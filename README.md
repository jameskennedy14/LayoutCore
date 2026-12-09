# triton-layout-bench

[![CI](https://github.com/jameskennedy14/LayoutCore/actions/workflows/ci.yml/badge.svg)](https://github.com/jameskennedy14/LayoutCore/actions/workflows/ci.yml)

A Lean 4 theorem-proving benchmark for AI agents, built on the **linear layouts** of the
Triton GPU compiler. A Triton layout is a linear map over F2 (bits under XOR) that says
which register, thread (lane), warp and block holds which tensor element. Its implementation,
`LinearLayout`, is a small C++ library with a published theory (Linear Layouts, ASPLOS '26)
and a git history full of real bookkeeping bugs. Its Python bindings make it possible to
check this repo's model against the real C++.

An agent gets a statement about the model and must prove it, or decide whether it is true
and prove that answer. Every item ships with a kernel-checked reference solution, and the
grader accepts only proofs the Lean kernel checks with the standard axioms.

**Status: pilot, 14 items.** 8 need real reasoning (a witness, a structural refutation or an
induction); 6 are calibration items that one bare tactic closes.

## How it fits together

```
 Triton C++ LinearLayout ──(Python bindings)──┐
                                               ├─ diff/  differential test: 2,000 random cases,
 LayoutCore/Basic.lean (Lean model) ──────────┘          0 mismatches; a planted bug is caught
        │
        ├─ Challenges/PXX.lean   trusted statement  TLB.PXX.stmt
        ├─ Reference/PXX.lean    reference proof or refutation (graded like a submission)
        ├─ items/PXX.json        metadata: answer key, Triton PR/commit, sweep, calibration
        └─ tasks/PXX.md          agent-facing prompt (never contains the key)

 grader/grade.py   lint → build → statement match → axiom audit → kernel replay
```

## Quickstart

Linux or WSL (the Triton wheels are Linux-only).

```bash
# Lean: install elan; it reads lean-toolchain (leanprover/lean4:v4.36.0). No Mathlib.
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
lake build                      # model, challenges, references
make selftest                   # all references pass, all known cheats fail (~30 s)
make sweep                      # which items does one bare tactic close? (~2 min)

# Differential test against the real C++ (needs the Triton wheel)
python3 -m venv .venv && .venv/bin/pip install "triton==3.9.0"
make diff TRITON_PY=.venv/bin/python        # writes diff/RESULTS.json
make mutation TRITON_PY=.venv/bin/python    # planted bug must be caught

# Grade one submission
python3 grader/grade.py --item P10 --solution Reference/P10.lean --verdict neg
```

CI runs build, self-test, task drift check, differential test and mutation check on every push.

## Evaluating models

`harness/run_eval.py` gives a model the agent-facing task plus the library source, grades each
answer with the real grader (kernel track), and feeds the grader's errors back for up to
`--attempts` tries. Answer keys never reach the model. `harness/summarize.py` reports, per
model: first-try and with-feedback solve rates, split into real-reasoning vs. calibration
items, verdict accuracy on prove-or-disprove items, output tokens and cost.

- **Open-weight models, free:** `harness/kaggle_run.py` runs Qwen3-8B (general) and two
  Lean-specialized provers, Goedel-Prover-V2-8B and DeepSeek-Prover-V2-7B, on Kaggle's free
  T4 GPUs through Ollama's OpenAI-compatible API. In a Kaggle notebook (GPU T4 x2, Internet on):
  `!curl -sSL https://raw.githubusercontent.com/jameskennedy14/LayoutCore/main/harness/kaggle_run.py -o run.py && python -u run.py`
- **Any OpenAI-compatible server:** `--backend openai --base-url http://host:port/v1`.
- **Claude models:** `--backend anthropic` (needs `ANTHROPIC_API_KEY`).
- **Free dry run:** `--models mock` replays the reference proofs after a deliberate failure.
- **Small models on a laptop CPU:** `harness/local_run.sh` runs Qwen3-1.7B against its Lean-tuned
  twin Kimina-Prover-Distill-1.7B.

### Results so far

| Run | Models | Result |
|---|---|---|
| [local-cpu-1.7b](results/local-cpu-1.7b/README.md) | Qwen3-1.7B vs. Kimina-Prover-Distill-1.7B (same base, Lean-tuned), 8 tasks, 1 attempt, 3,072 tokens | Both 0/8. 14 of 16 attempts ran out of tokens while evaluating definitions by hand; neither model tried `decide`, which closes all 6 calibration tasks |

## Items

| ID | Tier | Kind | Key | Source | Calibration? |
|----|------|------|-----|--------|--------------|
| P01 | 1 | compute | T | `MultiplyOverlapping`: `operator*` interleaves bases | yes (`decide`) |
| P02 | 1 | compute | T | header swizzle: L(t,w) = (t, w xor t) | yes (`decide`) |
| P03 | 1 | witness | T | `InvertAndCompose_Simple`: ∃ C, C ∘ l2 = l1 | **no** |
| P05 | 1 | witness | T | `SharedSwizzled2D_MaxPhaseOnly`: ∃ two-sided inverse of a swizzled shared-memory layout | **no** |
| P06 | 2 | prove/disprove | F | PR #10066: mask `log2(8)-1` vs `7` | yes (`decide`, raised recursion limit) |
| P07 | 2 | prove/disprove | F | PR #11566: XOR vs ADD at the regression bases | yes (`decide`, `simp`) |
| P10 | 2 | prove/disprove | F | PR #11645: an identity-factored conversion exists | **no** |
| P11 | 2 | prove/disprove | T | PR #11645 (fixed spec): some conversion exists | **no** |
| P15 | 2 | prove/disprove | T | PR #7480: subview agrees where bit 4 is clear | yes (`decide`) |
| P16 | 3 | theorem | T | `apply` is F2-linear for every well-formed layout | **no** |
| P17 | 3 | theorem | T | `compose` spec: (L then O)(x) = O(L(x)) for every well-formed pair | **no** |
| P18 | 3 | theorem | T | x xor y = x + y ↔ x and y = 0, for all Nat | **no** |
| P20 | 3 | prove/disprove | F | header claim: L∘O surjective ⇒ L surjective | **no** |
| P21 | 1 | prove/disprove | F | header claim: `[reg,lane] * [lane,reg]` is rejected | yes (`decide`) |

"Calibration" is measured, not assigned: `grader/sweep.py` tries `decide` (default and raised
recursion limit), `simp`, `simp_all; decide`, `omega`, `grind` and `bv_decide` in both
polarities, and sets `calibration: true` if any one of them closes the item. Headline scores
should exclude calibration items. Every polarity the sweep found agrees with the answer key.

## Design decisions

- **Model the C++, not the paper.** Real layout bugs live in bookkeeping: dimension names,
  dimension order, sizes and well-formedness. A bare F2 matrix cannot express them. Dims are
  `Nat` tags, sizes are stored as log2, order matters, and every function is structurally
  recursive so the Lean kernel can evaluate it.
- **Check the model against the real code.** The differential test compares `apply`,
  `compose`, `operator*`, surjectivity and injectivity with Triton's C++ on random
  well-formed layouts. A mutation check plants a bug in the model and requires the test to
  fail, so "0 mismatches" means something.
- **The harness owns every statement.** Submissions name `TLB.Sol.PXX.pos` or `.neg`, and
  the grader's `Check.lean` assigns that to the trusted `TLB.PXX.stmt`. A proof of a
  different statement fails to type-check.
- **Paired, polarity-hidden items.** P10 (false) and P11 (true) come from the same bug, so
  the polarity carries no signal. A kernel-checked proof of the polarity opposite the key
  is impossible unless the item is wrong, so such a result opens an erratum.
- **Witnesses over enumeration.** `decide` cannot search for an object, so items like P03,
  P05 and P11 make the agent construct one (e.g. undo a swizzle by solving over F2).
- **Trust policy.** On the headline (kernel) track, `#print axioms` may show only `propext`,
  `Classical.choice` and `Quot.sound`. On Lean 4.36.0, `bv_decide` adds axioms named
  `*._native.bv_decide.*`, which the separate bv_decide track allows. `native_decide` is
  rejected everywhere.

## Findings so far

Both are kernel-checked in the model and reproduced against Triton's C++ through the
triton 3.9.0 wheel. Neither has been reported upstream yet.

- **`supremum` does not error on opposite orders.** `LayoutUtils.h` says `supremum` errors
  for `[a, b]` vs `[b, a]`, which `operator*` relies on to reject incompatible dim orders.
  The code returns `[a, b]`, and the wheel accepts `[register, lane] * [lane, register]`
  (item P21). This could be a documentation fix or a missing check.
- **Compose surjectivity header.** The `compose` header documents an "iff" for
  surjectivity. Its "only if" half is false (item P20, refuted with a 2-dim example).

## Limitations

- **Not a sandbox.** Lean elaboration can run code. The lint blocks the known routes, but
  adversarial submissions must still be graded in a network-less container.
- **Replay is not independent.** `leanchecker` re-checks the check module's declarations in
  the same kernel. Export-and-replay (Comparator or nanoda) is the next layer.
- **Small pilot.** Too small for leaderboard claims. Items lifted from Triton's public tests
  are labelled `from_public_test` (contamination risk).

## Roadmap

1. Remaining pilot items: `divideLeft` and its soundness theorem (P04, P19), the #9873
   permutation check (P08, P09), #5468 reshape vs. transpose (P12), #6669 size re-inference
   (P13), #5476 elements per thread (P14). These need new model functions plus differential
   coverage from a source-built Triton, since the bindings don't expose them.
2. Baselines: two agents at pass@1 and pass@3 on the non-calibration items.
3. A generator of fresh items from random layouts, with a held-out split.
