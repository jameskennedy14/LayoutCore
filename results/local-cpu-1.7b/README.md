# Local CPU run: Qwen3-1.7B vs. Kimina-Prover-Distill-1.7B

Run on 2026-12-08 on a laptop CPU (Intel i7-1260P, WSL2, 4 threads, no GPU) with
`harness/local_run.sh`. Full tables are in [summary.md](summary.md); every attempt is in
`<model>/attempts.jsonl` and the complete model outputs are in `<model>/transcripts/`.

## Setup

| | |
|---|---|
| Models | Qwen3-1.7B (general) and Kimina-Prover-Distill-1.7B (Project Numina; the same Qwen3-1.7B base, fine-tuned for Lean 4 proving). Both as Q4_K_M GGUF builds, served by Ollama 0.40.21 |
| Tasks | 8 of the 14 items: all 6 calibration items (P01, P02, P06, P07, P15, P21), which one bare tactic such as `decide` closes, plus 2 real-reasoning items (P03 witness, P18 bitwise induction) |
| Budget | 1 attempt per task, up to 3,072 output tokens, 12,288-token context, temperature 0.6, top-p 0.95 |
| Grading | Kernel track, the same grader as every other submission; answers normalized for packaging (import, namespace, theorem name) before grading |
| Speed | About 45 tokens/s reading the prompt and 3-9 tokens/s generating; roughly 10 minutes per task |

## Results

| | Qwen3-1.7B | Kimina-Prover-Distill-1.7B |
|---|---|---|
| Solved | 0/8 | 0/8 |
| Ran out of output tokens while still reasoning | 7 | 7 |
| Returned the challenge statement instead of a proof | 1 (P21) | 1 (P03) |
| Produced a Lean file the grader could check | 0/8 | 0/8 |
| Mean output tokens per attempt | 2,975 | 2,965 |

## What the transcripts show

- **Both models try to evaluate the definitions by hand.** On the calibration items they step
  through `mul`, `mulEntry`, `applyDim` and the list arithmetic in prose, as if they were the
  Lean kernel, and run out of budget before writing any Lean. Neither model mentions `decide`,
  `rfl` or `simp` on P01 or P02, although a single `decide` call proves all 6 calibration
  statements (P06 needs a raised recursion limit; see each item's `triviality_sweep`).
- **The Lean-specific fine-tune did not change that.** Kimina frames its answers like a prover
  ("We need to prove the statement ..."), but its failure counts match Qwen's exactly (7 out of
  budget, 1 echo). On P02 its output degenerates into a repeated fragment.
- **Both models once echoed the task** (copied the challenge file back with no proof).

## Limits

A single attempt per task, a 3,072-token budget and 4-bit quantization all favour failure, and
8 tasks is a small sample; this is a floor measurement for 1.7B models, not a ranking. Larger
budgets and models are covered by `harness/kaggle_run.py` (8B models on GPUs) and the Anthropic
backend of `harness/run_eval.py`.
