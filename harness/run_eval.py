"""Run AI models against the benchmark and grade every attempt with the real grader.

For each (model, item, trial) the model gets the agent-facing task (tasks/PXX.md) plus the
trusted library source (LayoutCore/Basic.lean). It answers with one Lean file. The harness
grades it with grader/grade.py (kernel track). On failure, the grader's reason and compiler
output go back to the model, which may revise, up to --attempts times.

Recorded per attempt: verdict, grade status and reason, tokens, cost, latency. Answer keys
never reach the model; they are used only to score verdicts afterwards.

Usage (from the repo root, in Linux/WSL with Lean on PATH):
  python3 harness/run_eval.py --models claude-haiku-5-5 claude-sonnet-5-5 claude-opus-5-5
  python3 harness/run_eval.py --models mock          # free dry run with reference proofs
Credentials: ANTHROPIC_API_KEY or an `ant auth login` profile (read by the SDK).
"""
import argparse
import concurrent.futures as cf
import datetime
import glob
import json
import os
import re
import sys
import threading
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "grader"))
from grade import ROOT, grade, make_workspace  # noqa: E402

# $ per 1M tokens: input, output. Cache writes bill 1.25x input; cache reads 0.1x input.
PRICES = {
    "claude-haiku-5-5": (0.10, 0.50),
    "claude-sonnet-5-5": (2.00, 10.00),
    "claude-opus-5-5": (4.00, 20.00),
    "mock": (0.0, 0.0),
}

SYSTEM_TEMPLATE = """You are an expert Lean 4 theorem prover taking a benchmark task.

Environment: Lean 4 toolchain leanprover/lean4:v4.36.0, Lean core and Std only (no Mathlib).
The task statement is about `LayoutCore`, a model of the Triton GPU compiler's LinearLayout.
Its full source is below; you cannot modify it.

How to answer:
- Decide whether the statement is true (prove `pos`) or false (prove `neg`) when the task
  asks you to decide; otherwise prove `pos`.
- Reply with exactly one complete Lean file inside a single ```lean code block. It must start
  with `import Challenges.PXX` and declare `theorem pos` or `theorem neg` inside
  `namespace TLB.Sol.PXX`. You may add helper definitions and lemmas.
- Your file is compiled and kernel-checked. If it fails, you will get the error messages and
  may submit a corrected complete file.

=== LayoutCore/Basic.lean ===
{library}
=== end of LayoutCore/Basic.lean ==="""

USER_TEMPLATE = """{task}

Reply with your complete solution file in one ```lean code block."""

FEEDBACK_TEMPLATE = """Your submission failed grading.

Stage and reason: {reason}

Compiler output:
{log}

Submit a corrected, complete Lean file in one ```lean code block."""


def extract_lean(text):
    blocks = re.findall(r"```lean[^\n]*\n(.*?)```", text, flags=re.S)
    return blocks[-1] if blocks else None


def detect_verdict(src):
    pos = re.search(r"\btheorem\s+pos\b", src) is not None
    neg = re.search(r"\btheorem\s+neg\b", src) is not None
    if pos == neg:
        return None
    return "pos" if pos else "neg"


def normalize(item, src):
    """Fix the answer's packaging, never its content, the way prover evaluations usually do:
    add a missing `import Challenges.PXX`, name the main theorem `pos`/`neg` by its type,
    and wrap the file in `namespace TLB.Sol.PXX`. Safe because the grader still checks the
    renamed theorem against the trusted statement; a wrong proof still fails.
    Returns (source, list of fixes applied)."""
    fixes = []
    if not re.search(rf"^\s*import\s+Challenges\.{item}\b", src, flags=re.M):
        src = f"import Challenges.{item}\n" + src
        fixes.append("added import")
    if detect_verdict(src) is None:
        # theorem/lemma <name> : TLB.PXX.stmt   or   : ¬ TLB.PXX.stmt  (optionally parenthesized)
        pat = re.compile(rf"\b(theorem|lemma)\s+([^\s:({{\[]+)(\s*:\s*)(¬\s*\(?\s*)?TLB\.{item}\.stmt\b")
        hits = list(pat.finditer(src))
        names = {m.group(2) for m in hits}
        if len(hits) == 1 or (hits and names <= {"pos", "neg"} and len(names) == 1):
            m = hits[-1]
            verdict = "neg" if m.group(4) else "pos"
            src = src[:m.start()] + f"theorem {verdict}{m.group(3)}{m.group(4) or ''}TLB.{item}.stmt" + src[m.end():]
            fixes.append(f"renamed {m.group(2)!r} to {verdict!r}")
    if not re.search(rf"^\s*namespace\s+TLB\.Sol\.{item}\b", src, flags=re.M):
        lines = src.split("\n")
        head = 0
        while head < len(lines) and (lines[head].strip().startswith("import") or not lines[head].strip()):
            head += 1
        body = "\n".join(lines[head:]).rstrip()
        src = ("\n".join(lines[:head]).rstrip() + f"\n\nopen LayoutCore\n\nnamespace TLB.Sol.{item}\n\n"
               + body + f"\n\nend TLB.Sol.{item}\n")
        fixes.append("wrapped in namespace")
    return src, fixes


def cost_of(model, usage):
    pin, pout = PRICES[model]
    inp = usage.get("input_tokens", 0) or 0
    cw = usage.get("cache_creation_input_tokens", 0) or 0
    cr = usage.get("cache_read_input_tokens", 0) or 0
    out = usage.get("output_tokens", 0) or 0
    return (inp * pin + cw * pin * 1.25 + cr * pin * 0.1 + out * pout) / 1e6


class MockModel:
    """Free stand-in for a model: first submits `sorry`, then the reference proof.
    Exercises extraction, grading, the feedback loop and logging without API calls."""

    def respond(self, item, messages):
        n_assistant = sum(1 for m in messages if m["role"] == "assistant")
        key = json.load(open(os.path.join(ROOT, "items", f"{item}.json"), encoding="utf-8"))["key"]
        verdict = "pos" if key else "neg"
        if n_assistant == 0:
            goal = f"TLB.{item}.stmt" if key else f"¬ TLB.{item}.stmt"
            src = (f"import Challenges.{item}\nnamespace TLB.Sol.{item}\n"
                   f"theorem {verdict} : {goal} := sorry\nend TLB.Sol.{item}\n")
        else:
            src = open(os.path.join(ROOT, "Reference", f"{item}.lean"), encoding="utf-8").read()
        text = f"Verdict: {verdict}.\n```lean\n{src}```"
        return {"text": text, "content": text, "stop_reason": "end_turn", "usage": {},
                "model": "mock"}


class ClaudeModel:
    def __init__(self, model, effort, max_tokens):
        import anthropic
        self.anthropic = anthropic
        self.client = anthropic.Anthropic(max_retries=4)
        self.model, self.effort, self.max_tokens = model, effort, max_tokens

    def respond(self, item, messages, system):
        # Streaming avoids HTTP timeouts on long responses. Thinking is adaptive by default
        # on these models; effort is set explicitly so every model runs at the same level.
        # No refusal fallbacks: a fallback would let a different model answer and corrupt
        # the per-model comparison. Refusals are recorded as failures instead.
        with self.client.messages.stream(
            model=self.model,
            max_tokens=self.max_tokens,
            system=[{"type": "text", "text": system, "cache_control": {"type": "ephemeral"}}],
            messages=messages,
            output_config={"effort": self.effort},
        ) as stream:
            msg = stream.get_final_message()
        text = "".join(b.text for b in msg.content if b.type == "text")
        u = msg.usage
        usage = {"input_tokens": u.input_tokens, "output_tokens": u.output_tokens,
                 "cache_creation_input_tokens": u.cache_creation_input_tokens,
                 "cache_read_input_tokens": u.cache_read_input_tokens}
        return {"text": text, "content": msg.content, "stop_reason": msg.stop_reason,
                "usage": usage, "model": msg.model, "request_id": msg._request_id}


class OpenAICompatModel:
    """Open-weight models behind an OpenAI-compatible server (Ollama, vLLM, llama.cpp).

    The system text is folded into the first user turn, because some open models' chat
    templates have no system role; every open model gets the identical prompt this way.
    Reasoning between <think> tags is dropped from the history (as Qwen3 recommends) so later
    attempts fit in the context window."""

    THINK = re.compile(r"<think>.*?</think>", flags=re.S)

    def __init__(self, model, base_url, max_tokens, temperature, top_p):
        from openai import OpenAI
        self.client = OpenAI(base_url=base_url, api_key="unused", timeout=3600, max_retries=2)
        self.model, self.max_tokens = model, max_tokens
        self.temperature, self.top_p = temperature, top_p

    def respond(self, item, messages, system):
        msgs = [dict(m) for m in messages]
        msgs[0]["content"] = system + "\n\n" + msgs[0]["content"]
        r = self.client.chat.completions.create(
            model=self.model, messages=msgs, max_tokens=self.max_tokens,
            temperature=self.temperature, top_p=self.top_p)
        choice = r.choices[0]
        raw = choice.message.content or ""
        # Some servers return the reasoning in a separate field instead of <think> tags.
        extra = getattr(choice.message, "model_extra", None) or {}
        reasoning = extra.get("reasoning") or extra.get("reasoning_content") or ""
        text = self.THINK.sub("", raw)
        if "<think>" in text:            # reasoning never closed: no final answer was written
            text = ""
        stop = {"stop": "end_turn", "length": "max_tokens"}.get(choice.finish_reason,
                                                                choice.finish_reason)
        usage = {"input_tokens": r.usage.prompt_tokens if r.usage else 0,
                 "output_tokens": r.usage.completion_tokens if r.usage else 0}
        return {"text": text, "content": text, "stop_reason": stop, "usage": usage,
                "model": r.model, "raw": (reasoning + "\n" + raw).strip()}


class Budget:
    def __init__(self, limit):
        self.limit, self.spent, self.lock = limit, 0.0, threading.Lock()

    def add(self, x):
        with self.lock:
            self.spent += x

    def exhausted(self):
        with self.lock:
            return self.spent >= self.limit


_local = threading.local()


def workspace():
    if not hasattr(_local, "ws"):
        _local.ws = make_workspace()   # one grading workspace per worker thread
    return _local.ws


def run_one(model_name, item, trial, args, system, budget, log_lock, out_dir):
    meta = json.load(open(os.path.join(ROOT, "items", f"{item}.json"), encoding="utf-8"))
    task = open(os.path.join(ROOT, "tasks", f"{item}.md"), encoding="utf-8").read()
    if model_name == "mock":
        model = MockModel()
    elif args.backend == "openai":
        model = OpenAICompatModel(model_name, args.base_url, args.max_tokens,
                                  args.temperature, args.top_p)
    else:
        model = ClaudeModel(model_name, args.effort, args.max_tokens)
    messages = [{"role": "user", "content": USER_TEMPLATE.format(task=task)}]
    transcript = []
    solved_at = None
    for attempt in range(1, args.attempts + 1):
        if budget.exhausted():
            break
        if args.deadline and time.time() > args.deadline:
            print(f"[{model_name}] {item}: deadline reached, not starting attempt {attempt}", flush=True)
            break
        t0 = time.time()
        rec = {"model": model_name, "item": item, "trial": trial, "attempt": attempt,
               "tier": meta["tier"], "kind": meta["kind"], "key": meta["key"],
               "calibration": meta.get("calibration")}
        try:
            r = model.respond(item, messages) if model_name == "mock" else \
                model.respond(item, messages, system)
        except Exception as e:  # network/API failure: record and stop this item
            rec.update(status="api_error", reason=f"{type(e).__name__}: {e}"[:500])
            with log_lock, open(os.path.join(out_dir, "attempts.jsonl"), "a", encoding="utf-8") as f:
                f.write(json.dumps(rec) + "\n")
            break
        rec["api_seconds"] = round(time.time() - t0, 1)
        rec["usage"] = r["usage"]
        rec["cost_usd"] = round(cost_of(model_name, r["usage"]), 5) if model_name in PRICES else 0.0
        rec["stop_reason"] = r["stop_reason"]
        rec["served_by"] = r["model"]
        budget.add(rec["cost_usd"])
        messages.append({"role": "assistant", "content": r["content"]})
        transcript.append({"role": "assistant", "text": r["text"], "raw": r.get("raw", r["text"])})

        # The final answer's last ```lean block; failing that, the last one in the reasoning.
        src = extract_lean(r["text"])
        if src is None and r.get("raw") and r["stop_reason"] == "end_turn":   # not a cut-off draft
            src = extract_lean(r["raw"])
            if src is not None:
                rec["extracted_from_reasoning"] = True
        fixes = []
        if src is not None and model_name != "mock":
            src, fixes = normalize(item, src)
            if fixes:
                rec["normalized"] = fixes
        verdict = detect_verdict(src) if src else None
        rec["verdict"] = verdict
        if r["stop_reason"] == "refusal":
            rec.update(status="refusal", reason="model refused")
            feedback = None
        elif src is None and r["stop_reason"] == "max_tokens":
            rec.update(status="fail", reason="length: hit the output token limit before a final answer")
            feedback = FEEDBACK_TEMPLATE.format(
                reason=rec["reason"] + ". Think more briefly and give the final file sooner.",
                log="(not compiled)")
        elif src is None:
            rec.update(status="fail", reason="format: no ```lean block in the reply")
            feedback = FEEDBACK_TEMPLATE.format(reason=rec["reason"], log="(not compiled)")
        elif verdict is None:
            rec.update(status="fail", reason="format: declare exactly one of `theorem pos` / `theorem neg`")
            feedback = FEEDBACK_TEMPLATE.format(reason=rec["reason"], log="(not compiled)")
        else:
            g = grade(item, src, verdict, track="kernel", timeout=args.grade_timeout,
                      key=meta["key"], ws=workspace())
            rec.update(status=g["status"], reason=g.get("reason"), axioms=g.get("axioms"),
                       grade_seconds=g["seconds"])
            feedback = FEEDBACK_TEMPLATE.format(reason=g.get("reason"),
                                                log=g.get("log", "(no compiler output)"))
            if fixes:   # line numbers in the errors refer to the normalized file: show it
                feedback = (f"(The harness normalized your file: {', '.join(fixes)}. "
                            f"Graded file:\n```lean\n{src}```)\n\n" + feedback)
        with log_lock, open(os.path.join(out_dir, "attempts.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(rec) + "\n")
        out_tok = (rec.get("usage") or {}).get("output_tokens", 0)
        print(f"[{model_name}] {item} t{trial} a{attempt}: {rec['status']} verdict={verdict} "
              f"out={out_tok}tok {rec['api_seconds']}s {rec.get('reason') or ''}"[:200], flush=True)
        if rec["status"] == "pass":
            solved_at = attempt
            break
        if feedback is None:
            break
        messages.append({"role": "user", "content": feedback})
        transcript.append({"role": "user", "text": feedback})

    tdir = os.path.join(out_dir, "transcripts", model_name)
    os.makedirs(tdir, exist_ok=True)
    with open(os.path.join(tdir, f"{item}_t{trial}.json"), "w", encoding="utf-8") as f:
        json.dump({"item": item, "trial": trial, "solved_at": solved_at,
                   "first_user": messages[0]["content"], "turns": transcript}, f, indent=1)
    return solved_at


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--models", nargs="+", required=True)
    ap.add_argument("--items", nargs="*", help="default: every item in items/")
    ap.add_argument("--attempts", type=int, default=4, help="max attempts per item (with feedback)")
    ap.add_argument("--trials", type=int, default=1, help="independent runs per (model, item)")
    ap.add_argument("--backend", choices=["anthropic", "openai"], default="anthropic",
                    help="openai = any OpenAI-compatible server (Ollama, vLLM) for open models")
    ap.add_argument("--base-url", default="http://127.0.0.1:11434/v1")
    ap.add_argument("--temperature", type=float, default=0.6, help="openai backend only")
    ap.add_argument("--top-p", type=float, default=0.95, help="openai backend only")
    ap.add_argument("--effort", default="high", help="anthropic backend only")
    ap.add_argument("--max-tokens", type=int, default=64000)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--grade-timeout", type=int, default=300)
    ap.add_argument("--budget-usd", type=float, default=40.0, help="stop new calls past this spend")
    ap.add_argument("--deadline", type=float, default=0,
                    help="unix time after which no new attempt starts (0 = none)")
    ap.add_argument("--out", help="output dir (default results/<timestamp>)")
    a = ap.parse_args()
    for m in a.models:
        if a.backend == "anthropic" and m not in PRICES:
            sys.exit(f"unknown model {m!r}; add its prices to PRICES")
    items = a.items or sorted(os.path.basename(p)[:-5] for p in glob.glob(os.path.join(ROOT, "items", "P*.json")))
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    out_dir = a.out or os.path.join(ROOT, "results", stamp)
    os.makedirs(out_dir, exist_ok=True)
    library = open(os.path.join(ROOT, "LayoutCore", "Basic.lean"), encoding="utf-8").read()
    system = SYSTEM_TEMPLATE.format(library=library)
    with open(os.path.join(out_dir, "config.json"), "w", encoding="utf-8") as f:
        json.dump({"models": a.models, "items": items, "attempts": a.attempts, "trials": a.trials,
                   "backend": a.backend,
                   "effort": a.effort if a.backend == "anthropic" else None,
                   "temperature": a.temperature if a.backend == "openai" else None,
                   "top_p": a.top_p if a.backend == "openai" else None,
                   "max_tokens": a.max_tokens, "track": "kernel",
                   "started": stamp}, f, indent=2)
    budget, log_lock = Budget(a.budget_usd), threading.Lock()
    jobs = [(m, it, t) for t in range(1, a.trials + 1) for it in items for m in a.models]
    with cf.ThreadPoolExecutor(max_workers=a.workers) as ex:
        futs = [ex.submit(run_one, m, it, t, a, system, budget, log_lock, out_dir) for m, it, t in jobs]
        for f in futs:
            f.result()
    print(f"\nspent ${budget.spent:.2f}; results in {out_dir}")


if __name__ == "__main__":
    main()
