"""Summarize a run directory produced by harness/run_eval.py.

Metrics per model (each (item, trial) is one run):
  first-try    solved on attempt 1 (no feedback)
  w/ feedback  solved within the attempt limit, using grader feedback
  real / calib the same, split by the sweep's calibration flag (calib = one bare tactic closes it)
  verdict acc  on prove-or-disprove items: the first verdict the model declares matches the key
  cost         total $, and $ per solved run

Usage: python3 harness/summarize.py results/<run> [results/<run2> ...] [--out DIR]
Several run directories (e.g. one per model) are merged into one table.
"""
import collections
import json
import os
import sys


def pct(a, b):
    return f"{100 * a / b:.0f}% ({a}/{b})" if b else "-"


def main():
    args = sys.argv[1:]
    out = None
    if "--out" in args:
        i = args.index("--out")
        out = args[i + 1]
        args = args[:i] + args[i + 2:]
    dirs = args
    out = out or dirs[0]
    cfgs = [json.load(open(os.path.join(d, "config.json"), encoding="utf-8")) for d in dirs]
    cfg = dict(cfgs[0])
    cfg["models"] = [m for c in cfgs for m in c["models"]]
    rows = []
    for d in dirs:
        p = os.path.join(d, "attempts.jsonl")
        if os.path.exists(p):
            rows += [json.loads(l) for l in open(p, encoding="utf-8")]
    runs = collections.defaultdict(list)
    for r in rows:
        runs[(r["model"], r["item"], r["trial"])].append(r)

    summary = {}
    for model in cfg["models"]:
        mine = {k: sorted(v, key=lambda r: r["attempt"]) for k, v in runs.items() if k[0] == model}
        s = collections.Counter()
        cost = 0.0
        out_tokens = []
        for (_, item, _), atts in mine.items():
            first, calib = atts[0], atts[0]["calibration"]
            solved = any(a["status"] == "pass" for a in atts)
            first_ok = first["status"] == "pass"
            grp = "calib" if calib else "real"
            s["runs"] += 1
            s[f"runs_{grp}"] += 1
            s["first"] += first_ok
            s[f"first_{grp}"] += first_ok
            s["solved"] += solved
            s[f"solved_{grp}"] += solved
            declared = [a["verdict"] for a in atts if a.get("verdict")]
            if first["kind"] == "polarity_hidden" and declared:
                s["verdicts"] += 1          # first true/false answer the model committed to
                s["verdict_ok"] += declared[0] == ("pos" if first["key"] else "neg")
            s["refusals"] += any(a["status"] == "refusal" for a in atts)
            s["api_errors"] += any(a["status"] == "api_error" for a in atts)
            for a in atts:
                cost += a.get("cost_usd", 0) or 0
                if a.get("usage"):
                    out_tokens.append(a["usage"].get("output_tokens", 0))
                s["attempts"] += 1
                if a["status"] == "fail":
                    # stage before the colon: length, format, lint, build, match, axioms, replay
                    s["fail_" + (a.get("reason") or "unknown").split(":")[0].strip()] += 1
                s["graded"] += a["status"] in ("pass", "fail") and not (a.get("reason") or "").startswith(("length", "format"))
        row = collections.defaultdict(int, s)   # missing counts read as 0
        row.update(cost_usd=round(cost, 4),
                   mean_output_tokens=round(sum(out_tokens) / len(out_tokens)) if out_tokens else 0)
        summary[model] = row

    if cfg.get("backend") == "openai":
        setting = (f"open-weight models via an OpenAI-compatible server, temperature "
                   f"{cfg.get('temperature')}, top-p {cfg.get('top_p')}, max {cfg['max_tokens']} output tokens")
    else:
        setting = f"effort `{cfg.get('effort')}`"
    lines = [f"# Results: {', '.join(os.path.basename(os.path.normpath(d)) for d in dirs)}", "",
             f"Kernel track, {setting}, up to {cfg['attempts']} attempts with grader "
             f"feedback, {cfg['trials']} trial(s) per item, {len(cfg['items'])} items.", "",
             "| Model | First try | With feedback | Real items, first try | Real items, with feedback "
             "| Calibration, with feedback | Verdict accuracy | Avg output tokens | Cost | $/solved |",
             "|---|---|---|---|---|---|---|---|---|---|"]
    for model, s in summary.items():
        paid = s["cost_usd"] > 0
        per = f"${s['cost_usd'] / s['solved']:.3f}" if paid and s.get("solved") else "-"
        lines.append(
            f"| {model} | {pct(s['first'], s['runs'])} | {pct(s['solved'], s['runs'])} "
            f"| {pct(s['first_real'], s['runs_real'])} | {pct(s['solved_real'], s['runs_real'])} "
            f"| {pct(s['solved_calib'], s['runs_calib'])} | {pct(s['verdict_ok'], s['verdicts'])} "
            f"| {s['mean_output_tokens']} | {'$%.2f' % s['cost_usd'] if paid else 'free'} | {per} |")
    stages = ["length", "format", "lint", "build", "match", "axioms", "replay"]
    lines += ["", "## Where attempts failed", "",
              "`length` = ran out of output tokens; `format` = no usable Lean file; `lint`/`build`/"
              "`match`/`axioms`/`replay` = grader stages.", "",
              "| Model | Attempts | Reached the compiler | " + " | ".join(stages) + " |",
              "|---|---|---|" + "---|" * len(stages)]
    for model, s in summary.items():
        lines.append(f"| {model} | {s['attempts']} | {pct(s['graded'], s['attempts'])} | "
                     + " | ".join(str(s['fail_' + st]) for st in stages) + " |")
    lines += ["", "## Per item (attempt that passed; `-` = not solved)", "",
              "| Item | Calib | " + " | ".join(cfg["models"]) + " |",
              "|---|---|" + "---|" * len(cfg["models"])]
    for item in cfg["items"]:
        cells = []
        calib = None
        for model in cfg["models"]:
            outs = []
            for (m, it, t), atts in sorted(runs.items()):
                if m == model and it == item:
                    calib = atts[0]["calibration"]
                    p = [a["attempt"] for a in atts if a["status"] == "pass"]
                    outs.append(str(p[0]) if p else "-")
            cells.append(",".join(outs) or "?")
        lines.append(f"| {item} | {'yes' if calib else 'no'} | " + " | ".join(cells) + " |")
    text = "\n".join(lines) + "\n"
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, "summary.md"), "w", encoding="utf-8").write(text)
    json.dump(summary, open(os.path.join(out, "summary.json"), "w", encoding="utf-8"), indent=2)
    print(text)


if __name__ == "__main__":
    main()
