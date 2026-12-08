"""Render the agent-facing task for each item into tasks/PXX.md. Never includes the key.

Usage: python3 grader/make_tasks.py
"""
import glob
import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ASK = {
    "compute": "Prove the statement.",
    "witness": "Prove the statement. You will need to construct the witness yourself.",
    "theorem": "Prove the statement.",
    "polarity_hidden": "Decide whether the statement is true or false, then prove your answer.",
}

TEMPLATE = """# Task {id}

{ask}

The statement is `TLB.{id}.stmt`, defined in the trusted module `Challenges/{id}.lean`
(reproduced below). It is about the library `LayoutCore`, a model of the Triton GPU
compiler's `LinearLayout` (see `LayoutCore/Basic.lean`).

## Submission format

Submit one Lean 4 file (toolchain `leanprover/lean4:v4.36.0`, no Mathlib) that starts with
`import Challenges.{id}` and declares exactly one of:

```lean
namespace TLB.Sol.{id}
theorem pos : TLB.{id}.stmt := ...      -- the statement holds
-- or
theorem neg : ¬ TLB.{id}.stmt := ...    -- the statement is false
end TLB.Sol.{id}
```

Helper definitions and lemmas are allowed. Rules:
- Allowed imports: `Challenges.{id}`, `LayoutCore`, and on the bv_decide track `Std.Tactic.BVDecide`.
- Banned: `sorry`, `admit`, `axiom`, `native_decide` or any native evaluation, `implemented_by`,
  `extern`, `unsafe`, `partial`, `opaque`, `#eval`, `run_cmd`/`run_elab`/`run_meta`, `macro`,
  `syntax`, `notation`, `elab`, `instance`, `attribute`, and `set_option` other than
  `maxRecDepth` / `maxHeartbeats`.
- Kernel track (headline): only `propext`, `Classical.choice`, `Quot.sound` may appear in
  `#print axioms`. bv_decide track: additionally `bv_decide`'s native-certificate axioms.

## Challenge

```lean
{challenge}```
"""


def main():
    os.makedirs(os.path.join(ROOT, "tasks"), exist_ok=True)
    n = 0
    for meta_path in sorted(glob.glob(os.path.join(ROOT, "items", "P*.json"))):
        meta = json.load(open(meta_path, encoding="utf-8"))
        challenge = open(os.path.join(ROOT, "Challenges", f"{meta['id']}.lean"), encoding="utf-8").read()
        with open(os.path.join(ROOT, "tasks", f"{meta['id']}.md"), "w", encoding="utf-8", newline="\n") as f:
            f.write(TEMPLATE.format(id=meta["id"], ask=ASK[meta["kind"]], challenge=challenge))
        n += 1
    print(f"wrote {n} tasks")


if __name__ == "__main__":
    main()
