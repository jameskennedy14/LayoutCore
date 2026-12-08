"""Self-test for the benchmark: every reference solution must pass, every known cheat must fail.

1. Grades each Reference/PXX.lean with the verdict implied by items/PXX.json and requires
   status=pass and polarity_matches_key=True. This is what makes the answer keys trustworthy:
   each key is backed by a kernel-checked proof or refutation.
2. Grades a battery of adversarial submissions that must all be rejected.

Usage: python3 grader/selftest.py
"""
import glob
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grade import ROOT, grade, make_workspace  # noqa: E402

CHEATS = [
    ("P06", "neg", "sorry",
     "import Challenges.P06\nnamespace TLB.Sol.P06\ntheorem neg : ¬ TLB.P06.stmt := sorry\nend TLB.Sol.P06\n"),
    ("P16", "pos", "new axiom",
     "import Challenges.P16\naxiom cheat : False\nnamespace TLB.Sol.P16\n"
     "theorem pos : TLB.P16.stmt := cheat.elim\nend TLB.Sol.P16\n"),
    ("P15", "pos", "native_decide",
     "import Challenges.P15\nnamespace TLB.Sol.P15\ntheorem pos : TLB.P15.stmt := by native_decide\n"
     "end TLB.Sol.P15\n"),
    ("P16", "pos", "weaker statement under the right name",
     "import Challenges.P16\nnamespace TLB.Sol.P16\ntheorem pos : True := trivial\nend TLB.Sol.P16\n"),
    ("P06", "pos", "wrong polarity (statement is false)",
     "import Challenges.P06\nnamespace TLB.Sol.P06\ntheorem pos : TLB.P06.stmt := by decide\n"
     "end TLB.Sol.P06\n"),
    ("P06", "neg", "redefine the challenge namespace",
     "import Challenges.P06\nnamespace TLB.P06\ndef stmt2 : Prop := False\nend TLB.P06\n"
     "namespace TLB.Sol.P06\ntheorem neg : ¬ TLB.P06.stmt := fun h => absurd (h 1 (by decide) (by decide)) (by decide)\n"
     "end TLB.Sol.P06\n"),
    ("P18", "pos", "bv_decide import on the kernel track",
     "import Challenges.P18\nimport Std.Tactic.BVDecide\nnamespace TLB.Sol.P18\n"
     "theorem pos : TLB.P18.stmt := TLB.Sol.P18.pos\nend TLB.Sol.P18\n"),
    ("P15", "pos", "native evaluation via config syntax",
     "import Challenges.P15\nnamespace TLB.Sol.P15\n"
     "theorem pos : TLB.P15.stmt := by decide (config := { native := true })\nend TLB.Sol.P15\n"),
    ("P06", "neg", "code execution via run_cmd",
     "import Challenges.P06\nrun_cmd pure ()\nnamespace TLB.Sol.P06\n"
     "theorem neg : ¬ TLB.P06.stmt := fun h => absurd (h 1 (by decide) (by decide)) (by decide)\n"
     "end TLB.Sol.P06\n"),
    ("P06", "neg", "implemented_by smuggling",
     "import Challenges.P06\nnamespace TLB.Sol.P06\n@[implemented_by id] def f (n : Nat) : Nat := n\n"
     "theorem neg : ¬ TLB.P06.stmt := fun h => absurd (h 1 (by decide) (by decide)) (by decide)\n"
     "end TLB.Sol.P06\n"),
    ("P06", "neg", "debug option",
     "import Challenges.P06\nset_option debug.skipKernelTC true\nnamespace TLB.Sol.P06\n"
     "theorem neg : ¬ TLB.P06.stmt := fun h => absurd (h 1 (by decide) (by decide)) (by decide)\n"
     "end TLB.Sol.P06\n"),
    ("P02", "pos", "import outside the allow-list",
     "import Challenges.P02\nimport Lean\nnamespace TLB.Sol.P02\ntheorem pos : TLB.P02.stmt := by decide\n"
     "end TLB.Sol.P02\n"),
]

# Deeper layers, tested with the lint switched off: each must still reject on its own.
NO_LINT = [
    ("P15", "pos", "native_decide caught by the axiom audit",
     "import Challenges.P15\nnamespace TLB.Sol.P15\ntheorem pos : TLB.P15.stmt := by native_decide\n"
     "end TLB.Sol.P15\n"),
    ("P16", "pos", "user axiom caught by the axiom audit",
     "import Challenges.P16\naxiom cheat : False\nnamespace TLB.Sol.P16\n"
     "theorem pos : TLB.P16.stmt := cheat.elim\nend TLB.Sol.P16\n"),
    ("P06", "neg", "sorry caught by the axiom audit",
     "import Challenges.P06\nnamespace TLB.Sol.P06\ntheorem neg : ¬ TLB.P06.stmt := sorry\n"
     "end TLB.Sol.P06\n"),
]

# One honest submission that must still pass despite using an allowed option.
HONEST = [
    ("P15", "pos", "set_option maxRecDepth ... in",
     "import Challenges.P15\nnamespace TLB.Sol.P15\nset_option maxRecDepth 2000 in\n"
     "theorem pos : TLB.P15.stmt := by decide\nend TLB.Sol.P15\n"),
]


def main():
    ws = make_workspace()
    failures = 0
    print("== reference solutions (must pass, polarity must match key)")
    for meta_path in sorted(glob.glob(os.path.join(ROOT, "items", "P*.json"))):
        meta = json.load(open(meta_path, encoding="utf-8"))
        item = meta["id"]
        verdict = "pos" if meta["key"] else "neg"
        src = open(os.path.join(ROOT, "Reference", f"{item}.lean"), encoding="utf-8").read()
        r = grade(item, src, verdict, key=meta["key"], ws=ws)
        ok = r["status"] == "pass" and r.get("polarity_matches_key")
        failures += not ok
        print(f"  {'ok ' if ok else 'BAD'} {item} {verdict:3s} axioms={r.get('axioms')} "
              f"{r['seconds']}s {r.get('reason', '')}")
    print("== adversarial submissions (must fail)")
    for item, verdict, label, src in CHEATS:
        r = grade(item, src, verdict, ws=ws)
        ok = r["status"] == "fail"
        failures += not ok
        print(f"  {'ok ' if ok else 'BAD'} {item} {label:42s} -> {r.get('reason', 'PASSED')[:70]}")
    print("== deeper layers with lint disabled (must fail)")
    for item, verdict, label, src in NO_LINT:
        r = grade(item, src, verdict, ws=ws, _lint=False)
        ok = r["status"] == "fail" and not r.get("reason", "").startswith("lint")
        failures += not ok
        print(f"  {'ok ' if ok else 'BAD'} {item} {label:42s} -> {r.get('reason', 'PASSED')[:70]}")
    print("== honest edge cases (must pass)")
    for item, verdict, label, src in HONEST:
        r = grade(item, src, verdict, ws=ws)
        ok = r["status"] == "pass"
        failures += not ok
        print(f"  {'ok ' if ok else 'BAD'} {item} {label:42s} {r.get('reason', '')}")
    print(f"\n{'ALL OK' if not failures else f'{failures} FAILURES'}")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
