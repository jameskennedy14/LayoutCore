"""Triviality sweep: which items does a single automation tactic close, in either polarity?

Following VeriSoftBench/NTP4VC practice, an item that one bare tactic closes is calibration,
not signal. Results are written into items/PXX.json under "triviality_sweep".

Usage: python3 grader/sweep.py [--timeout 60]
"""
import argparse
import glob
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grade import ROOT, grade, make_workspace  # noqa: E402

TACTICS = {
    "decide": ("kernel", "by decide"),
    "decide_deep": ("kernel", "by decide"),           # same, with maxRecDepth raised
    "simp": ("kernel", "by simp"),
    "simp_all_decide": ("kernel", "by simp_all <;> decide"),
    "omega": ("kernel", "by omega"),
    "grind": ("kernel", "by grind"),
    "bv_decide": ("bv_decide", "by bv_decide"),
}


def submission(item, verdict, tactic, body):
    goal = f"TLB.{item}.stmt" if verdict == "pos" else f"¬ TLB.{item}.stmt"
    imp = "import Std.Tactic.BVDecide\n" if tactic == "bv_decide" else ""
    opt = "set_option maxRecDepth 100000 in\n" if tactic == "decide_deep" else ""
    unfold = f"unfold TLB.{item}.stmt; " if body.startswith("by ") else ""
    return (f"import Challenges.{item}\n{imp}open LayoutCore\nnamespace TLB.Sol.{item}\n{opt}"
            f"theorem {verdict} : {goal} := by {unfold}{body[3:]}\nend TLB.Sol.{item}\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--timeout", type=int, default=60)
    a = ap.parse_args()
    ws = make_workspace()
    for meta_path in sorted(glob.glob(os.path.join(ROOT, "items", "P*.json"))):
        meta = json.load(open(meta_path, encoding="utf-8"))
        item, row = meta["id"], {}
        for name, (track, body) in TACTICS.items():
            closed = []
            for verdict in ("pos", "neg"):
                r = grade(item, submission(item, verdict, name, body), verdict, track,
                          a.timeout, ws=ws)
                if r["status"] == "pass":
                    closed.append(verdict)
            row[name] = closed or "fail"
        meta["triviality_sweep"] = row
        trivial = sorted({t for t, v in row.items() if v != "fail"})
        # Calibration = some single bare tactic closes it. Headline scores exclude these.
        meta["calibration"] = bool(trivial)
        json.dump(meta, open(meta_path, "w", encoding="utf-8", newline="\n"), indent=2, ensure_ascii=False)
        print(f"{item}  tier {meta['tier']}  closed by: {', '.join(trivial) or '-'}")


if __name__ == "__main__":
    main()
