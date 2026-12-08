"""Grade one submission for one item.

A submission is a Lean file that declares, for item PXX, either
    theorem TLB.Sol.PXX.pos : TLB.PXX.stmt      (verdict "pos": the statement holds)
or  theorem TLB.Sol.PXX.neg : ¬ TLB.PXX.stmt    (verdict "neg": the statement is false)

The statement lives in the trusted module Challenges/PXX.lean. The grader never trusts
anything the submission says about the statement; it checks the submission against it.

Checks, in order (any failure stops grading):
  1. lint     reject banned constructs in the source (sorry, axioms, native code, macros, ...)
  2. build    compile submission + a grader-written Check.lean in a scratch copy of the project
  3. match    Check.lean ascribes the submission's theorem to the trusted statement
  4. axioms   `#print axioms` must be within the track's allow-list
  5. replay   `leanchecker` re-checks Check.lean's declarations in the kernel
Polarity vs. the answer key is reported, not graded: a kernel-checked proof of the
"wrong" polarity means the item or its key is wrong, so it opens an erratum.

NOT a sandbox. Lean elaboration can run code. Lint bans the obvious routes (#eval, run_cmd,
initialize, ...), but adversarial submissions must still be graded in a network-less
container. Comparator (export + independent replay) is the next layer; see README.

Usage:
  python3 grader/grade.py --item P06 --solution path/Sol.lean --verdict neg [--track kernel]
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Source-level bans. Word-boundary regexes, applied after stripping comments and strings.
BANNED = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b",
    r"\+native\b", r"\bnative\s*:=", r"\bimplemented_by\b", r"\bextern\b", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bcsimp\b", r"\brun_elab\b", r"\brun_cmd\b", r"\brun_meta\b",
    r"#eval\b", r"#exit\b", r"\binitialize\b", r"\bbuiltin_initialize\b",
    r"\bmacro\b", r"\bmacro_rules\b", r"\bsyntax\b", r"\belab\b", r"\belab_rules\b",
    r"\bnotation\b", r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b",
    r"\binstance\b", r"\battribute\b", r"\bdebug\.", r"\bprivate\b",
    r"\bLean\.(Elab|Meta|Compiler)\b", r"\bofReduceBool\b", r"\btrustCompiler\b",
]
# Options a legitimate proof may need (the wall-clock timeout bounds them); all others banned.
ALLOWED_OPTIONS = {"maxRecDepth", "maxHeartbeats"}
TRACK_IMPORTS = {
    "kernel": {"LayoutCore", "Init"},
    "bv_decide": {"LayoutCore", "Init", "Std.Tactic.BVDecide"},
}


def strip_comments_and_strings(src):
    out, i, depth = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = len(src) if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


def lint(src, item, track):
    code = strip_comments_and_strings(src)
    for pat in BANNED:
        m = re.search(pat, code)
        if m:
            return f"banned construct {m.group(0)!r}"
    for opt in re.findall(r"\bset_option\s+([\w.]+)", code):
        if opt not in ALLOWED_OPTIONS:
            return f"set_option {opt!r} not allowed"
    allowed = TRACK_IMPORTS[track] | {f"Challenges.{item}"}
    for imp in re.findall(r"^\s*import\s+(\S+)", code, flags=re.M):
        if imp not in allowed:
            return f"import {imp!r} not allowed on track {track!r}"
    if re.search(rf"\bTLB\.{item}\b\s*:=|namespace\s+TLB\.{item}\b", code):
        return "submission may not (re)define the challenge namespace"
    return None


def make_workspace():
    ws = tempfile.mkdtemp(prefix="tlb-grade-")
    for name in ["lakefile.toml", "lean-toolchain", "LayoutCore.lean", "Challenges.lean"]:
        shutil.copy(os.path.join(ROOT, name), ws)
    for d in ["LayoutCore", "Challenges"]:
        shutil.copytree(os.path.join(ROOT, d), os.path.join(ws, d))
    # Reuse compiled trusted modules; Reference oleans are deliberately not copied.
    src_build = os.path.join(ROOT, ".lake", "build")
    if os.path.isdir(src_build):
        shutil.copytree(src_build, os.path.join(ws, ".lake", "build"),
                        ignore=shutil.ignore_patterns("Reference*", "Submission*"))
    with open(os.path.join(ws, "lakefile.toml"), "a", encoding="utf-8") as f:
        f.write('\n[[lean_lib]]\nname = "Submission"\nglobs = ["Submission.+"]\n')
    os.makedirs(os.path.join(ws, "Submission"))
    return ws


def run(cmd, cwd, timeout):
    try:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, f"timeout after {timeout}s"


def grade(item, solution_src, verdict, track="kernel", timeout=600, key=None, ws=None,
          _lint=True):
    t0 = time.time()
    res = {"item": item, "verdict": verdict, "track": track, "status": "fail"}

    def done(reason=None, **kw):
        res.update(kw)
        if reason:
            res["reason"] = reason
        res["seconds"] = round(time.time() - t0, 2)
        if res["status"] == "pass" and key is not None:
            res["polarity_matches_key"] = (verdict == ("pos" if key else "neg"))
        return res

    if verdict not in ("pos", "neg"):
        return done("verdict must be 'pos' or 'neg'")
    why = lint(solution_src, item, track) if _lint else None
    if why:
        return done("lint: " + why)

    own_ws = ws is None
    ws = ws or make_workspace()
    try:
        with open(os.path.join(ws, "Submission", "Sol.lean"), "w", encoding="utf-8") as f:
            f.write(solution_src)
        target = f"TLB.{item}.stmt" if verdict == "pos" else f"¬ TLB.{item}.stmt"
        check = (f"import Challenges.{item}\nimport Submission.Sol\n\n"
                 f"theorem _tlb_check : {target} := TLB.Sol.{item}.{verdict}\n\n"
                 f"#print axioms _tlb_check\n")
        with open(os.path.join(ws, "Submission", "Check.lean"), "w", encoding="utf-8") as f:
            f.write(check)

        code, out = run(["lake", "build", "Submission.Check"], ws, timeout)
        if code != 0:
            errs = [l for l in out.splitlines() if "error" in l][:5]
            stage = "match" if "Submission/Check.lean" in out and "Sol.lean" not in "\n".join(errs) else "build"
            # Full compiler messages (minus Lake's trace noise), for feedback to agents.
            log = "\n".join(l for l in out.splitlines()
                            if not l.startswith(("trace:", "✔", "⣿")))[-6000:]
            return done(f"{stage}: " + (" | ".join(errs) or out[-500:]), log=log)

        m = re.search(r"'_tlb_check' depends on axioms: \[([^\]]*)\]", out)
        axioms = [a.strip() for a in m.group(1).split(",")] if m else []
        if not m and "does not depend on any axioms" not in out:
            return done("axioms: could not read #print axioms output")
        bad = []
        for a in axioms:
            if a in STD_AXIOMS:
                continue
            if track == "bv_decide" and "._native.bv_decide." in a:
                continue
            bad.append(a)
        if bad:
            return done(f"axioms: not allowed on track {track!r}: {bad}", axioms=axioms)

        code, out = run(["lake", "env", "leanchecker", "Submission.Check"], ws, timeout)
        if code != 0:
            return done("replay: " + out[-500:], axioms=axioms)
        res["status"] = "pass"
        return done(axioms=axioms)
    finally:
        if own_ws:
            shutil.rmtree(ws, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--item", required=True)
    ap.add_argument("--solution", required=True)
    ap.add_argument("--verdict", required=True, choices=["pos", "neg"])
    ap.add_argument("--track", default="kernel", choices=["kernel", "bv_decide"])
    ap.add_argument("--timeout", type=int, default=600)
    a = ap.parse_args()
    meta_path = os.path.join(ROOT, "items", f"{a.item}.json")
    key = json.load(open(meta_path, encoding="utf-8"))["key"] if os.path.exists(meta_path) else None
    r = grade(a.item, open(a.solution, encoding="utf-8").read(), a.verdict, a.track, a.timeout, key)
    print(json.dumps(r, indent=2, ensure_ascii=False))
    sys.exit(0 if r["status"] == "pass" else 1)


if __name__ == "__main__":
    main()
