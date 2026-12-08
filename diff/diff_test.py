"""Differential test: LayoutCore (Lean) vs. Triton's C++ LinearLayout (via its Python bindings).

Every benchmark item is a statement about LayoutCore. If LayoutCore disagrees with Triton,
items silently stop being about Triton. This script generates random well-formed layouts,
evaluates apply / compose / operator* / is_surjective / is_injective on both sides, and
reports every mismatch.

Usage:  python3 diff/diff_test.py [--n 300] [--seed 0] [--python /path/to/venv/python]
Requires: `lake build LayoutCore` done; a Python with `triton` installed.
"""
import argparse
import json
import os
import random
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IN_NAMES = ["register", "lane", "warp", "block"]
TAG = {"register": 0, "lane": 1, "warp": 2, "block": 3}
for k in range(8):
    TAG[f"dim{k}"] = 10 + k


# ---------- random layouts ----------

def rand_layout(rng, in_names=None, outs=None, max_bases=3):
    if outs is None:
        n_out = rng.randint(1, 2)
        outs = [[f"dim{k}", rng.randint(0, 4)] for k in range(n_out)]
    if in_names is None:
        in_names = rng.sample(IN_NAMES, rng.randint(1, 3))
    ins = []
    for name in in_names:
        nb = rng.randint(0, max_bases)
        bs = [[rng.randrange(1 << k) if rng.random() < 0.8 else 0 for _, k in outs]
              for _ in range(nb)]
        ins.append([name, bs])
    return {"ins": ins, "outs": outs}


def total_bits(L):
    return sum(len(bs) for _, bs in L["ins"]) + sum(k for _, k in L["outs"])


def gen_cases(rng, n):
    cases = []
    for i in range(n):
        op = rng.choice(["apply", "compose", "mul", "surj", "inj"])
        c = {"id": i, "op": op}
        if op == "apply":
            L = rand_layout(rng)
            c["L"] = L
            c["x"] = [[name, rng.randrange(1 << len(bs))] for name, bs in L["ins"]]
        elif op == "compose":
            L = rand_layout(rng)
            o_ins = [[n, k + rng.randint(0, 1)] for n, k in L["outs"]]  # O in-size >= L out-size
            rng.shuffle(o_ins)                                          # order may differ
            O_outs = [[f"dim{k}", rng.randint(0, 4)] for k in range(rng.randint(1, 2))]
            O = {"ins": [], "outs": O_outs}
            for n, k in o_ins:
                O["ins"].append([n, [[rng.randrange(1 << s) for _, s in O_outs] for _ in range(k)]])
            c["L"], c["O"] = L, O
        elif op == "mul":
            A = rand_layout(rng, max_bases=2)
            B = rand_layout(rng, max_bases=2)
            c["A"], c["B"] = A, B
        else:
            L = rand_layout(rng, max_bases=2)
            while total_bits(L) > 10:
                L = rand_layout(rng, max_bases=2)
            c["L"] = L
        cases.append(c)
    return cases


# ---------- Triton side ----------

def run_triton(cases, python):
    worker = os.path.join(ROOT, "diff", "triton_worker.py")
    results, pending = {}, list(cases)
    while pending:
        p = subprocess.Popen([python, worker], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, text=True)
        done = 0
        for c in pending:
            try:
                p.stdin.write(json.dumps(c) + "\n"); p.stdin.flush()
                line = p.stdout.readline()
            except BrokenPipeError:
                line = ""
            if not line:
                results[c["id"]] = "crash"
                done += 1
                break
            r = json.loads(line)
            results[r["id"]] = r["result"]
            done += 1
        p.kill()
        pending = pending[done:]
    return results


# ---------- Lean side ----------

def lean_ll(L):
    ins = ", ".join(f"({TAG[n]}, {json.dumps(bs)})" for n, bs in L["ins"])
    outs = ", ".join(f"({TAG[n]}, {k})" for n, k in L["outs"])
    return f"(⟨[{ins}], [{outs}]⟩ : LL)"


def lean_expr(c):
    if c["op"] == "apply":
        x = ", ".join(f"({TAG[n]}, {v})" for n, v in c["x"])
        return f"toString (apply {lean_ll(c['L'])} [{x}])"
    if c["op"] == "compose":
        return f"showLL (compose {lean_ll(c['L'])} {lean_ll(c['O'])})"
    if c["op"] == "mul":
        return f"(match mul {lean_ll(c['A'])} {lean_ll(c['B'])} with | some r => showLL r | none => \"crash\")"
    if c["op"] == "surj":
        return f"toString (decide (Surj {lean_ll(c['L'])}))"
    return f"toString (decide (Inj {lean_ll(c['L'])}))"


def run_lean(cases):
    lines = ["import LayoutCore", "open LayoutCore",
             'def showLL (L : LL) : String := toString (L.ins.map fun p => (p.1, p.2)) ++ "|" ++ toString L.outs']
    for c in cases:
        lines.append(f'#eval IO.println ("CASE {c["id"]} " ++ {lean_expr(c)})')
    path = os.path.join(ROOT, "diff", "_gen.lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    p = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit("Lean evaluation failed:\n" + (p.stdout + p.stderr)[-3000:])
    out = {}
    for line in p.stdout.splitlines():
        if line.startswith("CASE "):
            _, i, rest = line.split(" ", 2)
            out[int(i)] = rest
    return out


def triton_to_lean_string(c, r):
    """Render Triton's result in the Lean output format."""
    if r == "crash":
        return "crash"
    if c["op"] == "apply":
        return "[" + ", ".join(map(str, r)) + "]"
    if c["op"] in ("surj", "inj"):
        return "true" if r else "false"
    ins = "[" + ", ".join(f"({TAG[n]}, {json.dumps(bs).replace(',', ', ').replace(',  ', ', ')})"
                          for n, bs in r["ins"]) + "]"
    outs = "[" + ", ".join(f"({TAG[n]}, {k})" for n, k in r["outs"]) + "]"
    return ins + "|" + outs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--python", default=sys.executable)
    ap.add_argument("--record", help="write a JSON summary of the run to this path")
    a = ap.parse_args()
    cases = gen_cases(random.Random(a.seed), a.n)
    tri = run_triton(cases, a.python)
    lean = run_lean(cases)
    mism, by_op = [], {}
    for c in cases:
        t = triton_to_lean_string(c, tri[c["id"]])
        l = lean.get(c["id"], "<missing>")
        by_op.setdefault(c["op"], [0, 0])[0] += 1
        if t != l:
            by_op[c["op"]][1] += 1
            mism.append((c, t, l))
    for op, (n, bad) in sorted(by_op.items()):
        print(f"{op:8s} {n:4d} cases, {bad} mismatches")
    for c, t, l in mism[:5]:
        print("\nMISMATCH", json.dumps(c)[:400], "\n  triton:", t[:300], "\n  lean:  ", l[:300])
    crashes = sum(1 for v in tri.values() if v == "crash")
    print(f"\n{len(cases)} cases, {len(mism)} mismatches, {crashes} Triton aborts (matched against Lean 'none').")
    if a.record:
        ver = subprocess.run([a.python, "-c", "import triton; print(triton.__version__)"],
                             capture_output=True, text=True).stdout.strip()
        rec = {"triton_version": ver, "seed": a.seed, "cases": len(cases),
               "mismatches": len(mism), "triton_aborts": crashes,
               "by_op": {op: {"cases": n, "mismatches": bad}
                         for op, (n, bad) in sorted(by_op.items())}}
        with open(a.record, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(rec, fh, indent=2)
            fh.write("\n")
    sys.exit(1 if mism else 0)


if __name__ == "__main__":
    main()
