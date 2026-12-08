"""Evaluate one case per stdin line against the real Triton LinearLayout; print one JSON line.

Run as a child process: invalid inputs abort the whole process (report_fatal_error /
llvm_unreachable), so the parent restarts the worker and records the case as "crash".
"""
import json
import sys

from triton.tools import LinearLayout as TLL


def build(spec):
    bases = [(name, bs) for name, bs in spec["ins"]]
    out_names = [n for n, _ in spec["outs"]]
    out_sizes = [1 << k for _, k in spec["outs"]]
    return TLL.from_bases(bases, out_names, out_sizes, False)


def dump(ll):
    bases = [[name, [list(b) for b in bs]] for name, bs in ll.bases]
    outs = [[name, size.bit_length() - 1] for name, size in ll.out_dims]
    return {"ins": bases, "outs": outs}


def run(case):
    op = case["op"]
    if op == "apply":
        L = build(case["L"])
        out = L.apply(dict(case["x"]))
        return [out[n] for n, _ in case["L"]["outs"]]
    if op == "compose":
        return dump(build(case["L"]).compose(build(case["O"])))
    if op == "mul":
        return dump(build(case["A"]) * build(case["B"]))
    if op == "surj":
        return build(case["L"]).is_surjective()
    if op == "inj":
        return build(case["L"]).is_injective()
    raise ValueError(op)


for line in sys.stdin:
    case = json.loads(line)
    print(json.dumps({"id": case["id"], "result": run(case)}), flush=True)
