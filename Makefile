# Requires Lean v4.36.0 on PATH (elan reads lean-toolchain) and, for `diff`, a Python with triton.
PY ?= python3
TRITON_PY ?= python3

all: build selftest

build:
	lake build

diff:          ## model vs. Triton's C++ LinearLayout (needs `pip install triton`)
	$(PY) diff/diff_test.py --n 2000 --python $(TRITON_PY) --record diff/RESULTS.json

mutation:      ## plant a bug in the model; the differential test must catch it
	TRITON_PY=$(TRITON_PY) bash diff/mutation_check.sh

selftest:      ## every reference passes, every known cheat fails
	$(PY) grader/selftest.py

sweep:         ## which items does one bare tactic close?
	$(PY) grader/sweep.py

tasks:         ## render agent-facing prompts (no answer keys)
	$(PY) grader/make_tasks.py

.PHONY: all build diff mutation selftest sweep tasks
