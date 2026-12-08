#!/usr/bin/env bash
# Mutation check: is the differential test strong enough to catch a real bug?
#
# Plants a bug in operator* (the outer layout's bases are no longer shifted past the inner
# layout's out-dim bits), rebuilds, and requires the differential test to FAIL. The model is
# always restored on exit.
#
# Usage: TRITON_PY=/path/to/python-with-triton diff/mutation_check.sh
set -u
cd "$(dirname "$0")/.."
TRITON_PY="${TRITON_PY:-python3}"
MODEL=LayoutCore/Basic.lean
BACKUP="$(mktemp)"
cp "$MODEL" "$BACKUP"
trap 'cp "$BACKUP" "$MODEL"; rm -f "$BACKUP"; lake build LayoutCore >/dev/null 2>&1' EXIT

ORIG='    outer.getBasis d (i - off) o <<< (if inner.hasOut o then inner.outLog2 o else 0)'
MUT='    outer.getBasis d (i - off) o'
grep -qF "$ORIG" "$MODEL" || { echo "mutation site not found; update this script"; exit 2; }
sed -i "s|$ORIG|$MUT|" "$MODEL"
lake build LayoutCore >/dev/null 2>&1 || { echo "mutant does not build"; exit 2; }

if python3 diff/diff_test.py --n 500 --python "$TRITON_PY"; then
  echo "FAIL: the differential test did not detect the planted bug"
  exit 1
fi
echo "OK: the differential test detected the planted bug"
