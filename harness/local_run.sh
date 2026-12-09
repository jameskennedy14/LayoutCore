#!/usr/bin/env bash
# Local CPU run: Qwen3-1.7B (general) vs. Kimina-Prover-Distill-1.7B (same Qwen3-1.7B base,
# fine-tuned for Lean proving), through Ollama's OpenAI-compatible API.
#
# Needs: Lean (elan) on PATH, `ollama` on PATH, a Python with the `openai` package.
# Usage: TLB_PY=python3 bash harness/local_run.sh
# Results: results/local-cpu-1.7b/ (summary.md, per-attempt logs, transcripts)
set -uo pipefail
cd "$(dirname "$0")/.."
PY="${TLB_PY:-python3}"
export OLLAMA_HOST="${OLLAMA_HOST:-127.0.0.1:11500}" OLLAMA_NUM_PARALLEL=1 OLLAMA_KEEP_ALIVE=-1 \
       OLLAMA_MAX_LOADED_MODELS=1
OUT=results/local-cpu-1.7b
ITEMS="P01 P02 P06 P07 P15 P21 P03 P18"   # all 6 calibration items + 2 real-reasoning items
THREADS="${TLB_THREADS:-4}"               # 4 was fastest on an i7-1260P (9.0 tok/s vs 3.0 at 12)

ollama serve > /tmp/ollama-tlb.log 2>&1 &
SRV=$!
trap 'kill $SRV 2>/dev/null' EXIT
for _ in $(seq 1 30); do curl -s "$OLLAMA_HOST/api/version" > /dev/null && break; sleep 1; done

MODELS=("qwen3-1.7b hf.co/ggml-org/Qwen3-1.7B-GGUF:Q4_K_M"
        "kimina-prover-distill-1.7b hf.co/mradermacher/Kimina-Prover-Distill-1.7B-GGUF:Q4_K_M")
for pair in "${MODELS[@]}"; do
  set -- $pair
  ollama pull "$2" > /dev/null
  printf 'FROM %s\nPARAMETER num_ctx 12288\nPARAMETER num_thread %s\n' "$2" "$THREADS" > "/tmp/Modelfile.$1"
  ollama create "$1" -f "/tmp/Modelfile.$1" > /dev/null && echo "configured $1 ($2)"
done
lake build > /dev/null
rm -rf "$OUT"
for pair in "${MODELS[@]}"; do
  set -- $pair
  echo "=== $1"
  "$PY" -u harness/run_eval.py --backend openai --base-url "http://$OLLAMA_HOST/v1" \
    --models "$1" --items $ITEMS --attempts 1 --workers 1 --max-tokens 3072 --out "$OUT/$1"
  ollama stop "$1" > /dev/null 2>&1 || true
done
"$PY" harness/summarize.py "$OUT/qwen3-1.7b" "$OUT/kimina-prover-distill-1.7b" --out "$OUT"
