"""One-command Kaggle runner: open-weight models on the benchmark, graded by the Lean kernel.

Paste this single line into a Kaggle notebook cell (GPU T4 x2 and Internet turned on):

  !curl -sSL https://raw.githubusercontent.com/jameskennedy14/LayoutCore/main/harness/kaggle_run.py -o run.py && python -u run.py

Steps: check GPU and internet -> install Lean, clone and build the repo, run the grader
self-test -> install Ollama -> download three ~8B models (GGUF Q8_0 from Hugging Face) ->
smoke test (one easy item per model) -> full evaluation -> summary + tlb_results.zip in
/kaggle/working (the notebook's Output tab).

Models: Qwen3-8B (general) vs. Lean-specialized provers Goedel-Prover-V2-8B and
DeepSeek-Prover-V2-7B. Set TLB_SMOKE_ONLY=1 to stop after the smoke test.
"""
import json
import os
import shutil
import subprocess
import sys
import time
import urllib.request

REPO_URL = "https://github.com/jameskennedy14/LayoutCore.git"
REPO = "/root/LayoutCore"
WORK = "/kaggle/working" if os.path.isdir("/kaggle/working") else os.getcwd()
OUT = os.path.join(WORK, "results")
ATTEMPTS = 2          # first try + 1 retry with grader feedback (keeps the run under 12 h)
TRIALS = 1
ITEMS = os.environ.get("TLB_ITEMS", "").split() or None
RUN_LIMIT_H = 11.3    # Kaggle stops sessions at 12 h; leave time for the summary and zip
SMOKE_ONLY = os.environ.get("TLB_SMOKE_ONLY") == "1"

# GGUF Q8_0 (near-lossless) builds. These models reason at length (Qwen3-8B used >4k tokens
# on the easiest item), so each answer may use 16k tokens; num_ctx 32k holds that plus the
# ~5k-token prompt and the previous attempt. DeepSeek-Prover-V2-7B has no grouped-query
# attention (KV cache ~3x larger per token): on two GPUs it gets both, on one a smaller build.
MODELS = {
    "qwen3-8b": {"gguf": "hf.co/Qwen/Qwen3-8B-GGUF:Q8_0", "num_ctx": 32768, "max_tokens": 16384},
    "goedel-prover-v2-8b": {"gguf": "hf.co/mradermacher/Goedel-Prover-V2-8B-GGUF:Q8_0",
                            "num_ctx": 32768, "max_tokens": 16384},
    "deepseek-prover-v2-7b": {"gguf": "hf.co/unsloth/DeepSeek-Prover-V2-7B-GGUF:Q8_0",
                              "num_ctx": 32768, "max_tokens": 16384},
}

os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"]
servers = {}


def say(msg):
    print(f"\n=== {msg}", flush=True)


def sh(cmd):
    """Run in bash with pipefail, so a failure inside `a | tail` is not hidden."""
    print("$", cmd, flush=True)
    subprocess.run(["bash", "-o", "pipefail", "-c", cmd], check=True)


def stop(msg):
    print(f"\nSTOPPED: {msg}", flush=True)
    sys.exit(1)


def check_environment():
    say("1/7 Checking GPU and internet")
    gpus = subprocess.run("nvidia-smi -L", shell=True, capture_output=True, text=True).stdout
    n = len([l for l in gpus.splitlines() if l.startswith("GPU")])
    print(gpus.strip() or "no GPU visible")
    if n == 0:
        stop("no GPU. In the notebook: Settings -> Accelerator -> GPU T4 x2, then run again.")
    try:
        urllib.request.urlopen("https://github.com", timeout=10)
    except Exception:
        stop("no internet. Turn Internet on (Settings / right panel 'Session options'); "
             "Kaggle requires a phone-verified account for this.")
    return n


def schedule(n_gpus):
    if n_gpus >= 2:   # one model per GPU, then DeepSeek across both
        return [[("qwen3-8b", "0", 11434), ("goedel-prover-v2-8b", "1", 11435)],
                [("deepseek-prover-v2-7b", "0,1", 11436)]]
    MODELS["deepseek-prover-v2-7b"].update(
        gguf="hf.co/unsloth/DeepSeek-Prover-V2-7B-GGUF:Q6_K", num_ctx=16384, max_tokens=8192)
    return [[("qwen3-8b", "0", 11434)], [("goedel-prover-v2-8b", "0", 11435)],
            [("deepseek-prover-v2-7b", "0", 11436)]]


def install():
    say("2/7 Installing Lean, building the benchmark, running the grader self-test")
    sh("curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh"
       " | sh -s -- -y --default-toolchain none > /dev/null")
    shutil.rmtree(REPO, ignore_errors=True)
    sh(f"git clone -q {REPO_URL} {REPO}")
    sh(f"cd {REPO} && git log --oneline -1 && lake build 2>&1 | tail -1")
    sh(f"cd {REPO} && python3 grader/selftest.py | tail -1")
    say("3/7 Installing the openai client and Ollama")
    sh(f"{sys.executable} -m pip install -q openai zstandard")
    install_ollama()


OLLAMA_URL = "https://ollama.com/download/ollama-linux-amd64.tar.zst"


def install_ollama(dest="/usr/local"):
    """Install Ollama the way its install.sh does (unpack the release archive into /usr/local,
    giving bin/ollama and lib/ollama), but decompress in Python, so the `zstd` command-line
    tool and apt are not needed."""
    if shutil.which("ollama"):
        print("ollama already installed:", shutil.which("ollama"), flush=True)
        return
    import tarfile
    import zstandard
    print(f"downloading and unpacking {OLLAMA_URL} (~1.7 GB) into {dest}", flush=True)
    req = urllib.request.urlopen(OLLAMA_URL, timeout=60)
    kw = {"filter": "data"} if hasattr(tarfile, "data_filter") else {}
    with zstandard.ZstdDecompressor().stream_reader(req) as r, \
            tarfile.open(fileobj=r, mode="r|") as t:
        t.extractall(dest, **kw)
    exe = os.path.join(dest, "bin", "ollama")
    if not os.access(exe, os.X_OK):
        stop(f"Ollama install failed: {exe} missing or not executable")
    if dest == "/usr/local" and not shutil.which("ollama"):
        stop("Ollama unpacked but not on PATH")
    print("installed", exe, flush=True)


def start_server(port, gpus):
    env = dict(os.environ, OLLAMA_HOST=f"127.0.0.1:{port}", CUDA_VISIBLE_DEVICES=gpus,
               OLLAMA_MODELS="/root/ollama-models", OLLAMA_NUM_PARALLEL="1",
               OLLAMA_KEEP_ALIVE="-1")
    log = open(os.path.join(WORK, f"ollama_{port}.log"), "w")
    servers[port] = subprocess.Popen(["ollama", "serve"], env=env, stdout=log,
                                     stderr=subprocess.STDOUT)
    for _ in range(60):
        try:
            urllib.request.urlopen(f"http://127.0.0.1:{port}/api/version", timeout=2)
            return
        except Exception:
            time.sleep(1)
    stop(f"Ollama did not start on port {port}; see ollama_{port}.log in the Output tab")


def stop_servers():
    for p in servers.values():
        p.terminate()
    for p in servers.values():
        p.wait()
    servers.clear()


def ollama(port, *args, check=True, quiet=False):
    """Run an ollama CLI command. quiet=True sends its progress bars to a log file instead
    of flooding the notebook output."""
    env = dict(os.environ, OLLAMA_HOST=f"127.0.0.1:{port}")
    if quiet:
        with open(os.path.join(WORK, "ollama_cli.log"), "a") as log:
            r = subprocess.run(["ollama", *args], env=env, stdout=log, stderr=subprocess.STDOUT)
        if check and r.returncode != 0:
            stop(f"`ollama {' '.join(args)}` failed; see ollama_cli.log in the Output tab")
        return
    r = subprocess.run(["ollama", *args], env=env, capture_output=True, text=True)
    print(r.stdout.strip(), flush=True)
    if check and r.returncode != 0:
        stop(f"`ollama {' '.join(args)}` failed: {r.stderr.strip()[-500:]}")


def prepare(name, port, pull=True):
    m = MODELS[name]
    if pull:
        t0 = time.time()
        ollama(port, "pull", m["gguf"], quiet=True)
        print(f"pulled {m['gguf']} in {time.time() - t0:.0f}s", flush=True)
    path = f"/root/Modelfile.{name}"
    with open(path, "w") as f:
        f.write(f"FROM {m['gguf']}\nPARAMETER num_ctx {m['num_ctx']}\n")
    ollama(port, "create", name, "-f", path, quiet=True)


def harness(name, port, out, items=None, attempts=ATTEMPTS, max_tokens=None, deadline=0):
    cmd = [sys.executable, "-u", "harness/run_eval.py", "--backend", "openai",
           "--base-url", f"http://127.0.0.1:{port}/v1", "--models", name,
           "--attempts", str(attempts), "--trials", str(TRIALS), "--workers", "2",
           "--max-tokens", str(max_tokens or MODELS[name]["max_tokens"]), "--out", out,
           "--deadline", str(deadline)]
    if items:
        cmd += ["--items", *items]
    return subprocess.Popen(cmd, cwd=REPO)      # progress lines print straight to the cell


def main():
    t_start = time.time()
    n_gpus = check_environment()
    phases = schedule(n_gpus)
    every = [e for ph in phases for e in ph]
    print(f"{n_gpus} GPU(s); schedule:", [[m for m, _, _ in ph] for ph in phases])
    install()
    os.makedirs(OUT, exist_ok=True)

    say("4/7 Downloading models (about 25 GB; ~5 minutes; progress in ollama_cli.log)")
    for name, gpus, port in every:
        start_server(port, gpus)
        prepare(name, port)

    say("5/7 Smoke test: task P02, one attempt per model, full token budget")
    for name, gpus, port in every:     # one at a time, so models never compete for memory
        harness(name, port, os.path.join(OUT, f"smoke-{name}"), items=["P02"], attempts=1).wait()
        ollama(port, "ps", check=False)          # PROCESSOR should read 100% GPU
        ollama(port, "stop", name, check=False)  # unload before the next model
    stop_servers()
    if SMOKE_ONLY:
        say("TLB_SMOKE_ONLY=1: stopping after the smoke test")
        return

    say("6/7 Full evaluation (several hours; every attempt is saved as it happens)")
    for i, phase in enumerate(phases, 1):
        t0 = time.time()
        # Kaggle kills a run at 12 h. Split the time left (to 11.3 h) evenly over the phases
        # still to run; after its deadline a phase starts no new attempts, so the summary and
        # zip are always written.
        end = t_start + RUN_LIMIT_H * 3600
        deadline = t0 + (end - t0) / (len(phases) - i + 1)
        print(f"phase {i}: no new attempts after {(deadline - t_start) / 3600:.1f} h", flush=True)
        running = []
        for name, gpus, port in phase:
            start_server(port, gpus)
            prepare(name, port, pull=False)
            running.append((name, harness(name, port, os.path.join(OUT, name), items=ITEMS,
                                          deadline=deadline)))
        for name, p in running:
            p.wait()
            print(f"{name} finished (exit {p.returncode})", flush=True)
        stop_servers()
        print(f"phase {i}/{len(phases)} took {(time.time() - t0) / 3600:.1f} h", flush=True)

    say("7/7 Summary")
    subprocess.run([sys.executable, "harness/summarize.py",
                    *[os.path.join(OUT, n) for n, _, _ in every], "--out", OUT],
                   cwd=REPO, check=True)
    env = subprocess.run(f"cd {REPO} && git rev-parse HEAD; ollama --version; "
                         "nvidia-smi --query-gpu=name,memory.total --format=csv",
                         shell=True, capture_output=True, text=True).stdout
    with open(os.path.join(OUT, "environment.txt"), "w") as f:
        f.write(env + "\n" + json.dumps(MODELS, indent=2) + "\n")
    shutil.make_archive(os.path.join(WORK, "tlb_results"), "zip", WORK, "results")
    print(f"\nDONE in {(time.time() - t_start) / 3600:.1f} h. Download tlb_results.zip from "
          "the Output tab.", flush=True)


if __name__ == "__main__":
    main()
