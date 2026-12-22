"""Build and time the AWFY ports, interleaved, with the steady-half median.

For every benchmark and round the variants run one after another (so a drift of the host
load hits all of them alike); each prints "<B>: iterations=1 runtime: <n>us" per iteration;
the figure of a run is the median of the second half of its iterations (steady state) and
the figure of a variant is the best of its rounds.

A variant is "<label>=<root>[:<level>]": <root> is a built checkout (it holds
llvm_compiler/bin/bravac.exe, llvm_compiler/runtime/runtime.obj, standard_source/), <level> is
the -test-inline-values level (omit it for a compiler that has no such flag). The ports come
from the first variant's checkout, with ClockMocked replaced by ClockWindows (a mocked clock
prints 0us). "cpp=<harness.exe>" adds the C++ build of the upstream sources, e.g.

  python awfy_time.py --work P:/brava-scratch/awfy \
      L3=D:/wt/master:3 L0=D:/wt/master:0 old=D:/wt/old cpp=P:/brava-scratch/awfy-native/cpp/harness.exe

Options: --bench Name,Name (default all 14), --rounds N (2), --budget S (20: seconds a run
should take; the iteration count is sized from a one-iteration probe, 3..30), --build-only.
Results: <work>/results.json and a table on stdout (ms per iteration, ratio to the last
variant when it is "cpp"). Run it on a quiet host: it does not control the load.
"""
import argparse, json, math, os, re, shutil, statistics, subprocess, sys

INNER = {"DeltaBlue": 12000, "Richards": 100, "Json": 100, "CD": 250, "Havlak": 1,
         "Bounce": 1500, "List": 1500, "Mandelbrot": 500, "NBody": 250000,
         "Permute": 1000, "Queens": 1000, "Sieve": 3000, "Storage": 1000, "Towers": 600}
LLVM = r"C:\Program Files\LLVM\bin"
PAT = re.compile(r"iterations=1 runtime: (\d+)us")


def build(work, label, root, level, bench, srcdir):
    """Compile one port with the checkout's bravac; returns the exe path."""
    n = bench.lower()
    out = os.path.join(work, f"out-{label}-{n}")
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out)
    cmd = [os.path.join(root, "llvm_compiler", "bin", "bravac.exe"), "-O3", "--prove=false"]
    if level is not None:
        cmd += ["-test-inline-values", level]
    cmd += ["--out", out, "--opt", LLVM + r"\opt.exe", "--llc", LLVM + r"\llc.exe", "--link",
            "--linker", LLVM + r"\lld-link.exe", "--runtime",
            os.path.join(root, "llvm_compiler", "runtime", "runtime.obj"), "--exe", n,
            "-stdlib", os.path.join(root, "standard_source"), n + ".brava"]
    r = subprocess.run(cmd, cwd=os.path.join(srcdir, n), capture_output=True, text=True)
    exe = os.path.join(out, n + ".exe")
    if r.returncode or not os.path.exists(exe):
        sys.exit(f"build {label} {bench} failed:\n{(r.stdout + r.stderr)[-800:]}")
    return exe


def run(exe, bench, it):
    p = subprocess.run([exe, bench, str(it), str(INNER[bench])], capture_output=True,
                       text=True, timeout=900)
    xs = [int(m) for m in PAT.findall(p.stdout)]
    return xs if xs and not p.returncode else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("variants", nargs="+")
    ap.add_argument("--work", required=True)
    ap.add_argument("--bench", default=",".join(INNER))
    ap.add_argument("--rounds", type=int, default=2)
    ap.add_argument("--budget", type=float, default=20)
    ap.add_argument("--build-only", action="store_true")
    a = ap.parse_args()
    benches = a.bench.split(",")
    variants = []  # (label, root-or-None, level, exe-for-cpp)
    for v in a.variants:
        label, spec = v.split("=", 1)
        if label == "cpp":
            variants.append((label, None, None, spec))
        else:
            root, _, level = spec.rpartition(":") if re.search(r":\d$", spec) else (spec, "", None)
            variants.append((label, root, level or None, None))
    os.makedirs(a.work, exist_ok=True)
    srcdir = os.path.join(a.work, "src")
    shutil.rmtree(srcdir, ignore_errors=True)
    first = next(v[1] for v in variants if v[1])
    shutil.copytree(os.path.join(first, "verification", "tests", "programs", "awfy"), srcdir)
    for d in os.listdir(srcdir):
        m = os.path.join(srcdir, d, "manifest.brava")
        if os.path.exists(m):
            s = open(m).read().replace("ClockMocked", "ClockWindows")
            open(m, "w").write(s)
    exes = {}
    for label, root, level, exe in variants:
        for b in benches:
            exes[(label, b)] = exe if root is None else build(a.work, label, root, level, b, srcdir)
    if a.build_only:
        return
    res = {}
    for b in benches:
        probe = run(exes[(variants[0][0], b)], b, 1)
        if not probe:
            print(b, "probe failed", flush=True)
            continue
        it = max(3, min(30, math.ceil(a.budget / max(probe[0] / 1e6, 1e-3))))
        meds = {}
        for _ in range(a.rounds):
            for label, *_ in variants:
                r = run(exes[(label, b)], b, it)
                if r:
                    meds.setdefault(label, []).append(statistics.median(r[len(r) // 2:]) / 1000)
        res[b] = {k: min(v) for k, v in meds.items()}
        print(f"{b:11} it={it:3} " + " ".join(f"{k}={v:9.2f}" for k, v in res[b].items()), flush=True)
    json.dump(res, open(os.path.join(a.work, "results.json"), "w"), indent=1)
    if variants[-1][0] == "cpp":
        for label, *_ in variants[:-1]:
            ratios = [r[label] / r["cpp"] for r in res.values() if label in r and "cpp" in r]
            print(f"geomean {label}/cpp = {math.exp(sum(map(math.log, ratios)) / len(ratios)):.2f}")


main()
