# Exhaustive binary32 evidence (R-17-MATH-15): every one-argument
# binary32 kernel of Math, on every binary32 input of its domain, on the
# compiled executable (exhaust32.brava), against a high-precision reference.
#
# Reference: numpy's binary64 libm value of f(x) rounded to binary32, except
# where that binary64 value lies within 2^-16 binary32 ulp of a binary32
# rounding boundary (libm's error is far below that; `sample` measures it
# against mpmath), where mpmath at 256 bits decides; a zero result is exact
# only at the exact cases, else mpmath decides. The harness prints two
# position-weighted hashes per block of 2^16 inputs; a block whose hashes
# differ is rerun in dump mode and every differing input is arbitrated by
# mpmath (a mismatch is then the kernel's or the reference's fault).
#
# Usage (from the repository root; EXE built from exhaust32.brava, see
# evidence/README.md):
#   python verification/tools/crmath/exhaust32.py run EXE FN [FN ...] [--blocks a:b] [--jobs 8]
#   python verification/tools/crmath/exhaust32.py sample N FN [FN ...]
# Output: verification/tools/crmath/evidence/exhaust32_<fn>.json
import json
import os
import subprocess
import sys
import time
from multiprocessing import Pool
from pathlib import Path

import mpmath as mp
import numpy as np

FNS = ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "ln", "log2", "log10", "cbrt"]
NP = {"sin": np.sin, "cos": np.cos, "tan": np.tan, "asin": np.arcsin, "acos": np.arccos,
      "atan": np.arctan, "exp": np.exp, "ln": np.log, "log2": np.log2, "log10": np.log10,
      "cbrt": np.cbrt}
P = 2147483647
WEIGHT = 48271
BLOCK = 1 << 16
MARGIN = 2.0 ** -16
OUT = Path(__file__).resolve().parent / "evidence"
IDLE = 0x00000040  # IDLE_PRIORITY_CLASS

W = np.empty(BLOCK, dtype=np.int64)
_w = 1
for _i in range(BLOCK):
    W[_i] = _w
    _w = _w * WEIGHT % P


def low_priority():
    if os.name == "nt":
        import ctypes
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), IDLE)


def exact(fn, x):
    v = mp.mpf(x)
    if fn == "sin": return mp.sin(v)
    if fn == "cos": return mp.cos(v)
    if fn == "tan": return mp.tan(v)
    if fn == "asin": return mp.asin(v)
    if fn == "acos": return mp.acos(v)
    if fn == "atan": return mp.atan(v)
    if fn == "exp": return mp.exp(v)
    if fn == "ln": return mp.log(v)
    if fn == "log2": return mp.log(v, 2)
    if fn == "log10": return mp.log10(v)
    if fn == "cbrt": return mp.cbrt(v) if v >= 0 else -mp.cbrt(-v)
    raise ValueError(fn)


def round_to(v, prec, emin, maxval):
    """The value of the format (prec bits, least normal exponent emin) nearest
    the real v (ties to even, subnormals included), and the distance of v from
    the nearest rounding boundary in ulp of the result."""
    if v == 0:
        return 0.0, mp.mpf(1)
    a = abs(v)
    qmin = emin - prec + 1
    if a < mp.mpf(2) ** emin:
        e = qmin
    else:
        e = int(mp.floor(mp.log(a, 2))) - (prec - 1)
        sc = a / mp.mpf(2) ** e
        if sc >= 2 ** prec:
            e += 1
        elif sc < 2 ** (prec - 1):
            e -= 1
    sc = a / mp.mpf(2) ** e
    q = int(mp.floor(sc))
    fr = sc - q
    d = abs(fr - mp.mpf(0.5))
    if fr > 0.5 or (fr == 0.5 and q % 2 == 1):
        q += 1
    r = float(mp.ldexp(q, e))
    if r > maxval:
        r = float("inf")
    return (-r if v < 0 else r), d


def round32(v):
    return round_to(v, 24, -126, 3.4028234663852886e38)


def mp_round(fn, x):
    with mp.workprec(256):
        r, d = round32(exact(fn, x))
    return r, float(d)


def domain(fn, x, pat):
    ok = np.isfinite(x) & (pat != np.uint32(0x80000000))
    if fn == "tan":
        ok &= np.abs(x) <= 1.5707963267948966
    elif fn in ("asin", "acos"):
        ok &= np.abs(x) <= 1.0
    elif fn == "exp":
        ok &= x <= 88.72283172607421875
    elif fn in ("ln", "log2", "log10"):
        ok &= x > 0.0
    return ok


def exact_zero(fn, x):
    if fn in ("sin", "tan", "asin", "atan", "cbrt"):
        return x == 0.0
    if fn in ("ln", "log2", "log10", "acos"):
        return x == 1.0
    return np.zeros_like(x, dtype=bool)


def boundary_dist(y):
    a = np.abs(y)
    m, _ = np.frexp(a)
    sc = np.where(a >= 2.0 ** -126, np.ldexp(m, 24), np.ldexp(a, 149))
    return np.abs(sc - np.floor(sc) - 0.5)


def bits32(r):
    b = int(np.array([r], dtype=np.float32).view(np.uint32)[0])
    return 0 if b == 0x80000000 else b


def expected(fn, lo_block, hi_block):
    """Expected result bits (uint32) for the inputs of the blocks, the
    domain mask, the number of inputs decided by mpmath, and the inputs whose
    exact value lies within 2^-150 ulp of a boundary (none expected)."""
    pat = np.arange(lo_block * BLOCK, (hi_block + 1) * BLOCK, dtype=np.uint64).astype(np.uint32)
    x = pat.view(np.float32).astype(np.float64)
    ok = domain(fn, x, pat)
    with np.errstate(all="ignore"):
        y = NP[fn](np.where(ok, x, 0.5))
        r32 = y.astype(np.float32)
    zero = exact_zero(fn, x)
    if fn == "exp":
        # exp x below 2^-160 (binary64 0.0 included: x < -745) is far below
        # the least binary32 midpoint 2^-150: the result is 0 with certainty
        zero = zero | (y < 2.0 ** -160)
        y = np.where(y < 2.0 ** -160, 0.0, y)
        r32 = y.astype(np.float32)
    amb = ok & ((((boundary_dist(y) < MARGIN) & (y != 0)) | ((y == 0) & ~zero)) | ~np.isfinite(y))
    idx = np.nonzero(amb)[0]
    tight = []
    for i in idx:
        r, d = mp_round(fn, float(x[i]))
        r32[i] = np.float32(r)
        if d < 2.0 ** -150:
            tight.append(int(pat[i]))
    bits = r32.view(np.uint32).copy()
    bits[bits == np.uint32(0x80000000)] = 0
    bits[~ok] = 0
    return pat, bits, ok, len(idx), tight


def hashes(bits, ok):
    m = (bits & np.uint32(0x7FFFFF)).astype(np.int64)
    e = ((bits >> np.uint32(23)) & np.uint32(0xFF)).astype(np.int64)
    s = (bits >> np.uint32(31)).astype(np.int64)
    nb = len(bits) // BLOCK
    m = m.reshape(nb, BLOCK); e = e.reshape(nb, BLOCK); s = s.reshape(nb, BLOCK); ok = ok.reshape(nb, BLOCK)
    h1 = np.where(ok, ((m + 1) * W) % P, 0).sum(axis=1) % P
    h2 = np.where(ok, ((2 * e + s + 1) * W) % P, 0).sum(axis=1) % P
    return h1, h2


def run_exe(exe, fn, lo, hi, dump=False):
    args = [exe, str(FNS.index(fn)), str(lo), str(hi)] + (["dump"] if dump else [])
    r = subprocess.run(args, capture_output=True, text=True,
                       creationflags=IDLE if os.name == "nt" else 0)
    if r.returncode != 0:
        raise RuntimeError(f"{args}: exit {r.returncode}: {r.stdout[-300:]} {r.stderr[-400:]}")
    return r.stdout.split("\n")


def job(a):
    exe, fn, lo, hi = a
    t0 = time.time()
    pat, bits, ok, namb, tight = expected(fn, lo, hi)
    h1, h2 = hashes(bits, ok)
    t1 = time.time()
    got = {}
    for line in run_exe(exe, fn, lo, hi):
        p = line.split()
        if len(p) == 3:
            got[int(p[0])] = (int(p[1]), int(p[2]))
    t2 = time.time()
    bad, missing = [], []
    for k, b in enumerate(range(lo, hi + 1)):
        if b not in got:
            missing.append(b)
        elif got[b] != (int(h1[k]), int(h2[k])):
            bad.append(b)
    mism = []
    for b in bad:
        for line in run_exe(exe, fn, b, b, dump=True):
            p = line.split()
            if len(p) != 4:
                continue
            pt, rm, re, rs = map(int, p)
            kb = (rs << 31) | (re << 23) | rm
            i = pt - lo * BLOCK
            if int(bits[i]) != kb:
                x = float(pat[i:i + 1].view(np.float32)[0])
                ref, _ = mp_round(fn, x)
                refb = bits32(ref)
                mism.append({"pattern": pt, "x": x, "kernel_bits": kb, "reference_bits": int(bits[i]),
                             "mpmath_bits": refb, "kernel_wrong": refb != kb})
    return {"fn": fn, "lo": lo, "hi": hi, "inputs": int(ok.sum()), "mpmath": namb, "tight": tight,
            "bad_blocks": bad, "missing_blocks": missing, "mismatches": mism,
            "t_ref": t1 - t0, "t_exe": t2 - t1}


def run(argv):
    exe = argv[0]
    rest = argv[1:]
    blocks = (0, 65535)
    jobs = 8
    chunk = 128
    fns = []
    i = 0
    while i < len(rest):
        if rest[i] == "--blocks":
            a, b = rest[i + 1].split(":"); blocks = (int(a), int(b)); i += 2
        elif rest[i] == "--jobs":
            jobs = int(rest[i + 1]); i += 2
        elif rest[i] == "--chunk":
            chunk = int(rest[i + 1]); i += 2
        else:
            fns.append(rest[i]); i += 1
    OUT.mkdir(parents=True, exist_ok=True)
    with Pool(min(jobs, 8), initializer=low_priority) as pool:
        for fn in fns:
            t0 = time.time()
            tasks = [(exe, fn, b, min(b + chunk - 1, blocks[1])) for b in range(blocks[0], blocks[1] + 1, chunk)]
            tot = {"fn": fn, "blocks": list(blocks), "inputs": 0, "mpmath": 0, "tight": [], "bad_blocks": [],
                   "missing_blocks": [], "mismatches": [], "t_ref": 0.0, "t_exe": 0.0}
            for r in pool.imap_unordered(job, tasks):
                for k in ("inputs", "mpmath", "t_ref", "t_exe"):
                    tot[k] += r[k]
                for k in ("tight", "bad_blocks", "missing_blocks", "mismatches"):
                    tot[k] += r[k]
            tot["wall_seconds"] = round(time.time() - t0, 1)
            tot["t_ref"] = round(tot["t_ref"], 1); tot["t_exe"] = round(tot["t_exe"], 1)
            tot["bad_blocks"].sort(); tot["missing_blocks"].sort()
            tot["kernel_mismatches"] = sum(1 for m in tot["mismatches"] if m["kernel_wrong"])
            tag = "" if blocks == (0, 65535) else f"_{blocks[0]}_{blocks[1]}"
            (OUT / f"exhaust32_{fn}{tag}.json").write_text(json.dumps(tot, indent=1) + "\n", encoding="utf-8", newline="\n")
            print(f"{fn}: inputs {tot['inputs']}, mpmath-decided {tot['mpmath']}, differing blocks {len(tot['bad_blocks'])}, "
                  f"missing {len(tot['missing_blocks'])}, mismatches {len(tot['mismatches'])} "
                  f"(kernel wrong {tot['kernel_mismatches']}), {tot['wall_seconds']} s", flush=True)


def sample(argv):
    n = int(argv[0])
    rng = np.random.default_rng(20261128)
    res = {}
    for fn in argv[1:]:
        pat = rng.integers(0, 1 << 32, size=4 * n, dtype=np.uint64).astype(np.uint32)
        x = pat.view(np.float32).astype(np.float64)
        ok = domain(fn, x, pat) & (x != 0) & ~((x == 1.0) & np.isin(fn, ["ln", "log2", "log10", "acos"]))
        if fn == "exp":
            # below -708 the binary64 result is subnormal or 0; exp32 there
            # is 0 with certainty (exp x < 2^-160, see expected())
            ok &= x >= -708.0
        x = x[ok][:n]
        with np.errstate(all="ignore"):
            y = NP[fn](x)
        worst = 0.0
        for xi, yi in zip(x, y):
            with mp.workprec(256):
                v = exact(fn, float(xi))
                if v == 0:
                    continue
                rel = abs((mp.mpf(float(yi)) - v) / v)
            worst = max(worst, float(rel))
        res[fn] = {"n": int(len(x)), "max_relative_error": worst,
                   "max_log2": (float(np.log2(worst)) if worst > 0 else None)}
        print(fn, res[fn], flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "libm_sample.json").write_text(json.dumps(res, indent=1) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "run":
        run(sys.argv[2:])
    elif len(sys.argv) > 1 and sys.argv[1] == "sample":
        sample(sys.argv[2:])
    else:
        print(__doc__)
