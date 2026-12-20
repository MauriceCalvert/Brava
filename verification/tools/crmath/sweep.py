# Sampled evidence (R-17-MATH-15): the binary32 two-argument
# kernels (atan2, power) on random and constructed pairs, and every binary64
# function of Math on the published hard cases available in the repository
# plus random arguments uniform over exponents, each on the compiled
# executable (sweep.brava) against mpmath (300 bits; a value closer than
# 2^-200 ulp to a rounding boundary is decided exactly or flagged).
#
# Usage (from the repository root; EXE built from sweep.brava, see
# evidence/README.md):
#   python verification/tools/crmath/sweep.py EXE PART [PART ...] [--n N] [--jobs 8]
# PART: f32-atan2, f32-power, or f64-<fn> for fn in FNS64; `all` = every part.
# Output: verification/tools/crmath/evidence/sweep_<part>.json
import json
import math
import os
import random
import struct
import subprocess
import sys
import time
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

import mpmath as mp
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_inputs64 as G  # noqa: E402

ROOT = HERE.parents[2]
OUT = HERE / "evidence"
IDLE = 0x00000040
FNS = ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "ln", "log2", "log10", "cbrt", "atan2", "power"]
FNS64 = FNS
MAX64 = 1.7976931348623157e308
MAX32 = 3.4028234663852886e38
LN_BOUND = 709.78271289338


def low_priority():
    if os.name == "nt":
        import ctypes
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), IDLE)


def bits64(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def f32(x):
    return float(np.float32(x))


def exact(fn, a, b):
    x = mp.mpf(a)
    if fn == "sin": return mp.sin(x)
    if fn == "cos": return mp.cos(x)
    if fn == "tan": return mp.tan(x)
    if fn == "asin": return mp.asin(x)
    if fn == "acos": return mp.acos(x)
    if fn == "atan": return mp.atan(x)
    if fn == "exp": return mp.exp(x)
    if fn == "ln": return mp.log(x)
    if fn == "log2": return mp.log(x, 2)
    if fn == "log10": return mp.log10(x)
    if fn == "cbrt": return mp.cbrt(x) if a >= 0 else -mp.cbrt(-x)
    if fn == "atan2":
        if a == 0 and b == 0:
            return mp.mpf(0)
        return mp.atan2(x, mp.mpf(b))
    if fn == "power": return mp.power(x, mp.mpf(b))
    raise ValueError(fn)


def round_to(v, prec, emin, maxval):
    if v == 0:
        return 0.0, mp.mpf(1), None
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
    mid = (Fraction(2 * q + 1, 2) * Fraction(2) ** e) if d < mp.mpf(2) ** -200 else None
    if fr > 0.5 or (fr == 0.5 and q % 2 == 1):
        q += 1
    r = float(mp.ldexp(q, e))
    if r > maxval:
        r = float("inf")
    return (-r if v < 0 else r), d, (q, e)


def power_tie(a, b, mid):
    """For a power whose value lies (at 300 bits) on the midpoint `mid`:
    True when base ** exponent equals it exactly, decided in integers."""
    y = Fraction(b)
    if y.denominator > 2 ** 12 or abs(y.numerator) > 2 ** 14:
        return None
    lhs = Fraction(a) ** y.numerator
    rhs = mid ** y.denominator
    return lhs == rhs


def reference(fmt, fn, a, b):
    prec, emin, maxval = (24, -126, MAX32) if fmt == 32 else (53, -1022, MAX64)
    with mp.workprec(300):
        v = exact(fn, a, b)
        r, d, qe = round_to(v, prec, emin, maxval)
        note = None
        if d < mp.mpf(2) ** -200:
            q, e = qe
            if fn == "power":
                # the candidate midpoint (q0 + 1/2) 2^e, q0 the floor before rounding
                q0 = int(mp.floor(abs(v) / mp.mpf(2) ** e))
                mid = Fraction(2 * q0 + 1, 2) * Fraction(2) ** e
                t = power_tie(a, b, mid)
                if t:
                    qq = q0 + (q0 % 2)  # ties to even
                    r = float(Fraction(qq) * Fraction(2) ** e)
                    note = "exact midpoint, ties to even"
                elif t is None:
                    note = "tight: undecided"
                else:
                    note = "tight: not a midpoint"
            else:
                note = "tight"
    return r, float(d), note


def gen(part, n, seed=20261128):
    rng = random.Random(seed)
    out = []
    fmt, fn = part.split("-")
    if fmt == "f32" and fn == "atan2":
        def any32():
            while True:
                x = f32(struct.unpack("<f", struct.pack("<I", rng.getrandbits(32)))[0])
                if math.isfinite(x):
                    return x + 0.0
        for _ in range(n):
            r = rng.random()
            if r < 0.5:
                out.append((any32(), any32()))
            elif r < 0.75:
                out.append((f32(rng.uniform(-5, 5)), f32(rng.uniform(-5, 5))))
            else:
                y = f32(rng.choice((-1, 1)) * 2.0 ** rng.uniform(-60, 60))
                out.append((y, f32(y * (1 + rng.choice((-1, 1)) * 2.0 ** rng.uniform(-24, -1)))))
        edges = [0.0, 1.0, -1.0, 1e-45, -1e-45, MAX32, -MAX32, 1.1754944e-38, 3.0, -3.0]
        out += [(f32(y), f32(x)) for y in edges for x in edges]
    elif fn == "power":
        prec_lo, prec_hi, bias = (-149.0, 127.9, 126) if fmt == "f32" else (-1074.0, 1023.9, 1022)
        rnd = f32 if fmt == "f32" else float
        while len(out) < n:
            r = rng.random()
            if r < 0.4:
                e = rng.uniform(-bias - 20, bias + 1)
                base = rnd(2.0 ** e * rng.uniform(1, 2))
            elif r < 0.6:
                base = rnd(rng.uniform(0.01, 100.0))
            else:
                base = rnd(1.0 + rng.choice((-1, 1)) * 2.0 ** rng.uniform(-23 if fmt == "f32" else -52, -1))
            if not (base > 0 and math.isfinite(base)) or base == 1.0:
                continue
            lb = math.log2(base)
            r2 = rng.random()
            if r2 < 0.3:
                y = float(rng.randint(-40, 40))
            else:
                y = rnd(rng.uniform(prec_lo, prec_hi) / lb)
            t = y * lb
            if not (prec_lo < t < prec_hi) or not math.isfinite(y):
                continue
            if fmt == "f64" and y * math.log(base) > LN_BOUND - 1e-6:
                continue
            out.append((base, y))
        # exact cases and midpoints: c^(2^k) ** (m / 2^k), c^2 ** 1.5 = c^3
        lim = 2 ** 24 if fmt == "f32" else 2 ** 53
        for c in range(2, 300):
            for k in (1, 2, 3):
                bse = c ** (2 ** k)
                if bse >= lim:
                    break
                for m in range(-7, 8):
                    if m:
                        out.append((float(bse), m / 2 ** k))
        cs = range(256, 323) if fmt == "f32" else range(208065, 214065)
        for c in cs:
            if c % 2 == 1:
                for j in (0, 1, -2, 5):
                    out.append((float(c * c) * 4.0 ** j, 1.5))
        out.append((104329.0, 1.5))
    else:
        if fn in ("sin", "cos", "tan"):
            for _ in range(n):
                if fn == "tan":
                    x = rng.choice((-1, 1)) * min(2.0 ** rng.uniform(-1074, 0.65), 1.5707963267948966)
                else:
                    x = rng.choice((-1, 1)) * 2.0 ** rng.uniform(-1074, 1023.99)
                out.append((x, 0.0))
            # Lefevre's hrcases-trig arguments as committed in the fixtures,
            # and reduction stress: nearest binary64 to k pi/2, and
            # 6381956970095103 * 2^797 (closest to a multiple of pi/2)
            import re
            fx = (ROOT / "verification/tests/core/17_library/R-17-MATH-12/run_trig_hard_cases.brava").read_text()
            for m in re.finditer(r"Math\.%s\(([-0-9.e+]+)\)" % fn, fx):
                out.append((float(m.group(1)), 0.0))
            with mp.workprec(200):
                for k in range(1, 3000):
                    x = float(k * mp.pi / 2)
                    if fn != "tan" or abs(x) <= 1.5707963267948966:
                        out.append((x, 0.0))
                if fn != "tan":
                    out += [(6381956970095103.0 * 2.0 ** 797, 0.0), (-6381956970095103.0 * 2.0 ** 797, 0.0),
                            (MAX64, 0.0), (5e-324, 0.0), (1e22, 0.0)]
                else:
                    out += [(1.5707963267948966, 0.0), (-1.5707963267948966, 0.0), (5e-324, 0.0)]
        elif fn == "atan2":
            for _ in range(n):
                out.append(G.random_atan2(rng))
            out += G.hard_atan2()
        elif fn == "power":
            pass
        else:
            for _ in range(n):
                out.append((G.random_args(fn, rng), 0.0))
            out += [(v, 0.0) for v in G.hard(fn, None)]
            if fn in ("asin", "acos", "atan"):
                d = json.loads((HERE / "hard_trig.json").read_text())
                out += [(h[1], 0.0) for h in d[fn]["hardest"]]
    clean = []
    for a, b in out:
        a = a + 0.0
        b = b + 0.0
        if fn == "exp" and a > 709.782712893384:
            continue
        if fn in ("ln", "log2", "log10") and not a > 0:
            continue
        if fn in ("asin", "acos") and abs(a) > 1:
            continue
        if fn == "tan" and abs(a) > 1.5707963267948966:
            continue
        clean.append((a, b))
    return fmt, fn, clean


def job(args):
    exe, fmt, fn, pairs = args
    fmtn = 32 if fmt == "f32" else 64
    lines = []
    for a, b in pairs:
        ba, bb = bits64(a), bits64(b)
        lines.append(f"{FNS.index(fn)} {fmtn} {ba >> 32} {ba & 0xFFFFFFFF} {bb >> 32} {bb & 0xFFFFFFFF}")
    # bytes, not text: no CR is added to the lines the harness parses
    r = subprocess.run([exe], input=("\n".join(lines) + "\nend\n").encode(), capture_output=True,
                       creationflags=IDLE if os.name == "nt" else 0)
    r.stdout = r.stdout.decode()
    r.stderr = r.stderr.decode()
    got = r.stdout.split()
    res = {"n": len(pairs), "mismatches": [], "notes": [], "exit": r.returncode,
           "missing": max(0, len(pairs) - len(got))}
    if r.returncode != 0:
        res["stderr"] = r.stderr[-300:] + r.stdout[-200:]
    for (a, b), g in zip(pairs, got):
        k = float(g)
        if fmtn == 32:
            k = f32(k)
        ref, d, note = reference(fmtn, fn, a, b)
        if note:
            res["notes"].append({"a": a, "b": b, "note": note, "kernel": k, "reference": ref})
        if k != ref:
            res["mismatches"].append({"a": a, "b": b, "kernel": k, "reference": ref, "distance_ulp": d})
    return res


def main(argv):
    exe = argv[0]
    parts, n, jobs = [], None, 8
    i = 1
    while i < len(argv):
        if argv[i] == "--n":
            n = int(argv[i + 1]); i += 2
        elif argv[i] == "--jobs":
            jobs = int(argv[i + 1]); i += 2
        else:
            parts.append(argv[i]); i += 1
    if parts == ["all"]:
        parts = ["f32-atan2", "f32-power"] + ["f64-" + f for f in FNS64]
    OUT.mkdir(parents=True, exist_ok=True)
    with Pool(min(jobs, 8), initializer=low_priority) as pool:
        for part in parts:
            t0 = time.time()
            nn = n if n is not None else (1000000 if part.startswith("f32") else 100000)
            fmt, fn, pairs = gen(part, nn)
            chunks = [(exe, fmt, fn, pairs[j:j + 5000]) for j in range(0, len(pairs), 5000)]
            tot = {"part": part, "inputs": 0, "mismatches": [], "notes": [], "missing": 0, "errors": []}
            for r in pool.imap_unordered(job, chunks):
                tot["inputs"] += r["n"]
                tot["mismatches"] += r["mismatches"]
                tot["notes"] += r["notes"]
                tot["missing"] += r["missing"]
                if r["exit"] != 0:
                    tot["errors"].append(r.get("stderr", ""))
            tot["wall_seconds"] = round(time.time() - t0, 1)
            kinds = {}
            for nt in tot["notes"]:
                kinds[nt["note"]] = kinds.get(nt["note"], 0) + 1
            tot["note_counts"] = kinds
            tot["notes"] = tot["notes"][:20]  # a sample; the counts are complete
            (OUT / f"sweep_{part}.json").write_text(json.dumps(tot, indent=1) + "\n", encoding="utf-8", newline="\n")
            print(f"{part}: inputs {tot['inputs']}, mismatches {len(tot['mismatches'])}, notes {len(tot['notes'])}, "
                  f"missing {tot['missing']}, errors {len(tot['errors'])}, {tot['wall_seconds']} s", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
