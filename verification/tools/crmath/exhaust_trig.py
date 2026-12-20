# Exhaustive binary32 hard-case search: every binary32 x in the domain;
# numpy binary64 f(x) locates candidates within 2^-20 ulp32 of a binary32
# rounding boundary, mpmath (200 bits) gives their exact distance.
import numpy as np, sys, json, mpmath as mp
from multiprocessing import Pool
mp.mp.prec = 300
FN = {'sin': np.sin, 'cos': np.cos, 'tan': np.tan, 'asin': np.arcsin, 'acos': np.arccos, 'atan': np.arctan}
MF = {'sin': mp.sin, 'cos': mp.cos, 'tan': mp.tan, 'asin': mp.asin, 'acos': mp.acos, 'atan': mp.atan}
T = 2.0**-20
def dist(y):
    a = np.abs(y)
    m, e = np.frexp(a)
    sc = np.where(a >= 2.0**-126, np.ldexp(m, 24), np.ldexp(a, 149))
    return np.abs(sc - np.floor(sc) - 0.5)
def chunk(args):
    name, lo = args
    bits = np.arange(lo, lo + (1 << 22), dtype=np.uint64).astype(np.uint32)
    x = bits.view(np.float32).astype(np.float64)
    if name in ('asin', 'acos'):
        ok = np.isfinite(x) & (np.abs(x) <= 1.0)
    else:
        ok = np.isfinite(x)
    x = x[ok]
    if x.size == 0: return []
    with np.errstate(all='ignore'):
        y = FN[name](x)
    y = y[y != 0]  # exact zero results (ln 1) are exact cases
    xs = x[FN[name](x) != 0] if False else None
    with np.errstate(all='ignore'):
        yy = FN[name](x)
    d = dist(yy)
    sel = (d < T) & (yy != 0)
    return [float(v) for v in x[sel]]
def exact_d(name, x):
    v = MF[name](mp.mpf(x))
    a = abs(v)
    if a >= mp.mpf(2)**-126:
        e = mp.floor(mp.log(a, 2)); sc = a / mp.mpf(2)**(e - 23)
    else:
        sc = a * mp.mpf(2)**149
    fr = sc - mp.floor(sc)
    return abs(fr - mp.mpf(0.5))
if __name__ == '__main__':
    out = {}
    with Pool(8) as pool:
        for name in sys.argv[1:]:
            starts = [i << 22 for i in range(1024) if name == "acos" or i < 512]
            cands = [c for r in pool.map(chunk, [(name, s) for s in starts]) for c in r]
            ds = sorted((float(mp.log(exact_d(name, c), 2)), c) for c in cands)
            out[name] = {'candidates': len(cands), 'hardest': ds[:40]}
            print(name, len(cands), ds[:3], flush=True)
    json.dump(out, open(sys.argv[0].replace('exhaust_trig.py', 'hard_trig.json'), 'w'), indent=1)
