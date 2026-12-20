# Ziv-window edge test of the binary64 ln, log2 and log10 (finding #1630):
# random arguments whose result lies near a binary64 midpoint run on the
# compiled sweep executable against mpmath. The 64-bit first tier decides
# outside +-eps units of 2^-11 ulp, eps following the result's
# normalisation (log64.evaluate), so the selection keeps every argument
# within 0.03 ulp of a midpoint and every one within 1.25 eps / 2048 + 0.002
# ulp of it: the undecided window of the tier, its edge and the cases just
# outside it, whatever the shift. The arguments are drawn uniformly over
# the exponents (32%), from [0.5, 1) and [1, 2) (the cancellation region
# of e = -1, 0: 40%), and beside the near-1 boundary |x - 1| = 2^-12 (28%).
#   python verification/tools/crmath/ziv_edge_log.py SWEEP_EXE N [FN ...]
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import sweep as S
import log64 as L
import wide64 as W
mp.mp.prec = 200
random.seed(1630)
EXE = sys.argv[1]
N = int(sys.argv[2])
FNS = sys.argv[3:] or list(L.KINDS)
EXACT = {'ln': mp.log, 'log2': lambda v: mp.log(v, 2), 'log10': mp.log10}


def draw():
    t = random.random()
    if t < 0.32:
        return 2.0 ** random.uniform(-60, 60) * random.uniform(1, 2)
    if t < 0.52:
        return random.uniform(0.5, 1.0)
    if t < 0.72:
        return random.uniform(1.0, 2.0)
    return 1.0 + random.choice((-1, 1)) * 2.0 ** random.uniform(-13, -11) * random.uniform(0.9, 1.1)


for fn in FNS:
    sel = []
    sizes = []
    for t in range(N):
        x = draw()
        if x <= 0 or x == 1.0:
            continue
        v = abs(EXACT[fn](mp.mpf(x)))
        ex = int(mp.floor(mp.log(v, 2)))
        ulp = mp.mpf(2) ** (ex - 52)
        q = v / ulp
        d = float(abs(q - mp.floor(q) - mp.mpf(1) / 2))
        neg, mm, e2, eps = L.evaluate(x, fn, 1)
        if d < 0.03 or d < 1.25 * eps / 2048 + 0.002:
            sel.append((x, 0.0))
            sizes.append(W.round_value(mm, 1, e2, eps) is None)
    print(fn, 'selected', len(sel), 'of', N, '; undecided by the 64-bit tier (fall to 128 bits):',
          sum(sizes), 'decided by it:', len(sizes) - sum(sizes), flush=True)
    res = S.job((EXE, 'f64', fn, sel))
    print(fn, 'n', res['n'], 'mismatches', len(res['mismatches']), 'missing', res['missing'], 'exit', res['exit'], flush=True)
    print(res['mismatches'][:3])
