# Ziv-window edge test of the binary64 exp (finding #990): random arguments
# whose exp lies within 0.03 ulp of a binary64 midpoint (the 64-bit first
# tier decides outside +-32 units of 2^-11 ulp = 0.0156 ulp, so this band
# holds both its undecided window and the cases just outside it) run on
# the compiled sweep executable against mpmath.
#   python verification/tools/crmath/ziv_edge_exp.py SWEEP_EXE N
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import sweep as S
mp.mp.prec = 160
random.seed(990)
EXE = sys.argv[1]
N = int(sys.argv[2])
sel = []
near = 0
for t in range(N):
    e = random.uniform(-54, 9.4)
    x = random.choice((-1, 1)) * 2.0 ** e * random.uniform(1, 2)
    if x <= -745.1 or x > 709.78: continue
    v = mp.exp(mp.mpf(x))
    # distance from the nearest midpoint in ulps (normal range only)
    ex = int(mp.floor(mp.log(v, 2)))
    if ex < -1022: continue
    ulp = mp.mpf(2) ** (ex - 52)
    q = v / ulp
    d = abs(q - mp.floor(q) - mp.mpf(1) / 2)
    # the K=1 window is |tail - half| <= 32 units of 2^-11 ulp = 0.0156 ulp; keep a band around it and the closest cases
    if d < 0.03:
        sel.append((x, 0.0))
print('selected', len(sel), 'of', N)
pairs = [(a, 0.0) for a, _ in sel]
res = S.job((EXE, 'f64', 'exp', pairs))
print('n', res['n'], 'mismatches', len(res['mismatches']), 'missing', res['missing'], 'exit', res['exit'])
print(res['mismatches'][:3])
