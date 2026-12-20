# Ziv-window edge test of the binary64 cbrt (finding #1632): random
# arguments whose cube root lies near a binary64 midpoint, run on the
# compiled sweep executable against mpmath. The one-word estimate y of
# cbrt v (cbrt64.estimate) decides the last bit when its tail (the 12 bits
# below the 53-bit significand, in units of 2^-64) is more than ZIV from
# the midpoint (tail 2048); otherwise the exact comparison with the cube of
# the midpoint decides. The selection keeps every argument whose exact
# cube root lies within 0.03 ulp of a midpoint (123 units), every one within
# 1.25 ZIV + 8 units of it (the undecided window, its edge and the cases
# just outside it), and every one whose estimate's tail lies within 8 units
# of the window edge (2048 +- ZIV), whichever side of the midpoint. The
# arguments are drawn uniformly over the exponents (30%), uniform in [1, 8)
# (the three octaves of the seed, 25%), beside the seed's sub-interval ends
# (15%), beside v = 1, 2, 4, 8 (the first and last arguments of an octave;
# the clamp of the one-word t at v = 1, 15%), and beside the cubes of
# midpoints (15%).
#   python verification/tools/crmath/ziv_edge_cbrt.py SWEEP_EXE N
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import sweep as S
import cbrt64 as C
import wide64 as W
mp.mp.prec = 200
random.seed(1632)
EXE = sys.argv[1]
N = int(sys.argv[2])


def draw():
    t = random.random()
    k = random.randrange(-300, 300)
    if t < 0.30:
        return 2.0 ** random.uniform(-1070, 1020) * random.uniform(1, 2)
    if t < 0.55:
        return random.uniform(1.0, 8.0) * 8.0 ** random.randrange(-30, 30)
    if t < 0.70:
        # beside a seed sub-interval end 2^rho (1 + f/128)
        rho = random.randrange(3)
        f = random.randrange(129)
        v = 2.0 ** rho * (1 + f / 128)
        return (v + random.choice((-1, 1)) * random.randrange(0, 64) * 2.0 ** (rho - 52)) * 8.0 ** (k // 3)
    if t < 0.85:
        v = random.choice((1.0, 2.0, 4.0, 8.0))
        return (v + random.choice((-1, 1)) * random.randrange(0, 4000) * 2.0 ** (-52 + (v > 1) + (v > 2) + (v > 4))) * 8.0 ** (k // 3)
    y = random.randrange(1 << 52, 1 << 53)
    c = (2 * y + 1) ** 3                          # midpoint^3 2^159
    shift = random.randrange(0, 3)
    v = float((c >> 107) + random.randrange(-3, 4)) * 2.0 ** -52     # v in [1, 8)
    return v * 8.0 ** (k // 3)


sel = []
undecided = 0
edge = 0
for _ in range(N):
    x = draw()
    if not (5e-324 <= x <= 1.7976931348623157e308):
        continue
    q, a, y = C.estimate(x)
    v = mp.mpf(a) / mp.mpf(2) ** 52
    yt = mp.cbrt(v) * mp.mpf(2) ** 64
    tail_true = float(yt - 4096 * mp.floor(yt / 4096))
    dt = abs(tail_true - 2048)
    de = abs((y & 4095) - 2048) if (y >> 64) == 1 else 0
    near = dt < 123 or dt < 1.25 * C.ZIV + 8
    on_edge = (y >> 64) == 1 and abs(de - C.ZIV) <= 8
    if near or on_edge or (y >> 64) != 1:
        sel.append((x, 0.0))
        if not C.decided(y):
            undecided += 1
        if on_edge:
            edge += 1
print('cbrt selected', len(sel), 'of', N, '; undecided by the Ziv test (exact comparison):', undecided,
      'decided by it:', len(sel) - undecided, '; of which on the window edge (+-8):', edge, flush=True)
res = S.job((EXE, 'f64', 'cbrt', sel))
print('cbrt n', res['n'], 'mismatches', len(res['mismatches']), 'missing', res['missing'], 'exit', res['exit'], flush=True)
print(res['mismatches'][:3])
