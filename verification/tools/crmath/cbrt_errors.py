# Measured error of the one-word estimate of the binary64 cbrt (finding
# #1632): y = v t^2 2^64 of cbrt64.estimate against mpmath's cbrt v 2^64,
# in units of 2^-64, with the bound cbrt64.bound() proves for it (and the
# ZIV the kernel's Ziv test uses). Arguments: random significands in each
# of the three octaves (rho), the ends of the 128 seed sub-intervals of
# each octave and their neighbours, v = 1 and the powers of two. Also the
# model's result against the correctly rounded value on the same
# arguments.
#   python verification/tools/crmath/cbrt_errors.py [n]
import random, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import cbrt64 as C
import wide64 as W

mp.mp.prec = 300
random.seed(1632)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
bound = float(C.bound()[1])
worst = 0.0
worst_arg = None
bad = 0
total = 0
decided = 0


def check(m, rho):
    global worst, worst_arg, bad, total, decided
    a = m << rho
    x = float(a) * 2.0 ** -52
    if x != a * 2.0 ** -52:
        return
    q, a2, y = C.estimate(x)
    assert a2 == a
    yt = mp.cbrt(mp.mpf(a) / mp.mpf(2) ** 52) * mp.mpf(2) ** 64
    err = abs(float(yt - y))
    if err > worst:
        worst = err
        worst_arg = x
    total += 1
    if C.decided(y):
        decided += 1
    if C.cbrt(x) != W.nearest(mp.cbrt(mp.mpf(x))):
        bad += 1


for rho in range(3):
    for f in range(129):
        base = (1 << 52) + (f << 45) if f < 128 else (1 << 53) - 1
        for dm in (-3, -2, -1, 0, 1, 2, 3):
            m = base * 1 + dm
            if (1 << 52) <= m < (1 << 53):
                check(m, rho)
for rho in range(3):
    for dm in range(0, 2000):
        check((1 << 52) + dm, rho)
        check((1 << 53) - 1 - dm, rho)
for _ in range(n):
    check(random.randrange(1 << 52, 1 << 53), random.randrange(3))
print('arguments', total, 'max |y - cbrt v| %.2f units of 2^-64 (at %r), bound %.2f, ratio %.2f' % (worst, worst_arg, bound, worst / bound))
print('decided by the Ziv test (ZIV = %d): %.2f%%; model results differing from the correctly rounded: %d' % (C.ZIV, 100.0 * decided / total, bad))
