# Measured error of the double-double first tier (atan_dd.py, finding
# #1680) against mpmath: the largest relative error of hi + lo over random
# arguments of every range the tier covers, the share of arguments the
# Ziv test decides, and the largest error over EPS_REL.
#   python verification/tools/crmath/atan_dd_errors.py N [FN ...]
import random
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import atan_dd as D

random.seed(1680)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
FNS = sys.argv[2:] or ['atan', 'atan2', 'asin', 'acos']


from atan_dd_draws import draw, valid


worst_all = 0.0
for fn in FNS:
    worst = 0.0
    arg = None
    n = 0
    undecided = 0
    fallthrough = 0
    for _ in range(N):
        a, b = draw(fn)
        if not valid(fn, a, b):
            continue
        negx = a < 0.0
        if fn == 'atan2':
            r = D.evaluate(fn, abs(a), b)
        else:
            r = D.evaluate(fn, abs(a), None, negx_acos=negx)
        if r is None:
            fallthrough += 1
            continue
        n += 1
        sh, lt = r
        if fn == 'atan2':
            v = abs(mp.atan2(mp.mpf(abs(a)), mp.mpf(b)))
        elif fn == 'acos':
            v = mp.acos(mp.mpf(a))
        else:
            v = abs(D.EXACT[fn](mp.mpf(a)))
        err = abs(v - (mp.mpf(sh) + mp.mpf(lt))) / v
        if err > worst:
            worst, arg = err, (a, b)
        if D.decide(sh, lt) is None:
            undecided += 1
    print(fn, 'n', n, 'fell through (preconditions)', fallthrough, 'undecided', undecided,
          'max relative error 2^%.2f' % float(mp.log(worst, 2)), 'over EPS_REL %.3f' % (worst / D.EPS_REL), 'at', arg, flush=True)
    worst_all = max(worst_all, worst)
print('largest error over EPS_REL: %.3f' % (worst_all / D.EPS_REL))
