# Ziv-window edge test of the binary64 atan, atan2, asin and acos (findings
# #1631, #1680): random arguments whose result lies near a binary64 midpoint
# run on the compiled sweep executable against mpmath. The double-double
# first tier (atan_dd.py) decides outside +-EPS_REL of the value, i.e. outside
# EPS_REL v / ulp(v) <= 2^-12 ulp of a midpoint; the selection (made with
# the model, in floating point, so millions of candidates are scanned) keeps
# every argument within 3 times that distance of a midpoint plus 0.002 ulp:
# the undecided window of the tier, its edge and the cases just outside it,
# whatever the argument. The arguments cover the exponents, [0, 1] and [1, 4]
# (the table range), the table points j/64 and the rounding boundaries
# (j + 1/2)/64 of the index and their neighbourhood, the relative range below
# 1/128, both signs and all quadrants of atan2 (operands scaled out of
# 2^-400..2^400 included), and for asin and acos the whole (-1, 1), the
# neighbourhood of +-1 and of the swap point 1/sqrt 2.
#   python verification/tools/crmath/ziv_edge_atan.py SWEEP_EXE N [FN ...]
import sys, random
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mpmath as mp
import sweep as S
import atan_dd as D
import math
mp.mp.prec = 200
random.seed(1680)
EXE = sys.argv[1]
N = int(sys.argv[2])
FNS = sys.argv[3:] or ['atan', 'atan2', 'asin', 'acos']
EXACT = {'atan': mp.atan, 'asin': mp.asin, 'acos': mp.acos}


from atan_dd_draws import draw, valid


for fn in FNS:
    sel = []
    sizes = []
    for t in range(N):
        a, b = draw(fn)
        if not valid(fn, a, b):
            continue
        if fn == 'atan2':
            r = D.evaluate(fn, abs(a), b)
        else:
            r = D.evaluate(fn, abs(a), None, negx_acos=a < 0.0)
        if r is None:
            continue                       # the integer tiers' own cases: the sweep covers them
        sh, lt = r
        ulp = math.ulp(sh)
        d = abs(abs(lt) / ulp - 0.5)       # distance from a midpoint, in ulps
        window = D.EPS_REL * sh / ulp      # the tier's undecided half-width
        if d < 3 * window + 0.002:
            sel.append((a, 0.0 if b is None else b))
            sizes.append(D.decide(sh, lt) is None)
    print(fn, 'selected', len(sel), 'of', N, '; undecided by the double-double tier (fall to 128 bits):',
          sum(sizes), 'decided by it:', len(sizes) - sum(sizes), flush=True)
    res = S.job((EXE, 'f64', fn, sel))
    print(fn, 'n', res['n'], 'mismatches', len(res['mismatches']), 'missing', res['missing'], 'exit', res['exit'], flush=True)
    print(res['mismatches'][:3])
