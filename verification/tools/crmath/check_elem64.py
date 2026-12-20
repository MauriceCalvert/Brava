# Qualification of the correctly rounded binary64 exp, ln, log2, log10,
# atan, atan2, asin, acos and cbrt (finding #952): reads the lines
# "x result" ("y x result" for atan2) a Brava program printed (shortest
# round-trip decimals, so each parses to the exact binary64) and checks
# every result against the correctly rounded value from mpmath (a
# separate process, R-00-NOC-1) and against the bit-exact models.
# Usage:
#   python check_elem64.py fn results.txt [--no-model]
import sys
import mpmath as mp
import wide64 as W

mp.mp.prec = 1200


def exact(fn, a, b):
    x = mp.mpf(a)
    if fn == 'exp':
        return mp.exp(x)
    if fn == 'ln':
        return mp.log(x)
    if fn == 'log2':
        return mp.log(x, 2)
    if fn == 'log10':
        return mp.log10(x)
    if fn == 'atan':
        return mp.atan(x)
    if fn == 'atan2':
        return mp.atan2(x, mp.mpf(b))
    if fn == 'asin':
        return mp.asin(x)
    if fn == 'acos':
        return mp.acos(x)
    if fn == 'cbrt':
        return mp.cbrt(x) if a >= 0 else -mp.cbrt(-x)
    raise ValueError(fn)


def model(fn):
    if fn == 'exp':
        import exp64
        return lambda a, b, st: exp64.exp(a, st)
    if fn in ('ln', 'log2', 'log10'):
        import log64
        return lambda a, b, st: log64.log(a, fn, st)
    if fn == 'cbrt':
        import cbrt64
        return lambda a, b, st: cbrt64.cbrt(a)
    import atan64
    if fn == 'atan2':
        return lambda a, b, st: atan64.atan2(a, b, st)
    f = getattr(atan64, fn)
    return lambda a, b, st: f(a, st)


def correctly_rounded(fn, a, b):
    if fn == 'exp' and a <= -745.1332191019412:
        return 0.0
    if fn in ('ln', 'log2', 'log10') and a == 1.0:
        return 0.0
    if fn in ('atan', 'asin', 'cbrt') and a == 0.0:
        return 0.0
    if fn == 'atan2' and a == 0.0:
        return 3.141592653589793 if b < 0 else 0.0
    if fn == 'acos' and a == 1.0:
        return 0.0
    v = exact(fn, a, b)
    if v == 0:
        return 0.0
    return W.nearest(v)


def main():
    fn = sys.argv[1]
    use_model = '--no-model' not in sys.argv
    m = model(fn) if use_model else None
    n = bad = model_bad = 0
    stats = [0, 0, 0]
    for line in open(sys.argv[2]):
        p = line.split()
        if len(p) < 2:
            continue
        try:
            vals = [float(t) for t in p]
        except ValueError:
            continue
        if fn == 'atan2':
            if len(vals) != 3:
                continue
            a, b, got = vals
        else:
            if len(vals) != 2:
                continue
            a, got = vals
            b = None
        n += 1
        want = correctly_rounded(fn, a, b)
        if got != want:
            bad += 1
            if bad <= 10:
                print('MISMATCH', fn, repr(a), repr(b), repr(got), 'want', repr(want))
        if use_model:
            mv = m(a, b, stats)
            if mv != got:
                model_bad += 1
                if model_bad <= 10:
                    print('MODEL DIFFERS', fn, repr(a), repr(b), repr(got), repr(mv))
    print('%s: results %d, mismatches %d' % (fn, n, bad))
    if use_model:
        print('model differences: %d, model paths (tiers in order; atan family: double-double, 128-bit, 256-bit): %r' % (model_bad, stats))


if __name__ == '__main__':
    main()
