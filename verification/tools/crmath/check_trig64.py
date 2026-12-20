# Qualification of the binary64 sin, cos, tan (finding #898): reads lines
# "x sin(x) cos(x) [tan(x)]" printed by a Brava program (shortest
# round-trip decimals, so each parses to the exact binary64), and checks
# every result against the correctly rounded value from mpmath and
# against the bit-exact model trig64.py. Usage:
#   python check_trig64.py results.txt [--no-model]
import sys
import mpmath as mp
import trig64 as T

mp.mp.prec = 1400   # |x| < 2^1024: the reduction keeps 300+ bits


def nearest(v):
    """The binary64 nearest to mpf v (ties cannot occur: v is transcendental)."""
    c = float(v)
    best = None
    for cand in (c, T.float_of(T.bits_of(abs(c)) + 1) * (1 if c >= 0 else -1),
                 T.float_of(max(T.bits_of(abs(c)) - 1, 0)) * (1 if c >= 0 else -1)):
        d = abs(mp.mpf(cand) - v)
        if best is None or d < best[0]:
            best = (d, cand)
    return best[1]


FN = {'sin': mp.sin, 'cos': mp.cos, 'tan': mp.tan}


def main():
    use_model = '--no-model' not in sys.argv
    counts = {'sin': 0, 'cos': 0, 'tan': 0}
    bad = {'sin': 0, 'cos': 0, 'tan': 0}
    model_bad = 0
    stats = [0, 0]
    for line in open(sys.argv[1]):
        p = line.split()
        if len(p) < 3:
            continue
        x = float(p[0])
        for name, s in zip(('sin', 'cos', 'tan'), p[1:]):
            got = float(s)
            want = nearest(FN[name](mp.mpf(x)))
            counts[name] += 1
            if want == 0.0:
                want = 0.0
            if got != want:
                bad[name] += 1
                if bad[name] <= 10:
                    print('MISMATCH', name, repr(x), repr(got), 'want', repr(want))
            if use_model:
                m = T.trig(x, name, stats)
                if m != got:
                    model_bad += 1
                    if model_bad <= 10:
                        print('MODEL DIFFERS', name, repr(x), repr(got), repr(m))
    print('results:', counts, 'mismatches:', bad)
    if use_model:
        print('model differences:', model_bad, 'model paths (fast, slow):', stats)


if __name__ == '__main__':
    main()
