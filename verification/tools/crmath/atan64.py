# Bit-exact Python model of the correctly rounded binary64 atan, atan2,
# asin and acos of standard_source/Math/atan_kernels.brava (finding
# #952); the generator gen_atan64.py emits the Brava kernels from these
# constants and steps.
#
# One kernel computes B + s atan(n / d) for positive n, d given as
# normalised K-word mantissas and binary exponents: atan x is
# atan(|x| / 1), atan2(y, x) is atan(|y| / |x|) placed in the quadrant
# of (x, y), asin x is atan(|x| / sqrt(1 - x^2)) and acos x is
# atan(sqrt(1 - x^2) / x) (1 - x^2 exact, its square root by a Newton
# inverse square root). With n <= d (else atan(n/d) = pi/2 - atan(d/n)),
# j = floor(64 n/d) exactly (a binary64 estimate corrected by an exact
# comparison) and c = j/64:
#
#   j = 0:  atan(n/d) = rho (1 - z P(z)) 2^-h, n/d = rho 2^-h (a Newton
#           reciprocal of d), z = (n/d)^2: relative error at the last
#           place, however small n/d is;
#   j > 0:  atan(n/d) = atan(c) + atan(delta), delta = (64 n - j d) /
#           (64 d + j n) in [0, 1/64), exact numerator and denominator,
#           atan(c) from a table, in absolute fixed point (the result is
#           at least atan(1/64) > 2^-6.1).
#
# P is the series of (delta - atan delta) / delta^3 (Horner). The base
# B is 0, pi/2 or pi ((K+1)-word constants). The rounding is Ziv's test
# on the fast path (K = 2), to nearest on the slow path (K = 4). The first
# tier of every call is the double-double evaluation of atan_dd.py
# (finding #1680), which decides all but about 1 argument in 2000.
import math
import mpmath as mp
import wide64 as W

PI = mp.pi
TABLE = [W.fixed(mp.atan(mp.mpf(j) / 64), W.MASTER_K) for j in range(65)]
PI_W = W.fixed(PI, W.MASTER_K)          # integer part 3 above the 4 words
PIO2_W = W.fixed(PI / 2, W.MASTER_K)    # integer part 1
ZMAX = (mp.mpf(1) / 64) ** 2
EPS_REL = 64
EPS_ABS = 1 << 14
PATHS = (2, 4)           # 128-bit fast tier, 256-bit slow tier (the double-double tier is atan_dd)
TOINT = 6755399441055744.0


def nterms(k):
    n = 1
    while True:
        if ZMAX ** (n + 1) / (2 * n + 3) < mp.mpf(2) ** -(64 * k + 8):
            return n
        n += 1


NT = {k: nterms(k) for k in PATHS}
NMAX = NT[W.MASTER_K]
COEF = [W.fixed(mp.mpf(1) / (2 * i + 1), W.MASTER_K) for i in range(NMAX + 1)]


def coef(i, k):
    return W.top(COEF[i], W.MASTER_K, k)


ITER = {2: 2, 4: 3}         # Newton steps per tier


def reciprocal(dm, k):
    """y ~ 1 / (2 d), d = dm 2^-64k in [1/2, 1) (as trig64's tan)."""
    u = 64 * k
    one = 1 << u
    d0 = W.float_of((1022 << 52) + ((dm >> (u - 53)) - (1 << 52)))
    y0 = 1.0 / d0
    yb = W.bits_of(y0)
    if yb >> 52 == 1024:
        ym = (1 << 53) - 1
    else:
        ym = (yb & ((1 << 52) - 1)) | (1 << 52)
    y = ym << (u - 53)
    half = 1 << (u - 1)
    for _ in range(ITER[k]):
        p = W.mul(dm, y, k)
        if p <= half:
            y = y + 2 * W.mul(y, half - p, k)
            if y >= one:
                y = one - 1
        else:
            y = y - 2 * W.mul(y, p - half, k)
    return y


def tau_seed(om, k):
    """The binary64 seed of 1 / (2 sqrt(w)), w = om 2^-64k in [1/4, 1)."""
    u = 64 * k
    if om >= (1 << (u - 1)):          # w in [1/2, 1)
        w0 = W.float_of((1022 << 52) + ((om >> (u - 53)) - (1 << 52)))
    else:                             # w in [1/4, 1/2)
        w0 = W.float_of((1021 << 52) + (((om << 1) >> (u - 53)) - (1 << 52)))
    t0 = 1.0 / math.sqrt(w0)       # binary64 operations, each correctly rounded
    tb = W.bits_of(t0)
    if tb >> 52 == 1024:     # t0 = 2
        tm = (1 << 53) - 1
    else:
        tm = (tb & ((1 << 52) - 1)) | (1 << 52)
    return tm << (u - 53)


def inverse_sqrt(om, k):
    """tau ~ 1 / (2 sqrt(w)), w = om 2^-64k in [1/4, 1)."""
    u = 64 * k
    one = 1 << u
    quarter = 1 << (u - 2)
    tau = tau_seed(om, k)
    for _ in range(ITER[k]):
        p = W.mul(om, W.mul(tau, tau, k), k)
        if p <= quarter:
            tau = tau + 2 * W.mul(tau, quarter - p, k)
            if tau >= one:
                tau = one - 1
        else:
            tau = tau - 2 * W.mul(tau, p - quarter, k)
    return tau


def from_float(v, k):
    """|v| > 0 as (mantissa, exponent): |v| = mantissa 2^-64k 2^exponent."""
    m, e = W.decompose(v)
    return m << (64 * k - 53), e + 53


def sqrt_one_minus_square(x, k):
    """sqrt(1 - x^2) for 2^-60 <= |x| < 1 as (mantissa, exponent)."""
    u = 64 * k
    xm, ex = from_float(x, k)
    sq = xm * xm                       # x^2 = sq 2^-2u 2^(2 ex)
    x2 = sq >> (u - 2 * ex)            # x^2 2^u, floored
    w = (1 << u) - x2                  # 1 - x^2, in (0, 1)
    s = u - w.bit_length()
    g2 = s - (s & 1)
    om = w << g2                       # w = om 2^-u 2^-g2, om in [1/4, 1)
    tau = inverse_sqrt(om, k)
    q = W.mul(om, tau, k)              # sqrt(om) / 2
    qn, s3 = W.normalise(q, k)
    return qn, 1 - s3 - g2 // 2


def kernel(nm, en, dm, ed, negx, k):
    """(mm, e2, eps): B + s atan(n/d) ~ mm 2^-64k 2^e2."""
    u = 64 * k
    one = 1 << u
    swapped = en > ed or (en == ed and nm > dm)
    if swapped:
        nm, en, dm, ed = dm, ed, nm, en
    g = ed - en
    j = 0
    if g < 8:
        nf = W.float_of((1022 << 52) + ((nm >> (u - 53)) - (1 << 52)))
        df = W.float_of((1022 << 52) + ((dm >> (u - 53)) - (1 << 52)))
        q = (nf / df) * 64.0 * W.float_of((1023 - g) << 52)
        j = W.bits_of(q + TOINT) - W.bits_of(TOINT)
        j = max(0, min(64, j))
        n1 = nm >> g                    # n / 2^ed in K words (exact for binary64)
        num = (n1 << 6) - j * dm        # 64 n - j d
        if num < 0:
            j -= 1
            num += dm
        elif num >= dm:
            j += 1
            num -= dm
    if j == 0:
        y = reciprocal(dm, k)
        q = W.mul(nm, y, k)             # (n/d) / 2 in fraction units
        rho, s = W.normalise(q, k)
        h = g + s - 1                   # n/d = rho 2^-u 2^-h
        z = W.mul(rho, rho, k)
        z = z >> (2 * h) if 2 * h < u else 0
        acc = coef(NT[k], k)
        for i in range(NT[k] - 1, 0, -1):
            acc = coef(i, k) - W.mul(z, acc, k)
        a = rho - W.mul(rho, W.mul(z, acc, k), k)
        if not swapped and not negx:
            mm, s2 = W.normalise(a, k)
            return mm, -h - s2, EPS_REL
        sabs = a >> h if h < u else 0
    else:
        den = (dm << 6) + j * n1        # 64 d + j n, in [32, 128) units
        bl = den.bit_length()
        dn = den >> (bl - u)
        y = reciprocal(dn, k)
        delta = W.mul(num, y, k) >> (bl - u - 1)
        z = W.mul(delta, delta, k)
        acc = coef(NT[k], k)
        for i in range(NT[k] - 1, 0, -1):
            acc = coef(i, k) - W.mul(z, acc, k)
        sabs = W.top(TABLE[j], W.MASTER_K, k) + delta - W.mul(delta, W.mul(z, acc, k), k)
    if not swapped and not negx:
        v = sabs
    elif swapped and not negx:
        v = W.top(PIO2_W, W.MASTER_K, k) - sabs
    elif not swapped and negx:
        v = W.top(PI_W, W.MASTER_K, k) - sabs
    else:
        v = W.top(PIO2_W, W.MASTER_K, k) + sabs
    bl = v.bit_length()
    mm = v >> (bl - u) if bl > u else v << (u - bl)
    return mm, bl - u, EPS_ABS


def evaluate(fn, a, b, k):
    """(negative, mm, e2, eps) for fn in atan(a), atan2(a, b), asin(a), acos(a)."""
    if fn == 'atan':
        nm, en = from_float(a, k)
        return a < 0, *kernel(nm, en, 1 << (64 * k - 1), 1, False, k)
    if fn == 'atan2':
        nm, en = from_float(a, k)
        dm, ed = from_float(b, k)
        return a < 0, *kernel(nm, en, dm, ed, b < 0, k)
    sm, es = sqrt_one_minus_square(a, k)
    xm, ex = from_float(a, k)
    if fn == 'asin':
        return a < 0, *kernel(xm, ex, sm, es, False, k)
    return False, *kernel(sm, es, xm, ex, a < 0, k)


PIO2 = 1.5707963267948966     # the binary64 nearest pi/2
ONE_PI = 3.141592653589793


def run(fn, a, b, stats):
    """The correctly rounded value through the tiers: the double-double
    tier (atan_dd), the 128-bit tier, the 256-bit tier; stats counts the
    arguments each decided (None or a list of three)."""
    import atan_dd as D
    r = D.result(fn, a, b)
    if r is not None:
        if stats is not None:
            stats[0] += 1
        return r
    for i, k in enumerate(PATHS):
        negative, mm, e2, eps = evaluate(fn, a, b, k)
        pat = W.round_value(mm, k, e2, eps if i < 1 else None)
        if pat is not None:
            if stats is not None:
                stats[i + 1] += 1
            r = W.float_of(pat)
            return -r if negative else r
    raise RuntimeError('unreachable')


def atan(x, stats=None):
    if abs(x) < 2.0 ** -27:
        return x
    if abs(x) >= 2.0 ** 53:
        return -PIO2 if x < 0 else PIO2
    return run('atan', x, None, stats)


def atan2(y, x, stats=None):
    if y == 0.0:
        return ONE_PI if x < 0 else 0.0
    if x == 0.0:
        return -PIO2 if y < 0 else PIO2
    return run('atan2', y, x, stats)


def asin(x, stats=None):
    if abs(x) < 2.0 ** -26:
        return x
    if abs(x) == 1.0:
        return -PIO2 if x < 0 else PIO2
    return run('asin', x, None, stats)


def acos(x, stats=None):
    if abs(x) < 2.0 ** -57:
        return PIO2
    if x == 1.0:
        return 0.0
    if x == -1.0:
        return ONE_PI
    return run('acos', x, None, stats)


EXACT = {'atan': mp.atan, 'asin': mp.asin, 'acos': mp.acos}


def err_units(fn, a, b, k):
    negative, mm, e2, eps = evaluate(fn, a, b, k)
    unit = mp.mpf(2) ** (e2 - 64 * k)
    t = mp.atan2(mp.mpf(a), mp.mpf(b)) if fn == 'atan2' else EXACT[fn](mp.mpf(a))
    return abs(abs(t) - mm * unit) / unit


if __name__ == '__main__':
    print('terms', NT)
    for x in (0.5, 1.0, 2.0, -3.0, 1e-5, 1e10, 0.015625, 0.7071067811865476):
        print('atan', x, repr(atan(x)), repr(W.nearest(mp.atan(mp.mpf(x)))))
    for x in (0.5, -0.5, 0.999, 1e-8, 0.7071067811865476, 1 - 2.0 ** -53, -0.9999999):
        print('asin', x, repr(asin(x)), repr(W.nearest(mp.asin(mp.mpf(x)))),
              'acos', repr(acos(x)), repr(W.nearest(mp.acos(mp.mpf(x)))))
    for y, x in ((1.0, 2.0), (-1.0, -2.0), (3.0, -1e-300), (1e-300, 1e300), (1e-300, -1e300), (5.0, 5.0)):
        print('atan2', y, x, repr(atan2(y, x)), repr(W.nearest(mp.atan2(mp.mpf(y), mp.mpf(x)))))
