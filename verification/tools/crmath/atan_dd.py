# Bit-exact Python model of the double-double first tier of the correctly
# rounded binary64 atan, atan2, asin and acos (finding #1680, child of
# #1631 and #990): the kernel inverse_trig_kernel_0 of
# standard_source/Math/atan_kernels.brava, emitted by gen_atan64.py from
# the constants and steps below. Every operation is one binary64
# operation (math.fma is the single-rounding fused multiply-add of
# Math.fma), so the model and the compiled kernel agree bit for bit.
#
# The value is B + s atan(t), t = n/d <= 1 (else atan(n/d) = pi/2 - atan(d/n)),
# as a double-double (hi, lo):
#
#   n/d as a double-double (th, tl) (a division and one residual by fma);
#   j = the integer nearest 64 th (ties to even), c = j/64 exact;
#   u = (t - c) / (1 + t c) in [-2^-7, 2^-7] as (uh, ul): t - c exact in
#       binary64 (Sterbenz, j >= 1) and 1 + t c a double-double;
#   atan t = atan(c) + atan u, atan(c) from a table of (hi, lo) pairs,
#   atan u = u - u^3 (1/3 - u^2 (1/5 - u^2 (1/7 - u^2/9))) in binary64
#   (the tail T, at most 2^-22.6, from uh alone);
#   the sum ch + uh - T + cl + ul and the base B (0, pi/2, pi) by exact
#   Fast2Sum steps, each term below the previous one in magnitude.
#
# The Ziv test: with a bound EPS of the relative error of hi + lo, the
# rounding is decided when RN(hi + (lo - eps)) == RN(hi + (lo + eps)).
#
# Error of hi + lo against the exact B + s atan(t), in units U = 2^-73 of
# absolute error (every binary64 operation is bounded by 2^-53 of its
# result; |u| <= 2^-7 (1 + 2^-46), so |u|^3 <= 2^-21 and the tail T = u - atan u
# is at most 2^-22.58 (u^3 / 3); the result is at least atan(2^-7) > 2^-7 (1 - 2^-14) for
# j >= 1 and equals u + O(u^3) for j = 0), term by term:
#  - the quotient t = n/d (and the root of 1 - x^2 for asin and acos): th = nh/dh
#    is correctly rounded, the residual r = nh - th dh (+ nl - th dl) is
#    formed by two fma, tl = r (1/dh); the neglected dl/dh (below 2^-52) and
#    the roundings give a relative error of at most 2^-102 of t (the root, from
#    an exact 1 - x^2 as (wh, wl): 2^-103), so at most 2^-102 absolute in
#    atan t (atan' <= 1): below 2^-29 U;
#  - u: the numerator th - c is exact (Sterbenz, j >= 1), den = 1 + t c as
#    (s1, dl) has an absolute error below 2^-104, uh = numh / s1 is correctly
#    rounded, ul = r (1/s1) with the residual r by two fma: u is within 2^-100
#    of itself relatively (below 2^-30 U); |ul| <= 2^-53 (|uh| + t / s1);
#  - the table atan(c) = ch + cl: cl is rounded, error 2^-107 (2^-34 U);
#  - the tail T = uh z P(z), z = uh^2, P = 1/3 - z (1/5 - z (1/7 - z / 9)) by
#    four fma: the first dropped term of the series is u^11 / 11 < 2^-80.5
#    (0.01 U); the difference of u and uh is carried to first order by
#    ulc = ul (1 - z) (d(u - atan u) / du = u^2 / (1 + u^2); the second order
#    u ul^2 < 2^-120); z = fl(uh uh): 2^-53 of T (0.17 U); w3 = fl(uh z): 0.17 U;
#    P: the constant 1/3 (2^-54) and the last fma (2^-53) are 1.5 2^-53 of T
#    (0.25 U); T = fl(w3 P): 0.17 U; 0.77 U in all;
#  - the sums are Fast2Sum, exact (each pair satisfies |a| >= |b|: ch + uh,
#    hi1 - T, B + s hi2); the low parts are summed with errors below 2^-103;
#  - B (pi/2, pi) as a double-double: 2^-107.
# 0.78 U = 0.78 2^-73 in all. The result is at least 2^-7 where u is largest
# (for j = 0 the tail is u^3 / 3 against a value u: its relative error scales
# with u^2), so the relative error is at most 0.78 2^-66 < 2^-66.3.
# EPS_REL = 2^-65 is 1.6 times that bound (measured at most 0.23 of it,
# atan_dd_errors.py); a margin 2^-30 covers the roundings of lo -+ eps. The
# window of undecided arguments is 2 EPS_REL / 2^-53 <= 2^-11 of the results
# (0.05 percent).
import math
import mpmath as mp
import struct

fma = math.fma
mp.mp.prec = 400

TOINT = 6755399441055744.0
EPS_REL = 2.0 ** -65
EPS_FACTOR = 1.0 + 2.0 ** -30     # the margin of the roundings of lo -+ eps
EPS = EPS_REL * EPS_FACTOR
UNDECIDED = 1.0e300
TWO_P400 = 2.0 ** 400
TWO_M400 = 2.0 ** -400
MIN_NORMAL = 2.0 ** -1022
MAX_FINITE = 1.7976931348623157e308


def dd_of(v):
    """(hi, lo) with hi the binary64 nearest the mpf v and lo the one
    nearest v - hi."""
    hi = float(v)
    lo = float(v - mp.mpf(hi))
    return hi, lo


TABLE = [dd_of(mp.atan(mp.mpf(j) / 64)) for j in range(65)]
PIO2_DD = dd_of(mp.pi / 2)
PI_DD = dd_of(mp.pi)
COEF3 = 1.0 / 3.0
COEF5 = 1.0 / 5.0
COEF7 = 1.0 / 7.0
COEF9 = 1.0 / 9.0
PIO2 = 1.5707963267948966


def bits_of(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def quotient(nh, nl, dh, dl):
    """n/d as (th, tl), n = nh + nl, d = dh + dl."""
    th = nh / dh
    inv = 1.0 / dh
    r = fma(-th, dh, nh)
    r = r + nl
    r = fma(-th, dl, r)
    return th, r * inv


def one_minus_square_root(x):
    """sqrt(1 - x^2) as (s0, c) for 2^-57 <= x < 1."""
    p = x * x
    e = fma(x, x, -p)
    s = 1.0 - p
    c = (1.0 - s) - p
    tt = c - e
    wh = s + tt
    wl = tt - (wh - s)
    s0 = math.sqrt(wh)
    r = fma(-s0, s0, wh)
    r = r + wl
    return s0, r / (s0 + s0)


def tier(fn, a, b):
    """(negative, hi, lo) or None (a precondition fails: the next tier
    decides), a = |x| (atan, asin, acos) or |y| (atan2) with its sign
    given by the caller; b = x for atan2."""
    negx = False
    if fn == 'atan2':
        negx = b < 0.0
        bb = abs(b)
        if not (TWO_M400 <= a <= TWO_P400 and TWO_M400 <= bb <= TWO_P400):
            # both scaled by the power of two that brings |x| into [2, 4)
            # (exact); the scaled operands must lie in 2^-400..2^400
            if bb < MIN_NORMAL or bb > MAX_FINITE:
                return None
            scale = math.ldexp(1.0, 2 - math.frexp(bb)[1])
            a = a * scale
            bb = bb * scale
            if not (TWO_M400 <= a <= TWO_P400):
                return None
        nh, nl, dh, dl = a, 0.0, bb, 0.0
    elif fn == 'atan':
        nh, nl, dh, dl = a, 0.0, 1.0, 0.0
    else:
        s0, cc = one_minus_square_root(a)
        if fn == 'asin':
            nh, nl, dh, dl = a, 0.0, s0, cc
        else:
            nh, nl, dh, dl = s0, cc, a, 0.0
            negx = False                  # set by the caller for acos below
    swapped = nh > dh
    if swapped:
        nh, nl, dh, dl = dh, dl, nh, nl
    th, tl = quotient(nh, nl, dh, dl)
    return swapped, negx, th, tl


def angle(th, tl):
    """(hi, lo) of atan(t), t = th + tl <= 1 + 2^-52."""
    q = th * 64.0
    qr = q + TOINT
    j = bits_of(qr) - bits_of(TOINT)
    j = max(0, min(64, j))
    cf = float(j)
    c = cf * 0.015625
    ch, cl = TABLE[j]
    numh = th - c
    p = th * c
    pe = fma(th, c, -p)
    s1 = 1.0 + p
    e1 = p - (s1 - 1.0)
    dl = e1 + (pe + tl * c)
    uh = numh / s1
    inv = 1.0 / s1
    r = fma(-uh, s1, numh)
    r = r + tl
    r = fma(-uh, dl, r)
    ul = r * inv
    z = uh * uh
    w3 = uh * z
    p0 = fma(-z, COEF9, COEF7)
    p1 = fma(-z, p0, COEF5)
    pp = fma(-z, p1, COEF3)
    tail = w3 * pp
    hi1 = ch + uh
    e1 = uh - (hi1 - ch)
    hi2 = hi1 - tail
    e2 = (0.0 - tail) - (hi2 - hi1)
    ulc = fma(-z, ul, ul)
    lo = (e1 + e2) + (cl + ulc)
    return hi2, lo


def place(swapped, negx, hi2, lo):
    """B + s (hi2 + lo): 0 + , pi/2 - , pi - , pi/2 + ."""
    if swapped and not negx:
        bh, bl, sg = PIO2_DD[0], PIO2_DD[1], -1.0
    elif swapped and negx:
        bh, bl, sg = PIO2_DD[0], PIO2_DD[1], 1.0
    elif negx:
        bh, bl, sg = PI_DD[0], PI_DD[1], -1.0
    else:
        bh, bl, sg = 0.0, 0.0, 1.0
    g = sg * hi2
    sh = bh + g
    es = g - (sh - bh)
    return sh, (es + bl) + sg * lo


def evaluate(fn, a, b=None, negx_acos=False):
    """(negative, hi, lo) of the tier for the magnitude a > 0 (asin and
    acos: a = |x|, negx_acos the sign of x), or None."""
    r = tier(fn, a, b)
    if r is None:
        return None
    swapped, negx, th, tl = r
    if fn == 'acos':
        negx = negx_acos
    hi2, lo = angle(th, tl)
    sh, lt = place(swapped, negx, hi2, lo)
    return sh, lt


def decide(sh, lt):
    """The Ziv test: the nearest binary64 of sh + lt, or None."""
    eps = sh * EPS
    yl = sh + (lt - eps)
    yr = sh + (lt + eps)
    if yl == yr:
        return yl
    return None


def result(fn, a, b=None):
    """The tier's value for the public arguments (atan, asin, acos: a = x;
    atan2: a = y, b = x), or None when it cannot decide."""
    negative = a < 0.0
    r = evaluate(fn, abs(a), b, negx_acos=negative)
    if r is None:
        return None
    if fn == 'acos':
        negative = False
    v = decide(*r)
    if v is None:
        return None
    return -v if negative else v


EXACT = {'atan': mp.atan, 'asin': mp.asin, 'acos': mp.acos}


def exact(fn, x, y=None):
    if fn == 'atan2':
        return abs(mp.atan2(mp.mpf(x), mp.mpf(y)))
    return abs(EXACT[fn](mp.mpf(x)))


def rel_error(fn, a, b=None, negx_acos=False):
    """Relative error of the tier's hi + lo against the exact value."""
    r = evaluate(fn, a, b, negx_acos)
    if r is None:
        return None
    sh, lt = r
    if fn == 'atan2':
        v = abs(mp.atan2(mp.mpf(a), mp.mpf(b)))
    elif fn == 'acos':
        v = mp.acos(mp.mpf(-a if negx_acos else a))
    else:
        v = abs(EXACT[fn](mp.mpf(a)))
    return abs(v - (mp.mpf(sh) + mp.mpf(lt))) / v


if __name__ == '__main__':
    for x in (0.5, 1.0, 2.0, 3.0, 1e-5, 1e10, 0.015625, 0.7071067811865476):
        print('atan', x, result('atan', x), float(mp.atan(mp.mpf(x))))
