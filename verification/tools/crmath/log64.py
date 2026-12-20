# Bit-exact Python model of the correctly rounded binary64 ln, log2 and
# log10 of standard_source/Math/log_kernels.brava (finding #952); the
# generator gen_log64.py emits the Brava kernels from these constants.
#
# x = m 2^e exactly, m = M 2^-52 in [1, 2) (a subnormal normalised by its
# leading-zero count).
#
# Near 1 (1 - 2^-12 < x < 1 + 2^-12, x <> 1): u = x - 1 (or v = 1 - x),
# exact, normalised u = rho 2^-h; ln(1 + u) = u (1 - u A(u)) and
# ln(1 - v) = -v (1 + v B(v)), A and B the series of (u - ln(1 + u)) / u^2
# and (-ln(1 - v) - v) / v^2 by Horner: the relative error stays at the
# last place however close x is to 1.
#
# Elsewhere: two exact reciprocal steps m r1 r2 = 1 + w, r1 = R1 2^-10
# indexed by the top 6 fraction bits of m, r2 = R2 2^-16 by the next 12
# bits of m r1 - 1, so 0 <= w < 2^-11.9; ln m = T1 + T2 + w - w^2 A(w)
# (T1 = -ln r1, T2 = -ln r2 from tables), and the result is
# e C1 + (ln m) C2: (ln 2, 1) for ln, (1, 1/ln 2) for log2,
# (log10 2, log10 e) for log10, in (K+1)-word fixed point with an integer
# word; |result| >= 2^-13.3 there, so its normalisation shift is at most
# 14 bits and the Ziv test of the 128-bit tier takes the absolute error
# times 2^14.
#
# Three tiers (finding #1630): K = 1 (64 bits), K = 2 (128), K = 4 (256).
# The 64-bit tier cannot use that absolute bound (an 11-bit tail), so its
# Ziv bound follows the actual normalisation of the result: the absolute
# error E1 = 8 units of 2^-64 (proved below, EPS1_ABS) times 2^shift for a
# left shift, E1/2 + 1 for a right shift (the integer part of r reaches
# the word), exact for the arithmetic shown in the Brava kernel.
import mpmath as mp
import wide64 as W

LN2 = mp.log(2)
KINDS = ('ln', 'log2', 'log10')
C1 = {'ln': LN2, 'log2': mp.mpf(1), 'log10': mp.log10(2)}
C2 = {'ln': mp.mpf(1), 'log2': 1 / LN2, 'log10': mp.log10(mp.e)}
# C1 as (K+1)-word fractions (log2: 1 exactly, handled as the integer e)
C1W = {kd: W.fixed(C1[kd], W.MASTER_K + 1) for kd in ('ln', 'log10')}
# C2: log2 1/ln2 - 1 and log10 log10(e) as K-word fractions
C2W = {'log2': W.fixed(C2['log2'] - 1, W.MASTER_K), 'log10': W.fixed(C2['log10'], W.MASTER_K)}
# near-1 path: C2 normalised to [1/2, 1): (fraction, exponent)
C2N = {'log2': (W.fixed(C2['log2'] / 2, W.MASTER_K), 1), 'log10': (W.fixed(C2['log10'] * 2, W.MASTER_K), -1)}

R1 = [int(mp.ceil(mp.mpf(1024) / (1 + mp.mpf(j) / 64))) for j in range(64)]
J2MAX = 0
for j in range(64):
    # m r1 - 1 over the bucket [1 + j/64, 1 + (j+1)/64)
    hi = (1 + mp.mpf(j + 1) / 64) * R1[j] / 1024 - 1
    J2MAX = max(J2MAX, int(mp.floor(hi * 4096)))
R2 = [int(mp.ceil(mp.mpf(65536) / (1 + mp.mpf(j) / 4096))) for j in range(J2MAX + 1)]
T1 = [W.fixed(-mp.log(mp.mpf(R1[j]) / 1024), W.MASTER_K) for j in range(64)]
T2 = [W.fixed(-mp.log(mp.mpf(R2[j]) / 65536), W.MASTER_K) for j in range(J2MAX + 1)]
WMAX = mp.mpf(0)
for j in range(J2MAX + 1):
    WMAX = max(WMAX, (1 + mp.mpf(j + 1) / 4096) * R2[j] / 65536 - 1)
NEAR = mp.mpf(2) ** -12      # near path: |x - 1| < 2^-12


def nterms(k, umax):
    # smallest n: the dropped terms of u^2 A(u) (u^(n+1)/(n+1) on) < 2^-(64k + 8)
    n = 2
    while True:
        if 2 * umax ** (n + 1) / (n + 1) < mp.mpf(2) ** -(64 * k + 8):
            return n
        n += 1


PATHS = (1, 2, 4)            # 64-bit, 128-bit fast tiers, 256-bit slow tier
NT_FAR = {k: nterms(k, WMAX) for k in PATHS}
NT_NEAR = {k: nterms(k, NEAR) for k in PATHS}
NMAX = max(NT_FAR[W.MASTER_K], NT_NEAR[W.MASTER_K])
COEF = [W.fixed(mp.mpf(1) / n, W.MASTER_K) if n >= 2 else 0 for n in range(NMAX + 1)]
EPS_NEAR = 64
EPS_FAR = 1 << 18
# K = 1 far path: the absolute error of r = e C1 +- (ln m) C2 before its
# normalisation, in units of 2^-64. Every operation floors (error in
# (-1, 0] per floor): t1, t2, w (cut from 78 bits), the product w g (g
# = w A(w) carries at most 1.5 units, times w < 2^-11.9), and the
# dropped series terms (< 2^-8 unit). lnm = t1 + t2 + w - w g is within
# (-3, 1.01]; ln: e C1 adds (-1, 0] -> |error| < 4.1; log2: lnm 1.4427
# + C2 cut (-0.7, 0] + product floor (-1, 0] -> (-6.03, 1.46), e C1
# exact; log10: (-3.0, 0.44) plus e C1 (-1, 0] -> |error| < 4.1. 8 covers
# all three with margin; measured (log64.py main) below.
EPS1_ABS = 8


def coef(n, k):
    return W.top(COEF[n], W.MASTER_K, k)


def series(u, k, nt, alternating):
    """u A(u) (alternating: A = 1/2 - u/3 + ...) or u B(u) (B = 1/2 + u/3 ...)."""
    acc = coef(nt, k)
    for n in range(nt - 1, 1, -1):
        if alternating:
            acc = coef(n, k) - W.mul(u, acc, k)
        else:
            acc = coef(n, k) + W.mul(u, acc, k)
    return W.mul(u, acc, k)


def evaluate(x, kind, k):
    """(negative, mm, e2, eps): log_kind x ~ -+ mm 2^-64k 2^e2."""
    u = 64 * k
    one = 1 << u
    m, e = W.decompose(x)
    e += 52                            # x = (m 2^-52) 2^e
    b = W.bits_of(x)
    lo = W.bits_of(1.0 - float(NEAR))  # 1 - 2^-12, exact
    hi = W.bits_of(1.0 + float(NEAR))
    if lo < b < hi:
        if x > 1.0:
            ua = (m - (1 << 52)) << (u - 52)          # u, exact
            negative = False
        else:
            ua = ((1 << 53) - m) << (u - 53)          # v = 1 - x, exact (x = m 2^-53)
            negative = True
        rho, h = W.normalise(ua, k)                    # u = rho 2^-u 2^-h... rho 2^-h (fraction)
        g = series(ua, k, NT_NEAR[k], not negative)
        if not negative:
            mm = W.mul(rho, one - g, k)                # rho (1 - u A), in [1/4, 1)
            e2 = -h
        else:
            s = rho + W.mul(rho, g, k)                 # rho (1 + v B)
            e2 = -h
            if s >= one:
                s >>= 1
                e2 += 1
            mm = s
        if kind != 'ln':
            c, ce = C2N[kind]
            mm = W.mul(mm, W.top(c, W.MASTER_K, k), k)
            e2 += ce
        mm, s2 = W.normalise(mm, k)
        return negative, mm, e2 - s2, EPS_NEAR
    j1 = (m >> 46) & 63
    y1 = m * R1[j1]                                    # (1 + w1) 2^62
    j2 = (y1 - (1 << 62)) >> 50
    y2 = y1 * R2[j2]                                   # (1 + w) 2^78
    if u >= 78:
        w = (y2 - (1 << 78)) << (u - 78)               # exact
    else:
        w = (y2 - (1 << 78)) >> (78 - u)               # cut (K = 1)
    t1 = W.top(T1[j1], W.MASTER_K, k)
    t2 = W.top(T2[j2], W.MASTER_K, k)
    g = series(w, k, NT_FAR[k], True)                  # w A(w)
    lnm = t1 + t2 + w - W.mul(w, g, k)                 # ln m, in [0, ln 2)
    assert 0 <= lnm < one
    if kind == 'ln':
        lc = lnm
    else:
        lc = W.mul(lnm, W.top(C2W[kind], W.MASTER_K, k), k)
        if kind == 'log2':
            lc = lnm + lc                              # ln m (1 + (1/ln2 - 1))
    # e C1 in (K+1)-word fraction plus integer part, truncated to K words
    ae = abs(e)
    if kind == 'log2':
        ec = ae << u
    else:
        ec = (ae * W.top(C1W[kind], W.MASTER_K + 1, k + 1)) >> 64
    if e >= 0:
        r = ec + lc
        negative = False
    else:
        r = ec - lc
        negative = True
    assert r > 0
    # r has an integer part (r >> u) of at most 10 bits; normalise to k words
    bl = r.bit_length()
    if bl > u:
        mm = r >> (bl - u)
    else:
        mm = r << (u - bl)
    e2 = bl - u
    if k == 1:
        if bl > u:
            return negative, mm, e2, EPS1_ABS // 2 + 1  # right shift: one lost bit at least
        return negative, mm, e2, EPS1_ABS << (u - bl)
    return negative, mm, e2, EPS_FAR


def log(x, kind, stats=None):
    if x == 1.0:
        return 0.0
    for i, k in enumerate(PATHS):
        negative, mm, e2, eps = evaluate(x, kind, k)
        b = W.round_value(mm, k, e2, eps if i < 2 else None)
        if b is not None:
            if stats is not None:
                stats[i] += 1
            r = W.float_of(b)
            return -r if negative else r
    raise RuntimeError('unreachable')


EXACT = {'ln': mp.log, 'log2': lambda v: mp.log(v, 2), 'log10': mp.log10}


def err_units(x, kind, k):
    negative, mm, e2, eps = evaluate(x, kind, k)
    unit = mp.mpf(2) ** (e2 - 64 * k)
    return abs(abs(EXACT[kind](mp.mpf(x))) - mm * unit) / unit


if __name__ == '__main__':
    print('J2MAX', J2MAX, 'WMAX 2^%.3f' % float(mp.log(WMAX, 2)), 'terms far', NT_FAR, 'near', NT_NEAR)
    for x in (2.0, 0.5, 10.0, 1000.0, 1e-300, 5e-324, 1.7976931348623157e308, 1.0 + 2 ** -52, 1.0 - 2 ** -53, 0.75, 1.0001):
        print(x, [repr(log(x, kd)) for kd in KINDS], [repr(W.nearest(EXACT[kd](mp.mpf(x)))) for kd in KINDS])
