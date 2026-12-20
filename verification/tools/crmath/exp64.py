# Bit-exact Python model of the correctly rounded binary64 exp of
# standard_source/Math/exp_kernels.brava (finding #952); the generator
# gen_exp64.py emits the Brava kernels from these constants and steps.
#
# x = N ln2/64 + r exactly: N = the binary64 nearest-integer estimate of
# x 64/ln2, corrected once so that r = x - N ln2/64 (exact in (K+1)-word
# fixed point, ln2/64 floored to K+1 words) lies in [0, ln2/64). With
# N = 64 k + j, exp x = 2^k 2^(j/64) exp r: e = exp r - 1 = r + r^2 Q(r)
# by Horner (Q the Taylor series of (exp r - 1 - r) / r^2), t = 2^(j/64)
# - 1 from a table, F = t + e + t e = 2^(j/64) exp r - 1 in [0, 1), and
# the result (1 + F) 2^k is rounded under a Ziv test (fast path, K = 2)
# or to nearest (slow path, K = 4).
import mpmath as mp
import wide64 as W

LN2 = mp.log(2)
L64 = W.fixed(LN2 / 64, W.MASTER_K + 1)          # ln2/64, 5 words
C64 = float(64 / LN2)                             # binary64 64/ln2
TOINT = 6755399441055744.0                        # 1.5 2^52
TABLE = [W.fixed(mp.mpf(2) ** (mp.mpf(j) / 64) - 1, W.MASTER_K) for j in range(64)]
RMAX = LN2 / 64


def nterms(k):
    # smallest n: the dropped tail sum_{m > n} r^m / m! < 2^-(64k + 8)
    n = 2
    while True:
        tail = 2 * RMAX ** (n + 1) / mp.factorial(n + 1)
        if tail < mp.mpf(2) ** -(64 * k + 8):
            return n
        n += 1


PATHS = (1, 2, 4)                    # 64-bit, 128-bit fast paths, 256-bit slow path
NT = {k: nterms(k) for k in PATHS}
NMAX = NT[W.MASTER_K]
COEF = [W.fixed(1 / mp.factorial(n), W.MASTER_K) if n >= 2 else 0 for n in range(NMAX + 1)]
# The Ziv bound in units of the last place of the path's K words (the error
# bound below is 8 units at every K, measured 3.3): 64 at K = 2, 32 at K = 1
# (its tail is 11 bits: the window 2 EPS + 1 undecided of 2048 is 3.2%).
EPS = 64
EPS_OF = {1: 32, 2: 64, 4: None}

# exp x rounds to 1 for |x| < 2^-54; to +0 for x <= UNDERFLOW (exp x <
# 2^-1075, half the least subnormal; computed below).
TINY = 2.0 ** -54


def _underflow():
    # the largest binary64 x with exp x < 2^-1075: next to -1075 ln2
    c = -1075 * LN2
    b = W.bits_of(-float(c))
    while mp.exp(-mp.mpf(W.float_of(b))) < mp.mpf(2) ** -1075:
        b -= 1
    while mp.exp(-mp.mpf(W.float_of(b))) >= mp.mpf(2) ** -1075:
        b += 1
    return -W.float_of(b)


UNDERFLOW = _underflow()


def nearest_index(x):
    shifted = x * C64 + TOINT
    return W.bits_of(shifted) - W.bits_of(TOINT)


def evaluate(x, k):
    """(mm, e2): exp x ~ mm 2^-64k 2^e2, mm normalised."""
    u = 64 * k
    fw = 64 * (k + 1)
    m, e = W.decompose(x)
    X = m << (fw + e)                     # |x| 2^fw, exact (|x| >= 2^-54)
    L = W.top(L64, W.MASTER_K + 1, k + 1)
    n = nearest_index(x)
    if x >= 0:
        R = X - n * L
    else:
        R = -n * L - X
    if R < 0:
        n -= 1
        R += L
    assert 0 <= R < L + 1
    r = R >> 64                           # K words
    kk, j = divmod(n, 64)
    nt = NT[k]
    acc = W.top(COEF[nt], W.MASTER_K, k)
    for i in range(nt - 1, 1, -1):
        acc = W.top(COEF[i], W.MASTER_K, k) + W.mul(r, acc, k)
    r2 = W.mul(r, r, k)
    ev = r + W.mul(r2, acc, k)
    t = W.top(TABLE[j], W.MASTER_K, k)
    f = t + ev + W.mul(t, ev, k)
    assert f < (1 << u)
    mm = (1 << (u - 1)) | (f >> 1)
    return mm, kk + 1


def exp(x, stats=None):
    if abs(x) < TINY:
        return 1.0
    if x <= UNDERFLOW:
        return 0.0
    for i, k in enumerate(PATHS):
        mm, e2 = evaluate(x, k)
        b = W.round_value(mm, k, e2, EPS_OF[k])
        if b is not None:
            if stats is not None:
                stats[i] += 1
            return W.float_of(b)
    raise RuntimeError('unreachable')


def err_units(x, k):
    mm, e2 = evaluate(x, k)
    unit = mp.mpf(2) ** (e2 - 64 * k)
    return abs(mp.exp(mp.mpf(x)) - mm * unit) / unit


if __name__ == '__main__':
    print('terms', NT, 'underflow', repr(UNDERFLOW))
    for x in (1.0, -1.0, 0.5, 709.782712893384, -745.0, -708.5, 1e-10, -1e-10, 2.0 ** -54):
        print(x, repr(exp(x)), repr(W.nearest(mp.exp(mp.mpf(x)))))
