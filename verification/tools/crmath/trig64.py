# Bit-exact Python model of the correctly rounded binary64 sin, cos and
# tan of standard_source/Math/math.brava (finding #898). Every value is
# an unsigned fixed-point integer of K 64-bit words (value A 2^-64K);
# every product is floored to K words, as the Brava kernels compute it
# from multiply_wide / add_with_carry / subtract_with_borrow.
#
# Reduction (Payne-Hanek, exact): |x| = m 2^e, x 2/pi mod 4 from the
# N-word window of 2/pi starting at bit e - 1, the nearest-integer
# fraction f (|f| <= 1/2) normalised, r = f pi/2. Evaluation: Taylor
# series of sin r / r and cos r in K-word fixed point (Horner),
# tan r = sin r / cos r by a Newton reciprocal. Rounding: Ziv's test on
# the normalised K-word result with a proven error bound of EPS units
# in its last place; the fast path (K = 2, N = 4) hands an undecided
# case to the slow path (K = 4, N = 6).
import struct
import mpmath as mp

mp.mp.prec = 3000
MASK = (1 << 64) - 1
TABLE_WORDS = 23          # virtual words 0..22: word 0 zero (bits -63..0)
_v = 2 / mp.pi
TABLE = [0]
for _i in range(TABLE_WORDS - 1):
    _v *= mp.mpf(2) ** 64
    _d = int(mp.floor(_v))
    TABLE.append(_d)
    _v -= _d

MASTER_K = 4


def fixed(v, k):  # floor(v 2^64k)
    return int(mp.floor(v * mp.mpf(2) ** (64 * k)))


PIO4 = {k: fixed(mp.pi / 4, k) for k in (2, 4)}
ZMAX = (mp.pi / 4) ** 2 * (1 + mp.mpf(2) ** -100)


def nterms(k, odd):
    # smallest n: the first dropped term c_{n+1} z^(n+1) is below 2^-(64k + 8)
    n = 1
    while True:
        c = 1 / mp.factorial(2 * (n + 1) + (1 if odd else 0))
        if c * ZMAX ** (n + 1) < mp.mpf(2) ** -(64 * k + 8):
            return n
        n += 1


NS = {k: nterms(k, True) for k in (2, 4)}
NC = {k: nterms(k, False) for k in (2, 4)}
NMAX_S = NS[MASTER_K]
NMAX_C = NC[MASTER_K]
# coefficient tables at the master precision; a K-word coefficient is
# the master's top K words (= floor(c 2^64K))
SIN_COEF = [fixed(1 / mp.factorial(2 * j + 1), MASTER_K) for j in range(NMAX_S + 1)]
COS_COEF = [fixed(1 / mp.factorial(2 * j), MASTER_K) for j in range(NMAX_C + 1)]


def coef(table, j, k):
    return table[j] >> (64 * (MASTER_K - k))


EPS = {'sin': 128, 'cos': 128, 'tan': 512}
PATHS = ((2, 4), (4, 6))


def bits_of(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def float_of(b):
    return struct.unpack('<d', struct.pack('<Q', b))[0]


PIO4_BITS = bits_of(0.7853981633974483)


def reduce(a_bits, n):
    """|x| (pattern a_bits, > pi/4): quadrant q, fold flag, N-word F, lz."""
    field = a_bits >> 52
    m = (a_bits & ((1 << 52) - 1)) | (1 << 52)
    e = field - 1075
    s = e + 63                      # 1-based virtual bit of real bit e - 1
    k, o = divmod(s - 1, 64)
    win = 0
    for j in range(n):
        hi = TABLE[k + j]
        lo = TABLE[k + j + 1]
        w = ((hi << o) & MASK) | (lo >> (64 - o)) if o else hi
        win = (win << 64) | w
    p = (m * win) & ((1 << (64 * n)) - 1)
    q = p >> (64 * n - 2)
    f = p & ((1 << (64 * n - 2)) - 1)
    neg = False
    if f >> (64 * n - 3):
        f = (1 << (64 * n - 2)) - f
        q = (q + 1) & 3
        neg = True
    top = f >> (64 * (n - 1))
    lz = 64 - top.bit_length()
    lz = min(max(lz, 2), 63)
    return q, neg, f, lz


def shr(v, s):
    return v >> s


def series(z, k, u, table, nt):
    acc = coef(table, nt, k)
    for j in range(nt - 1, 0, -1):
        acc = coef(table, j, k) - ((z * acc) >> u)
    return (z * acc) >> u


def evaluate(a_bits, which, k, n):
    """K-word |sin x| etc.: (negative, M normalised, h'), value M 2^-64K 2^-h'."""
    u = 64 * k
    one = 1 << u
    q, neg = 0, False
    if a_bits <= PIO4_BITS:
        field = a_bits >> 52
        m = (a_bits & ((1 << 52) - 1)) | (1 << 52)
        rho = m << (u - 53)
        h = 1022 - field
    else:
        q, neg, f, lz = reduce(a_bits, n)
        g = (f << lz) >> (64 * n - u)       # phi, top K words, in [1/2, 1)
        t = (g * PIO4[k]) >> u              # phi pi/4
        if t >> (u - 1):
            rho, h = t, lz - 3
        else:
            rho, h = t << 1, lz - 2
    z = shr((rho * rho) >> u, 2 * h)
    if which == 'tan':
        need_sin = need_cos = True
    else:
        need_sin = (q & 1) == (0 if which == 'sin' else 1)
        need_cos = not need_sin
    sv = cv = None
    if need_sin:
        d = series(z, k, u, SIN_COEF, NS[k])
        sv = (rho - ((rho * d) >> u), h)     # sin r = S 2^-h
    if need_cos:
        ee = series(z, k, u, COS_COEF, NC[k])
        cv = (one - ee, 0) if ee else (one - 1, 0)

    def norm(v):
        mm, hx = v
        l = u - mm.bit_length()
        return mm << l, hx + l
    if which == 'sin':
        mm, hx = norm(sv if (q & 1) == 0 else cv)
        negative = (q >= 2) != (neg and (q & 1) == 0)
    elif which == 'cos':
        mm, hx = norm(cv if (q & 1) == 0 else sv)
        negative = (q == 1 or q == 2) != (neg and (q & 1) == 1)
    else:
        num, den = (sv, cv) if (q & 1) == 0 else (cv, sv)
        negative = neg != ((q & 1) == 1)    # tan r for r < 0, or -cot r
        nm, nh = norm(num)
        dm, dh = norm(den)
        # Newton reciprocal: yh ~ 1 / (2 d), d = dm 2^-u in [1/2, 1)
        d0 = float_of((1022 << 52) + ((dm >> (u - 53)) - (1 << 52)))   # in [0.5, 1)
        y0 = 1.0 / d0
        yb = bits_of(y0)
        if yb >> 52 == 1024:   # y0 = 2
            ym = (1 << 53) - 1
        else:
            ym = (yb & ((1 << 52) - 1)) | (1 << 52)
        yh = ym << (u - 53)          # y0 / 2
        half = 1 << (u - 1)
        for _ in range(2 if k == 2 else 3):
            p = (dm * yh) >> u
            if p <= half:
                yh = yh + 2 * ((yh * (half - p)) >> u)
                if yh >= one:
                    yh = one - 1
            else:
                yh = yh - 2 * ((yh * (p - half)) >> u)
        qm = (nm * yh) >> u          # (num / den) / 2 in fixed point
        # num/den = nm 2^-nh / (dm 2^-dh) = 2 qm 2^-u 2^(dh - nh)
        mm, hx = norm((qm, nh - dh - 1))
    return negative, mm, hx


def round_ziv(mm, hx, k, eps):
    """mm normalised (top bit set), value mm 2^-64k 2^-hx: the pattern of
    the binary64 nearest, or None when eps units do not decide."""
    u = 64 * k
    tail_w = u - 53
    tail = mm & ((1 << tail_w) - 1)
    half = 1 << (tail_w - 1)
    if abs(tail - half) <= eps:
        return None
    mant = mm >> tail_w
    up = 1 if tail > half else 0
    return ((1021 - hx) << 52) + mant + up


SMALL = {'sin': 2.0 ** -26, 'cos': 2.0 ** -27, 'tan': 2.0 ** -27}


def trig(x, which, stats=None):
    if x == 0.0:
        return 1.0 if which == 'cos' else 0.0
    a = abs(x)
    if a < SMALL[which]:
        return 1.0 if which == 'cos' else x
    ab = bits_of(a)
    b = None
    for i, (k, n) in enumerate(PATHS):
        negative, mm, hx = evaluate(ab, which, k, n)
        b = round_ziv(mm, hx, k, EPS[which])
        if b is not None:
            if stats is not None:
                stats[i] += 1
            break
    if b is None:
        raise RuntimeError('slow path undecided: %r' % x)
    if which != 'cos' and x < 0:
        negative = not negative
    r = float_of(b)
    return -r if negative else r


def err_units(x, which, k, n):
    """|computed - exact| in units of the K-word result's last place."""
    negative, mm, hx = evaluate(bits_of(abs(x)), which, k, n)
    unit = mp.mpf(2) ** (-64 * k - hx)
    v = mp.mpf(mm) * unit
    t = {'sin': mp.sin, 'cos': mp.cos, 'tan': mp.tan}[which](mp.mpf(abs(x)))
    return abs(abs(t) - v) / unit


if __name__ == '__main__':
    print('terms', NS, NC)
    for x in (0.5, 1.0, 2.0, 3.0, 10.0, 2.0e6, 1e22, 1.79e308, 6381956970095103 * 2.0 ** 797):
        print(x, trig(x, 'sin'), trig(x, 'cos'))
