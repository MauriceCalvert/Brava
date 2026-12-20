# Shared helpers of the bit-exact Python models of the correctly rounded
# binary64 elementary functions (findings #898, #952). A K-word number
# is a Python integer A, its value A 2^-64K; every product is floored to
# K words, as the Brava kernels compute it from Bits.multiply_wide,
# add_with_carry and subtract_with_borrow.
import struct
import mpmath as mp

mp.mp.prec = 3000
MASK = (1 << 64) - 1
MASTER_K = 4          # constants are generated at the slow path's width
PATHS = (2, 4)        # fast path K = 2 (128 bits), slow path K = 4 (256 bits)


def bits_of(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def float_of(b):
    return struct.unpack('<d', struct.pack('<Q', b))[0]


def fixed(v, words):
    """floor(v 2^(64 words)) for an mpf v >= 0."""
    return int(mp.floor(v * mp.mpf(2) ** (64 * words)))


def top(c, words, k):
    """The top k words of a constant c of `words` words."""
    return c >> (64 * (words - k))


def mul(a, b, k):
    return (a * b) >> (64 * k)


def decompose(x):
    """|x| = m 2^e, m a 53-bit integer with its top bit set (a subnormal
    is normalised by its leading-zero count, exactly)."""
    b = bits_of(abs(x))
    field = b >> 52
    frac = b & ((1 << 52) - 1)
    if field == 0:
        lz = 53 - frac.bit_length()
        return frac << lz, -1074 - lz
    return frac | (1 << 52), field - 1075


def round_value(mm, k, e2, eps):
    """mm (k words, top bit set) has the value mm 2^-64k 2^e2. The pattern
    of the nearest binary64 (subnormal results by a right shift of mm),
    or None when a value within eps units of mm's last place could be a
    midpoint (the Ziv test)."""
    u = 64 * k
    field_less_1 = 1021 + e2
    if e2 < -1074:                     # below 2^-1075: rounds to zero
        return 0
    if field_less_1 < 0:
        mm >>= -field_less_1
        field_less_1 = 0
    tail_w = u - 53
    tail = mm & ((1 << tail_w) - 1)
    half = 1 << (tail_w - 1)
    if eps is not None and abs(tail - half) <= eps:
        return None
    up = 1 if tail > half else 0
    if eps is None and tail == half:   # the slow path: never an exact midpoint
        raise RuntimeError('slow path on a midpoint')
    return (field_less_1 << 52) + (mm >> tail_w) + up


def normalise(a, k):
    """a > 0 (k words): (a shifted so its top bit is set, shift)."""
    s = 64 * k - a.bit_length()
    return a << s, s


def nearest(v, sign=1):
    """The binary64 nearest to mpf v (v is never a midpoint)."""
    c = float(v)
    best = None
    for cand in (c, float_of(bits_of(abs(c)) + 1) * (1 if c >= 0 else -1),
                 float_of(max(bits_of(abs(c)) - 1, 0)) * (1 if c >= 0 else -1)):
        d = abs(mp.mpf(cand) - v)
        if best is None or d < best[0]:
            best = (d, cand)
    r = best[1]
    return 0.0 if r == 0.0 else r


def ulp_distance(v):
    """Distance of mpf v > 0 from the nearest binary64 midpoint, in ulps
    of v's binade (as a float)."""
    v = abs(v)
    e = int(mp.floor(mp.log(v, 2)))
    if e < -1022:
        e = -1022
    ulp = mp.mpf(2) ** (e - 52)
    t = v / ulp
    return float(abs(t - mp.floor(t) - mp.mpf(1) / 2))
