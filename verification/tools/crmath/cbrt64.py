# Bit-exact Python model of the correctly rounded binary64 cbrt of
# standard_source/Math/cbrt_kernel.brava (findings #952, #1632);
# gen_cbrt64.py emits the Brava kernel from these constants and steps.
#
# |x| = v 2^(3q), v = A 2^-52 in [1, 8) (A = m 2^rho, m the 53-bit
# significand, rho = e mod 3). t ~ v^(-1/3) by Newton,
# t' = t + t (1 - v t^3) / 3, from a 384-entry seed, never above v^(-1/3) (|error| < 2^-8.5):
# three steps in ONE word, each one-sided (#1632; before it a 96-entry
# seed, three steps in one word and one in two, each with a sign test). y = v t^2 ~ cbrt v, one word; its error is
# bounded below (bound(), a few tens of units of 2^-64, against the
# half unit in the last place of the result, 2^11 of them), so
# Y = floor(y 2^52) is within one of the 53-bit significand nearest
# cbrt v, and the exact comparison of A 2^107 with (2 Y + 1)^3 (the cube
# of the midpoint above Y, in units of 2^-159) decides between Y and
# Y + 1. cbrt v is never a midpoint (a 54-bit odd significand's cube has
# more than 53 bits), so the result is the correctly rounded cbrt for
# every argument: no Ziv test, no slow path.
import mpmath as mp
import wide64 as W

SEED_BITS = 20
SEED_FRAC = 7                                       # 128 sub-intervals per octave
SEED = []
SEED_ERR = mp.mpf(0)
for _rho in range(3):
    for _f in range(1 << SEED_FRAC):
        a = (1 + mp.mpf(_f) / (1 << SEED_FRAC)) * 2 ** _rho
        b = (1 + mp.mpf(_f + 1) / (1 << SEED_FRAC)) * 2 ** _rho
        # t0 <= v^(-1/3) on the whole sub-interval (its value at the right
        # end b, rounded down): the seed's error is never positive
        t0q = int(mp.floor(mp.cbrt(1 / b) * 2 ** SEED_BITS))
        SEED.append(t0q << (64 - SEED_BITS))        # one word, value t0 (< 1)
        tq = mp.mpf(t0q) / 2 ** SEED_BITS
        assert tq * mp.cbrt(b) <= 1
        # v -> tq v^(1/3) - 1 is monotone on [a, b]: the ends bound it
        SEED_ERR = max(SEED_ERR, abs(tq * mp.cbrt(a) - 1), abs(tq * mp.cbrt(b) - 1))
THIRD = W.fixed(mp.mpf(1) / 3, 1)                   # (2^64 - 1) / 3
STEPS = 3
MASK = W.MASK


def step(t, a):
    """One Newton step in one word; a = A (v = A 2^-52). The error of t is
    never positive beyond the floors' noise (the seed's is not, one step
    of Newton for t^-3 - v maps it below zero), so v t^3 < 1 and the step
    adds t (1 - v t^3) / 3; when the floors leave v t^3 >= 1 the
    correction (at most the noise) is skipped. The factors are formed
    side by side, not one after the other: t^2, t / 3 and V = v t (3
    integer bits, 64 fraction bits), then v t^3 = V t^2."""
    one = 1 << 64
    t2 = (t * t) >> 64
    third = (t * THIRD) >> 64
    v_t = (a * t) >> 52                  # v t 2^64, below 2^67
    p = (v_t >> 64) * t2 + (((v_t & MASK) * t2) >> 64)      # v t^3 2^64
    if p < one:
        t = t + ((third * (one - p)) >> 64)
        if t >= one:
            t = one - 1
    return t


def bound():
    """(e3, d): a bound on the relative error of t after the steps, and a
    bound d, in units of 2^-64, on |y - cbrt v| for the y of cbrt().
    Units u = 2^-64; v < 8, so t* = v^(-1/3) > 1/2 and cbrt v < 2.

    One exact step maps the relative error e to -2 e^2 - 4/3 e^3 - e^4/3
    (t' / t* = 1 - 2 e^2 - 4/3 e^3 - e^4/3, never positive). The floored
    step adds, to the absolute value of t', at most (t < 1, v t^2 < 2 (1 + e)^2):
      t2 = floor(t t): 1 u (below t^2);  V = floor(v t 2^64): 1 u;
      p = Vh t2 + floor(Vl t2 / 2^64): below v t^3 by at most
        v t 1 + 1 + 1 = v t + 2 <= 4 + 2 = 6.01 u (v t = v^(2/3) (1 + e));
        1 - p is above 1 - v t^3 by that much (eta);
      third = floor(t THIRD / 2^64) within 1.0001 u below t / 3
        (THIRD = (2^64 - 1) / 3);
      m = floor(third d): d is at most 3 N (N the error below), so
        m is within t eta / 3 + 1.0001 d + 1 of t (1 - v t^3) / 3, with
        t eta = v t^2 + 2 t <= 2 (1 + e)^2 + 2: at most 1.34 + 1.0001 d + 1.
    With d < 0.1 that is below 2.5 u, relative to t* > 1/2 (1 - e):
    NOISE = 5.1 u / (1 - e), in either direction, so the error of t afterwards
    lies in [-N, NOISE], N the value below. When the floors leave p >= 1 the
    step is skipped, which leaves e (>= 0, so at most the previous NOISE) as
    it was: inside the same interval. The first error is not positive (the
    seed); the bound is the recursion on N. The final
    y = floor(A floor(t^2) / 2^52) lies in [v t^2 - (v + 1), v t^2], and
    v t^2 = cbrt v (1 + e)^2: y is within 2 cbrt v (2 |e| + e^2) + 9 u of
    cbrt v."""
    u = mp.mpf(2) ** -64
    e = SEED_ERR
    for _ in range(STEPS):
        assert 3 * e < mp.mpf('0.1')
        e = 2 * e ** 2 + mp.mpf(4) / 3 * e ** 3 + e ** 4 / 3 + mp.mpf('5.1') * u / (1 - e)
    e = max(e, mp.mpf('5.1') * u)
    d = (2 * 2 * e + 2 * e ** 2 * 2) / u + 9
    return e, d


# The Ziv test of the last bit: y = Y 2^-52 + tail 2^-64 (tail < 4096), the
# midpoint above Y at tail = 2048; |y - cbrt v| <= d < ZIV units, so a tail
# further than ZIV from 2048 decides the rounding (up from 2048 + ZIV, down
# below 2048 - ZIV, whatever the sign of the error).
ZIV = int(mp.ceil(bound()[1]))


def estimate(x):
    """(q, a, y): |x| = v 2^(3q), v = a 2^-52 in [1, 8), and y = v t^2 2^64
    (the one-word estimate of cbrt v 2^64, within bound()[1] units)."""
    m, e = W.decompose(x)
    big_e = e + 52                       # |x| = (m 2^-52) 2^big_e
    q, rho = divmod(big_e, 3)
    a = m << rho                         # v = a 2^-52 in [1, 8)
    idx = (rho << SEED_FRAC) + ((m >> (52 - SEED_FRAC)) & ((1 << SEED_FRAC) - 1))
    t = SEED[idx]
    for _ in range(STEPS):
        t = step(t, a)
    y = (a * W.mul(t, t, 1)) >> 52       # v t^2 2^64, in [2^64, 2^65)
    return q, a, y


def decided(y):
    """True when the Ziv test settles the last bit from the estimate y."""
    return (y >> 64) == 1 and abs((y & 4095) - 2048) > ZIV


def cbrt(x, stats=None):
    if x == 0.0:
        return 0.0
    q, a, y = estimate(x)
    tail = y & 4095
    if decided(y):
        big_y = (y >> 12) + (1 if tail > 2048 else 0)
        if stats is not None:
            stats.append(1)
    else:
        if stats is not None:
            stats.append(0)
        big_y = y >> 12
        if big_y >= 1 << 53:
            big_y = (1 << 53) - 1
        if big_y < 1 << 52:
            big_y = 1 << 52
        mu = 2 * big_y + 1
        if (a << 107) > mu ** 3:
            big_y += 1
    r = W.float_of(((q + 1022) << 52) + big_y)
    return -r if x < 0 else r


if __name__ == '__main__':
    e3, d = bound()
    print('seed error 2^%.2f, t error after the steps 2^%.2f, |y - cbrt v| <= %.1f units of 2^-64 (half ulp: 2048)' % (
        float(mp.log(SEED_ERR, 2)), float(mp.log(e3, 2)), float(d)))
    for x in (8.0, 27.0, 2.0, -3.0, 1e-300, 5e-324, 1.7976931348623157e308, 0.001, 1000.0, 7.999999999999999):
        print(x, repr(cbrt(x)), repr(W.nearest(mp.cbrt(mp.mpf(abs(x)))) * (1 if x > 0 else -1)))
