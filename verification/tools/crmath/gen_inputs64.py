# Arguments for the qualification of the binary64 exp, ln, log2, log10,
# atan, atan2, asin, acos and cbrt (finding #952): random arguments over
# the whole domain (every exponent, both signs), the special regions of
# each kernel, and constructed hard-to-round cases. One argument per line
# ("y x" for atan2), as shortest round-trip decimals. Usage:
#   python gen_inputs64.py fn random N seed
#   python gen_inputs64.py fn hard [lefevre-hrcases-trig.txt]
# The Lefevre file (hrcases-trig, from his testlibm page) is third-party
# data, read here and not part of the repository.
import random
import sys
import mpmath as mp
import wide64 as W

mp.mp.prec = 400


def any_finite(rng, sign=True):
    while True:
        b = rng.getrandbits(64) if sign else rng.getrandbits(63)
        x = W.float_of(b)
        if x == x and abs(x) != float('inf'):
            return x


def log_uniform(rng, lo, hi):
    return 2.0 ** rng.uniform(lo, hi)


def sgn(rng):
    return rng.choice((-1.0, 1.0))


def random_args(fn, rng):
    r = rng.random()
    if fn == 'exp':
        if r < 0.35:
            return rng.uniform(-745.1332191019411, 709.782712893384)
        if r < 0.75:
            return sgn(rng) * log_uniform(rng, -54, 9.47)
        if r < 0.9:
            return rng.uniform(-745.1332191019411, -708.39)      # subnormal results
        return sgn(rng) * log_uniform(rng, -60, -50)            # around the 2^-54 cut
    if fn in ('ln', 'log2', 'log10'):
        if r < 0.4:
            return abs(any_finite(rng))
        if r < 0.6:
            return rng.uniform(0.25, 4.0)
        if r < 0.8:
            return 1.0 + sgn(rng) * log_uniform(rng, -53, -12)   # near 1
        if r < 0.9:
            return 1.0 + sgn(rng) * log_uniform(rng, -12, -5)
        return W.float_of(rng.randrange(1, 1 << 52))             # subnormal
    if fn == 'atan':
        if r < 0.5:
            return any_finite(rng)
        if r < 0.8:
            return rng.uniform(-20.0, 20.0)
        return sgn(rng) * log_uniform(rng, -30, 60)
    if fn in ('asin', 'acos'):
        if r < 0.4:
            return rng.uniform(-1.0, 1.0)
        if r < 0.7:
            return sgn(rng) * (1.0 - log_uniform(rng, -53, -1))  # near +-1
        if r < 0.95:
            return sgn(rng) * log_uniform(rng, -60, -1)
        return sgn(rng) * W.float_of(rng.randrange(1, 1 << 52))  # subnormal
    if fn == 'cbrt':
        if r < 0.6:
            return any_finite(rng)
        if r < 0.9:
            return rng.uniform(-100.0, 100.0)
        return sgn(rng) * W.float_of(rng.randrange(1, 1 << 52))
    raise ValueError(fn)


def random_atan2(rng):
    r = rng.random()
    if r < 0.4:
        return any_finite(rng), any_finite(rng)
    if r < 0.7:
        return rng.uniform(-5, 5), rng.uniform(-5, 5)
    if r < 0.85:   # exponent gaps around the kernel's cuts
        y = sgn(rng) * log_uniform(rng, -30, 30)
        return y, sgn(rng) * abs(y) * log_uniform(rng, -70, 70)
    y = sgn(rng) * log_uniform(rng, -1, 1)
    return y, y * (1 + sgn(rng) * log_uniform(rng, -50, -3))   # ratio near 1


def hard(fn, lefevre):
    out = []
    if fn in ('atan', 'asin', 'acos') and lefevre:
        tag = {'atan': 'atn', 'asin': 'asn', 'acos': 'acs'}[fn]
        for line in open(lefevre):
            p = line.split()
            if len(p) < 3 or p[1] != tag:
                continue
            mant, ex = p[2].split('E')
            ip, fp = mant.split('.')
            v = float(int(ip + fp, 2) * mp.mpf(2) ** (int(ex) - len(fp)))
            out += [v, -v]
    if fn == 'exp':
        # 1 + x a midpoint: exp x lies (2t+1)^2 2^-55 ulp (x > 0) or
        # (2t+1)^2 2^-56 ulp (x < 0) from it
        for t in range(4000):
            out += [(2 * t + 1) * 2.0 ** -53, -(2 * t + 1) * 2.0 ** -54]
        out += [-745.1332191019411, -745.1332191019412, 709.782712893384, -708.3964185322641,
                -708.3964185322642, 2.0 ** -54, -(2.0 ** -54), 5.551115123125783e-17]
    if fn in ('ln', 'log2', 'log10'):
        # 1 + u, 1 - v with u, v small dyadic: the series' first terms meet
        # midpoints; every power of 2; the powers of 10
        for t in range(1, 3000):
            out += [1.0 + t * 2.0 ** -52, 1.0 - t * 2.0 ** -53]
        out += [2.0 ** e for e in range(-1074, 1024)]
        out += [float(10 ** n) for n in range(23)] + [10.0 ** -n for n in range(1, 30)]
        out += [1.0 + 2.0 ** -12, 1.0 - 2.0 ** -12, 1.0 + 2.0 ** -12 + 2.0 ** -52, 1.0 - 2.0 ** -12 - 2.0 ** -53,
                5e-324, 1.7976931348623157e308]
    if fn == 'cbrt':
        # arguments next to the cube of a midpoint (the hardest for a cube
        # root) and exact cubes
        rng = random.Random(952)
        for _ in range(4000):
            y = rng.randrange(1 << 52, 1 << 53)
            c = (2 * y + 1) ** 3                       # midpoint^3 2^159
            for a in (c >> 107, (c >> 107) + 1):
                rho = 0 if a < 1 << 53 else (1 if a < 1 << 54 else 2)
                m = a >> rho
                if m << rho != a:
                    continue
                q = rng.randrange(-340, 340)
                out.append(W.float_of(((1023 + rho + 3 * q) << 52) + (m - (1 << 52))))
        for n in range(1, 2000):
            out += [float(n ** 3), -float(n ** 3)]
        out += [5e-324, -5e-324, 1.7976931348623157e308, 8.0, 0.125]
    if fn in ('asin', 'acos'):
        out += [1.0, -1.0, 0.5, -0.5, 1.0 - 2.0 ** -53, -1.0 + 2.0 ** -53, 2.0 ** -26, 2.0 ** -27,
                2.0 ** -57, 2.0 ** -58, 0.7071067811865476, 0.7071067811865475]
    if fn == 'atan':
        out += [2.0 ** 53, 2.0 ** 53 - 1, 1.0, -1.0, 2.0 ** -27, 2.0 ** -28, 0.015625, 1 / 0.015625]
    return out


def hard_atan2():
    out = []
    for e in (-1074, -1022, -100, -61, -60, -59, -54, -53, -8, -7, -1, 0, 1, 7, 8, 53, 54, 60, 61, 100, 1023):
        for x in (1.0, -1.0, 1.5, -1.75):
            y = 2.0 ** e if e >= -1022 else 5e-324
            out += [(y, x), (-y, x), (x, y), (x, -y)]
    out += [(0.0, 1.0), (0.0, -1.0), (1.0, 0.0), (-1.0, 0.0), (5e-324, 1.7976931348623157e308),
            (5e-324, -1.7976931348623157e308), (1.7976931348623157e308, 5e-324), (3.0, 3.0), (-3.0, -3.0)]
    return out


def main():
    fn, mode = sys.argv[1], sys.argv[2]
    if mode == 'random':
        n, seed = int(sys.argv[3]), int(sys.argv[4])
        rng = random.Random(seed)
        for _ in range(n):
            if fn == 'atan2':
                y, x = random_atan2(rng)
                print(repr(y), repr(x))
            else:
                print(repr(random_args(fn, rng)))
    else:
        if fn == 'atan2':
            for y, x in hard_atan2():
                print(repr(y), repr(x))
        else:
            for v in hard(fn, sys.argv[3] if len(sys.argv) > 3 else None):
                print(repr(v))


if __name__ == '__main__':
    main()
