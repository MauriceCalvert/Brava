# Python model of the binary32 trig kernels (realtrig32.brava), operation
# for operation: binary64 + fma, 24-bit integer limbs for the 2/pi
# reduction, double-double evaluation, one rounding to binary32.
import math, struct
import mpmath as mp
import numpy as np

mp.mp.prec = 400
fma = math.fma

def dd_const(v):
    h = float(v); l = float(v - mp.mpf(h)); return h, l

TWO_OVER_PI = 2 / mp.pi
NLIMB = 14
LIMBS = [0, 0]  # two zero limbs: bit positions -47..0
_f = TWO_OVER_PI
for i in range(NLIMB):
    _f *= 2**24
    d = int(mp.floor(_f)); LIMBS.append(d); _f -= d
PIO2 = dd_const(mp.pi / 2)
PI = dd_const(mp.pi)
SIN_C = [dd_const((-1)**k / mp.factorial(2*k+1)) for k in range(14)]
COS_C = [dd_const((-1)**k / mp.factorial(2*k)) for k in range(15)]
ATAN_C = [dd_const(mp.mpf((-1)**k) / (2*k+1)) for k in range(22)]

def two_sum_err(a, b):
    s = a + b; bb = s - a
    return (a - (s - bb)) + (b - bb)
def prod_err(a, b):
    return fma(a, b, -(a * b))
def dd_mul(ah, al, bh, bl):
    p = ah * bh
    e = prod_err(ah, bh) + (ah * bl + al * bh)
    h = p + e
    return h, e - (h - p)
def dd_add(ah, al, bh, bl):
    s = ah + bh
    e = two_sum_err(ah, bh) + (al + bl)
    h = s + e
    return h, e - (h - s)
def dd_div(nh, nl, dh, dl):
    q = nh / dh
    r = fma(-q, dh, nh) + nl - q * dl
    ql = r / dh
    h = q + ql
    return h, ql - (h - q)
def dd_sqrt(ah, al):
    s = math.sqrt(ah)
    e = (fma(-s, s, ah) + al) / (2.0 * s)
    h = s + e
    return h, e - (h - s)

def limb(i):  # virtual limb index into LIMBS
    return LIMBS[i]

def window(p):
    # 24-bit limbs of 2/pi starting at bit position p (1-based after the
    # point; positions <= 0 read zero): virtual position b' = p + 48.
    out = []
    for j in range(6):
        b = p + 48 + 24 * j
        i = (b - 1) // 24; o = (b - 1) % 24
        v = ((limb(i) << o) | (limb(i + 1) >> (24 - o))) & 0xFFFFFF
        out.append(v)
    return out

def reduce(a):
    """a = |x| binary32 >= pi/4: returns (rh, rl, q, neg) with
    a = (4n + q) pi/2 + (-1)^neg (rh + rl)."""
    bits = struct.unpack('<Q', struct.pack('<d', a))[0]
    eb = bits >> 52
    m = ((bits & ((1 << 52) - 1)) | (1 << 52)) >> 29  # 24-bit significand
    e = eb - 1023 - 23                                 # a = m 2^e
    w = window(e - 1)
    c = 0; r = [0] * 6
    for j in range(5, -1, -1):
        t = m * w[j] + c
        r[j] = t & 0xFFFFFF; c = t >> 24
    q = r[0] >> 22
    neg = False
    if r[0] & (1 << 21):
        q = (q + 1) & 3; neg = True
        b = 0
        for j in range(5, 0, -1):
            v = r[j] + b
            if v == 0: r[j] = 0; b = 0
            else: r[j] = (1 << 24) - v; b = 1
        r[0] = (1 << 22) - (r[0] & 0x3FFFFF) - b
    else:
        r[0] &= 0x3FFFFF
    A = r[0] * 2.0**-22 + r[1] * 2.0**-46
    B = r[2] * 2.0**-70 + r[3] * 2.0**-94
    C = r[4] * 2.0**-118 + r[5] * 2.0**-142
    fh = A + B; fl = two_sum_err(A, B)
    fh, fl = dd_add(fh, fl, C, 0.0)
    rh, rl = dd_mul(fh, fl, PIO2[0], PIO2[1])
    return rh, rl, q, neg

def sincos_dd(rh, rl):
    zh = rh * rh; zl = prod_err(rh, rh) + 2.0 * rh * rl
    t = SIN_C[13][0]
    for k in range(12, 5, -1): t = t * zh + SIN_C[k][0]
    ph, pl = t, 0.0
    for k in range(5, 0, -1):
        ph, pl = dd_mul(ph, pl, zh, zl); ph, pl = dd_add(ph, pl, SIN_C[k][0], SIN_C[k][1])
    ph, pl = dd_mul(ph, pl, zh, zl); ph, pl = dd_mul(ph, pl, rh, rl)
    sh, sl = dd_add(rh, rl, ph, pl)
    t = COS_C[14][0]
    for k in range(13, 5, -1): t = t * zh + COS_C[k][0]
    ph, pl = t, 0.0
    for k in range(5, 0, -1):
        ph, pl = dd_mul(ph, pl, zh, zl); ph, pl = dd_add(ph, pl, COS_C[k][0], COS_C[k][1])
    ph, pl = dd_mul(ph, pl, zh, zl)
    ch, cl = dd_add(1.0, 0.0, ph, pl)
    return sh, sl, ch, cl

def round32(h, l):
    # model of real_round_dd(h, l, 0, 24, -126): nearest binary32 of h + l
    v = mp.mpf(h) + mp.mpf(l)
    return cr32(v)

def cr32(v):
    if v == 0: return np.float32(0)
    c = np.float32(float(v)); best = None
    for cand in (np.nextafter(c, np.float32(-np.inf)), c, np.nextafter(c, np.float32(np.inf))):
        d = abs(mp.mpf(float(cand)) - v)
        if best is None or d < best[0] or (d == best[0] and (int(np.array(cand).view(np.uint32)) & 1) == 0):
            best = (d, cand)
    return best[1]

def trig32(x, which):  # which: 0 sin, 1 cos, 2 tan
    if x == 0.0:
        return 1.0 if which == 1 else x
    a = abs(x)
    if a <= 0.78539816339744828:   # binary32 a < pi/4 (pi/4 not binary32)
        rh, rl, q, neg = a, 0.0, 0, False
    else:
        rh, rl, q, neg = reduce(a)
    sh, sl, ch, cl = sincos_dd(rh, rl)
    if neg: sh, sl = -sh, -sl
    if which == 0:
        sel = [(sh, sl), (ch, cl), (-sh, -sl), (-ch, -cl)][q]; h, l = sel
        if x < 0: h, l = -h, -l
    elif which == 1:
        h, l = [(ch, cl), (-sh, -sl), (-ch, -cl), (sh, sl)][q]
    else:
        if q & 1: h, l = dd_div(-ch, -cl, sh, sl)
        else: h, l = dd_div(sh, sl, ch, cl)
        if x < 0: h, l = -h, -l
    return h, l

def atan_ratio(nh, nl, dh, dl, c, sigma, neg):
    """c pi/2 + sigma atan(n/d), n <= d, n, d >= 0, negated when neg."""
    if nh == 0.0:
        th, tl = 0.0, 0.0
    else:
        th, tl = dd_div(nh, nl, dh, dl)
        for _ in range(2):
            uh, ul = dd_mul(th, tl, th, tl)
            uh, ul = dd_add(1.0, 0.0, uh, ul)
            uh, ul = dd_sqrt(uh, ul)
            uh, ul = dd_add(1.0, 0.0, uh, ul)
            th, tl = dd_div(th, tl, uh, ul)
        zh = th * th; zl = prod_err(th, th) + 2.0 * th * tl
        t = ATAN_C[21][0]
        for k in range(20, 9, -1): t = t * zh + ATAN_C[k][0]
        ph, pl = t, 0.0
        for k in range(9, 0, -1):
            ph, pl = dd_mul(ph, pl, zh, zl); ph, pl = dd_add(ph, pl, ATAN_C[k][0], ATAN_C[k][1])
        ph, pl = dd_mul(ph, pl, zh, zl); ph, pl = dd_mul(ph, pl, th, tl)
        th, tl = dd_add(th, tl, ph, pl)
        th, tl = 4.0 * th, 4.0 * tl
    if sigma < 0: th, tl = -th, -tl
    if c == 1: th, tl = dd_add(PIO2[0], PIO2[1], th, tl)
    if c == 2: th, tl = dd_add(PI[0], PI[1], th, tl)
    if neg: th, tl = -th, -tl
    return th, tl

def atan32(x):
    if x == 0.0: return x, 0.0
    a = abs(x)
    if a <= 1.0: return atan_ratio(a, 0.0, 1.0, 0.0, 0, 1, x < 0)
    return atan_ratio(1.0, 0.0, a, 0.0, 1, -1, x < 0)

def atan2_32(y, x):
    ny = y < 0
    if y == 0.0:
        return PI if x < 0 else (0.0, 0.0)
    if x == 0.0:
        return (-PIO2[0], -PIO2[1]) if ny else PIO2
    ay, ax = abs(y), abs(x)
    if ay <= ax:
        return atan_ratio(ay, 0.0, ax, 0.0, 0 if x > 0 else 2, 1 if x > 0 else -1, ny)
    return atan_ratio(ax, 0.0, ay, 0.0, 1, -1 if x > 0 else 1, ny)

def asin_acos32(x, acos):
    sh, sl = dd_add(1.0, 0.0, -(x * x), -prod_err(x, x))   # 1 - x^2 exactly
    dh, dl = dd_sqrt(sh, sl) if sh > 0 else (0.0, 0.0)
    a = abs(x)
    if not acos:
        if x == 0.0: return x, 0.0
        if a <= dh: return atan_ratio(a, 0.0, dh, dl, 0, 1, x < 0)
        return atan_ratio(dh, dl, a, 0.0, 1, -1, x < 0)
    # acos = atan2(sqrt(1 - x^2), x)
    if x == 0.0: return PIO2
    if dh <= a:
        return atan_ratio(dh, dl, a, 0.0, 0 if x > 0 else 2, 1 if x > 0 else -1, False)
    return atan_ratio(a, 0.0, dh, dl, 1, -1 if x > 0 else 1, False)

MPF = {'sin': mp.sin, 'cos': mp.cos, 'tan': mp.tan, 'asin': mp.asin, 'acos': mp.acos, 'atan': mp.atan}
def run(name, x):
    if name in ('sin', 'cos', 'tan'): return trig32(x, ['sin', 'cos', 'tan'].index(name))
    if name == 'atan': return atan32(x)
    return asin_acos32(x, name == 'acos')

if __name__ == '__main__':
    import sys, json, random
    random.seed(7)
    hard = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else {}
    worst = {}
    bad = 0
    for name in MPF:
        xs = [float(np.uint32(random.getrandbits(31)).view(np.float32)) for _ in range(3000)]
        xs = [v for v in xs if math.isfinite(v)]
        if name in ('asin', 'acos'): xs = [v for v in xs if abs(v) <= 1] + [random.uniform(-1, 1) for _ in range(2000)]
        xs = [float(np.float32(v)) for v in xs]
        xs += [-v for v in xs[:500]]
        xs += [c for _, c in hard.get(name, {}).get('hardest', [])]
        xs += [1.0, -1.0, 0.5, 2.0**-149, 3.4e38, 1e-30, float(np.float32(math.pi / 2)), float(np.float32(math.pi)), float(np.float32(math.pi/4))]
        xs = [float(np.float32(v)) for v in xs if name not in ('asin', 'acos') or abs(v) <= 1]
        we = mp.mpf(0)
        for v in xs:
            h, l = run(name, v)
            t = MPF[name](mp.mpf(v))
            if t != 0:
                e = abs((mp.mpf(h) + mp.mpf(l) - t) / t)
                we = max(we, e)
            if round32(h, l) != cr32(t):
                bad += 1; print('MISMATCH', name, repr(v))
        worst[name] = float(mp.log(we, 2)) if we else None
        print(name, len(xs), 'worst rel err 2^', worst[name], flush=True)
    # atan2 random
    we = mp.mpf(0)
    for _ in range(3000):
        y = float(np.float32(random.uniform(-1, 1) * 10**random.uniform(-30, 30)))
        x = float(np.float32(random.uniform(-1, 1) * 10**random.uniform(-30, 30)))
        h, l = atan2_32(y, x)
        t = mp.atan2(mp.mpf(y), mp.mpf(x))
        we = max(we, abs((mp.mpf(h) + mp.mpf(l) - t) / t))
        if round32(h, l) != cr32(t): bad += 1; print('MISMATCH atan2', y, x)
    print('atan2 worst 2^', float(mp.log(we, 2)), 'mismatches', bad)
