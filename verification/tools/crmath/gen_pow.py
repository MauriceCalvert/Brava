# Generates llvm_compiler/Runtime/RtRealpowslow/realpowslow.brava: the triple-double
# slow path of `power` (finding #640) and its exact-case test.
import sys
import mpmath as mp
mp.mp.prec = 400

def td_const(v):
    h = float(v); r = v - mp.mpf(h); m = float(r); l = float(r - mp.mpf(m)); return h, m, l

LN2 = td_const(mp.log(2))

class G:
    # small: every operand lies within 1e4 (the reduced ln and exp
    # arguments and their series), so the error terms use the bounded
    # dd_sum_err / dd_prod_err; else real_pow_sum_err / real_pow_prod_err.
    def __init__(s, ind, small=True): s.lines = []; s.n = 0; s.ind = ind; s.small = small
    def e(s, line): s.lines.append('    ' * s.ind + line)
    def let(s, expr):
        s.n += 1; v = f'v{s.n}'; s.e(f'{v}: Real64 = {expr}'); return v
    def two_sum(s, a, b):
        f = 'dd_sum_err' if s.small else 'real_pow_sum_err'
        return s.let(f'{a} + {b}'), s.let(f'{f}({a}, {b})')
    def two_prod(s, a, b):
        f = 'dd_prod_err' if s.small else 'real_pow_prod_err'
        return s.let(f'{a} * {b}'), s.let(f'{f}({a}, {b})')
    def renorm(s, a, b, c):
        b1, c1 = s.two_sum(b, c)
        a1, b2 = s.two_sum(a, b1)
        b3, c2 = s.two_sum(b2, c1)
        a2, b4 = s.two_sum(a1, b3)
        return a2, b4, c2
    def add(s, a, b):
        s0, t0 = s.two_sum(a[0], b[0])
        s1, t1 = s.two_sum(a[1], b[1])
        s2 = s.let(f'{a[2]} + {b[2]}')
        s1b, t0b = s.two_sum(s1, t0)
        s2b = s.let(f'{s2} + ({t0b} + {t1})')
        return s.renorm(s0, s1b, s2b)
    def mul(s, a, b):
        p0, q0 = s.two_prod(a[0], b[0])
        p1, q1 = s.two_prod(a[0], b[1])
        p2, q2 = s.two_prod(a[1], b[0])
        p3 = s.let(f'({a[0]} * {b[2]} + {a[1]} * {b[1]}) + {a[2]} * {b[0]}')
        s1, e1 = s.two_sum(p1, p2)
        s1b, e2 = s.two_sum(s1, q0)
        s2 = s.let(f'({e1} + {e2}) + (({q1} + {q2}) + {p3})')
        return s.renorm(p0, s1b, s2)
    def recip(s, d):
        # 1 / d for an exact double d, as a triple-double.
        c0 = s.let(f'1.0 / {d}')
        r = s.let(f'dd_fma_rem(0.0 - {c0}, {d}, 1.0)')
        c1 = s.let(f'{r} / {d}')
        r2 = s.let(f'dd_fma_rem(0.0 - {c1}, {d}, {r})')
        c2 = s.let(f'{r2} / {d}')
        return s.renorm(c0, c1, c2)
    def assign(s, names, vals):
        for n, v in zip(names, vals): s.e(f'{n} = {v}')
    def clamp(s, name, lo, hi, why):
        # a literal guard (R-02-FLOAT-CEILING) the value never meets
        s.e(f'-- {why}: never acts')
        s.e(f'if {name} > {hi}'); s.e(f'    {name} = {hi}'); s.e('end if')
        s.e(f'if {name} < {lo}'); s.e(f'    {name} = {lo}'); s.e('end if')

def lit(v):
    if v < 0: return '(0.0 - ' + lit(-v) + ')'
    r = repr(float(v))
    if 'e' in r and '.' not in r.split('e')[0]:
        m, ex = r.split('e'); r = m + '.0e' + ex
    return r

def body():
    L = []
    # ---- ln(m) ----
    g = G(2)
    # s = num / (den_h + den_l), num exact
    g.e('q0: Real64 = num / den_h')
    g.e('rr: Real64 = dd_fma_rem(0.0 - q0, den_h, num)')
    g.e('u: Real64 = q0 * den_l')
    g.e('ue: Real64 = dd_prod_err(q0, den_l)')
    g.e('r_h: Real64 = rr - u')
    g.e('r_l: Real64 = dd_sum_err(rr, 0.0 - u) - ue')
    g.e('q1: Real64 = r_h / den_h')
    g.e('r2: Real64 = (dd_fma_rem(0.0 - q1, den_h, r_h) + r_l) - q1 * den_l')
    g.e('q2: Real64 = r2 / den_h')
    s = g.renorm('q0', 'q1', 'q2')
    g.e(f's0: Real64 = {s[0]}'); g.e(f's1: Real64 = {s[1]}'); g.e(f's2: Real64 = {s[2]}')
    z = g.mul(('s0', 's1', 's2'), ('s0', 's1', 's2'))
    g.e(f'z0: Real64 = {z[0]}'); g.e(f'z1: Real64 = {z[1]}'); g.e(f'z2: Real64 = {z[2]}')
    c = g.recip('61.0')
    g.e(f'p0: Real64 = {c[0]}'); g.e(f'p1: Real64 = {c[1]}'); g.e(f'p2: Real64 = {c[2]}')
    L += g.lines
    L.append('        d: Real64 = 59.0')
    L.append('        while TRUE')
    L.append('            invariant d <= 59.0')
    L.append('            invariant p0 >= 0.0 and p0 <= 2.0')
    L.append('            invariant p1 >= -1.0e-11 and p1 <= 1.0e-11 and p2 >= -1.0e-11 and p2 <= 1.0e-11')
    L.append('            exit when d < 1.0')
    g = G(3); g.n = 1000
    m = g.mul(('p0', 'p1', 'p2'), ('z0', 'z1', 'z2'))
    c = g.recip('d')
    a = g.add(m, c)
    g.assign(('p0', 'p1', 'p2'), a)
    g.clamp('p0', '0.0', '2.0', 'each partial sum lies within 0.016..1.02 (|s| <= 0.172)')
    g.e('d = d - 2.0')
    L += g.lines
    L.append('        end while')
    g = G(2); g.n = 2000
    lm = g.mul(('s0', 's1', 's2'), ('p0', 'p1', 'p2'))
    lm = tuple(g.let(f'2.0 * {x}') for x in lm)
    kl = g.mul(('k', '0.0', '0.0'), tuple(lit(x) for x in LN2))
    ln = g.add(kl, lm)
    L += g.lines
    g = G(2, small=False); g.n = 2500
    t = g.mul(('y', '0.0', '0.0'), ln)
    g.e(f't0: Real64 = {t[0]}'); g.e(f't1: Real64 = {t[1]}'); g.e(f't2: Real64 = {t[2]}')
    L += g.lines
    L.append('''        if t0 > 709.79
            -- past the format: outside power's domain (R-17-MATH-4), so
            -- this saturation is never returned
            return 1.7976931348623157e308
        end if
        if t0 < -745.2
            return 0.0
        end if''')
    g = G(2); g.n = 2900
    g.clamp('t1', '-1.0e-10', '1.0e-10', 'below an ulp of |t0| <= 745.2')
    g.clamp('t2', '-1.0e-10', '1.0e-10', 'below an ulp of |t0| <= 745.2')
    L += g.lines
    L.append('''        j: Real64 = (t0 * 1.442_695_040_888_963_387 + 6_755_399_441_055_744.0) - 6_755_399_441_055_744.0''')
    g = G(2); g.n = 3000
    jl = g.mul(('j', '0.0', '0.0'), tuple(lit(x) for x in LN2))
    r = g.add(('t0', 't1', 't2'), tuple(f'(0.0 - {x})' for x in jl))
    g.e(f'e0: Real64 = {r[0]}'); g.e(f'e1: Real64 = {r[1]}'); g.e(f'e2: Real64 = {r[2]}')
    g.clamp('e0', '-0.36', '0.36', '|r| <= ln2 / 2 (j is the nearest integer to t / ln2)')
    L += g.lines
    L.append('''        x0: Real64 = 1.0
        x1: Real64 = 0.0
        x2: Real64 = 0.0
        i: Real64 = 30.0
        while TRUE
            invariant i <= 30.0
            invariant x0 >= 0.0 and x0 <= 4.0
            invariant x1 >= -1.0e-11 and x1 <= 1.0e-11 and x2 >= -1.0e-11 and x2 <= 1.0e-11
            exit when i < 1.0''')
    g = G(3); g.n = 4000
    c = g.recip('i')
    w = g.mul(('e0', 'e1', 'e2'), c)
    v = g.mul(w, ('x0', 'x1', 'x2'))
    o = g.add(('1.0', '0.0', '0.0'), v)
    g.assign(('x0', 'x1', 'x2'), o)
    g.clamp('x0', '0.0', '4.0', 'each partial sum lies within 0.7..1.5 (|r| <= 0.36)')
    g.e('i = i - 1.0')
    L += g.lines
    L.append('''        end while
        lo: Real64 = x1 + x2
        hi: Real64 = x0 + lo
        return real_round_dd(hi, lo - (hi - x0), j, p, emin)''')
    return '\n'.join(L)

HEAD = '''-- runtime/realpowslow.brava — the slow path of `power` (finding #640).
-- Generated by the finding's gen_pow.py; edit both.
--
-- real_pow and real_pow32 first evaluate base ** y in double-double and
-- round with a Ziv test (real_round_ziv): when the result's error bound
-- straddles a rounding boundary they call real_pow_slow, which
--
-- * returns the exact result when base ** y is a dyadic number of at
--   most 62 significant bits (real_pow_exact): base = o 2^e with o odd,
--   y = n / 2^k; o = 1 (a power of two) and e y integral, or y > 0,
--   k <= 5, o = c^(2^k) and c^n < 2^62. Every exact binary64 or binary32
--   rounding boundary (a midpoint) has this form, so ties are exact;
-- * else evaluates exp(y ln(base)) in triple-double (ln(m) = 2 atanh(s)
--   to z^29, exp(r) to r^30, |r| <= ln2 / 2), relative error below
--   2^-140, and rounds once.

package Runtime.RtRealpowslow is
    use Runtime.RtIntrinsics
    use Runtime.RtPanicL2
    use Runtime.RtRealpowL0

public

    -- (h + l) 2^j rounded once to (p, emin) when every value within
    -- eps |h| of h + l rounds alike; else -1.0 (the caller's slow path).
    function real_round_ziv(h: Real64, l: Real64, j: Real64, p: Real64, emin: Real64, eps: Real64) return Real64
        require h >= -1.0e290 and h <= 1.0e290 and l >= -1.0e290 and l <= 1.0e290
        require j >= -4096.0 and j <= 4096.0
        require p >= 1.0 and p <= 53.0 and emin >= -1022.0 and emin <= 0.0
        require eps >= 0.0 and eps <= 1.0e-10
    is
        d: Real64 = h * eps
        if d < 0.0
            d = 0.0 - d
        end if
        u1: Real64 = l - d
        h1: Real64 = h + u1
        r1: Real64 = real_round_dd(h1, u1 - (h1 - h), j, p, emin)
        u2: Real64 = l + d
        h2: Real64 = h + u2
        r2: Real64 = real_round_dd(h2, u2 - (h2 - h), j, p, emin)
        if r1 == r2
            return r1
        end if
        return -1.0
    end real_round_ziv

    -- The binary exponent of the lowest set bit of the significand of
    -- the finite v > 0 (v = odd 2^result).
    function real_pow_odd_exp(v: Real64) return Real64
        ensure real_pow_odd_exp'result >= -1074.0 and real_pow_odd_exp'result <= 1023.0
    is
        bits: Count = real_bits(v)
        eb: Real64 = rm_biased_exp(bits)
        mant: Count = raw_bit_and(bits, 4_503_599_627_370_495)
        e0: Real64 = -1074.0
        if eb > 0.0
            mant = raw_bit_or(mant, 4_503_599_627_370_496)
            e0 = eb - 1075.0
        end if
        lsb: Count = raw_bit_and(raw_bit_and(mant, raw_sub(0, mant)), 9_007_199_254_740_991)
        -- the guards (R-02-FLOAT-CEILING) never act: lsb is a bit of
        -- the 53-bit significand, and the result an exponent of v's
        if lsb > 4_503_599_627_370_496
            lsb = 4_503_599_627_370_496
        end if
        r: Real64 = e0 + (rm_biased_exp(real_bits(rm_real(lsb))) - 1023.0)
        if r < -1074.0
            r = -1074.0
        end if
        if r > 1023.0
            r = 1023.0
        end if
        return r
    end real_pow_odd_exp

    -- The odd part of the significand of the finite v > 0.
    function real_pow_odd(v: Real64) return Count
        ensure real_pow_odd'result >= 1 and real_pow_odd'result <= 9_007_199_254_740_991
    is
        bits: Count = real_bits(v)
        mant: Count = raw_bit_and(bits, 4_503_599_627_370_495)
        if raw_shift_right(bits, 52) > 0
            mant = raw_bit_or(mant, 4_503_599_627_370_496)
        end if
        r: Count = raw_quotient(mant, raw_bit_and(mant, raw_sub(0, mant)))
        -- an odd part of a nonzero significand below 2^53: never acts
        if r < 1
            r = 1
        end if
        if r > 9_007_199_254_740_991
            r = 9_007_199_254_740_991
        end if
        return r
    end real_pow_odd

    -- a ** y rounded once to (p, emin) when it is exact (see above),
    -- else -1.0. a > 0 finite, y finite, nonzero.
    function real_pow_exact(a: Real64, y: Real64, p: Real64, emin: Real64) return Real64
        require p >= 1.0 and p <= 53.0 and emin >= -1022.0 and emin <= 0.0
    is
        ay: Real64 = y
        if ay < 0.0
            ay = 0.0 - ay
        end if
        if raw_shift_right(real_bits(ay), 52) == 0
            return -1.0
        end if
        e: Real64 = real_pow_odd_exp(a)
        o: Count = real_pow_odd(a)
        ky: Real64 = real_pow_odd_exp(ay)
        if o == 1
            if ky < -10.0 or ay > 4000.0
                return -1.0
            end if
            big_e: Real64 = e * ay
            if y < 0.0
                big_e = 0.0 - big_e
            end if
            if ((big_e + 6_755_399_441_055_744.0) - 6_755_399_441_055_744.0) <> big_e
                return -1.0
            end if
            -- 2^big_e past +-4096 is past the format either way
            if big_e > 4096.0
                big_e = 4096.0
            end if
            if big_e < -4096.0
                big_e = -4096.0
            end if
            return real_round_dd(1.0, 0.0, big_e, p, emin)
        end if
        if y < 0.0 or ky < -5.0 or ay > 62.0
            return -1.0
        end if
        -- ay = odd 2^ky <= 62, so ky <= 5: the guards never act
        if ky > 5.0
            return -1.0
        end if
        pw2: Real64 = rm_pow2(0.0 - ky)
        if pw2 > 32.0
            pw2 = 32.0
        end if
        n: Count = rm_count(ay * pw2)
        k: Real64 = 0.0
        if ky < 0.0
            k = 0.0 - ky
        else
            n = rm_count(ay)
        end if
        -- e n / 2^k must be an integer: 2^k divides e (n is odd when k > 0).
        pk: Real64 = rm_pow2(0.0 - k)
        if pk > 1.0
            pk = 1.0 -- (never: k >= 0)
        end if
        q: Real64 = e * pk
        if ((q + 6_755_399_441_055_744.0) - 6_755_399_441_055_744.0) <> q
            return -1.0
        end if
        -- c = o^(1 / 2^k), verified exactly.
        cd: Real64 = rm_real(raw_bit_and(raw_shift_right(o, 1), 4_503_599_627_370_495)) * 2.0 + 1.0
        i: Real64 = 0.0
        while TRUE
            invariant cd >= 0.0 and cd <= 9.007199254740992e15
            exit when i >= k
            cd = real_sqrt(cd)
            -- a square root of 1..2^53 stays there: never acts
            if cd > 9.007199254740992e15
                cd = 9.007199254740992e15
            end if
            if cd < 0.0
                cd = 0.0
            end if
            i = i + 1.0
        end while
        c: Count = o
        if k > 0.0
            cr: Real64 = (cd + 6_755_399_441_055_744.0) - 6_755_399_441_055_744.0
            -- cd <= 2^26.5 once k >= 1: never acts
            if cr > 4.503599627370495e15
                cr = 4.503599627370495e15
            end if
            if cr < 0.0
                cr = 0.0
            end if
            c = rm_count(cr)
        end if
        pw: Count = c
        i = 0.0
        while TRUE
            exit when i >= k
            if pw > 3_037_000_499
                return -1.0
            end if
            pw = raw_mul(pw, pw)
            i = i + 1.0
        end while
        if pw <> o
            return -1.0
        end if
        if c == 0
            return -1.0 -- (never: c^(2^k) = o >= 1)
        end if
        -- V = c^n < 2^62.
        v: Count = 1
        m: Count = 0
        while TRUE
            exit when m >= n
            if v > raw_quotient(4_611_686_018_427_387_904, c)
                return -1.0
            end if
            v = raw_mul(v, c)
            m = m + 1
        end while
        -- v <= 2^62, so v / 2^31 < 2^32: the masks keep every bit
        vh0: Real64 = rm_real(raw_bit_and(raw_shift_right(v, 31), 4_294_967_295)) * 2_147_483_648.0
        vlo: Real64 = rm_real(raw_bit_and(v, 2_147_483_647))
        vh: Real64 = vh0 + vlo
        vl: Real64 = real_pow_sum_err(vh0, vlo)
        -- scale V into [1, 2) so real_round_dd's 2^j stays in range
        eh: Real64 = rm_biased_exp(real_bits(vh)) - 1023.0
        if eh < 0.0
            eh = 0.0 -- (never: 1 <= V <= 2^62)
        end if
        if eh > 62.0
            eh = 62.0
        end if
        sc: Real64 = rm_pow2(0.0 - eh)
        if sc > 1.0
            sc = 1.0 -- (never: eh >= 0)
        end if
        j: Real64 = q * rm_real(n) + eh
        -- (h + l) 2^j past +-4096 is past the format either way
        if j > 4096.0
            j = 4096.0
        end if
        if j < -4096.0
            j = -4096.0
        end if
        return real_round_dd(vh * sc, vl * sc, j, p, emin)
    end real_pow_exact

    -- a ** y for a > 0 finite and y finite, nonzero, correctly rounded
    -- to (p, emin): the exact case, else triple-double exp(y ln(a)).
    function real_pow_slow(a: Real64, y: Real64, p: Real64, emin: Real64) return Real64
        require a > 0.0
        require y >= -1.0e150 and y <= 1.0e150
        require p >= 1.0 and p <= 53.0 and emin >= -1022.0 and emin <= 0.0
    is
        ex: Real64 = real_pow_exact(a, y, p, emin)
        if ex >= 0.0
            return ex
        end if
        v: Real64 = a
        bias: Real64 = 0.0
        if v < 2.2250738585072014e-308
            v = v * 18_014_398_509_481_984.0
            bias = 54.0
        end if
        bits: Count = real_bits(v)
        m: Real64 = real_from_bits(raw_bit_or(raw_bit_and(bits, 4_503_599_627_370_495), 4_607_182_418_800_017_408))
        -- v's fraction under the exponent of 1.0: m in 1..2, so the
        -- guards (R-02-FLOAT-CEILING) never act
        if m < 1.0
            m = 1.0
        end if
        if m > 2.0
            m = 2.0
        end if
        k: Real64 = (rm_biased_exp(bits) - 1023.0) - bias
        if m > 1.414_213_562_373_095
            m = m * 0.5
            k = k + 1.0
        end if
        num: Real64 = m - 1.0
        den_h: Real64 = m + 1.0
        den_l: Real64 = dd_sum_err(m, 1.0)
'''

TAIL = '''
    end real_pow_slow

end Runtime.RtRealpowslow
'''

if __name__ == '__main__':
    open(sys.argv[1], 'w', encoding='utf-8', newline='').write(HEAD + body() + TAIL)
