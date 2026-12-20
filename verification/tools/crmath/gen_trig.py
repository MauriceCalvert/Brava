# Generates llvm_compiler/Runtime/RtRealtrig32/realtrig32.brava from the Python model
# trig32.py (same operations, same constants).
import sys
import trig32 as T

class G:
    def __init__(s): s.lines = []; s.n = 0; s.ind = 2
    def fresh(s, p='t'):
        s.n += 1; return f'{p}{s.n}'
    def e(s, line): s.lines.append('    ' * s.ind + line)
    def let(s, expr, p='t'):
        v = s.fresh(p); s.e(f'{v}: Real64 = {expr}'); return v
    def dd_mul(s, a, b):
        ah, al = a; bh, bl = b
        p = s.let(f'{ah} * {bh}')
        e = s.let(f'dd_prod_err({ah}, {bh}) + ({ah} * {bl} + {al} * {bh})')
        h = s.let(f'{p} + {e}')
        l = s.let(f'trig_low({e}, {h}, {p})')
        return h, l
    def dd_add(s, a, b):
        ah, al = a; bh, bl = b
        p = s.let(f'{ah} + {bh}')
        e = s.let(f'dd_sum_err({ah}, {bh}) + ({al} + {bl})')
        h = s.let(f'{p} + {e}')
        l = s.let(f'trig_low({e}, {h}, {p})')
        return h, l
    def dd_div(s, n, d):
        nh, nl = n; dh, dl = d
        q = s.let(f'{nh} / {dh}')
        r = s.let(f'(dd_fma_rem(0.0 - {q}, {dh}, {nh}) + {nl}) - {q} * {dl}')
        ql = s.let(f'{r} / {dh}')
        h = s.let(f'{q} + {ql}')
        l = s.let(f'trig_low({ql}, {h}, {q})')
        return h, l
    def dd_sqrt(s, a, lo, hi, why):
        # sqrt of a double-double whose root lies within lo..hi (why):
        # the literal guards (R-02-FLOAT-CEILING) never act
        ah, al = a
        q = s.let(f'real_sqrt({ah})')
        s.e(f'-- {why}: never acts')
        s.e(f'if {q} < {lo}'); s.e(f'    {q} = {lo}'); s.e('end if')
        s.e(f'if {q} > {hi}'); s.e(f'    {q} = {hi}'); s.e('end if')
        e = s.let(f'(dd_fma_rem(0.0 - {q}, {q}, {ah}) + {al}) / (2.0 * {q})')
        h = s.let(f'{q} + {e}')
        l = s.let(f'trig_low({e}, {h}, {q})')
        return h, l
    def dd_sq(s, a):
        ah, al = a
        h = s.let(f'{ah} * {ah}')
        l = s.let(f'dd_prod_err({ah}, {ah}) + 2.0 * {ah} * {al}')
        return h, l

def lit(v):
    if float(v) < 0:
        return '(0.0 - ' + lit(-float(v)) + ')'
    r = repr(float(v))
    if 'e' not in r and '.' not in r: r += '.0'
    if 'e' in r and '.' not in r.split('e')[0]:
        m, ex = r.split('e'); r = m + '.0e' + ex
    return r

def horner(g, coeffs, z, k_hi, k_dd):
    # double Horner for k_hi..k_dd+1, then double-double for k_dd..1:
    # returns P(z) with sum_{k>=1} c_k z^k = z P(z).
    t = g.let(lit(coeffs[k_hi][0]))
    for k in range(k_hi - 1, k_dd, -1):
        c = coeffs[k][0]
        op = '+' if c >= 0 else '-'
        g.e(f'{t} = {t} * {z[0]} {op} {lit(abs(c))}')
    p = (t, '0.0')
    for k in range(k_dd, 0, -1):
        p = g.dd_mul(p, z)
        c = coeffs[k]
        p = g.dd_add(p, (lit(c[0]), lit(c[1])))
    return g.dd_mul(p, z)

def gen_sincos(g):
    z = g.dd_sq(('rh', 'rl'))
    ps = horner(g, T.SIN_C, z, 13, 5)
    ps = g.dd_mul(ps, ('rh', 'rl'))
    sh, sl = g.dd_add(('rh', 'rl'), ps)
    pc = horner(g, T.COS_C, z, 14, 5)
    ch, cl = g.dd_add(('1.0', '0.0'), pc)
    g.e(f's_h: Real64 = {sh}'); g.e(f's_l: Real64 = {sl}')
    g.e(f'c_h: Real64 = {ch}'); g.e(f'c_l: Real64 = {cl}')

def gen_atan(g):
    t = g.dd_div(('sn_h', 'sn_l'), ('sd_h', 'sd_l'))
    for _ in range(2):
        u = g.dd_sq(t)
        u = g.dd_add(('1.0', '0.0'), u)
        u = g.dd_sqrt(u, '1.0', '2.5', 'sqrt(1 + t^2) for 0 <= t <= 1 lies within 1..1.42')
        u = g.dd_add(('1.0', '0.0'), u)
        t = g.dd_div(t, u)
    z = g.dd_sq(t)
    p = horner(g, T.ATAN_C, z, 21, 9)
    p = g.dd_mul(p, t)
    th, tl = g.dd_add(t, p)
    g.e(f'th = 4.0 * {th}'); g.e(f'tl = 4.0 * {tl}')

def main(out):
    L = []
    L.append(HEADER)
    # 2/pi limb table
    L.append('    -- 24-bit limb i of 2/pi (limbs 0, 1 are zero: bit positions')
    L.append('    -- -47..0; limb i >= 2 holds bits 24(i-2)+1 .. 24(i-1) after the point).')
    L.append('    function real_two_over_pi_limb(i: Count) return Count is')
    for i, v in enumerate(T.LIMBS):
        if i < 2: continue
        L.append(f'        if i == {i}')
        L.append(f'            return {v:_}')
        L.append('        end if')
    L.append('        return 0')
    L.append('    end real_two_over_pi_limb')
    L.append('')
    g = G(); gen_sincos(g)
    pre = TRIG_PRE
    for k in (22, 46, 70, 94, 118, 142):
        pre = pre.replace(f'@P{k}@', lit(2.0 ** -k))  # exact powers of two
    L.append(pre.replace('@PIO2H@', lit(T.PIO2[0])).replace('@PIO2L@', lit(T.PIO2[1])))
    L.extend(g.lines)
    L.append(TRIG_POST)
    g = G(); gen_atan(g)
    L.append(ATAN_PRE)
    g.ind = 3
    L.extend(g.lines)
    L.append(ATAN_POST.replace('@PIO2H@', lit(T.PIO2[0])).replace('@PIO2L@', lit(T.PIO2[1]))
             .replace('@PIH@', lit(T.PI[0])).replace('@PIL@', lit(T.PI[1])))
    L.append(INVERSE.replace('@PIO2H@', lit(T.PIO2[0])).replace('@PIH@', lit(T.PI[0])).replace('@PIL@', lit(T.PI[1])))
    L.append('end Runtime.RtRealtrig32')
    open(out, 'w', encoding='utf-8', newline='').write('\n'.join(L) + '\n')

HEADER = '''-- runtime/realtrig32.brava — correctly rounded binary32 trigonometry
-- (finding #617). Generated by verification/tools/crmath/gen_trig.py
-- (constants and operations of its model trig32.py); regenerate, do not
-- edit by hand.
--
-- `Math.sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2` at a
-- `digits 1..7` type lower here (lower/single.go) and round once,
-- directly to binary32 (R-02-FLOAT-REPRO-2 item 1, R-17-MATH-14).
--
-- sin, cos, tan: |x| <= pi/4 is used as is; otherwise x = m 2^e
-- (m < 2^24) is reduced exactly modulo pi/2 (Payne-Hanek): a 144-bit
-- window of 2/pi starting at bit e - 1 times m in 24-bit integer limbs
-- gives x 2/pi mod 4 with 142 fraction bits, the quadrant from its two
-- integer bits; the fraction, folded to |f| <= 1/2, times pi/2 in
-- double-double is the reduced argument r, |r| <= pi/4. sin r and cos r
-- are their Taylor polynomials in double-double (the terms below 2^-36
-- in binary64); tan is a double-double quotient. Relative error below
-- 2^-84.
--
-- atan, atan2, asin, acos: c pi/2 + s atan(n / d) for 0 <= n <= d
-- (asin x = atan2(x, sqrt(1 - x^2)), acos x = atan2(sqrt(1 - x^2), x),
-- 1 - x^2 exact in double-double), atan of the double-double quotient
-- after two halvings t / (1 + sqrt(1 + t^2)) (|t| <= tan(pi/16)) by its
-- Taylor polynomial. Relative error below 2^-100.
--
-- Exhaustive search over every binary32 argument (finding #617) puts
-- every exact sin, cos, tan, asin, acos, atan value farther than
-- 2^-33.4 binary32 ulp (2^-57 relative) from a binary32 rounding
-- boundary, far outside the kernel error (2^-84 relative = 2^-60 ulp),
-- so one rounding of the double-double is the correctly rounded result;
-- atan2 relies on the 2^-100 bound (2^-76 binary32 ulp).
--
-- Worst-case cost (binary64 operations, fixed sequences, no
-- data-dependent loop): sin, cos about 360 (the reduction about 25 of
-- them plus 60 integer operations); tan about 370; atan, atan2 about
-- 360; asin, acos about 380.

package Runtime.RtRealtrig32 is
    use Runtime.RtIntrinsics
    use Runtime.RtPanicL2
    use Runtime.RtRealpowL0

public

    -- The low part e - (h - p) of h = p + e rounded, |e| below an ulp of
    -- p (Fast2Sum): the exact rounding error, below 2^-53 |h| <= 2^-53
    -- 2e4, so the guards (R-02-FLOAT-CEILING) never act.
    function trig_low(e: Real64, h: Real64, p: Real64) return Real64
        require e >= -1.0e4 and e <= 1.0e4 and h >= -2.0e4 and h <= 2.0e4
        require p >= -1.0e4 and p <= 1.0e4
        ensure trig_low'result >= -1.0e-10 and trig_low'result <= 1.0e-10
    is
        r: Real64 = e - (h - p)
        if r > 1.0e-10
            r = 1.0e-10
        end if
        if r < -1.0e-10
            r = -1.0e-10
        end if
        return r
    end trig_low

public
'''

TRIG_PRE = '''    -- sin (which 0), cos (1) or tan (2) of a binary32 x, correctly
    -- rounded to binary32.
    function real_trig32(x: Real64, which: Count) return Real64
        require x >= -3.4028234663852886e38 and x <= 3.4028234663852886e38
    is
        if x == 0.0
            if which == 1
                return 1.0
            end if
            return 0.0
        end if
        a: Real64 = x
        if a < 0.0
            a = 0.0 - a
        end if
        rh: Real64 = a
        rl: Real64 = 0.0
        q: Count = 0
        folded: Boolean = FALSE
        if a > 0.7853981633974483
            bits: Count = real_bits(a)
            m: Count = raw_shift_right(raw_bit_or(raw_bit_and(bits, 4_503_599_627_370_495), 4_503_599_627_370_496), 29)
            -- a = m 2^e, e = eb - 1046; the window of 2/pi starts at bit
            -- e - 1, virtual position b = e + 47 (two zero limbs first)
            b: Count = raw_sub(raw_shift_right(bits, 52), 999)
            li: Count = raw_quotient(b - 1, 24)
            o: Count = raw_remainder(b - 1, 24)
            mask: Count = 16_777_215
            w0: Count = raw_bit_and(raw_bit_or(raw_shift_left(real_two_over_pi_limb(li), o), raw_shift_right(real_two_over_pi_limb(li + 1), 24 - o)), mask)
            w1: Count = raw_bit_and(raw_bit_or(raw_shift_left(real_two_over_pi_limb(li + 1), o), raw_shift_right(real_two_over_pi_limb(li + 2), 24 - o)), mask)
            w2: Count = raw_bit_and(raw_bit_or(raw_shift_left(real_two_over_pi_limb(li + 2), o), raw_shift_right(real_two_over_pi_limb(li + 3), 24 - o)), mask)
            w3: Count = raw_bit_and(raw_bit_or(raw_shift_left(real_two_over_pi_limb(li + 3), o), raw_shift_right(real_two_over_pi_limb(li + 4), 24 - o)), mask)
            w4: Count = raw_bit_and(raw_bit_or(raw_shift_left(real_two_over_pi_limb(li + 4), o), raw_shift_right(real_two_over_pi_limb(li + 5), 24 - o)), mask)
            w5: Count = raw_bit_and(raw_bit_or(raw_shift_left(real_two_over_pi_limb(li + 5), o), raw_shift_right(real_two_over_pi_limb(li + 6), 24 - o)), mask)
            -- m * W mod 2^144 in 24-bit limbs r0 (top) .. r5
            c: Count = raw_mul(m, w5)
            r5: Count = raw_bit_and(c, mask)
            c = raw_add(raw_mul(m, w4), raw_shift_right(c, 24))
            r4: Count = raw_bit_and(c, mask)
            c = raw_add(raw_mul(m, w3), raw_shift_right(c, 24))
            r3: Count = raw_bit_and(c, mask)
            c = raw_add(raw_mul(m, w2), raw_shift_right(c, 24))
            r2: Count = raw_bit_and(c, mask)
            c = raw_add(raw_mul(m, w1), raw_shift_right(c, 24))
            r1: Count = raw_bit_and(c, mask)
            c = raw_add(raw_mul(m, w0), raw_shift_right(c, 24))
            r0: Count = raw_bit_and(c, mask)
            q = raw_shift_right(r0, 22)
            r0 = raw_bit_and(r0, 4_194_303)
            if raw_bit_and(r0, 2_097_152) <> 0
                -- fraction f >= 1/2: use f - 1 (negated), quadrant + 1
                q = raw_bit_and(q + 1, 3)
                folded = TRUE
                brw: Count = 0
                if r5 <> 0
                    r5 = 16_777_216 - r5
                    brw = 1
                end if
                if r4 + brw <> 0
                    r4 = 16_777_216 - (r4 + brw)
                    brw = 1
                end if
                if r3 + brw <> 0
                    r3 = 16_777_216 - (r3 + brw)
                    brw = 1
                end if
                if r2 + brw <> 0
                    r2 = 16_777_216 - (r2 + brw)
                    brw = 1
                end if
                if r1 + brw <> 0
                    r1 = 16_777_216 - (r1 + brw)
                    brw = 1
                end if
                r0 = 4_194_304 - (r0 + brw)
            end if
            -- the limbs scaled by 2^-22, 2^-46, ... 2^-142
            fa: Real64 = rm_real(r0) * @P22@ + rm_real(r1) * @P46@
            fb: Real64 = rm_real(r2) * @P70@ + rm_real(r3) * @P94@
            fc: Real64 = rm_real(r4) * @P118@ + rm_real(r5) * @P142@
            -- each below 1 (limbs below 2^24): the guards never act
            if fa > 1.0
                fa = 1.0
            end if
            if fb > 1.0
                fb = 1.0
            end if
            if fc > 1.0
                fc = 1.0
            end if
            f1: Real64 = fa + fb
            f1l: Real64 = dd_sum_err(fa, fb)
            f2: Real64 = f1 + fc
            f2e: Real64 = dd_sum_err(f1, fc) + f1l
            fh: Real64 = f2 + f2e
            fl: Real64 = trig_low(f2e, fh, f2)
            p0: Real64 = fh * @PIO2H@
            p0e: Real64 = dd_prod_err(fh, @PIO2H@) + (fh * @PIO2L@ + fl * @PIO2H@)
            rh = p0 + p0e
            rl = trig_low(p0e, rh, p0)
        end if
        -- |r| <= pi/4 and |rl| below 2^-52 |r|: the guards
        -- (R-02-FLOAT-CEILING) never act
        if rh > 0.8
            rh = 0.8
        end if
        if rh < -0.8
            rh = -0.8
        end if
        if rl > 1.0e-10
            rl = 1.0e-10
        end if
        if rl < -1.0e-10
            rl = -1.0e-10
        end if'''

TRIG_POST = '''        if folded
            s_h = 0.0 - s_h
            s_l = 0.0 - s_l
        end if
        h: Real64 = 0.0
        l: Real64 = 0.0
        if which == 2
            nh: Real64 = s_h
            nl: Real64 = s_l
            dh: Real64 = c_h
            dl: Real64 = c_l
            if raw_bit_and(q, 1) == 1
                nh = 0.0 - c_h
                nl = 0.0 - c_l
                dh = s_h
                dl = s_l
            end if
            -- n / d with d > 0: negating both is exact, every bit unchanged
            if dh < 0.0
                nh = 0.0 - nh
                nl = 0.0 - nl
                dh = 0.0 - dh
                dl = 0.0 - dl
            end if
            if dh < 1.0e-9
                -- tan's argument lies within the principal branch
                -- (R-17-MATH-4), at least 7.5e-8 from pi/2, so |d| >=
                -- 7.4e-8: outside the domain, never returned
                return 0.0
            end if
            qq: Real64 = nh / dh
            -- the residual of nh / dh is below 2^-52 |nh| <= 2^-52: the
            -- guards (R-02-FLOAT-CEILING) never act
            rr0: Real64 = real_fma(0.0 - qq, dh, nh)
            if rr0 > 1.0e-10
                rr0 = 1.0e-10
            end if
            if rr0 < -1.0e-10
                rr0 = -1.0e-10
            end if
            rr: Real64 = (rr0 + nl) - qq * dl
            ql: Real64 = rr / dh
            h = qq + ql
            l = ql - (h - qq)
        else
            -- sin x = sin, cos, -sin, -cos of r for quadrant q; cos x is
            -- sin x one quadrant on.
            k: Count = q
            if which == 1
                k = raw_bit_and(q + 1, 3)
            end if
            h = s_h
            l = s_l
            if raw_bit_and(k, 1) == 1
                h = c_h
                l = c_l
            end if
            if k >= 2
                h = 0.0 - h
                l = 0.0 - l
            end if
        end if
        if x < 0.0 and which <> 1
            h = 0.0 - h
            l = 0.0 - l
        end if
        return real_round_dd(h, l, 0.0, 24.0, -126.0)
    end real_trig32
'''

ATAN_PRE = '''    -- c pi/2 + (-1 when minus) atan(n / d), negated when neg, rounded
    -- once to binary32: n = nh + nl, d = dh + dl double-doubles with
    -- 0 <= n <= d, d > 0, c in 0..2.
    function real_atan_ratio32(nh: Real64, nl: Real64, dh: Real64, dl: Real64, c: Count, minus: Boolean, neg: Boolean) return Real64
        require nh >= 0.0 and nh <= 3.4028234663852886e38 and dh >= 0.0 and dh <= 3.4028234663852886e38
        require nl >= -1.0e-10 and nl <= 1.0e-10 and dl >= -1.0e-10 and dl <= 1.0e-10
    is
        th: Real64 = 0.0
        tl: Real64 = 0.0
        if nh <> 0.0
            if dh < 1.0e-45
                return 0.0 -- (never: d is a positive binary32, or at least n > 0)
            end if
            -- n and d times one power of two putting d in [1, 2): exact,
            -- so every result bit is unchanged, and n <= d < 2. The
            -- guards (R-02-FLOAT-CEILING) never act.
            sc: Real64 = rm_pow2(1023.0 - rm_biased_exp(real_bits(dh)))
            if sc > 1.5e45
                sc = 1.5e45
            end if
            sn_h: Real64 = nh * sc
            sn_l: Real64 = nl * sc
            sd_h: Real64 = dh * sc
            sd_l: Real64 = dl * sc
            if sn_h > 2.0
                sn_h = 2.0
            end if
            if sd_h < 1.0
                sd_h = 1.0
            end if
            if sd_h > 2.0
                sd_h = 2.0
            end if
            if sn_l > 1.0e-10
                sn_l = 1.0e-10
            end if
            if sn_l < -1.0e-10
                sn_l = -1.0e-10
            end if
            if sd_l > 1.0e-10
                sd_l = 1.0e-10
            end if
            if sd_l < -1.0e-10
                sd_l = -1.0e-10
            end if'''

ATAN_POST = '''        end if
        if minus
            th = 0.0 - th
            tl = 0.0 - tl
        end if
        if c > 0
            kh: Real64 = @PIO2H@
            kl: Real64 = @PIO2L@
            if c == 2
                kh = @PIH@
                kl = @PIL@
            end if
            s: Real64 = kh + th
            se: Real64 = dd_sum_err(kh, th) + (kl + tl)
            th = s + se
            tl = se - (th - s)
        end if
        if th == 0.0
            return 0.0
        end if
        if neg
            th = 0.0 - th
            tl = 0.0 - tl
        end if
        return real_round_dd(th, tl, 0.0, 24.0, -126.0)
    end real_atan_ratio32
'''

INVERSE = '''    function real_sin32(x: Real64) return Real64
        require x >= -3.4028234663852886e38 and x <= 3.4028234663852886e38
    is
        return real_trig32(x, 0)
    end real_sin32

    function real_cos32(x: Real64) return Real64
        require x >= -3.4028234663852886e38 and x <= 3.4028234663852886e38
    is
        return real_trig32(x, 1)
    end real_cos32

    function real_tan32(x: Real64) return Real64
        require x >= -3.4028234663852886e38 and x <= 3.4028234663852886e38
    is
        return real_trig32(x, 2)
    end real_tan32

    -- atan(x) for a binary32 x, correctly rounded to binary32.
    function real_atan32(x: Real64) return Real64
        require x >= -3.4028234663852886e38 and x <= 3.4028234663852886e38
    is
        if x == 0.0
            return 0.0
        end if
        a: Real64 = x
        if a < 0.0
            a = 0.0 - a
        end if
        if a <= 1.0
            return real_atan_ratio32(a, 0.0, 1.0, 0.0, 0, FALSE, x < 0.0)
        end if
        return real_atan_ratio32(1.0, 0.0, a, 0.0, 1, TRUE, x < 0.0)
    end real_atan32

    -- atan2(y, x) for binary32 y and x, correctly rounded to binary32.
    -- Zero has no sign (R-17-MATH-10): atan2(0, x) is 0 for x >= 0 and
    -- pi for x < 0.
    function real_atan2_32(y: Real64, x: Real64) return Real64
        require y >= -3.4028234663852886e38 and y <= 3.4028234663852886e38
        require x >= -3.4028234663852886e38 and x <= 3.4028234663852886e38
    is
        ny: Boolean = y < 0.0
        if y == 0.0
            if x < 0.0
                return real_round_dd(@PIH@, @PIL@, 0.0, 24.0, -126.0)
            end if
            return 0.0
        end if
        if x == 0.0
            if ny
                return 0.0 - real_round_dd(@PIO2H@, 0.0, 0.0, 24.0, -126.0)
            end if
            return real_round_dd(@PIO2H@, 0.0, 0.0, 24.0, -126.0)
        end if
        ay: Real64 = y
        if ay < 0.0
            ay = 0.0 - ay
        end if
        ax: Real64 = x
        if ax < 0.0
            ax = 0.0 - ax
        end if
        return real_atan2_dd32(ay, 0.0, ax, x < 0.0, ny)
    end real_atan2_32

    -- atan2(y, x) for y = yh + yl >= 0, |x| = ax, x negative when xneg,
    -- negated when neg (asin, acos and atan2 share it).
    function real_atan2_dd32(yh: Real64, yl: Real64, ax: Real64, xneg: Boolean, neg: Boolean) return Real64
        require yh >= 0.0 and yh <= 3.4028234663852886e38 and ax >= 0.0 and ax <= 3.4028234663852886e38
        require yl >= -1.0e-10 and yl <= 1.0e-10
    is
        if yh <= ax
            if xneg
                return real_atan_ratio32(yh, yl, ax, 0.0, 2, TRUE, neg)
            end if
            return real_atan_ratio32(yh, yl, ax, 0.0, 0, FALSE, neg)
        end if
        return real_atan_ratio32(ax, 0.0, yh, yl, 1, not xneg, neg)
    end real_atan2_dd32

    -- sqrt(1 - x^2) high part for a binary32 |x| <= 1 (1 - x^2 is exact
    -- in double-double); real_asin_dl32 is its low part.
    function real_asin_dh32(x: Real64) return Real64
        require x >= -1.0 and x <= 1.0
        ensure real_asin_dh32'result >= 0.0 and real_asin_dh32'result <= 1.0
    is
        p: Real64 = x * x
        s: Real64 = 1.0 - p
        se: Real64 = dd_sum_err(1.0, 0.0 - p) - dd_prod_err(x, x)
        h: Real64 = s + se
        l: Real64 = se - (h - s)
        -- 1 - x^2 is 0 or at least 2^-23 for a binary32 |x| <= 1
        if h <= 1.0e-10
            return 0.0
        end if
        q: Real64 = real_sqrt(h)
        -- (the root of 2^-23..1 lies within 3.4e-4..1: the guards
        -- (R-02-FLOAT-CEILING) never act)
        if q < 1.0e-5
            q = 1.0e-5
        end if
        if q > 1.0
            q = 1.0
        end if
        e: Real64 = (dd_fma_rem(0.0 - q, q, h) + l) / (2.0 * q)
        r: Real64 = q + e
        if r < 0.0
            r = 0.0
        end if
        if r > 1.0
            r = 1.0
        end if
        return r
    end real_asin_dh32

    function real_asin_dl32(x: Real64) return Real64
        require x >= -1.0 and x <= 1.0
        ensure real_asin_dl32'result >= -1.0e-10 and real_asin_dl32'result <= 1.0e-10
    is
        p: Real64 = x * x
        s: Real64 = 1.0 - p
        se: Real64 = dd_sum_err(1.0, 0.0 - p) - dd_prod_err(x, x)
        h: Real64 = s + se
        l: Real64 = se - (h - s)
        if h <= 1.0e-10
            return 0.0 -- (as in real_asin_dh32)
        end if
        q: Real64 = real_sqrt(h)
        if q < 1.0e-5
            q = 1.0e-5
        end if
        if q > 1.0
            q = 1.0
        end if
        e: Real64 = (dd_fma_rem(0.0 - q, q, h) + l) / (2.0 * q)
        r: Real64 = e - ((q + e) - q)
        -- a low part below 2^-53 of the root <= 1: never acts
        if r > 1.0e-10
            r = 1.0e-10
        end if
        if r < -1.0e-10
            r = -1.0e-10
        end if
        return r
    end real_asin_dl32

    -- asin(x) = atan2(x, sqrt(1 - x^2)) for a binary32 |x| <= 1.
    function real_asin32(x: Real64) return Real64 is
        if x == 0.0
            return 0.0
        end if
        if x < -1.0
            return 0.0 -- (outside the domain, R-17-MATH-4: never returned)
        end if
        if x > 1.0
            return 0.0 -- (as above)
        end if
        a: Real64 = x
        if a < 0.0
            a = 0.0 - a
        end if
        dh: Real64 = real_asin_dh32(x)
        dl: Real64 = real_asin_dl32(x)
        if a <= dh
            return real_atan_ratio32(a, 0.0, dh, dl, 0, FALSE, x < 0.0)
        end if
        return real_atan_ratio32(dh, dl, a, 0.0, 1, TRUE, x < 0.0)
    end real_asin32

    -- acos(x) = atan2(sqrt(1 - x^2), x) for a binary32 |x| <= 1.
    function real_acos32(x: Real64) return Real64 is
        if x < -1.0
            return 0.0 -- (outside the domain, R-17-MATH-4: never returned)
        end if
        if x > 1.0
            return 0.0 -- (as above)
        end if
        if x == 0.0
            return real_round_dd(@PIO2H@, 0.0, 0.0, 24.0, -126.0)
        end if
        a: Real64 = x
        if a < 0.0
            a = 0.0 - a
        end if
        return real_atan2_dd32(real_asin_dh32(x), real_asin_dl32(x), a, x < 0.0, FALSE)
    end real_acos32
'''

if __name__ == '__main__':
    main(sys.argv[1])
