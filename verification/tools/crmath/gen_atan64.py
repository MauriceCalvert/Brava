# Generates standard_source/Math/atan_kernels.brava from the bit-exact
# model atan64.py (same constants, same operations): the correctly
# rounded binary64 atan, atan2, asin and acos of finding #952.
# Regenerate, do not edit the output by hand:
#   python verification/tools/crmath/gen_atan64.py > standard_source/Math/atan_kernels.brava
import sys
import wide64 as W
import atan64 as A
import atan_dd as DD
from wordgen64 import G2, hexw, words_of
from gen_trig64 import shl_low

COSTS = {}


def prim_total(g):
    c = g.cstack[-1][0]
    return sum(v for kk, v in c.items() if kk in g.PRIMS)


def shift_left_into(g, a, amount, out_len):
    """(a << amount) with amount 1..63 as out_len = len(a) + 1 words."""
    k = len(a)
    out = []
    nm = g.fresh('sl')
    g.e('%s: Word64 = Bits.shift_right(%s, 64 - %s)' % (nm, a[0], amount))
    out.append(nm)
    for i in range(k):
        nm = g.fresh('sl')
        if i + 1 < k:
            g.e('%s: Word64 = Bits.bit_or(%s, Bits.shift_right(%s, 64 - %s))'
                % (nm, shl_low(a[i], amount, g), a[i + 1], amount))
        else:
            g.e('%s: Word64 = %s' % (nm, shl_low(a[i], amount, g)))
        out.append(nm)
    return out


def reciprocal(g, dm, k):
    """y ~ 1 / (2 d), d = dm 2^-64K in [1/2, 1): the Newton reciprocal of
    trig64 / atan64.reciprocal."""
    ds = g.fresh('d_seed')
    yt = g.fresh('y_top')
    ys = g.fresh('y_seed')
    g.e('%s: Real64 = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % (ds, dm[0]))
    g.e('if %s < 0.5 %s = 0.5 end if' % (ds, ds))
    g.e('if %s > ONE_BELOW %s = ONE_BELOW end if' % (ds, ds))
    g.e('%s: Real64 = 1.0 / %s' % (ys, ds))
    g.e('%s: Word64 = 0x001F_FFFF_FFFF_FFFF' % yt)
    g.e('if %s < 2.0' % ys)
    g.e('    %s = Bits.bit_or(Bits.bit_and(f64_to_bits(%s), 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)' % (yt, ys))
    g.e('end if')
    y = [g.fresh('recip') for _ in range(k)]
    g.e('%s: Word64 = Bits.shift_left(%s, 11)' % (y[0], yt))
    for w in y[1:]:
        g.e('%s: Word64 = 0' % w)
    half = ['0x8000_0000_0000_0000'] + ['0'] * (k - 1)
    for step in range(A.ITER[k]):
        p = g.mul_trunc(dm, y)
        cond = '%s < 0x8000_0000_0000_0000 or (%s == 0x8000_0000_0000_0000%s)' % (
            p[0], p[0], ''.join(' and %s == 0' % w for w in p[1:]))
        g.e('if %s' % cond)
        g.arms_begin()
        g.ind += 1
        g.e('# 2 d y <= 1: y = y + 2 y (1/2 - d y)')
        dl = g.sub(half, p)
        corr = g.mul_trunc(y, dl)
        cw = g.copy('cr', corr)
        g.shift_left_var(cw, '1')
        sm, cy = g.add(y, cw)
        g.assign(y, sm)
        g.e('if %s == 1' % cy)
        g.ind += 1
        for w in y:
            g.e('%s = 0xFFFF_FFFF_FFFF_FFFF' % w)
        g.ind -= 1
        g.e('end if')
        g.ind -= 1
        g.e('else')
        g.arm_next()
        g.ind += 1
        g.e('# 2 d y > 1: y = y - 2 y (d y - 1/2)')
        dl = g.sub(p, half)
        corr = g.mul_trunc(y, dl)
        cw = g.copy('cs', corr)
        g.shift_left_var(cw, '1')
        g.sub(y, cw, dst=y)
        g.ind -= 1
        g.arms_end()
        g.e('end if')
    return y


def tau_seed(g, om, k):
    """The binary64 seed tau ~ 1 / (2 sqrt(w)), w = om 2^-64K in [1/4, 1)
    (atan64.tau_seed), as k words."""
    ws = g.fresh('w_seed')
    ts = g.fresh('t_seed')
    tt = g.fresh('t_top')
    g.e('%s: Real64 = 0.5' % ws)
    g.e('if %s >= 0x8000_0000_0000_0000' % om[0])
    g.e('    %s = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % (ws, om[0]))
    g.e('else')
    g.e('    %s = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 10), 0x000F_FFFF_FFFF_FFFF), 0x3FD0_0000_0000_0000))' % (ws, om[0]))
    g.e('end if')
    g.e('# w0 in [1/4, 1) by its pattern; the narrowing states it.')
    g.e('if %s < 0.25 %s = 0.25 end if' % (ws, ws))
    g.e('if %s > ONE_BELOW %s = ONE_BELOW end if' % (ws, ws))
    rt = g.fresh('w_root')
    g.e('# sqrt(w0) in [1/2, 1); the narrowing states it.')
    g.e('%s: Real64 = llvm_sqrt(%s)' % (rt, ws))
    g.e('if %s < 0.5 %s = 0.5 end if' % (rt, rt))
    g.e('if %s > 1.0 %s = 1.0 end if' % (rt, rt))
    g.e('%s: Real64 = 1.0 / %s' % (ts, rt))
    g.e('%s: Word64 = 0x001F_FFFF_FFFF_FFFF' % tt)
    g.e('if %s < 2.0' % ts)
    g.e('    %s = Bits.bit_or(Bits.bit_and(f64_to_bits(%s), 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)' % (tt, ts))
    g.e('end if')
    tau = [g.fresh('tau') for _ in range(k)]
    g.e('%s: Word64 = Bits.shift_left(%s, 11)' % (tau[0], tt))
    for w in tau[1:]:
        g.e('%s: Word64 = 0' % w)
    return tau


def inverse_sqrt(g, om, k):
    """tau ~ 1 / (2 sqrt(w)), w = om 2^-64K in [1/4, 1): Newton from a
    binary64 seed (atan64.inverse_sqrt)."""
    tau = tau_seed(g, om, k)
    quarter = ['0x4000_0000_0000_0000'] + ['0'] * (k - 1)
    for step in range(A.ITER[k]):
        t2 = g.mul_trunc(tau, tau)
        p = g.mul_trunc(om, t2)
        cond = '%s < 0x4000_0000_0000_0000 or (%s == 0x4000_0000_0000_0000%s)' % (
            p[0], p[0], ''.join(' and %s == 0' % w for w in p[1:]))
        g.e('if %s' % cond)
        g.arms_begin()
        g.ind += 1
        g.e('# w tau^2 <= 1/4: tau = tau + 2 tau (1/4 - w tau^2)')
        dl = g.sub(quarter, p)
        corr = g.mul_trunc(tau, dl)
        cw = g.copy('cq', corr)
        g.shift_left_var(cw, '1')
        sm, cy = g.add(tau, cw)
        g.assign(tau, sm)
        g.e('if %s == 1' % cy)
        g.ind += 1
        for w in tau:
            g.e('%s = 0xFFFF_FFFF_FFFF_FFFF' % w)
        g.ind -= 1
        g.e('end if')
        g.ind -= 1
        g.e('else')
        g.arm_next()
        g.ind += 1
        g.e('# w tau^2 > 1/4: tau = tau - 2 tau (w tau^2 - 1/4)')
        dl = g.sub(p, quarter)
        corr = g.mul_trunc(tau, dl)
        cw = g.copy('cv', corr)
        g.shift_left_var(cw, '1')
        g.sub(tau, cw, dst=tau)
        g.ind -= 1
        g.arms_end()
        g.e('end if')
    return tau


def operand(g, value, k, prefix):
    """|value| (a nonzero binary64) as K words mantissa (top bit set) and
    exponent: |value| = mantissa 2^-64K 2^exponent."""
    b = g.fresh(prefix + '_bits')
    f = g.fresh(prefix + '_field')
    fr = g.fresh(prefix + '_fraction')
    mt = g.fresh(prefix + '_mantissa')
    ex = prefix + '_exponent'
    g.e('%s: Word64 = f64_to_bits(%s)' % (b, value))
    g.e('%s: ExponentField = Math.remainder(Bits.shift_right(%s, 52), 2048)' % (f, b))
    g.e('%s: Word64 = Bits.bit_and(%s, 0x000F_FFFF_FFFF_FFFF)' % (fr, b))
    g.e('%s: Word64 = Bits.bit_or(%s, 0x0010_0000_0000_0000)' % (mt, fr))
    g.e('%s = %s - 1022' % (ex, f))
    g.e('if %s == 0' % f)
    g.ind += 1
    lz = g.fresh('sub_lead')
    sh = g.fresh('sub_shift')
    g.e('# a nonzero subnormal: 12..63 leading zeros; shifted by them the')
    g.e('# fraction loses no bit, and its low 11 bits are zero')
    g.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (lz, fr))
    g.e('if %s < 12 or %s > 63 panic "Math: a subnormal fraction is zero" end if' % (lz, lz))
    g.e('%s: WordShift = %s - 11' % (sh, lz))
    g.e('%s = Bits.shift_right(Bits.shift_left(%s, %s), 11)' % (mt, fr, lz))
    g.e('%s = -1021 - %s' % (ex, sh))
    g.ind -= 1
    g.e('end if')
    return mt


def kernel(g, k, decide):
    u = 64 * k
    name = 'inverse_trig_kernel_%d' % k
    g.cost_begin()
    g.e('# atan(x), atan2(y, x), asin(x) or acos(x), %d-bit evaluation (K = %d' % (u, k))
    g.e('# words), for magnitude = |x| (|y| for atan2) > 0 of the sign `negative`')
    g.e('# and other = x for atan2 (asin, acos: magnitude < 1): the nearest')
    if decide:
        g.e('# binary64, or UNDECIDED when the Ziv test cannot decide it.')
    else:
        g.e('# binary64 (the slow path rounds its value to nearest).')
    g.e('function %s(magnitude: Real64, negative: Boolean, other: Real64, kind: InverseKind) return Real64' % name)
    g.e('    require magnitude >= 5.0e-324')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('result_negative: Boolean = negative')
    g.e('if kind == InverseKind.Acos result_negative = FALSE end if')
    g.e('x_negative: Boolean = FALSE')
    g.e('if kind == InverseKind.Atan2 x_negative = other < 0.0 end if')
    g.e('if kind == InverseKind.Acos x_negative = negative end if')
    g.e('first_exponent: InverseExponent = 0')
    am = operand(g, 'magnitude', k, 'first')
    nm = g.decl_words('numerator', k)
    dm = g.decl_words('denominator', k)
    g.e('numerator_exponent: InverseExponent = first_exponent')
    g.e('denominator_exponent: InverseExponent = 1')
    g.e('%s = Bits.shift_left(%s, 11)' % (nm[0], am))
    g.e('%s = 0x8000_0000_0000_0000' % dm[0])
    g.e('if kind == InverseKind.Atan2')
    g.ind += 1
    g.e('second_exponent: InverseExponent = 0')
    g.e('second_value: Real64 = other')
    g.e('if second_value < 0.0 second_value = 0.0 - other end if')
    g.e('if second_value < 5.0e-324 second_value = 5.0e-324 end if')
    bm = operand(g, 'second_value', k, 'second')
    g.e('%s = Bits.shift_left(%s, 11)' % (dm[0], bm))
    g.e('denominator_exponent = second_exponent')
    g.ind -= 1
    g.e('end if')
    g.e('if kind == InverseKind.Asin or kind == InverseKind.Acos')
    g.ind += 1
    kw = k       # 1 - a^2 is formed in K words
    g.e('# sqrt(1 - a^2), |a| < 1: 1 - a^2 exact to %d bits, its root by a' % u)
    g.e('# Newton inverse square root.')
    before = prim_total(g)
    xm = g.copy('square_root_of', [nm[0]] + ['0'] * (kw - 1))
    sq = g.mul_trunc(xm, xm)
    g.e('# a^2 = square 2^-%d 2^(2 first_exponent), first_exponent <= 0' % (64 * kw))
    g.e('square_shift: InverseShift = 0')
    g.e('if first_exponent <= 0 and first_exponent >= -1100 square_shift = 0 - 2 * first_exponent end if')
    g.shift_right_words(sq, 'square_shift', 2200)
    w = g.sub(['0'] * kw, sq)
    wl = g.fresh('w_lead')
    g.e('# 1 - a^2 >= 2^-53: its top word is not zero')
    g.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (wl, w[0]))
    g.e('if %s > 63 panic "Math: 1 - a ** 2 has a zero top word" end if' % wl)
    half = g.fresh_sh('half_lead')
    odd = g.fresh_sh('odd_lead')
    g.e('%s: WordShift = WordShift(Math.quotient(%s, 2))' % (half, wl))
    g.e('even_shift: WordShift = 2 * %s' % half)
    g.e('%s: WordShift = %s - even_shift' % (odd, wl))
    om = g.copy('omega', w)
    g.e('if even_shift > 0')
    g.ind += 1
    # the top word shifted by its leading zeros loses no bit; shifted
    # back by one when their count is odd (that bit is zero); the lower
    # words as shift_left_var shifts them
    top = 'Bits.shift_right(Bits.shift_left(%s, %s), %s)' % (om[0], wl, odd)
    if len(om) > 1:
        g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 64 - even_shift))' % (om[0], top, om[1]))
    else:
        g.e('%s = %s' % (om[0], top))
    for i in range(1, len(om)):
        up = shl_low(om[i], 'even_shift', g)
        if i + 1 < len(om):
            g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 64 - even_shift))' % (om[i], up, om[i + 1]))
        else:
            g.e('%s = %s' % (om[i], up))
    g.ind -= 1
    g.e('end if')
    tau = inverse_sqrt(g, om, k)
    q = g.mul_trunc(om, tau)
    qn = g.copy('root', q)
    g.e('root_lead: ResultShift = 0')
    g.normalise(qn, 'root_lead')
    g.e('root_exponent: InverseExponent = 1 - root_lead - Math.quotient(even_shift, 2)')
    sqrt_cost = prim_total(g) - before
    g.e('if kind == InverseKind.Asin')
    g.ind += 1
    g.assign(dm, qn)
    g.e('denominator_exponent = root_exponent')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.e('denominator_exponent = first_exponent')
    g.e('%s = %s' % (dm[0], nm[0]))
    for w_ in dm[1:]:
        g.e('%s = 0' % w_)
    g.assign(nm, qn)
    g.e('numerator_exponent = root_exponent')
    g.ind -= 1
    g.e('end if')
    g.ind -= 1
    g.e('end if')
    g.e('# n <= d, else atan(n/d) = pi/2 - atan(d/n)')
    g.e('swapped: Boolean = numerator_exponent > denominator_exponent or (numerator_exponent == denominator_exponent and %s)'
        % g.less(dm, nm))
    g.e('if swapped')
    g.ind += 1
    tmp = g.copy('swap', nm)
    g.assign(nm, dm)
    g.assign(dm, tmp)
    g.e('swap_exponent: InverseExponent = numerator_exponent')
    g.e('numerator_exponent = denominator_exponent')
    g.e('denominator_exponent = swap_exponent')
    g.ind -= 1
    g.e('end if')
    g.e('gap: InverseGap = 0')
    g.e('if denominator_exponent >= numerator_exponent gap = denominator_exponent - numerator_exponent end if')
    g.e('# j = floor(64 n/d): a binary64 estimate, corrected exactly')
    g.e('table_index: InverseTableIndex = 0')
    num = g.decl_words('excess', k + 1)
    n1 = g.copy('aligned', nm)
    g.e('if gap < 8')
    g.ind += 1
    g.e('numerator_seed: Real64 = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % nm[0])
    g.e('denominator_seed: Real64 = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % dm[0])
    g.e('if numerator_seed < 0.5 numerator_seed = 0.5 end if')
    g.e('if numerator_seed > ONE_BELOW numerator_seed = ONE_BELOW end if')
    g.e('if denominator_seed < 0.5 denominator_seed = 0.5 end if')
    g.e('if denominator_seed > ONE_BELOW denominator_seed = ONE_BELOW end if')
    g.e('# 2^-gap, gap in 0..7 (the narrowing states it)')
    g.e('gap_scale: Real64 = power_of_two(ScaleExponent(0 - gap))')
    g.e('if gap_scale > 1.0 gap_scale = 1.0 end if')
    g.e('index_seed: Real64 = (numerator_seed / denominator_seed) * 64.0 * gap_scale + 6755399441055744.0')
    g.e('index_bits: Word64 = f64_to_bits(index_seed)')
    g.e('if index_bits < 0x4338_0000_0000_0000 index_bits = 0x4338_0000_0000_0000 end if')
    g.e('if index_bits > 0x4338_0000_0000_0040 index_bits = 0x4338_0000_0000_0040 end if')
    g.e('table_index = index_bits - 0x4338_0000_0000_0000')
    g.e('if gap > 0')
    g.ind += 1
    g.e('gap_shift: WordShift = 7')
    g.e('if gap <= 7 gap_shift = WordShift(gap) end if')
    g.shift_right_var(n1, 'gap_shift')
    g.ind -= 1
    g.e('end if')
    g.e('# 64 n - j d in %d words, exact' % (k + 1))
    six = shift_left_into(g, n1, '6', k + 1)
    jw = g.fresh('index_word')
    g.e('%s: Word64 = Word64(table_index)' % jw)
    jd = g.mul_small(dm, jw)
    diff, br = g.sub_borrow(six, jd)
    g.assign(num, diff)
    dpad = ['0'] + dm
    g.e('if %s == 1' % br)
    g.ind += 1
    g.e('if table_index > 0 table_index = table_index - 1 end if')
    g.assign(num, g.add_free(num, dpad))
    g.ind -= 1
    g.e('end if')
    g.e('if %s == 0 and not %s' % (br, g.less(num, dpad)))
    g.ind += 1
    g.e('if table_index < 64 table_index = table_index + 1 end if')
    g.sub(num, dpad, dst=num)
    g.ind -= 1
    g.e('end if')
    g.ind -= 1
    g.e('end if')
    sabs = g.decl_words('angle', k)
    g.e('if table_index == 0')
    g.arms_begin()
    g.ind += 1
    g.e('# n/d < 1/64: atan(n/d) = rho (1 - z P(z)) 2^-h, n/d = rho 2^-h')
    y = reciprocal(g, dm, k)
    q2 = g.mul_trunc(nm, y)
    rho = g.copy('rho', q2)
    g.e('rho_lead: ResultShift = 0')
    g.normalise(rho, 'rho_lead')
    g.e('# n/d < 2^-6, so h >= 6 (the narrowing changes no value)')
    g.e('half_scale: InverseHalfScale = 6')
    g.e('if gap + rho_lead >= 7 half_scale = gap + rho_lead - 1 end if')
    z = g.mul_trunc(rho, rho)
    zs = g.copy('z', z)
    g.e('double_scale: InverseShift = 2 * half_scale')
    g.shift_right_words(zs, 'double_scale', 4600)
    acc = horner(g, zs, k)
    zp = g.mul_trunc(zs, acc)
    t = g.mul_trunc(rho, zp)
    av = g.sub(rho, t)
    g.e('if (not swapped) and (not x_negative)')
    g.ind += 1
    g.e('relative_lead: ResultShift = 0')
    mm = g.copy('relative', av)
    g.normalise(mm, 'relative_lead')
    g.e('relative_scale: InverseScale = 0')
    g.e('relative_scale = 0 - half_scale - relative_lead')
    rel_bound = A.EPS_REL
    g.round_return(mm, 'relative_scale', rel_bound if decide else None, 'result_negative', 'UNDECIDED',
                   subnormal=True)
    g.ind -= 1
    g.e('end if')
    g.assign(sabs, av)
    g.shift_right_words(sabs, 'half_scale', 2300)
    g.ind -= 1
    g.e('else')
    g.arm_next()
    g.ind += 1
    g.e('# delta = (64 n - j d) / (64 d + j n) in [0, 1/64)')
    dsix = shift_left_into(g, dm, '6', k + 1)
    g.e('index_value: Word64 = Word64(table_index)')
    jn = g.mul_small(n1, 'index_value')
    den = g.add_free(dsix, jn)
    dl = g.fresh('den_lead')
    g.e('# 64 d + j n in [32, 128): its top word has 57 or 58 leading zeros')
    g.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (dl, den[0]))
    g.e('den_shift: WordShift = 6')
    g.e('if %s == 57 den_shift = 7 end if' % dl)
    dn = []
    for i in range(k):
        nmx = g.fresh('den_norm')
        g.e('%s: Word64 = Bits.bit_or(%s, Bits.shift_right(%s, den_shift))'
            % (nmx, shl_low(den[i], '64 - den_shift', g), den[i + 1]))
        dn.append(nmx)
    y = reciprocal(g, dn, k)
    dq = g.mul_trunc(num[1:], y)
    delta = g.copy('delta', dq)
    g.e('delta_shift: WordShift = den_shift - 1')
    g.shift_right_var(delta, 'delta_shift')
    z = g.mul_trunc(delta, delta)
    acc = horner(g, z, k)
    zp = g.mul_trunc(z, acc)
    dz = g.mul_trunc(delta, zp)
    tv = g.lookup('atan_c', 'atan_table', 'table_index', k)
    s1 = g.add_free(tv, delta)
    g.sub(s1, dz, dst=sabs)
    g.ind -= 1
    g.arms_end()
    g.e('end if')
    g.e('# B + s angle: 0 + angle, pi/2 - angle, pi - angle, pi/2 + angle')
    v = g.decl_words('placed', k + 1)
    pio2 = W.top(A.PIO2_W, W.MASTER_K, k)
    pi = W.top(A.PI_W, W.MASTER_K, k)
    pio2w = words_of(pio2, k + 1)
    piw = words_of(pi, k + 1)
    pad = ['0'] + sabs
    g.e('if swapped and (not x_negative)')
    g.ind += 1
    g.sub([hexw(w_) for w_ in pio2w], pad, dst=v)
    g.ind -= 1
    g.e('elsif swapped and x_negative')
    g.ind += 1
    g.assign(v, g.add_free([hexw(w_) for w_ in pio2w], pad))
    g.ind -= 1
    g.e('elsif x_negative')
    g.ind += 1
    g.sub([hexw(w_) for w_ in piw], pad, dst=v)
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.assign(v, pad)
    g.ind -= 1
    g.e('end if')
    res = g.decl_words('result', k)
    g.e('placed_scale: InverseScale = 0')
    g.e('if %s > 0' % v[0])
    g.ind += 1
    g.e('# 1 <= value < 4: shift right 1 or 2')
    g.e('placed_shift: WordShift = 1')
    g.e('if %s >= 2 placed_shift = 2 end if' % v[0])
    for i in range(k):
        g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, placed_shift))'
            % (res[i], shl_low(v[i], '64 - placed_shift', g), v[i + 1]))
    g.e('placed_scale = InverseScale(placed_shift)')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.e('# value >= atan(1/64) > 2^-6.1: at most 6 leading zeros')
    g.assign(res, v[1:])
    g.e('placed_lead: ResultShift = 0')
    g.normalise(res, 'placed_lead')
    g.e('placed_scale = 0 - placed_lead')
    g.ind -= 1
    g.e('end if')
    placed_bound = A.EPS_ABS
    g.round_return(res, 'placed_scale', placed_bound if decide else None, 'result_negative', 'UNDECIDED')
    g.ind -= 1
    g.e('end %s' % name)
    g.blank()
    COSTS[k] = g.cost_end() + (sqrt_cost,)


def lit(x):
    """x as a Brava Real64 literal: the shortest decimal of its binary64
    value, with a point before the exponent."""
    r = repr(float(x))
    if 'e' in r:
        m, e = r.split('e')
        if '.' not in m:
            m += '.0'
        return m + 'e' + e
    if '.' not in r:
        r += '.0'
    return r


def emit_block(g, text):
    """Emit the lines of `text`, whose indentation is relative (4 spaces a level)."""
    for line in text.strip('\n').split('\n'):
        if line.strip() == '':
            g.blank()
            continue
        lead = len(line) - len(line.lstrip(' '))
        g.ind += lead // 4
        g.e(line.strip())
        g.ind -= lead // 4


def dd_tables(g):
    for name, idx in (('high', 0), ('low', 1)):
        g.e('# The %s part of atan(j/64) as a double-double (atan_dd.TABLE).' % name)
        g.e('function atan_dd_%s(i: InverseTableIndex) return Real64' % name)
        g.e('    require none')
        g.e('    ensure none')
        g.e('is')
        g.ind += 1
        g.e('value: Real64 = 0.0')
        g.e('case i is')
        g.ind += 1
        for j in range(65):
            g.e('when %d' % j)
            g.e('    value = %s' % lit(DD.TABLE[j][idx]))
        g.ind -= 1
        g.e('end case')
        g.e('return value')
        g.ind -= 1
        g.e('end atan_dd_%s' % name)
        g.blank()


def kernel_dd(g):
    """inverse_trig_kernel_0: the double-double tier (atan_dd.py, #1680)."""
    lo = lit(DD.TWO_M400)
    hi = lit(DD.TWO_P400)
    text = """
# atan(x), atan2(y, x), asin(x) or acos(x), double-double evaluation on
# binary64 operations and fma (atan_dd.py, finding #1680), for magnitude =
# |x| (|y| for atan2) > 0 of the sign `negative` and other = x for atan2
# (asin, acos: magnitude < 1): the nearest binary64, or UNDECIDED when the
# Ziv test cannot decide it or an operand is outside 2^-400..2^400.
function inverse_trig_kernel_0(magnitude: Real64, negative: Boolean, other: Real64, kind: InverseKind) return Real64
    require magnitude >= 5.0e-324
    ensure none
is
    numerator_high: Real64 = magnitude
    numerator_low: Real64 = 0.0
    denominator_high: Real64 = 1.0
    denominator_low: Real64 = 0.0
    result_negative: Boolean = negative
    x_negative: Boolean = FALSE
    if kind == InverseKind.Atan2
        second_value: Real64 = other
        if second_value < 0.0
            x_negative = TRUE
            second_value = 0.0 - other
        end if
        if second_value < {LO} or second_value > {HI} or magnitude < {LO} or magnitude > {HI}
            # both operands scaled by the power of two that brings |x| into
            # [2, 4) (exact); the scaled operands must lie in 2^-400..2^400
            second_bits: Word64 = f64_to_bits(second_value)
            second_field: ExponentField = Math.remainder(Bits.shift_right(second_bits, 52), 2048)
            if second_field < 1 or second_field > 2046 return UNDECIDED end if
            scale: Real64 = bits_to_f64(Word64(2047 - second_field) * 0x0010_0000_0000_0000)
            if scale < 1.0e-308 or scale > 1.0e308 return UNDECIDED end if
            # second_value * scale: the significand of second_value with the exponent field 1024, in [2, 4)
            second_value = bits_to_f64(Bits.bit_or(Bits.bit_and(second_bits, 0x000F_FFFF_FFFF_FFFF), 0x4000_0000_0000_0000))
            if second_value < 2.0 or second_value > 4.0 return UNDECIDED end if
            # magnitude * scale, with the operand ranges that keep the product finite
            if magnitude <= 1.0
                numerator_high = magnitude * scale
            elsif scale <= 1.0
                numerator_high = magnitude * scale
            else
                if magnitude > {HI} or scale > {HI} return UNDECIDED end if
                numerator_high = magnitude * scale
            end if
            if numerator_high < {LO} or numerator_high > {HI} return UNDECIDED end if
        end if
        denominator_high = second_value
    else
        if magnitude < {LO} or magnitude > {HI} return UNDECIDED end if
    end if
    if kind == InverseKind.Asin or kind == InverseKind.Acos
        # sqrt(1 - a^2), |a| < 1: 1 - a^2 as an exact double-double
        # (w_high, w_low), its root by the correction (residual by fma) of
        # the binary64 root.
        if magnitude >= 1.0 return UNDECIDED end if
        square: Real64 = magnitude * magnitude
        square_error: Real64 = llvm_fma(magnitude, magnitude, 0.0 - square)
        one_less: Real64 = 1.0 - square
        one_less_error: Real64 = (1.0 - one_less) - square
        small_sum: Real64 = one_less_error - square_error
        # |small_sum| <= 2^-52: the two rounding errors of the products above
        if small_sum < -1.0e-15 or small_sum > 1.0e-15 return UNDECIDED end if
        w_high: Real64 = one_less + small_sum
        w_low: Real64 = small_sum - (w_high - one_less)
        root: Real64 = llvm_sqrt(w_high)
        if root < 1.0e-30 or root > 2.0 return UNDECIDED end if
        root_fma: Real64 = llvm_fma(0.0 - root, root, w_high)
        # |w_high - root^2| is below 2^-51 (one rounding of the root)
        if root_fma < -1.0e-10 or root_fma > 1.0e-10 return UNDECIDED end if
        root_residual: Real64 = root_fma + w_low
        root_low: Real64 = root_residual / (root + root)
        if kind == InverseKind.Asin
            denominator_high = root
            denominator_low = root_low
        else
            numerator_high = root
            numerator_low = root_low
            denominator_high = magnitude
            x_negative = negative
            result_negative = FALSE
        end if
    end if
    # n <= d, else atan(n/d) = pi/2 - atan(d/n)
    swapped: Boolean = numerator_high > denominator_high
    if swapped
        swap_high: Real64 = numerator_high
        swap_low: Real64 = numerator_low
        numerator_high = denominator_high
        numerator_low = denominator_low
        denominator_high = swap_high
        denominator_low = swap_low
    end if
    if denominator_high < {LO} return UNDECIDED end if
    if numerator_high > {HI} return UNDECIDED end if
    # the low parts are below one unit in the last place of the high parts
    if numerator_low < -1.0e130 or numerator_low > 1.0e130 return UNDECIDED end if
    if denominator_low < -1.0e130 or denominator_low > 1.0e130 return UNDECIDED end if
    # t = n/d as (quotient_high, quotient_low)
    quotient_high: Real64 = numerator_high / denominator_high
    if quotient_high < 0.0 or quotient_high > 2.0 return UNDECIDED end if
    quotient_inverse: Real64 = 1.0 / denominator_high
    residual: Real64 = llvm_fma(0.0 - quotient_high, denominator_high, numerator_high)
    if residual < -1.0e130 or residual > 1.0e130 return UNDECIDED end if
    residual = residual + numerator_low
    residual = llvm_fma(0.0 - quotient_high, denominator_low, residual)
    if residual < -1.0e130 or residual > 1.0e130 return UNDECIDED end if
    quotient_low: Real64 = residual * quotient_inverse
    if quotient_low < -1.0e-10 or quotient_low > 1.0e-10 return UNDECIDED end if
    # j = the integer nearest 64 t (ties to even), c = j/64
    index_seed: Real64 = quotient_high * 64.0 + 6755399441055744.0
    index_bits: Word64 = f64_to_bits(index_seed)
    if index_bits < 0x4338_0000_0000_0000 index_bits = 0x4338_0000_0000_0000 end if
    if index_bits > 0x4338_0000_0000_0040 index_bits = 0x4338_0000_0000_0040 end if
    table_index: InverseTableIndex = index_bits - 0x4338_0000_0000_0000
    center: Real64 = (bits_to_f64(index_bits) - 6755399441055744.0) * 0.015625
    if center < 0.0 center = 0.0 end if
    if center > 1.0 center = 1.0 end if
    # u = (t - c) / (1 + t c) as (reduced_high, reduced_low)
    numerator_reduced: Real64 = quotient_high - center
    product: Real64 = quotient_high * center
    product_error: Real64 = llvm_fma(quotient_high, center, 0.0 - product)
    if product_error < -1.0e-10 or product_error > 1.0e-10 return UNDECIDED end if
    denominator_reduced: Real64 = 1.0 + product
    denominator_error: Real64 = product - (denominator_reduced - 1.0)
    denominator_tail: Real64 = denominator_error + (product_error + quotient_low * center)
    if denominator_reduced < 1.0 return UNDECIDED end if
    reduced_high: Real64 = numerator_reduced / denominator_reduced
    reduced_inverse: Real64 = 1.0 / denominator_reduced
    reduced_residual: Real64 = llvm_fma(0.0 - reduced_high, denominator_reduced, numerator_reduced)
    if reduced_residual < -1.0e-10 or reduced_residual > 1.0e-10 return UNDECIDED end if
    reduced_residual = reduced_residual + quotient_low
    reduced_residual = llvm_fma(0.0 - reduced_high, denominator_tail, reduced_residual)
    if reduced_residual < -1.0e-10 or reduced_residual > 1.0e-10 return UNDECIDED end if
    reduced_low: Real64 = reduced_residual * reduced_inverse
    # atan u = u - T, T = u^3 (1/3 - u^2 (1/5 - u^2 (1/7 - u^2/9)))
    u_square: Real64 = reduced_high * reduced_high
    u_cube: Real64 = reduced_high * u_square
    series_a: Real64 = llvm_fma(0.0 - u_square, 0.1111111111111111, 0.14285714285714285)
    if series_a < -10.0 or series_a > 10.0 return UNDECIDED end if
    series_b: Real64 = llvm_fma(0.0 - u_square, series_a, 0.2)
    if series_b < -10.0 or series_b > 10.0 return UNDECIDED end if
    series_c: Real64 = llvm_fma(0.0 - u_square, series_b, 0.3333333333333333)
    if series_c < -10.0 or series_c > 10.0 return UNDECIDED end if
    tail: Real64 = u_cube * series_c
    # atan(c) + u - T, each Fast2Sum step with the larger term first
    table_high: Real64 = atan_dd_high(table_index)
    table_low: Real64 = atan_dd_low(table_index)
    if table_high < -4.0 or table_high > 4.0 return UNDECIDED end if
    if table_low < -1.0e-10 or table_low > 1.0e-10 return UNDECIDED end if
    sum_high: Real64 = table_high + reduced_high
    sum_error: Real64 = reduced_high - (sum_high - table_high)
    angle_high: Real64 = sum_high - tail
    angle_error: Real64 = (0.0 - tail) - (angle_high - sum_high)
    reduced_corrected: Real64 = llvm_fma(0.0 - u_square, reduced_low, reduced_low)
    if reduced_corrected < -10.0 or reduced_corrected > 10.0 return UNDECIDED end if
    angle_low: Real64 = (sum_error + angle_error) + (table_low + reduced_corrected)
    # B + s atan(t): 0 + , pi/2 - , pi - , pi/2 +
    base_high: Real64 = 0.0
    base_low: Real64 = 0.0
    sign: Real64 = 1.0
    if swapped
        base_high = PIO2_HI
        base_low = PIO2_LOW
        if not x_negative sign = -1.0 end if
    else
        if x_negative
            base_high = M_PI
            base_low = PI_LOW
            sign = -1.0
        end if
    end if
    signed_high: Real64 = sign * angle_high
    placed_high: Real64 = base_high + signed_high
    placed_error: Real64 = signed_high - (placed_high - base_high)
    placed_low: Real64 = (placed_error + base_low) + sign * angle_low
    # Ziv test: the value is within EPS (relative) of placed_high + placed_low
    margin: Real64 = placed_high * DD_EPS
    low_below: Real64 = placed_low - margin
    low_above: Real64 = placed_low + margin
    rounded_below: Real64 = placed_high + low_below
    rounded_above: Real64 = placed_high + low_above
    if rounded_below < rounded_above return UNDECIDED end if
    if result_negative return 0.0 - rounded_below end if
    return rounded_below
end inverse_trig_kernel_0
""".replace('{LO}', lo).replace('{HI}', hi)
    g.ind = 1
    emit_block(g, text)
    g.blank()


def horner(g, z, k):
    """P(z) = 1/3 - z/5 + z^2/7 - ... to its 1/(2 NT + 1) term."""
    nt = A.NT[k]
    acc = [g.fresh('atan_acc') for _ in range(k)]
    for i, a in enumerate(acc):
        g.e('%s: Word64 = atan_coefficient_%d(%d)' % (a, i + 1, nt))
    g.e('for term in 1..%d step -1' % (nt - 1))
    g.loop_begin(nt - 1)
    g.ind += 1
    p = g.mul_trunc(z, acc)
    cw = g.lookup('cw', 'atan_coefficient', 'term', k)
    g.sub(cw, p, dst=acc)
    g.ind -= 1
    g.loop_end()
    g.e('end for')
    return acc


def main():
    g = G2()
    g.ind = 0
    out = g.lines
    head = '''# atan_kernels.brava: the correctly rounded binary64 atan, atan2, asin
# and acos (finding #952, R-02-FLOAT-REPRO-2, R-17-MATH-12). Generated by
# verification/tools/crmath/gen_atan64.py from its bit-exact models
# atan_dd.py (the first tier) and atan64.py; regenerate, do not edit by hand.
#
# Three tiers under one Ziv test each (Math.inverse_rounded):
#
# The first tier, inverse_trig_kernel_0 (finding #1680), is a double-double
# evaluation on binary64 operations and fma, about 70 of them and three
# divisions (a square root and a fourth division for asin and acos): the
# quotient t = n/d as a double-double, j = the integer nearest 64 t,
# u = (t - c) / (1 + t c) (c = j/64) as a double-double, atan(c) from a table
# of (high, low) pairs, atan u = u - u^3 (1/3 - u^2 (1/5 - u^2 (1/7 - u^2/9)))
# with the tail in binary64, and the base B (0, pi/2, pi) by exact Fast2Sum
# steps. Its error is at most 2^-66.3 relative (derived term by term in
# atan_dd.py, measured at most 2^-67.1); the Ziv test takes 2^-65, so it
# decides all but about 1 argument in 2,000 (undecided arguments, operands
# outside 2^-400..2^400 after the scaling of atan2, and ratios outside
# 2^-399..2^399 fall to the next tier).
#
# The two integer tiers are exact multi-word arithmetic on the Bits wide-word
# primitives (R-17-BITS-3); binary64 operations only seed the Newton
# iterations and estimate the table index. One kernel computes B + s atan(n/d)
# for positive n, d: atan x = atan(|x| / 1), atan2(y, x) = atan(|y| / |x|)
# in the quadrant of (x, y), asin x = atan(|x| / sqrt(1 - x^2)),
# acos x = atan(sqrt(1 - x^2) / x) (1 - x^2 exact to the K-word last
# place, its square root by a Newton inverse square root).
#
# With n <= d (else atan(n/d) = pi/2 - atan(d/n)), j = floor(64 n/d)
# exactly (a binary64 estimate and an exact comparison):
#   j = 0: atan(n/d) = rho (1 - z P(z)) 2^-h, n/d = rho 2^-h by a Newton
#          reciprocal of d, z = (n/d)^2: relative to n/d, so the last
#          place is kept however small n/d is;
#   j > 0: atan(n/d) = atan(j/64) + atan(delta), delta = (64 n - j d) /
#          (64 d + j n) in [0, 1/64), exact numerator and denominator,
#          atan(j/64) from the table, in absolute fixed point.
# P is the series of (delta - atan delta) / delta^3 to its 1/%d (K = 2) /
# 1/%d (K = 4) term by Horner, the dropped terms below 2^-(64K + 8). The
# base B is 0, pi/2 or pi ((K+1)-word constants).
#
# Error of the integer tiers, in units of the result's last place: at most 12
# relative (j = 0 and B = 0; measured 5.5), at most 160 otherwise (a value of
# at least 2^-6.1 with an absolute error of at most 20 units; measured 75):
# the Ziv test of the 128-bit kernel takes %d and %d (atan64.err_units).
#
# Rounding. The fast kernels (the double-double one and K = 2) round when no
# value within their error bound is a midpoint, else return UNDECIDED; the
# slow kernel (K = 4, relative error below 2^-240) rounds to nearest. atan,
# asin, acos of a binary64 other than the exact cases (0, 1, -1) are
# transcendental, never a midpoint.

package Math is

    use Bits

internal

    # Which function the inverse kernel computes.
    type InverseKind is (Atan, Atan2, Asin, Acos)

    type InverseExponent   is -1200..1200
    type InverseGap        is 0..2400
    type InverseShift      is 0..5200
    type InverseHalfScale  is 0..2500
    type InverseScale      is -2600..2600
    type InverseTableIndex is 0..64
    type InverseTerm       is 1..%d

''' % (2 * A.NT[2] + 1, 2 * A.NT[4] + 1, A.EPS_REL, A.EPS_ABS, A.NMAX)
    for line in head.split('\n'):
        out.append(line)
    g.ind = 1
    g.e('# The double-double tier (finding #1680): pi/2 and pi beyond their binary64')
    g.e('# nearest (M_PI, PIO2_HI), and the relative bound of its Ziv test.')
    g.e('PIO2_LOW: Real64 = %s' % lit(DD.PIO2_DD[1]))
    g.e('PI_LOW: Real64 = %s' % lit(DD.PI_DD[1]))
    g.e('DD_EPS: Real64 = %s' % lit(DD.EPS))
    g.blank()
    g.table_functions('atan_coefficient', [(i, A.COEF[i]) for i in range(1, A.NMAX + 1)],
                      W.MASTER_K, 'InverseTerm', '1/(2i + 1), %d-word fixed point' % W.MASTER_K)
    g.table_functions('atan_table', list(enumerate(A.TABLE)), W.MASTER_K, 'InverseTableIndex',
                      'atan(j/64), %d-word fixed point' % W.MASTER_K)
    dd_tables(g)
    kernel_dd(g)
    kernel(g, 2, True)
    kernel(g, 4, False)
    g.ind = 0
    g.e('end Math')
    print('\n'.join(out))
    for k, (wide, other, c, sq) in COSTS.items():
        print('inverse_trig_kernel_%d: %d wide-word primitives (%d of them the square root), %d shifts/bitwise %r'
              % (k, wide, sq, other, c), file=sys.stderr)


if __name__ == '__main__':
    main()
