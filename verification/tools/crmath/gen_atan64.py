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


from outline import Fns, words, wparams

# Every stage of a kernel is a function of the generated package (outline.py);
# the kernel calls them in order.
FNS = Fns()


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


def times_64(g, a):
    """64 a as len(a) + 1 words."""
    k = len(a)
    name = FNS.define('inverse_times_64_%d' % k, wparams('xin', k), ['Word64'] * (k + 1),
                      lambda h, *x: shift_left_into(h, list(x), '6', k + 1),
                      '64 a over %d words (a shifted left by 6 bits): %d words.' % (k, k + 1))
    return FNS.call(g, name, a, prefix='six')


def shift_words(g, a, amount, type_name):
    """In place: a = a >> amount over len(a) words (zero when amount >= 64
    len(a)); amount is a variable of range type `type_name`."""
    k = len(a)

    def build(h, *p):
        xl = h.copy('x', list(p[:k]))
        h.shift_right_words_inline(xl, p[k], 5200)
        return xl
    name = FNS.define('inverse_shift_words_%d' % k, wparams('xin', k) + [('amount', 'InverseShift')],
                      ['Word64'] * k, build,
                      'a >> amount over %d words, zero when amount >= %d.' % (k, 64 * k))
    arg = amount if type_name == 'InverseShift' else 'InverseShift(%s)' % amount
    FNS.call(g, name, list(a) + [arg], lhs=list(a))


def horner(g, z, k):
    """P(z) = 1/3 - z/5 + z^2/7 - ... to its 1/(2 NT + 1) term."""
    def build(h, *p):
        nt = A.NT[k]
        acc = [h.fresh('atan_acc') for _ in range(k)]
        for i, a in enumerate(acc):
            h.e('%s: Word64 = atan_coefficient_%d(%d)' % (a, i + 1, nt))
        h.e('for term in 1..%d step -1' % (nt - 1))
        h.loop_begin(nt - 1)
        h.ind += 1
        pr = h.mul_trunc(list(p), acc)
        cw = h.lookup('cw', 'atan_coefficient', 'term', k)
        h.sub(cw, pr, dst=acc)
        h.ind -= 1
        h.loop_end()
        h.e('end for')
        return acc
    name = FNS.define('inverse_horner_%d' % k, wparams('zin', k), ['Word64'] * k, build,
                      'P(z) = 1/3 - z/5 + z^2/7 - ... to its 1/%d term by Horner (z, P in %d-word fixed point).' % (2 * A.NT[k] + 1, k))
    return FNS.call(g, name, z, prefix='acc')


# ── the Newton iterations ─────────────────────────────────────────────

def newton_step(h, fixed, y, k, half_hex, kind):
    """One Newton step of the reciprocal (kind 'recip') or the inverse square
    root (kind 'isqrt'): y' = y + 2 y (half - fixed y) (or its square form)."""
    yl = h.copy('y', y)
    if kind == 'recip':
        p = h.mul_trunc(fixed, yl)
    else:
        t2 = h.mul_trunc(yl, yl)
        p = h.mul_trunc(fixed, t2)
    half = [half_hex] + ['0'] * (k - 1)
    cond = '%s < %s or (%s == %s%s)' % (p[0], half_hex, p[0], half_hex, ''.join(' and %s == 0' % w for w in p[1:]))
    h.e('if %s' % cond)
    h.arms_begin()
    h.ind += 1
    if kind == 'recip':
        h.e('# 2 d y <= 1: y = y + 2 y (1/2 - d y)')
    else:
        h.e('# w tau^2 <= 1/4: tau = tau + 2 tau (1/4 - w tau^2)')
    dl = h.sub(half, p)
    corr = h.mul_trunc(yl, dl)
    cw = h.shift_left_one_new(corr)
    h.add_into(yl, cw, yl)
    h.ind -= 1
    h.e('else')
    h.arm_next()
    h.ind += 1
    if kind == 'recip':
        h.e('# 2 d y > 1: y = y - 2 y (d y - 1/2)')
    else:
        h.e('# w tau^2 > 1/4: tau = tau - 2 tau (w tau^2 - 1/4)')
    dl = h.sub(p, half)
    corr = h.mul_trunc(yl, dl)
    cw = h.shift_left_one_new(corr)
    h.sub(yl, cw, dst=yl)
    h.ind -= 1
    h.arms_end()
    h.e('end if')
    return yl


def reciprocal_seed(h, dm, k):
    """The binary64 seed of the reciprocal, as k words."""
    ds = h.fresh('d_seed')
    yt = h.fresh('y_top')
    ys = h.fresh('y_seed')
    h.e('%s: Real64 = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % (ds, dm[0]))
    h.e('if %s < 0.5 %s = 0.5 end if' % (ds, ds))
    h.e('if %s > ONE_BELOW %s = ONE_BELOW end if' % (ds, ds))
    h.e('%s: Real64 = 1.0 / %s' % (ys, ds))
    h.e('%s: Word64 = 0x001F_FFFF_FFFF_FFFF' % yt)
    h.e('if %s < 2.0' % ys)
    h.e('    %s = Bits.bit_or(Bits.bit_and(f64_to_bits(%s), 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)' % (yt, ys))
    h.e('end if')
    y = [h.fresh('recip') for _ in range(k)]
    h.e('%s: Word64 = Bits.shift_left(%s, 11)' % (y[0], yt))
    for w in y[1:]:
        h.e('%s: Word64 = 0' % w)
    return y


def tau_seed(h, om, k):
    """The binary64 seed tau ~ 1 / (2 sqrt(w)), w = om 2^-64K in [1/4, 1)
    (atan64.tau_seed), as k words."""
    ws = h.fresh('w_seed')
    ts = h.fresh('t_seed')
    tt = h.fresh('t_top')
    h.e('%s: Real64 = 0.5' % ws)
    h.e('if %s >= 0x8000_0000_0000_0000' % om[0])
    h.e('    %s = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % (ws, om[0]))
    h.e('else')
    h.e('    %s = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 10), 0x000F_FFFF_FFFF_FFFF), 0x3FD0_0000_0000_0000))' % (ws, om[0]))
    h.e('end if')
    h.e('# w0 in [1/4, 1) by its pattern; the narrowing states it.')
    h.e('if %s < 0.25 %s = 0.25 end if' % (ws, ws))
    h.e('if %s > ONE_BELOW %s = ONE_BELOW end if' % (ws, ws))
    rt = h.fresh('w_root')
    h.e('# sqrt(w0) in [1/2, 1); the narrowing states it.')
    h.e('%s: Real64 = llvm_sqrt(%s)' % (rt, ws))
    h.e('if %s < 0.5 %s = 0.5 end if' % (rt, rt))
    h.e('if %s > 1.0 %s = 1.0 end if' % (rt, rt))
    h.e('%s: Real64 = 1.0 / %s' % (ts, rt))
    h.e('%s: Word64 = 0x001F_FFFF_FFFF_FFFF' % tt)
    h.e('if %s < 2.0' % ts)
    h.e('    %s = Bits.bit_or(Bits.bit_and(f64_to_bits(%s), 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)' % (tt, ts))
    h.e('end if')
    tau = [h.fresh('tau') for _ in range(k)]
    h.e('%s: Word64 = Bits.shift_left(%s, 11)' % (tau[0], tt))
    for w in tau[1:]:
        h.e('%s: Word64 = 0' % w)
    return tau


def newton(g, fixed, k, kind):
    """The Newton reciprocal (kind 'recip') or inverse square root ('isqrt') of
    `fixed`: a seed and ITER steps, each its own function."""
    half_hex = '0x8000_0000_0000_0000' if kind == 'recip' else '0x4000_0000_0000_0000'
    what = {'recip': 'reciprocal', 'isqrt': 'inverse_root'}[kind]
    step = FNS.define('inverse_%s_step_%d' % (what, k), wparams('fin', k) + wparams('yin', k), ['Word64'] * k,
                      lambda h, *p: newton_step(h, list(p[:k]), list(p[k:]), k, half_hex, kind),
                      'One Newton step of the %s, %d words.' % (what.replace('_', ' '), k))

    def build(h, *p):
        y = (reciprocal_seed if kind == 'recip' else tau_seed)(h, list(p), k)
        for _ in range(A.ITER[k]):
            FNS.call(h, step, list(p) + y, lhs=y)
        return y
    comment = ('y ~ 1 / (2 d), d = d 2^-%d in [1/2, 1): the binary64 seed and %d Newton steps, %d words.' if kind == 'recip'
               else 'tau ~ 1 / (2 sqrt(w)), w = w 2^-%d in [1/4, 1): the binary64 seed and %d Newton steps, %d words.') % (64 * k, A.ITER[k], k)
    name = FNS.define('inverse_%s_%d' % (what, k), wparams('din', k), ['Word64'] * k, build, comment)
    return FNS.call(g, name, fixed, prefix=what)


def reciprocal(g, dm, k):
    return newton(g, dm, k, 'recip')


def inverse_sqrt(g, om, k):
    return newton(g, om, k, 'isqrt')


# ── the operands ──────────────────────────────────────────────────────

def operand(h, value):
    """Emit into h: |value| (a nonzero binary64) as the top word of its mantissa
    (top bit of the mantissa at bit 63) and its exponent: |value| =
    mantissa 2^-64K 2^exponent. Returns (top, exponent)."""
    b = h.fresh('bits')
    f = h.fresh('field')
    fr = h.fresh('fraction')
    mt = h.fresh('mantissa')
    h.e('%s: Word64 = f64_to_bits(%s)' % (b, value))
    h.e('%s: ExponentField = Math.remainder(Bits.shift_right(%s, 52), 2048)' % (f, b))
    h.e('%s: Word64 = Bits.bit_and(%s, 0x000F_FFFF_FFFF_FFFF)' % (fr, b))
    h.e('%s: Word64 = Bits.bit_or(%s, 0x0010_0000_0000_0000)' % (mt, fr))
    h.e('exponent: InverseExponent = %s - 1022' % f)
    h.e('if %s == 0' % f)
    h.ind += 1
    lz = h.fresh('sub_lead')
    sh = h.fresh('sub_shift')
    h.e('# a nonzero subnormal: 12..63 leading zeros; shifted by them the')
    h.e('# fraction loses no bit, and its low 11 bits are zero')
    h.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (lz, fr))
    h.e('if %s < 12 or %s > 63 panic "Math: a subnormal fraction is zero" end if' % (lz, lz))
    h.e('%s: WordShift = %s - 11' % (sh, lz))
    h.e('%s = Bits.shift_right(Bits.shift_left(%s, %s), 11)' % (mt, fr, lz))
    h.e('exponent = -1021 - %s' % sh)
    h.ind -= 1
    h.e('end if')
    h.e('top: Word64 = Bits.shift_left(%s, 11)' % mt)
    return ['top', 'exponent']


def operand_functions():
    first = FNS.define('inverse_operand', [('value', 'Real64')], ['Word64', 'InverseExponent'],
                       lambda h, v: operand(h, v),
                       '|value| as the top word of its mantissa (bit 63 set) and its exponent:\n'
                       '|value| = top 2^-64 2^exponent, for a nonzero value.',
                       require='value >= 5.0e-324')

    def second(h, other):
        h.e('second_value: Real64 = %s' % other)
        h.e('if second_value < 0.0 second_value = 0.0 - %s end if' % other)
        h.e('if second_value < 5.0e-324 second_value = 5.0e-324 end if')
        FNS.call(h, first, ['second_value'], lhs=['top: Word64', 'exponent: InverseExponent'])
        return ['top', 'exponent']
    sec = FNS.define('inverse_second_operand', [('value', 'Real64')], ['Word64', 'InverseExponent'], second,
                     'The mantissa top word and exponent of |value| (atan2: the x operand), a zero\n'
                     'value read as the least subnormal.')
    return first, sec


# ── asin, acos: sqrt(1 - a^2) ─────────────────────────────────────────

def root_function(k):
    kw = k

    def build(h, top, first_exponent):
        h.e('# sqrt(1 - a^2), |a| < 1: 1 - a^2 exact to %d bits, its root by a' % (64 * k))
        h.e('# Newton inverse square root.')
        xm = h.copy('square_root_of', [top] + ['0'] * (kw - 1))
        sq = h.mul_trunc(xm, xm)
        h.e('# a^2 = square 2^-%d 2^(2 first_exponent), first_exponent <= 0' % (64 * kw))
        h.e('square_shift: InverseShift = 0')
        h.e('if %s <= 0 and %s >= -1100 square_shift = 0 - 2 * %s end if' % (first_exponent, first_exponent, first_exponent))
        shift_words(h, sq, 'square_shift', 'InverseShift')
        w = h.sub(['0'] * kw, sq)
        wl = h.fresh('w_lead')
        h.e('# 1 - a^2 >= 2^-53: its top word is not zero')
        h.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (wl, w[0]))
        h.e('if %s > 63 panic "Math: 1 - a ** 2 has a zero top word" end if' % wl)
        half = h.fresh_sh('half_lead')
        odd = h.fresh_sh('odd_lead')
        h.e('%s: WordShift = WordShift(Math.quotient(%s, 2))' % (half, wl))
        h.e('even_shift: WordShift = 2 * %s' % half)
        h.e('%s: WordShift = %s - even_shift' % (odd, wl))
        om = h.copy('omega', w)
        h.e('if even_shift > 0')
        h.ind += 1
        # the top word shifted by its leading zeros loses no bit; shifted
        # back by one when their count is odd (that bit is zero); the lower
        # words as shift_left_var shifts them
        top_expr = 'Bits.shift_right(Bits.shift_left(%s, %s), %s)' % (om[0], wl, odd)
        if len(om) > 1:
            h.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 64 - even_shift))' % (om[0], top_expr, om[1]))
        else:
            h.e('%s = %s' % (om[0], top_expr))
        for i in range(1, len(om)):
            up = shl_low(om[i], 'even_shift', h)
            if i + 1 < len(om):
                h.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 64 - even_shift))' % (om[i], up, om[i + 1]))
            else:
                h.e('%s = %s' % (om[i], up))
        h.ind -= 1
        h.e('end if')
        tau = inverse_sqrt(h, om, k)
        q = h.mul_trunc(om, tau)
        h.e('root_lead: WordShift = 0')
        qn = h.copy('root', q)
        h.normalise(qn, 'root_lead')
        h.e('root_exponent: InverseExponent = 1 - root_lead - Math.quotient(even_shift, 2)')
        return qn + ['root_exponent']
    return FNS.define('inverse_root_%d' % k, [('top', 'Word64'), ('first_exponent', 'InverseExponent')],
                      ['Word64'] * k + ['InverseExponent'], build,
                      'sqrt(1 - a^2) for a = top 2^-64 2^first_exponent < 1, as %d words and an exponent.' % k)


def setup_function(k):
    first, sec = operand_functions()
    root = root_function(k)
    kind_t = 'InverseKind'

    def build(h, magnitude, other, kind):
        FNS.call(h, first, [magnitude], lhs=['first_top: Word64', 'first_exponent: InverseExponent'])
        nm = h.decl_words('numerator', k)
        dm = h.decl_words('denominator', k)
        h.e('numerator_exponent: InverseExponent = first_exponent')
        h.e('denominator_exponent: InverseExponent = 1')
        h.e('%s = first_top' % nm[0])
        h.e('%s = 0x8000_0000_0000_0000' % dm[0])
        h.e('if %s == InverseKind.Atan2' % kind)
        h.ind += 1
        FNS.call(h, sec, [other], lhs=['second_top: Word64', 'second_exponent: InverseExponent'])
        h.e('%s = second_top' % dm[0])
        h.e('denominator_exponent = second_exponent')
        h.ind -= 1
        h.e('end if')
        h.e('if %s == InverseKind.Asin or %s == InverseKind.Acos' % (kind, kind))
        h.ind += 1
        qn = FNS.call(h, root, ['first_top', 'first_exponent'],
                      lhs=['%s: Word64' % h.fresh('root') for _ in range(k)] + ['root_exponent: InverseExponent'])
        qn = qn[:k]
        h.e('if %s == InverseKind.Asin' % kind)
        h.ind += 1
        h.assign(dm, qn)
        h.e('denominator_exponent = root_exponent')
        h.ind -= 1
        h.e('else')
        h.ind += 1
        h.e('denominator_exponent = first_exponent')
        h.e('%s = first_top' % dm[0])
        for w_ in dm[1:]:
            h.e('%s = 0' % w_)
        h.assign(nm, qn)
        h.e('numerator_exponent = root_exponent')
        h.ind -= 1
        h.e('end if')
        h.ind -= 1
        h.e('end if')
        return nm + dm + ['numerator_exponent', 'denominator_exponent']
    return FNS.define('inverse_setup_%d' % k,
                      [('magnitude', 'Real64'), ('other', 'Real64'), ('kind', kind_t)],
                      ['Word64'] * (2 * k) + ['InverseExponent', 'InverseExponent'], build,
                      'The numerator and denominator of atan(n/d) as %d-word mantissas with exponents:\n'
                      'atan: |x| / 1; atan2: |y| / |x|; asin: |x| / sqrt(1 - x^2); acos: sqrt(1 - x^2) / x.' % k,
                      require='magnitude >= 5.0e-324')


def order_function(k):
    def build(h, *p):
        nm, dm = list(p[:k]), list(p[k:2 * k])
        ne, de = p[2 * k], p[2 * k + 1]
        h.e('# n <= d, else atan(n/d) = pi/2 - atan(d/n)')
        h.e('swapped: Boolean = %s > %s or (%s == %s and %s)' % (ne, de, ne, de, h.less(dm, nm)))
        h.e('if swapped')
        h.ind += 1
        h.e('return %s, TRUE' % ', '.join(dm + nm + [de, ne]))
        h.ind -= 1
        h.e('end if')
        h.e('return %s, FALSE' % ', '.join(nm + dm + [ne, de]))
        return None
    return FNS.define('inverse_order_%d' % k,
                      wparams('numer', k) + wparams('denom', k) + [('nexp', 'InverseExponent'), ('dexp', 'InverseExponent')],
                      ['Word64'] * (2 * k) + ['InverseExponent', 'InverseExponent', 'Boolean'], build,
                      'n and d ordered so that n <= d (swapped otherwise), and whether they were swapped.')


# ── the table index ───────────────────────────────────────────────────

def estimate_function():
    def build(h, numer, denom, gap):
        h.e('# j = floor(64 n/d): a binary64 estimate, corrected exactly')
        h.e('table_index: InverseTableIndex = 0')
        h.e('if %s < 8' % gap)
        h.ind += 1
        h.e('numerator_seed: Real64 = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % numer)
        h.e('denominator_seed: Real64 = bits_to_f64(Bits.bit_or(Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF), 0x3FE0_0000_0000_0000))' % denom)
        h.e('if numerator_seed < 0.5 numerator_seed = 0.5 end if')
        h.e('if numerator_seed > ONE_BELOW numerator_seed = ONE_BELOW end if')
        h.e('if denominator_seed < 0.5 denominator_seed = 0.5 end if')
        h.e('if denominator_seed > ONE_BELOW denominator_seed = ONE_BELOW end if')
        h.e('# 2^-gap, gap in 0..7 (the narrowing states it)')
        h.e('gap_scale: Real64 = power_of_two(ScaleExponent(0 - %s))' % gap)
        h.e('if gap_scale > 1.0 gap_scale = 1.0 end if')
        h.e('index_seed: Real64 = (numerator_seed / denominator_seed) * 64.0 * gap_scale + 6755399441055744.0')
        h.e('index_bits: Word64 = f64_to_bits(index_seed)')
        h.e('if index_bits < 0x4338_0000_0000_0000 index_bits = 0x4338_0000_0000_0000 end if')
        h.e('if index_bits > 0x4338_0000_0000_0040 index_bits = 0x4338_0000_0000_0040 end if')
        h.e('table_index = index_bits - 0x4338_0000_0000_0000')
        h.ind -= 1
        h.e('end if')
        return ['table_index']
    return FNS.define('inverse_estimate', [('numer', 'Word64'), ('denom', 'Word64'), ('gap', 'InverseGap')],
                      ['InverseTableIndex'], build,
                      'The binary64 estimate of j = floor(64 n/d) from the top words of n and d (n <= d,\n'
                      'n/d 2^-gap): 0 when gap >= 8; within one of the exact index.')


def residual_function(k):
    est = estimate_function()

    def build(h, *p):
        nm, dm = list(p[:k]), list(p[k:2 * k])
        gap, estimate = p[2 * k], p[2 * k + 1]
        h.e('table_index: InverseTableIndex = %s' % estimate)
        n1 = h.copy('aligned', nm)
        h.e('if %s > 0' % gap)
        h.ind += 1
        h.e('gap_shift: WordShift = 7')
        h.e('if %s <= 7 gap_shift = WordShift(%s) end if' % (gap, gap))
        h.shift_right_var(n1, 'gap_shift')
        h.ind -= 1
        h.e('end if')
        h.e('# 64 n - j d in %d words, exact' % (k + 1))
        six = shift_left_into_call(h, n1)
        jw = h.fresh('index_word')
        h.e('%s: Word64 = Word64(table_index)' % jw)
        jd = h.mul_small(dm, jw)
        num = ['excess%d' % (i + 1) for i in range(k + 1)]
        br = 'borrow'
        h.wide_call('subtract', k + 1, six + jd, ['%s: Word64' % n for n in num] + ['%s: CarryBit' % br])
        dpad = ['0'] + dm
        h.e('if %s == 1' % br)
        h.ind += 1
        h.e('if table_index > 0 table_index = table_index - 1 end if')
        h.add_into(num, dpad, num)
        h.ind -= 1
        h.e('end if')
        h.e('if %s == 0 and not %s' % (br, h.less(num, dpad)))
        h.ind += 1
        h.e('if table_index < 64 table_index = table_index + 1 end if')
        h.sub(num, dpad, dst=num)
        h.ind -= 1
        h.e('end if')
        return ['table_index'] + n1 + num
    return FNS.define('inverse_residual_%d' % k,
                      wparams('numer', k) + wparams('denom', k) + [('gap', 'InverseGap'), ('estimate', 'InverseTableIndex')],
                      ['InverseTableIndex'] + ['Word64'] * (k + k + 1), build,
                      'The exact j = floor(64 n/d) (the estimate corrected by one), n aligned to d (n >> gap, k words)\n'
                      'and the remainder 64 n - j d in %d words.' % (k + 1))


def shift_left_into_call(h, a):
    return times_64(h, a)


# ── the two arms and the placement ────────────────────────────────────

def round_small_function(k, decide):
    def build(h, *p):
        av, half_scale, negative = list(p[:k]), p[k], p[k + 1]
        h.e('relative_lead: WordShift = 0')
        mm = h.copy('relative', av)
        h.normalise(mm, 'relative_lead')
        h.e('relative_scale: InverseScale = 0')
        h.e('relative_scale = 0 - %s - relative_lead' % half_scale)
        h.round_return(mm, 'relative_scale', A.EPS_REL if decide else None, negative, 'UNDECIDED', subnormal=True)
        return None
    return FNS.define('inverse_round_small_%d' % k,
                      wparams('angle', k) + [('half_scale', 'InverseHalfScale'), ('negative', 'Boolean')],
                      ['Real64'], build,
                      'The binary64 nearest (or UNDECIDED) to angle 2^-half_scale, angle a %d-word fixed point\n'
                      'number, rounded relative to its own size (subnormal results included).' % k)


def small_function(k):
    def build(h, *p):
        nm, dm = list(p[:k]), list(p[k:2 * k])
        gap = p[2 * k]
        h.e('# n/d < 1/64: atan(n/d) = rho (1 - z P(z)) 2^-h, n/d = rho 2^-h')
        y = reciprocal(h, dm, k)
        q2 = h.mul_trunc(nm, y)
        rho = h.copy('rho', q2)
        h.e('rho_lead: WordShift = 0')
        h.normalise(rho, 'rho_lead')
        h.e('# n/d < 2^-6, so h >= 6 (the narrowing changes no value)')
        h.e('half_scale: InverseHalfScale = 6')
        h.e('if %s + rho_lead >= 7 half_scale = %s + rho_lead - 1 end if' % (gap, gap))
        z = h.mul_trunc(rho, rho)
        zs = h.copy('z', z)
        h.e('double_scale: InverseShift = 2 * half_scale')
        shift_words(h, zs, 'double_scale', 'InverseShift')
        acc = horner(h, zs, k)
        zp = h.mul_trunc(zs, acc)
        t = h.mul_trunc(rho, zp)
        av = h.sub(rho, t)
        return av + ['half_scale']
    return FNS.define('inverse_small_%d' % k, wparams('numer', k) + wparams('denom', k) + [('gap', 'InverseGap')],
                      ['Word64'] * k + ['InverseHalfScale'], build,
                      'atan(n/d) for n/d < 1/64: rho (1 - z P(z)) with n/d = rho 2^-half_scale, as a\n'
                      '%d-word number (still to be shifted right by half_scale) and half_scale.' % k)


def den_function(k):
    def build(h, *p):
        den = list(p)
        dl = h.fresh('den_lead')
        h.e('# 64 d + j n in [32, 128): its top word has 57 or 58 leading zeros')
        h.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (dl, den[0]))
        h.e('den_shift: InverseDenShift = 6')
        h.e('if %s == 57 den_shift = 7 end if' % dl)
        dn = []
        for i in range(k):
            nmx = h.fresh('den_norm')
            h.e('%s: Word64 = Bits.bit_or(%s, Bits.shift_right(%s, den_shift))'
                % (nmx, shl_low(den[i], '64 - den_shift', h), den[i + 1]))
            dn.append(nmx)
        return dn + ['den_shift']
    return FNS.define('inverse_den_%d' % k, wparams('den', k + 1), ['Word64'] * k + ['InverseDenShift'], build,
                      '64 d + j n (%d words, in [32, 128)) normalised to [1/2, 1) as %d words, and the shift.' % (k + 1, k))


def table_function(k):
    den = den_function(k)

    def build(h, *p):
        dm = list(p[:k])
        n1 = list(p[k:2 * k])
        num = list(p[2 * k:3 * k + 1])
        table_index = p[3 * k + 1]
        h.e('# delta = (64 n - j d) / (64 d + j n) in [0, 1/64)')
        dsix = times_64(h, dm)
        h.e('index_value: Word64 = Word64(%s)' % table_index)
        jn = h.mul_small(n1, 'index_value')
        dn_ = h.add_free(dsix, jn)
        dn, ds_ = FNS.call(h, den, dn_, lhs=['%s: Word64' % h.fresh('den_norm') for _ in range(k)] + ['den_shift: InverseDenShift'])[:k], 'den_shift'
        y = reciprocal(h, dn, k)
        dq = h.mul_trunc(num[1:], y)
        h.e('delta_shift: WordShift = den_shift - 1')
        delta = dq
        h.shift_right_var(delta, 'delta_shift')
        z = h.mul_trunc(delta, delta)
        acc = horner(h, z, k)
        zp = h.mul_trunc(z, acc)
        dz = h.mul_trunc(delta, zp)
        tv = h.lookup('atan_c', 'atan_table', table_index, k)
        s1 = h.add_free(tv, delta)
        return h.sub(s1, dz)
    return FNS.define('inverse_table_%d' % k,
                      wparams('denom', k) + wparams('aligned', k) + wparams('excess', k + 1) + [('index', 'InverseTableIndex')],
                      ['Word64'] * k, build,
                      'atan(j/64) + atan(delta) for j >= 1, delta = (64 n - j d) / (64 d + j n) in [0, 1/64),\n'
                      'in %d-word absolute fixed point.' % k)


def place_function(k):
    def build(h, *p):
        sabs = list(p[:k])
        swapped, x_negative = p[k], p[k + 1]
        h.e('# B + s angle: 0 + angle, pi/2 - angle, pi - angle, pi/2 + angle')
        v = h.decl_words('placed', k + 1)
        pio2 = W.top(A.PIO2_W, W.MASTER_K, k)
        pi = W.top(A.PI_W, W.MASTER_K, k)
        pio2w = words_of(pio2, k + 1)
        piw = words_of(pi, k + 1)
        pad = ['0'] + sabs
        h.e('if %s and (not %s)' % (swapped, x_negative))
        h.ind += 1
        h.sub([hexw(w_) for w_ in pio2w], pad, dst=v)
        h.ind -= 1
        h.e('elsif %s and %s' % (swapped, x_negative))
        h.ind += 1
        h.add_into([hexw(w_) for w_ in pio2w], pad, v)
        h.ind -= 1
        h.e('elsif %s' % x_negative)
        h.ind += 1
        h.sub([hexw(w_) for w_ in piw], pad, dst=v)
        h.ind -= 1
        h.e('else')
        h.ind += 1
        h.assign(v, pad)
        h.ind -= 1
        h.e('end if')
        return v
    return FNS.define('inverse_place_%d' % k, wparams('angle', k) + [('swapped', 'Boolean'), ('x_negative', 'Boolean')],
                      ['Word64'] * (k + 1), build,
                      'B + s angle in %d words: angle, pi/2 - angle, pi - angle or pi/2 + angle.' % (k + 1))


def finish_function(k, decide):
    def build(h, *p):
        v = list(p[:k + 1])
        negative = p[k + 1]
        res = h.decl_words('result', k)
        h.e('placed_scale: InverseScale = 0')
        h.e('if %s > 0' % v[0])
        h.ind += 1
        h.e('# 1 <= value < 4: shift right 1 or 2')
        h.e('placed_shift: WordShift = 1')
        h.e('if %s >= 2 placed_shift = 2 end if' % v[0])
        for i in range(k):
            h.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, placed_shift))'
                % (res[i], shl_low(v[i], '64 - placed_shift', h), v[i + 1]))
        h.e('placed_scale = InverseScale(placed_shift)')
        h.ind -= 1
        h.e('else')
        h.ind += 1
        h.e('# value >= atan(1/64) > 2^-6.1: at most 6 leading zeros')
        h.assign(res, v[1:])
        h.e('placed_lead: WordShift = 0')
        h.normalise(res, 'placed_lead')
        h.e('placed_scale = 0 - placed_lead')
        h.ind -= 1
        h.e('end if')
        h.round_return(res, 'placed_scale', A.EPS_ABS if decide else None, negative, 'UNDECIDED')
        return None
    return FNS.define('inverse_finish_%d' % k, wparams('placed', k + 1) + [('negative', 'Boolean')], ['Real64'], build,
                      'The binary64 nearest (or UNDECIDED) to the %d-word value B + s angle.' % (k + 1))


def kernel(g, k, decide):
    u = 64 * k
    name = 'inverse_trig_kernel_%d' % k
    g.cost_begin()
    setup = setup_function(k)
    order = order_function(k)
    est = estimate_function()
    residual = residual_function(k)
    small = small_function(k)
    round_small = round_small_function(k, decide)
    table = table_function(k)
    place = place_function(k)
    finish = finish_function(k, decide)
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
    # the numerator n and denominator d of atan(n/d), n <= d
    g.e('# the numerator and denominator of atan(n/d)')
    nd = FNS.call(g, setup, ['magnitude', 'other', 'kind'],
                  lhs=['%s: Word64' % w for w in words('numerator_', k)] + ['%s: Word64' % w for w in words('denominator_', k)] +
                      ['numerator_exponent: InverseExponent', 'denominator_exponent: InverseExponent'])
    nm, dm = nd[:k], nd[k:2 * k]
    sqrt_cost = sum(v for kk, v in FNS.cost(root_function(k)).items() if kk in g.PRIMS)
    FNS.call(g, order, nm + dm + ['numerator_exponent', 'denominator_exponent'],
             lhs=nm + dm + ['numerator_exponent', 'denominator_exponent', 'swapped: Boolean'])
    g.e('gap: InverseGap = 0')
    g.e('if denominator_exponent >= numerator_exponent gap = denominator_exponent - numerator_exponent end if')
    FNS.call(g, est, [nm[0], dm[0], 'gap'], lhs=['estimate: InverseTableIndex'])
    r = FNS.call(g, residual, nm + dm + ['gap', 'estimate'],
                 lhs=['table_index: InverseTableIndex'] + ['%s: Word64' % w for w in words('aligned_', k)] +
                     ['%s: Word64' % w for w in words('excess_', k + 1)])
    n1, num = r[1:k + 1], r[k + 1:]
    sabs = g.decl_words('angle', k)
    g.e('if table_index == 0')
    g.arms_begin()
    g.ind += 1
    av = FNS.call(g, small, nm + dm + ['gap'], lhs=['%s: Word64' % w for w in words('small_', k)] + ['half_scale: InverseHalfScale'])
    g.e('if (not swapped) and (not x_negative)')
    g.ind += 1
    g.e('return %s(%s)' % (round_small, ', '.join(av[:k] + ['half_scale', 'result_negative'])))
    c, m = g.cstack[-1]
    for key, v in FNS.cost(round_small).items():
        c[key] = c.get(key, 0) + v * m
    g.ind -= 1
    g.e('end if')
    shift_words(g, av[:k], 'half_scale', 'InverseHalfScale')
    g.assign(sabs, av[:k])
    g.ind -= 1
    g.e('else')
    g.arm_next()
    g.ind += 1
    FNS.call(g, table, dm + n1 + num + ['table_index'], lhs=sabs)
    g.ind -= 1
    g.arms_end()
    g.e('end if')
    v = FNS.call(g, place, sabs + ['swapped', 'x_negative'], lhs=['%s: Word64' % w for w in words('placed_', k + 1)])
    g.e('return %s(%s)' % (finish, ', '.join(v + ['result_negative'])))
    c, m = g.cstack[-1]
    for key, val in FNS.cost(finish).items():
        c[key] = c.get(key, 0) + val * m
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


def dd_stage(name, params, rets, text, comment, require=None):
    """A stage of the double-double tier: `text` is its body, indented relative."""
    lo = lit(DD.TWO_M400)
    hi = lit(DD.TWO_P400)
    body = text.replace('{LO}', lo).replace('{HI}', hi)

    def build(h, *p):
        emit_block(h, body)
        return None
    return FNS.define(name, params, rets, build, comment, require=require)


FAIL4 = 'return 0.0, 0.0, FALSE, FALSE'


def kernel_dd(g):
    """inverse_trig_kernel_0: the double-double tier (atan_dd.py, #1680), as
    stages: operands, the root of asin and acos, the quotient, the reduction,
    the angle and the placement with its Ziv test. A stage that cannot decide
    returns ok = FALSE and the kernel returns UNDECIDED."""
    operands = dd_stage('inverse_dd_operands',
                        [('magnitude', 'Real64'), ('other', 'Real64'), ('kind', 'InverseKind')],
                        ['Real64', 'Real64', 'Boolean', 'Boolean'], """
numerator_high: Real64 = magnitude
denominator_high: Real64 = 1.0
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
        if second_field < 1 or second_field > 2046 FAIL4 end if
        scale: Real64 = bits_to_f64(Word64(2047 - second_field) * 0x0010_0000_0000_0000)
        if scale < 1.0e-308 or scale > 1.0e308 FAIL4 end if
        # second_value * scale: the significand of second_value with the exponent field 1024, in [2, 4)
        second_value = bits_to_f64(Bits.bit_or(Bits.bit_and(second_bits, 0x000F_FFFF_FFFF_FFFF), 0x4000_0000_0000_0000))
        if second_value < 2.0 or second_value > 4.0 FAIL4 end if
        # magnitude * scale, with the operand ranges that keep the product finite
        if magnitude <= 1.0
            numerator_high = magnitude * scale
        elsif scale <= 1.0
            numerator_high = magnitude * scale
        else
            if magnitude > {HI} or scale > {HI} FAIL4 end if
            numerator_high = magnitude * scale
        end if
        if numerator_high < {LO} or numerator_high > {HI} FAIL4 end if
    end if
    denominator_high = second_value
else
    if magnitude < {LO} or magnitude > {HI} FAIL4 end if
end if
return numerator_high, denominator_high, x_negative, TRUE
""".replace('FAIL4', FAIL4),
                        'The scaled operands of atan(n/d) in the double-double tier: n = |y|, d = |x| for atan2\n'
                        '(both scaled by one power of two when either is outside 2^-400..2^400), n = |x|, d = 1\n'
                        'otherwise; x_negative for atan2; ok = FALSE when an operand is out of range.',
                        require='magnitude >= 5.0e-324')
    root = dd_stage('inverse_dd_root', [('magnitude', 'Real64')], ['Real64', 'Real64', 'Boolean'], """
# sqrt(1 - a^2), |a| < 1: 1 - a^2 as an exact double-double
# (w_high, w_low), its root by the correction (residual by fma) of
# the binary64 root.
if magnitude >= 1.0 return 0.0, 0.0, FALSE end if
square: Real64 = magnitude * magnitude
square_error: Real64 = llvm_fma(magnitude, magnitude, 0.0 - square)
one_less: Real64 = 1.0 - square
one_less_error: Real64 = (1.0 - one_less) - square
small_sum: Real64 = one_less_error - square_error
# |small_sum| <= 2^-52: the two rounding errors of the products above
if small_sum < -1.0e-15 or small_sum > 1.0e-15 return 0.0, 0.0, FALSE end if
w_high: Real64 = one_less + small_sum
w_low: Real64 = small_sum - (w_high - one_less)
# 1 - a^2 >= 2^-53 for |a| < 1 (so w_high > 0); the guard states it
if w_high < 0.0 return 0.0, 0.0, FALSE end if
root: Real64 = llvm_sqrt(w_high)
if root < 1.0e-30 or root > 2.0 return 0.0, 0.0, FALSE end if
root_fma: Real64 = llvm_fma(0.0 - root, root, w_high)
# |w_high - root^2| is below 2^-51 (one rounding of the root)
if root_fma < -1.0e-10 or root_fma > 1.0e-10 return 0.0, 0.0, FALSE end if
root_residual: Real64 = root_fma + w_low
root_low: Real64 = root_residual / (root + root)
return root, root_low, TRUE
""", 'sqrt(1 - a^2) as a double-double (high, low) for 0 < a < 1; ok = FALSE when a check of the\n'
     'derivation fails.', require='magnitude >= 5.0e-324')
    quotient = dd_stage('inverse_dd_quotient',
                        [('top_high', 'Real64'), ('top_low', 'Real64'), ('bottom_high', 'Real64'), ('bottom_low', 'Real64')],
                        ['Real64', 'Real64', 'Boolean', 'Boolean'], """
# the operands lie in 2^-400..2^400 (the operand stage states it; restated for the proof)
if top_high < {LO} or top_high > {HI} or bottom_high < {LO} or bottom_high > {HI} return 0.0, 0.0, FALSE, FALSE end if
numerator_high: Real64 = top_high
numerator_low: Real64 = top_low
denominator_high: Real64 = bottom_high
denominator_low: Real64 = bottom_low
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
if denominator_high < {LO} return 0.0, 0.0, FALSE, FALSE end if
if numerator_high > {HI} return 0.0, 0.0, FALSE, FALSE end if
# the low parts are below one unit in the last place of the high parts
if numerator_low < -1.0e130 or numerator_low > 1.0e130 return 0.0, 0.0, FALSE, FALSE end if
if denominator_low < -1.0e130 or denominator_low > 1.0e130 return 0.0, 0.0, FALSE, FALSE end if
# t = n/d as (quotient_high, quotient_low)
quotient_high: Real64 = numerator_high / denominator_high
if quotient_high < 0.0 or quotient_high > 2.0 return 0.0, 0.0, FALSE, FALSE end if
quotient_inverse: Real64 = 1.0 / denominator_high
residual: Real64 = llvm_fma(0.0 - quotient_high, denominator_high, numerator_high)
if residual < -1.0e130 or residual > 1.0e130 return 0.0, 0.0, FALSE, FALSE end if
residual = residual + numerator_low
residual = llvm_fma(0.0 - quotient_high, denominator_low, residual)
if residual < -1.0e130 or residual > 1.0e130 return 0.0, 0.0, FALSE, FALSE end if
quotient_low: Real64 = residual * quotient_inverse
if quotient_low < -1.0e-10 or quotient_low > 1.0e-10 return 0.0, 0.0, FALSE, FALSE end if
return quotient_high, quotient_low, swapped, TRUE
""", 'The quotient t = n/d of the double-double tier as (high, low), n <= d after a swap (swapped);\n'
     'ok = FALSE when a range check of the derivation fails.')
    reduce_ = dd_stage('inverse_dd_reduce',
                       [('quotient_high', 'Real64'), ('quotient_low', 'Real64')],
                       ['InverseTableIndex', 'Real64', 'Real64', 'Boolean'], """
if quotient_high < 0.0 or quotient_high > 2.0 return 0, 0.0, 0.0, FALSE end if
if quotient_low < -1.0e-10 or quotient_low > 1.0e-10 return 0, 0.0, 0.0, FALSE end if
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
if product_error < -1.0e-10 or product_error > 1.0e-10 return 0, 0.0, 0.0, FALSE end if
denominator_reduced: Real64 = 1.0 + product
denominator_error: Real64 = product - (denominator_reduced - 1.0)
denominator_tail: Real64 = denominator_error + (product_error + quotient_low * center)
if denominator_reduced < 1.0 return 0, 0.0, 0.0, FALSE end if
reduced_high: Real64 = numerator_reduced / denominator_reduced
reduced_inverse: Real64 = 1.0 / denominator_reduced
reduced_residual: Real64 = llvm_fma(0.0 - reduced_high, denominator_reduced, numerator_reduced)
if reduced_residual < -1.0e-10 or reduced_residual > 1.0e-10 return 0, 0.0, 0.0, FALSE end if
reduced_residual = reduced_residual + quotient_low
reduced_residual = llvm_fma(0.0 - reduced_high, denominator_tail, reduced_residual)
if reduced_residual < -1.0e-10 or reduced_residual > 1.0e-10 return 0, 0.0, 0.0, FALSE end if
reduced_low: Real64 = reduced_residual * reduced_inverse
return table_index, reduced_high, reduced_low, TRUE
""", 'The table index j = the integer nearest 64 t and u = (t - c) / (1 + t c), c = j/64, as (high, low);\n'
     'ok = FALSE when a range check of the derivation fails.')
    angle = dd_stage('inverse_dd_angle',
                     [('reduced_high', 'Real64'), ('reduced_low', 'Real64'), ('table_index', 'InverseTableIndex')],
                     ['Real64', 'Real64', 'Boolean'], """
# |u| < 2^-6 and |u_low| < 2^-33 (the reduction states it; restated for the proof)
if reduced_high < -1.0 or reduced_high > 1.0 return 0.0, 0.0, FALSE end if
if reduced_low < -1.0e-10 or reduced_low > 1.0e-10 return 0.0, 0.0, FALSE end if
# atan u = u - T, T = u^3 (1/3 - u^2 (1/5 - u^2 (1/7 - u^2/9)))
u_square: Real64 = reduced_high * reduced_high
u_cube: Real64 = reduced_high * u_square
series_a: Real64 = llvm_fma(0.0 - u_square, 0.1111111111111111, 0.14285714285714285)
if series_a < -10.0 or series_a > 10.0 return 0.0, 0.0, FALSE end if
series_b: Real64 = llvm_fma(0.0 - u_square, series_a, 0.2)
if series_b < -10.0 or series_b > 10.0 return 0.0, 0.0, FALSE end if
series_c: Real64 = llvm_fma(0.0 - u_square, series_b, 0.3333333333333333)
if series_c < -10.0 or series_c > 10.0 return 0.0, 0.0, FALSE end if
tail: Real64 = u_cube * series_c
# atan(c) + u - T, each Fast2Sum step with the larger term first
table_high: Real64 = atan_dd_high(table_index)
table_low: Real64 = atan_dd_low(table_index)
if table_high < -4.0 or table_high > 4.0 return 0.0, 0.0, FALSE end if
if table_low < -1.0e-10 or table_low > 1.0e-10 return 0.0, 0.0, FALSE end if
sum_high: Real64 = table_high + reduced_high
sum_error: Real64 = reduced_high - (sum_high - table_high)
angle_high: Real64 = sum_high - tail
angle_error: Real64 = (0.0 - tail) - (angle_high - sum_high)
reduced_corrected: Real64 = llvm_fma(0.0 - u_square, reduced_low, reduced_low)
if reduced_corrected < -10.0 or reduced_corrected > 10.0 return 0.0, 0.0, FALSE end if
angle_low: Real64 = (sum_error + angle_error) + (table_low + reduced_corrected)
return angle_high, angle_low, TRUE
""", 'atan(c) + atan(u) as a double-double (high, low): the table value at c = j/64 and u - T, T the\n'
     'series of atan u; ok = FALSE when a range check of the derivation fails.')
    place = dd_stage('inverse_dd_place',
                     [('angle_high', 'Real64'), ('angle_low', 'Real64'), ('swapped', 'Boolean'),
                      ('x_negative', 'Boolean'), ('result_negative', 'Boolean')],
                     ['Real64'], """
# 0 < angle < pi/4 + 2^-6 (the angle stage states it; restated for the proof)
if angle_high < -16.0 or angle_high > 16.0 return UNDECIDED end if
if angle_low < -1.0e-3 or angle_low > 1.0e-3 return UNDECIDED end if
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
""", 'B + s atan(t) as a double-double, rounded: the nearest binary64, or UNDECIDED when the Ziv test\n'
     'cannot decide it.')
    g.e('# atan(x), atan2(y, x), asin(x) or acos(x), double-double evaluation on')
    g.e('# binary64 operations and fma (atan_dd.py, finding #1680), for magnitude =')
    g.e('# |x| (|y| for atan2) > 0 of the sign `negative` and other = x for atan2')
    g.e('# (asin, acos: magnitude < 1): the nearest binary64, or UNDECIDED when the')
    g.e('# Ziv test cannot decide it or an operand is outside 2^-400..2^400.')
    text = """
function inverse_trig_kernel_0(magnitude: Real64, negative: Boolean, other: Real64, kind: InverseKind) return Real64
    require magnitude >= 5.0e-324
    ensure none
is
    result_negative: Boolean = negative
    if kind == InverseKind.Acos result_negative = FALSE end if
    numerator_high: Real64 = 0.0
    denominator_high: Real64 = 0.0
    x_negative: Boolean = FALSE
    ok: Boolean = FALSE
    numerator_high, denominator_high, x_negative, ok = inverse_dd_operands(magnitude, other, kind)
    if not ok return UNDECIDED end if
    numerator_low: Real64 = 0.0
    denominator_low: Real64 = 0.0
    if kind == InverseKind.Asin or kind == InverseKind.Acos
        root_high: Real64 = 0.0
        root_low: Real64 = 0.0
        root_high, root_low, ok = inverse_dd_root(magnitude)
        if not ok return UNDECIDED end if
        if kind == InverseKind.Asin
            denominator_high = root_high
            denominator_low = root_low
        else
            numerator_high = root_high
            numerator_low = root_low
            denominator_high = magnitude
            x_negative = negative
        end if
    end if
    quotient_high: Real64 = 0.0
    quotient_low: Real64 = 0.0
    swapped: Boolean = FALSE
    quotient_high, quotient_low, swapped, ok = inverse_dd_quotient(numerator_high, numerator_low, denominator_high, denominator_low)
    if not ok return UNDECIDED end if
    table_index: InverseTableIndex = 0
    reduced_high: Real64 = 0.0
    reduced_low: Real64 = 0.0
    table_index, reduced_high, reduced_low, ok = inverse_dd_reduce(quotient_high, quotient_low)
    if not ok return UNDECIDED end if
    angle_high: Real64 = 0.0
    angle_low: Real64 = 0.0
    angle_high, angle_low, ok = inverse_dd_angle(reduced_high, reduced_low, table_index)
    if not ok return UNDECIDED end if
    return inverse_dd_place(angle_high, angle_low, swapped, x_negative, result_negative)
end inverse_trig_kernel_0
"""
    g.ind = 1
    emit_block(g, text)
    g.blank()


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
    # The shift that normalises 64 d + j n (6 or 7 bits).
    type InverseDenShift   is 6..7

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
    FNS.emit(out)
    g.ind = 0
    g.e('end Math')
    print('\n'.join(out))
    for k, (wide, other, c, sq) in COSTS.items():
        print('inverse_trig_kernel_%d: %d wide-word primitives (%d of them the square root), %d shifts/bitwise %r'
              % (k, wide, sq, other, c), file=sys.stderr)


if __name__ == '__main__':
    main()
