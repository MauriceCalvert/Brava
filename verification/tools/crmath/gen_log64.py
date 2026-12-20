# Generates standard_source/Math/log_kernels.brava from the bit-exact
# model log64.py (same constants, same operations): the correctly rounded
# binary64 ln, log2 and log10 of finding #952. Regenerate, do not edit:
#   python verification/tools/crmath/gen_log64.py > standard_source/Math/log_kernels.brava
import sys
import wide64 as W
import log64 as L
from wordgen64 import G2, hexw, words_of
from gen_trig64 import shl_low

COSTS = {}


def series(g, ua, k, nt, alternating):
    """u A(u) (alternating) or u B(u): Horner over 1/n."""
    acc = [g.fresh('log_acc') for _ in range(k)]
    for i, a in enumerate(acc):
        g.e('%s: Word64 = log_coefficient_%d(%d)' % (a, i + 1, nt))
    g.e('for term in 2..%d step -1' % (nt - 1))
    g.loop_begin(nt - 2)
    g.ind += 1
    p = g.mul_trunc(ua, acc)
    cw = g.lookup('cw', 'log_coefficient', 'term', k)
    if alternating:
        g.sub(cw, p, dst=acc)
    else:
        g.assign(acc, g.add_free(cw, p))
    g.ind -= 1
    g.loop_end()
    g.e('end for')
    return g.mul_trunc(ua, acc)


def kernel(g, k, decide):
    u = 64 * k
    name = 'log_kernel_%d' % k
    g.cost_begin()
    g.e('# ln, log2 or log10 of x > 0, %d-bit evaluation (K = %d words): the' % (u, k))
    if decide:
        g.e('# nearest binary64, or LOG_UNDECIDED when the Ziv test cannot decide it.')
    else:
        g.e('# nearest binary64 (the slow path rounds its value to nearest).')
    g.e('function %s(x: Real64, kind: LogKind) return Real64' % name)
    g.e('    require x > 0.0')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('bits: Word64 = f64_to_bits(x)')
    g.e('if bits == 0x3FF0_0000_0000_0000 return 0.0 end if')
    g.e('field: ExponentField = Math.remainder(Bits.shift_right(bits, 52), 2048)')
    g.e('fraction: Word64 = Bits.bit_and(bits, 0x000F_FFFF_FFFF_FFFF)')
    g.e('if bits > 0x3FEF_FE00_0000_0000 and bits < 0x3FF0_0100_0000_0000')
    g.arms_begin()
    g.ind += 1
    g.e('# Near 1: u = x - 1 or v = 1 - x, exact, below 2^-12; ln(1 + u) =')
    g.e('# u (1 - u A(u)), ln(1 - v) = -v (1 + v B(v)), relative to u or v.')
    g.e('near_negative: Boolean = bits < 0x3FF0_0000_0000_0000')
    ua = g.decl_words('near', k)
    g.e('if near_negative')
    g.e('    # x = (fraction + 2^52) 2^-53, v = (2^52 - fraction) 2^-53')
    g.e('    below_one: Word64 = 0x0010_0000_0000_0000 - fraction')
    g.e('    %s = Bits.shift_left(below_one, 11)' % ua[0])
    g.e('else')
    g.e('    %s = Bits.shift_left(fraction, 12)' % ua[0])
    g.e('end if')
    g.e('near_shift: ResultShift = 0')
    rho = g.copy('rho', ua)
    g.normalise(rho, 'near_shift')
    g.e('near_scale: LogScale = 0 - near_shift')
    mm = g.decl_words('near_result', k)
    g.e('if near_negative')
    g.arms_begin()
    g.ind += 1
    gb = series(g, ua, k, L.NT_NEAR[k], False)
    pr = g.mul_trunc(rho, gb)
    sm, cy = g.add(rho, pr)
    g.assign(mm, sm)
    g.e('if %s == 1' % cy)
    g.ind += 1
    g.e('# rho (1 + v B) >= 1: halve it')
    g.e('%s = Math.quotient(%s, 2) + 0x8000_0000_0000_0000' % (mm[0], sm[0]))
    for i in range(1, k):
        g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 1))' % (mm[i], shl_low(sm[i - 1], 63), sm[i]))
    g.e('near_scale = near_scale + 1')
    g.ind -= 1
    g.e('end if')
    g.ind -= 1
    g.e('else')
    g.arm_next()
    g.ind += 1
    ga = series(g, ua, k, L.NT_NEAR[k], True)
    zero = ['0'] * k
    w = g.sub(zero, ga)
    pr = g.mul_trunc(rho, w)
    g.assign(mm, pr)
    g.ind -= 1
    g.arms_end()
    g.e('end if')
    for kind in ('log2', 'log10'):
        c, ce = L.C2N[kind]
        g.e('if kind == LogKind.%s' % ('Log2' if kind == 'log2' else 'Log10'))
        g.ind += 1
        cn = g.const('scale_%s' % kind, W.top(c, W.MASTER_K, k), k)
        pr = g.mul_trunc(mm, cn)
        g.assign(mm, pr)
        g.e('near_scale = near_scale + %d' % ce)
        g.ind -= 1
        g.e('end if')
    g.e('near_lead: ResultShift = 0')
    g.normalise(mm, 'near_lead')
    g.e('near_scale = near_scale - near_lead')
    g.round_return(mm, 'near_scale', L.EPS_NEAR if decide else None, 'near_negative', 'LOG_UNDECIDED')
    g.ind -= 1
    g.arm_next()
    g.e('end if')
    g.e('# Elsewhere: x = m 2^e, m = mantissa 2^-52 in [1, 2) (a subnormal')
    g.e('# normalised by its leading-zero count, exactly).')
    g.e('mantissa: Word64 = Bits.bit_or(fraction, 0x0010_0000_0000_0000)')
    g.e('binary_exponent: LogExponent = field - 1023')
    g.e('if field == 0')
    g.ind += 1
    g.e('# x > 0: the fraction is not zero, so it has 12..63 leading zeros')
    g.e('sub_lead: Word64BitCount = Bits.leading_zeros(fraction)')
    g.e('if sub_lead < 12 or sub_lead > 63 panic "Math: a subnormal fraction is zero" end if')
    g.e('sub_shift: WordShift = sub_lead - 11')
    g.e('mantissa = Bits.shift_right(Bits.shift_left(fraction, sub_lead), 11)')
    g.e('binary_exponent = -1022 - sub_shift')
    g.ind -= 1
    g.e('end if')
    g.e('# m r1 = (1 + w1): r1 = R1 2^-10 by the top 6 fraction bits; then')
    g.e('# (1 + w1) r2 = 1 + w, r2 = R2 2^-16 by the next 12 bits: exact.')
    g.e('first_index: LogFirstIndex = Math.remainder(Bits.shift_right(mantissa, 46), 64)')
    g.e('first_high: Word64, first_product: Word64 = Bits.multiply_wide(mantissa, Word64(log_first_reciprocal(first_index)))')
    g.e('second_top: Word64 = Bits.shift_right(first_product, 50)')
    g.e('# m r1 is in [2^62, 2^62 (1 + 2^-5.9)): the narrowing changes no value')
    g.e('if second_top < 4096 second_top = 4096 end if')
    g.e('if second_top > %d second_top = %d end if' % (4096 + L.J2MAX, 4096 + L.J2MAX))
    g.e('second_index: LogSecondIndex = second_top - 4096')
    g.e('second_high: Word64, second_low: Word64 = Bits.multiply_wide(first_product, Word64(log_second_reciprocal(second_index)))')
    g.e('# (1 + w) 2^78 = second_high 2^64 + second_low, second_high in')
    g.e('# [2^14, 2^14 + 2^2.1): w 2^%d is that less 2^78, shifted left %d.' % (u, u - 78))
    g.e('second_excess: Word64 = 0')
    g.e('if second_high >= 16384 and second_high <= 16399 second_excess = second_high - 16384 end if')
    wv = g.decl_words('far', k)
    g.e('%s = Bits.bit_or(Bits.shift_left(second_excess, 50), Bits.shift_right(second_low, 14))' % wv[0])
    if k > 1:
        g.e('%s = %s' % (wv[1], shl_low('second_low', 50)))
    g.e('# ln m = T1 + T2 + w - w^2 A(w) in [0, ln 2)')
    t1 = g.lookup('first_term', 'log_first_term', 'first_index', k)
    t2 = g.lookup('second_term', 'log_second_term', 'second_index', k)
    ga = series(g, wv, k, L.NT_FAR[k], True)
    wg = g.mul_trunc(wv, ga)
    s1 = g.add_free(t1, t2)
    s2 = g.add_free(s1, wv)
    lnm = g.sub(s2, wg)
    lc = g.decl_words('scaled', k)
    g.assign(lc, lnm)
    g.e('if kind == LogKind.Log2')
    g.ind += 1
    c2 = g.const('log2_e_less_1', W.top(L.C2W['log2'], W.MASTER_K, k), k)
    pr = g.mul_trunc(lnm, c2)
    g.assign(lc, g.add_free(lnm, pr))
    g.ind -= 1
    g.e('end if')
    g.e('if kind == LogKind.Log10')
    g.ind += 1
    c2 = g.const('log10_e', W.top(L.C2W['log10'], W.MASTER_K, k), k)
    pr = g.mul_trunc(lnm, c2)
    g.assign(lc, pr)
    g.ind -= 1
    g.e('end if')
    g.e('# e C1: ln 2 or log10 2 floored to %d words, or the integer e itself' % (k + 1))
    g.e('exponent_magnitude: Word64 = 0')
    g.e('if binary_exponent >= 0')
    g.e('    exponent_magnitude = binary_exponent')
    g.e('else')
    g.e('    exponent_magnitude = 0 - binary_exponent')
    g.e('end if')
    ec = g.decl_words('integral', k + 1)
    g.e('%s = exponent_magnitude' % ec[0])
    for kind, kname in (('ln', 'Ln'), ('log10', 'Log10')):
        g.e('if kind == LogKind.%s' % kname)
        g.ind += 1
        cw = g.const('%s_2' % kind, W.top(L.C1W[kind], W.MASTER_K + 1, k + 1), k + 1)
        pr = g.mul_small(cw, 'exponent_magnitude')
        g.assign(ec, pr[:k + 1])
        g.ind -= 1
        g.e('end if')
    rv = g.decl_words('total', k + 1)
    g.e('far_negative: Boolean = binary_exponent < 0')
    g.e('if far_negative')
    g.arms_begin()
    g.ind += 1
    g.e('# e C1 > ln(m) C2 (ln m < ln 2): |result| = e C1 - ln(m) C2')
    g.sub(ec, ['0'] + lc, dst=rv)
    g.ind -= 1
    g.e('else')
    g.arm_next()
    g.ind += 1
    g.assign(rv, g.add_free(ec, ['0'] + lc))
    g.ind -= 1
    g.arms_end()
    g.e('end if')
    g.e('# |result| >= 2^-13.3 (|x - 1| >= 2^-12): normalise, at most 14 bits')
    g.e('# left or 11 right (|e| <= 1074).')
    res = g.decl_words('result', k)
    g.e('far_scale: LogScale = 0')
    if k == 1:
        g.e('# The Ziv bound of this tier follows the normalisation (finding #1630):')
        g.e('# the absolute error of r is at most %d units of 2^-64 (log64.EPS1_ABS);' % L.EPS1_ABS)
        g.e('# a left shift by s multiplies it by 2^s (1024, always undecided, from')
        g.e('# s = 7: the tail holds 11 bits), a right shift leaves %d.' % (L.EPS1_ABS // 2 + 1))
        g.e('far_eps: Word64 = 1024')
    g.e('if %s > 0' % rv[0])
    g.ind += 1
    g.e('top_lead: Word64BitCount = Bits.leading_zeros(%s)' % rv[0])
    g.e('right_shift: WordShift = 1')
    g.e('if top_lead >= 53 and top_lead <= 63 right_shift = 64 - top_lead end if')
    for i in range(k):
        g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, right_shift))'
            % (res[i], shl_low(rv[i], '64 - right_shift', g), rv[i + 1]))
    g.e('far_scale = LogScale(right_shift)')
    if k == 1:
        g.e('far_eps = %d' % (L.EPS1_ABS // 2 + 1))
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.assign(res, rv[1:])
    g.e('far_lead: ResultShift = 0')
    g.normalise(res, 'far_lead')
    g.e('far_scale = 0 - far_lead')
    if k == 1:
        g.e('if far_lead >= 0 and far_lead <= 6 far_eps = Bits.shift_left(Word64(%d), WordShift(far_lead)) end if' % L.EPS1_ABS)
    g.ind -= 1
    g.e('end if')
    far_bound = ('far_eps' if k == 1 else L.EPS_FAR) if decide else None
    g.round_return(res, 'far_scale', far_bound, 'far_negative', 'LOG_UNDECIDED')
    g.arms_end()
    g.ind -= 1
    g.e('end %s' % name)
    g.blank()
    COSTS[k] = g.cost_end()


def main():
    g = G2()
    g.ind = 0
    out = g.lines
    head = '''# log_kernels.brava: the correctly rounded binary64 ln, log2 and log10
# (finding #952, R-02-FLOAT-REPRO-2, R-17-MATH-12). Generated by
# verification/tools/crmath/gen_log64.py from its bit-exact model
# log64.py; regenerate, do not edit by hand.
#
# Exact multi-word integer arithmetic on the Bits wide-word primitives
# (R-17-BITS-3) throughout. For x > 0, x <> 1:
#
# Near 1 (1 - 2^-12 < x < 1 + 2^-12): u = x - 1 or v = 1 - x is exact;
# ln(1 + u) = u (1 - u A(u)) and ln(1 - v) = -v (1 + v B(v)), A and B the
# series of (u - ln(1 + u)) / u^2 and (-ln(1 - v) - v) / v^2 to their
# %d-th (K = 1) / %d-th (K = 2) / %d-th (K = 4) terms by Horner, computed relative to u
# (v), so the last place is kept however close x is to 1; log2 and log10
# multiply by 1/ln 2 or log10 e.
#
# Elsewhere: x = m 2^e exactly; m r1 r2 = 1 + w with r1 = R1 2^-10
# (indexed by the top 6 fraction bits of m) and r2 = R2 2^-16 (the next
# 12 bits), exact products, 0 <= w < 2^-11.9; ln m = T1 + T2 + w -
# w^2 A(w) (T1 = -ln r1, T2 = -ln r2 from the tables, A to its %d-th /
# %d-th / %d-th term), and the result is e C1 + (ln m) C2: (ln 2, 1) for ln,
# (1, 1/ln 2) for log2, (log10 2, log10 e) for log10, in (K+1)-word fixed
# point with an integer word.
#
# Error. Near 1 at most 8 units of the result's last place (measured
# 4.5, log64.err_units): the Ziv test takes %d. Elsewhere at most 12
# units of 2^-64K absolute, and |result| >= 2^-13.3, so at most 12 2^14
# units of the last place (measured 9,951): the Ziv test takes 2^18.
# The 64-bit tier (K = 1, finding #1630) takes the near-1 bound and, for
# the far path, a bound that follows the result's normalisation: the
# absolute error before it is at most %d units of 2^-64 (proved in
# log64.py, EPS1_ABS; measured at most 5.1), times 2^s for a left shift
# by s, %d for a right shift; from s = 7 the 11-bit tail cannot decide
# and the kernel returns LOG_UNDECIDED.
#
# Rounding. The fast kernels (K = 1, then K = 2) round when no value
# within their error bound is a midpoint, else return LOG_UNDECIDED (the
# next tier then evaluates); the slow kernel
# (K = 4, relative error below 2^-236) rounds to nearest. The exact
# value is never a midpoint (a logarithm of a binary64 x is rational only
# when it is an integer: log2 2^n, log10 10^n, which round exactly).

package Math is

    use Bits

internal

    # Which logarithm a kernel computes.
    type LogKind is (Ln, Log2, Log10)

    # The fast logarithm kernel's answer when its Ziv test cannot decide
    # (every logarithm of a binary64 is below 1075 in magnitude).
    LOG_UNDECIDED: Real64 = 1.0e300

    type LogExponent      is -1075..1024
    type LogScale         is -128..64
    type LogFirstIndex    is 0..63
    type LogSecondIndex   is 0..%d
    type LogFirstFactor   is 513..1024
    type LogSecondFactor  is 32768..65536
    type LogTerm          is 2..%d

''' % (L.NT_NEAR[1], L.NT_NEAR[2], L.NT_NEAR[4], L.NT_FAR[1], L.NT_FAR[2], L.NT_FAR[4], L.EPS_NEAR, L.EPS1_ABS, L.EPS1_ABS // 2 + 1, L.J2MAX, L.NMAX)
    for line in head.split('\n'):
        out.append(line)
    g.ind = 1
    for nm, tbl, it, rt in (('log_first_reciprocal', L.R1, 'LogFirstIndex', 'LogFirstFactor'),
                            ('log_second_reciprocal', L.R2, 'LogSecondIndex', 'LogSecondFactor')):
        g.e('# R with %s: the reciprocal factor of index i.' % rt)
        g.e('function %s(i: %s) return %s' % (nm, it, rt))
        g.e('    require none')
        g.e('    ensure none')
        g.e('is')
        g.ind += 1
        g.e('factor: %s = %d' % (rt, tbl[0]))
        g.e('case i is')
        g.ind += 1
        for i, v in enumerate(tbl):
            g.e('when %d' % i)
            g.e('    factor = %d' % v)
        g.ind -= 1
        g.e('end case')
        g.e('return factor')
        g.ind -= 1
        g.e('end %s' % nm)
        g.blank()
    g.table_functions('log_coefficient', [(n, L.COEF[n]) for n in range(2, L.NMAX + 1)],
                      W.MASTER_K, 'LogTerm', '1/n, %d-word fixed point' % W.MASTER_K)
    g.table_functions('log_first_term', list(enumerate(L.T1)), W.MASTER_K, 'LogFirstIndex',
                      '-ln(R1 2^-10), %d-word fixed point' % W.MASTER_K)
    g.table_functions('log_second_term', list(enumerate(L.T2)), W.MASTER_K, 'LogSecondIndex',
                      '-ln(R2 2^-16), %d-word fixed point' % W.MASTER_K)
    kernel(g, 1, True)
    kernel(g, 2, True)
    kernel(g, 4, False)
    g.ind = 0
    g.e('end Math')
    print('\n'.join(out))
    for k, (wide, other, c) in COSTS.items():
        print('log_kernel_%d: %d wide-word primitives, %d shifts/bitwise %r' % (k, wide, other, c), file=sys.stderr)


if __name__ == '__main__':
    main()
