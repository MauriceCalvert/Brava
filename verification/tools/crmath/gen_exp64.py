# Generates standard_source/Math/exp_kernels.brava from the bit-exact
# model exp64.py (same constants, same operations): the correctly rounded
# binary64 exp of finding #952. Regenerate, do not edit the output:
#   python verification/tools/crmath/gen_exp64.py > standard_source/Math/exp_kernels.brava
import mpmath as mp
import wide64 as W
import exp64 as X
from wordgen64 import G2, hexw, words_of
from gen_trig64 import shl_low

COSTS = {}


def kernel(g, k, decide):
    u = 64 * k
    fw = 64 * (k + 1)
    name = 'exp_kernel_%d' % k
    g.cost_begin()
    g.e('# exp x, %d-bit evaluation (K = %d words): the nearest binary64%s' %
        (u, k, ', or EXP_UNDECIDED when the Ziv test cannot decide it.' if decide else
         ' (the slow path rounds its value to nearest).'))
    g.e('function %s(x: Real64) return Real64' % name)
    g.e('    require x > -745.1332191019412 and x <= 709.782712893384 and (x <= -5.551115123125783e-17 or x >= 5.551115123125783e-17)')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('bits: Word64 = f64_to_bits(x)')
    g.e('field: ExponentField = Math.remainder(Bits.shift_right(bits, 52), 2048)')
    g.e('mantissa: Word64 = Bits.bit_or(Bits.bit_and(bits, 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)')
    g.e('# 2^-54 <= |x| < 746: the field is 969..1032 (the narrowing changes no')
    g.e('# value). |x| = mantissa 2^(field - 1075) is placed exactly in %d words,' % (k + 2))
    g.e('# one integer word and %d fraction words: bit field - 1075 + %d from' % (k + 1, fw))
    g.e('# the bottom holds the mantissa\'s lowest bit.')
    g.e('exp_field: ExpField = 969')
    g.e('if field >= 969 and field <= 1032 exp_field = ExpField(field) end if')
    g.e('place: ExpPlace = exp_field + %d' % (fw - 1075))
    g.e('place_word: ExpPlaceWord = ExpPlaceWord(Math.quotient(place, 64))')
    g.e('place_bit: WordShift = WordShift(Math.remainder(place, 64))')
    xw = g.decl_words('magnitude', k + 2)       # most significant first
    lo_place = fw - 1075 + 969
    hi_place = fw - 1075 + 1032
    for wi in range(lo_place // 64, hi_place // 64 + 1):
        g.e('if place_word == %d' % wi)
        g.ind += 1
        low = xw[k + 1 - wi]
        g.e('%s = %s' % (low, shl_low('mantissa', 'place_bit', g)))
        if wi + 1 <= k + 1:
            high = xw[k - wi]
            g.e('if place_bit > 0 %s = Bits.shift_right(mantissa, 64 - place_bit) end if' % high)
        g.ind -= 1
        g.e('end if')
    g.e('# N, the nearest integer to x 64/ln2 in binary64 (x 64/ln2 + 1.5 2^52')
    g.e('# rounds to 1.5 2^52 + N, whose pattern is 0x4338_0000_0000_0000 + N;')
    g.e('# |N| <= 68_810, so the narrowing changes no value), is within one of')
    g.e('# the exact one; the exact remainder below corrects it.')
    g.e('shifted: Real64 = x * 92.33248261689366 + 6755399441055744.0')
    g.e('shifted_bits: Word64 = f64_to_bits(shifted)')
    g.e('if shifted_bits < 0x4337_FFFF_FFFE_F000 shifted_bits = 0x4337_FFFF_FFFE_F000 end if')
    g.e('if shifted_bits > 0x4338_0000_0001_1000 shifted_bits = 0x4338_0000_0001_1000 end if')
    g.e('# (each difference is formed non-negative: finding #953)')
    g.e('index: ExpIndex = 0')
    g.e('if shifted_bits >= 0x4338_0000_0000_0000')
    g.e('    index = shifted_bits - 0x4338_0000_0000_0000')
    g.e('else')
    g.e('    below: ExpMagnitude = 0x4338_0000_0000_0000 - shifted_bits')
    g.e('    index = 0 - below')
    g.e('end if')
    g.e('index_magnitude: Word64 = 0')
    g.e('if index >= 0')
    g.e('    index_magnitude = index')
    g.e('else')
    g.e('    index_magnitude = 0 - index')
    g.e('end if')
    lc = g.const('ln2_64th', W.top(X.L64, W.MASTER_K + 1, k + 1), k + 1)
    g.e('# r = x - N ln2/64 in %d words (ln2/64 floored to %d fraction words).' % (k + 2, k + 1))
    nl = g.mul_small(lc, 'index_magnitude')
    rem = g.decl_words('remainder', k + 2)
    g.e('borrow: CarryBit = 0')
    g.e('if x >= 0.0')
    g.arms_begin()
    g.ind += 1
    out, br = g.sub_borrow(xw, nl)
    g.assign(rem, out)
    g.e('borrow = %s' % br)
    g.ind -= 1
    g.e('else')
    g.arm_next()
    g.ind += 1
    out, br = g.sub_borrow(nl, xw)
    g.assign(rem, out)
    g.e('borrow = %s' % br)
    g.ind -= 1
    g.arms_end()
    g.e('end if')
    g.e('if borrow == 1')
    g.ind += 1
    g.e('# r < 0: N - 1, r + ln2/64 (now in [0, ln2/64))')
    g.e('index = index - 1')
    lz = ['0'] + lc
    s2 = g.add_free(rem, lz)
    g.assign(rem, s2)
    g.ind -= 1
    g.e('end if')
    g.e('scale: ExpScale = ExpScale(Math.quotient(index, 64))')
    g.e('table_index: ExpTableIndex = ExpTableIndex(Math.remainder(index, 64))')
    r = rem[1:k + 1]
    g.e('# e = exp r - 1 = r + r^2 Q(r), Q to its 1/%d! term by Horner.' % X.NT[k])
    acc = ['exp_acc_%d' % (i + 1) for i in range(k)]
    for i, a in enumerate(acc):
        g.e('%s: Word64 = exp_coefficient_%d(%d)' % (a, i + 1, X.NT[k]))
    g.e('for term in 2..%d step -1' % (X.NT[k] - 1))
    g.loop_begin(X.NT[k] - 2)
    g.ind += 1
    p = g.mul_trunc(r, acc)
    cw = g.lookup('cw', 'exp_coefficient', 'term', k)
    s3 = g.add_free(cw, p)
    g.assign(acc, s3)
    g.ind -= 1
    g.loop_end()
    g.e('end for')
    r2 = g.mul_trunc(r, r)
    qv = g.mul_trunc(r2, acc)
    ev = g.add_free(r, qv)
    g.e('# F = t + e + t e = 2^(j/64) exp r - 1 in [0, 1), t = 2^(j/64) - 1.')
    tv = g.lookup('tw', 'exp_table', 'table_index', k)
    te = g.mul_trunc(tv, ev)
    f1 = g.add_free(tv, ev)
    f = g.add_free(f1, te)
    g.e('# exp x = (1 + F) 2^scale; mm = (1 + F) / 2 normalised.')
    mm = g.decl_words('result', k)
    g.e('%s = Math.quotient(%s, 2) + 0x8000_0000_0000_0000' % (mm[0], f[0]))
    for i in range(1, k):
        g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 1))' % (mm[i], shl_low(f[i - 1], 63), f[i]))
    g.e('result_scale: ExpResultScale = scale + 1')
    g.round_return(mm, 'result_scale', X.EPS_OF[k], None, 'EXP_UNDECIDED', subnormal=True)
    g.ind -= 1
    g.e('end %s' % name)
    g.blank()
    COSTS[k] = g.cost_end()


def main():
    g = G2()
    g.ind = 0
    out = g.lines
    head = '''# exp_kernels.brava: the correctly rounded binary64 exp (finding #952,
# R-02-FLOAT-REPRO-2, R-17-MATH-12). Generated by
# verification/tools/crmath/gen_exp64.py from its bit-exact model
# exp64.py; regenerate, do not edit by hand.
#
# Exact multi-word integer arithmetic on the Bits wide-word primitives
# (R-17-BITS-3); binary64 operations only estimate the reduction's index.
# For 2^-54 <= |x| <= 746 (exp x rounds to 1 below, to 0 at or below
# -745.1332191019412, where exp x < 2^-1075):
#
# Reduction (exact). x = N ln2/64 + r: N is the binary64 nearest integer
# to x 64/ln2 (within one of the exact one), r = x - N ln2/64 is computed
# exactly in (K+2)-word fixed point (|x| placed exactly, ln2/64 floored
# to K+1 fraction words, error below 2^-47 units of the K-word last
# place), and one exact correction (N - 1, r + ln2/64 when r < 0) puts r
# in [0, ln2/64). N = 64 scale + j.
#
# Evaluation in K-word fixed point (every product floored): e = exp r - 1
# = r + r^2 Q(r), Q the Taylor series to its 1/%d! (K = 1) / 1/%d!
# (K = 2) / 1/%d! (K = 4) term by Horner, the dropped tail below 2^-(64K + 8);
# F = t + e + t e with t = 2^(j/64) - 1 from the table; exp x =
# (1 + F) 2^scale, rounded at 53 bits (subnormal results: at the bit of
# 2^-1074, the same pattern arithmetic).
#
# Error, in units of the result's last place (2^-64K relative to
# 1 + F): r at most 1, e at most 3, t 1, t e 4, F at most 8, the
# normalised value at most 5, a subnormal shift 1 more: the Ziv test
# takes %d units at K = 2 and 32 at K = 1 (measured 3.6 at K = 2, 3.5 at
# K = 1 over 20,000 arguments, exp64.err_units); the bound counts the
# floored coefficients of Q (at most 1 more unit: they are multiplied by
# r^2 < 2^-13).
#
# Rounding. The two fast kernels (K = 1, then K = 2 when K = 1 cannot
# decide: 3.7%% of arguments) round when no value within their error bound
# is a midpoint, else return EXP_UNDECIDED; the slow kernel (K = 4,
# relative error below 2^-250) rounds to nearest. exp of a
# nonzero binary64 is transcendental, never a midpoint.

package Math is

    use Bits

internal

    # A fast exp kernel's answer when its Ziv test cannot decide (exp is
    # positive).
    EXP_UNDECIDED: Real64 = -1.0

    type ExpField       is 969..1032
    # ExpPlace starts at 0: Math.quotient / remainder (place, 64) is typed
    # by it (section 17.4), so it holds the divisor 64 and the results too.
    type ExpPlace       is 0..%d
    type ExpPlaceWord   is 0..8
    type ExpIndex       is -70_000..70_000
    type ExpMagnitude   is 0..70_000
    type ExpScale       is -1100..1100
    type ExpResultScale is -1100..1100
    type ExpTableIndex  is 0..63
    type ExpTerm        is 2..%d

''' % (X.NT[1], X.NT[2], X.NT[4], X.EPS, 64 * 5 - 1075 + 1032, X.NMAX)
    for line in head.split('\n'):
        out.append(line)
    g.ind = 1
    g.table_functions('exp_coefficient', [(n, X.COEF[n]) for n in range(2, X.NMAX + 1)],
                      W.MASTER_K, 'ExpTerm', '1/n!, %d-word fixed point' % W.MASTER_K)
    g.table_functions('exp_table', list(enumerate(X.TABLE)), W.MASTER_K, 'ExpTableIndex',
                      '2^(j/64) - 1, %d-word fixed point' % W.MASTER_K)
    kernel(g, 2, True)
    kernel(g, 4, False)
    kernel(g, 1, True)       # last: the other kernels' fresh names stay as before
    g.ind = 0
    g.e('end Math')
    print('\n'.join(out))
    import sys
    for k, (wide, other, c) in COSTS.items():
        print('exp_kernel_%d: %d wide-word primitives, %d shifts/bitwise %r' % (k, wide, other, c), file=sys.stderr)


if __name__ == '__main__':
    main()
