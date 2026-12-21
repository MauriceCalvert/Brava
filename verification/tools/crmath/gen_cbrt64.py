# Generates standard_source/Math/cbrt_kernel.brava from the bit-exact
# model cbrt64.py (same constants, same operations): the correctly
# rounded binary64 cbrt of finding #952. Regenerate, do not edit:
#   python verification/tools/crmath/gen_cbrt64.py > standard_source/Math/cbrt_kernel.brava
import sys
import mpmath as mp
import wide64 as W
import cbrt64 as C
from wordgen64 import G2, hexw
from gen_trig64 import shl_low
from outline import Fns

FNS = Fns()

COSTS = {}


def product_shifted(g, t3, a):
    """(a t3) >> 52 for t3 of k words: (integer part, k fraction words)."""
    k = len(t3)
    pr = g.mul_small(t3, a)             # k + 1 words
    out = []
    for i in range(k):
        nm = g.fresh('pf')
        # the top 12 bits of word i move up (to pi or the word above)
        g.e('%s: Word64 = Bits.bit_or(%s, Bits.shift_right(%s, 52))' % (nm, shl_low(pr[i], 12, g), pr[i + 1]))
        out.append(nm)
    pi = g.fresh('pi')
    g.e('%s: Word64 = Bits.shift_right(%s, 52)' % (pi, pr[0]))
    return pi, out


def step(g, t):
    """One Newton step t' = t + t (1 - v t^3) / 3 in one word (in place),
    the model's step(): t^2, t / 3 and v t formed side by side."""
    third = g.const('third', C.THIRD, 1)[0]
    ph_t2, pl_t2 = g.fresh('ph'), g.fresh('pl')
    g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (ph_t2, pl_t2, t, t))
    ph_3, pl_3 = g.fresh('ph'), g.fresh('pl')
    g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (ph_3, pl_3, t, third))
    pr_h, pr_l = g.fresh('mh'), g.fresh('ml')
    g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(scaled, %s)' % (pr_h, pr_l, t))
    vh, vl = g.fresh('vh'), g.fresh('vl')
    g.e('# v t 2^64 = floor(scaled t / 2^52), vh 3 bits, vl 64')
    g.e('%s: Word64 = Bits.shift_right(%s, 52)' % (vh, pr_h))
    g.e('%s: Word64 = Bits.bit_or(%s, Bits.shift_right(%s, 52))' % (vl, shl_low(pr_h, 12, g), pr_l))
    h1, l1 = g.fresh('ph'), g.fresh('pl')
    g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (h1, l1, vh, ph_t2))
    h2, l2 = g.fresh('ph'), g.fresh('pl')
    g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (h2, l2, vl, ph_t2))
    pf, c1 = g.fresh('pf'), g.fresh('pc')
    g.e('# v t^3 = vh t^2 + vl t^2 / 2^64: integer part pi, fraction pf')
    g.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, %s, 0)' % (pf, c1, l1, h2))
    pi, c2 = g.fresh('pi'), g.fresh('pc')
    g.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, 0, %s)' % (pi, c2, h1, c1))
    g.e('if %s == 0' % pi)
    g.arms_begin()
    g.ind += 1
    g.e('# v t^3 < 1 (the error of t is never positive but for the floors):')
    g.e('# t = t + t (1 - v t^3) / 3; otherwise t stays')
    d, bw = g.fresh('sd'), g.fresh('sb')
    g.e('%s: Word64, %s: CarryBit = Bits.subtract_with_borrow(0, %s, 0)' % (d, bw, pf))
    mh, ml = g.fresh('ph'), g.fresh('pl')
    g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (mh, ml, ph_3, d))
    ad, ac = g.fresh('ad'), g.fresh('ac')
    g.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, %s, 0)' % (ad, ac, t, mh))
    g.e('%s = %s' % (t, ad))
    g.e('if %s == 1' % ac)
    g.e('    %s = 0xFFFF_FFFF_FFFF_FFFF' % t)
    g.e('end if')
    g.ind -= 1
    g.arms_end()
    g.e('end if')


def newton_step_function():
    def build(h, scaled, root):
        h.e('step_root: Word64 = %s' % root)
        step(h, 'step_root')
        return ['step_root']
    return FNS.define('cbrt_newton_step', [('scaled', 'Word64'), ('root', 'Word64')], ['Word64'], build,
                      'One Newton step t\' = t + t (1 - v t^3) / 3 in one word (v = scaled 2^-52).')


def kernel(g):
    newton_step_function()
    g.cost_begin()
    g.e('# cbrt(magnitude) for magnitude > 0, correctly rounded (see above).')
    g.e('function cbrt_kernel(magnitude: Real64) return Real64')
    g.e('    require magnitude >= 5.0e-324')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('bits: Word64 = f64_to_bits(magnitude)')
    g.e('field: ExponentField = Math.remainder(Bits.shift_right(bits, 52), 2048)')
    g.e('fraction: Word64 = Bits.bit_and(bits, 0x000F_FFFF_FFFF_FFFF)')
    g.e('mantissa: Word64 = Bits.bit_or(fraction, 0x0010_0000_0000_0000)')
    g.e('# magnitude = (mantissa 2^-52) 2^binary_exponent')
    g.e('binary_exponent: CbrtExponent = field - 1023')
    g.e('if field == 0')
    g.ind += 1
    g.e('# a nonzero subnormal: 12..63 leading zeros; shifted by them the')
    g.e('# fraction loses no bit, and its low 11 bits are zero')
    g.e('sub_lead: Word64BitCount = Bits.leading_zeros(fraction)')
    g.e('if sub_lead < 12 or sub_lead > 63 panic "Math: a subnormal fraction is zero" end if')
    g.e('sub_shift: WordShift = sub_lead - 11')
    g.e('mantissa = Bits.shift_right(Bits.shift_left(fraction, sub_lead), 11)')
    g.e('binary_exponent = -1022 - sub_shift')
    g.ind -= 1
    g.e('end if')
    g.e('third_exponent: CbrtThird = CbrtThird(Math.quotient(binary_exponent, 3))')
    g.e('rest: CbrtRest = CbrtRest(Math.remainder(binary_exponent, 3))')
    g.e('# v = scaled 2^-52 in [1, 8), magnitude = v 2^(3 third_exponent)')
    g.e('scaled: Word64 = Bits.shift_left(mantissa, rest)')
    g.e('seed_index: CbrtSeedIndex = rest * 128 + Math.remainder(Bits.shift_right(mantissa, 45), 128)')
    t = ['inverse_root']
    g.e('inverse_root: Word64 = cbrt_seed(seed_index)')
    g.e('# t ~ v^(-1/3): three Newton steps in one word')
    g.e('for _ in 1..3')
    g.loop_begin(3)
    g.ind += 1
    FNS.call(g, 'cbrt_newton_step', ['scaled', t[0]], lhs=[t[0]])
    g.ind -= 1
    g.loop_end()
    g.e('end for')
    g.e('# y = v t^2 ~ cbrt v in [1, 2), within %d units of 2^-64 of it' % C.ZIV)
    g.e('# (cbrt64.bound): y = (2^52 + Y) 2^-52 + tail 2^-64, tail < 4096, and the')
    g.e('# midpoint above Y lies at tail = 2048')
    tt = g.mul_trunc(t, t)
    pi, pf = product_shifted(g, tt, 'scaled')
    g.e('significand: Word64 = 0x001F_FFFF_FFFF_FFFF')
    g.e('tail: Word64 = Bits.bit_and(%s, 0x0FFF)' % pf[0])
    g.e('if %s == 1 and (tail > %d or tail < %d)' % (pi, 2048 + C.ZIV, 2048 - C.ZIV))
    g.arms_begin()
    g.ind += 1
    g.e('# decided: the tail is more than %d from the midpoint, the error of y is not' % C.ZIV)
    g.e('significand = Bits.shift_right(%s, 12) + 0x0010_0000_0000_0000 + Bits.bit_and(Bits.shift_right(%s, 11), 1)' % (pf[0], pf[0]))
    g.ind -= 1
    g.e('else')
    g.arm_next()
    g.ind += 1
    g.e('# undecided: Y = floor(y 2^52) is within one of the nearest 53-bit significand;')
    g.e('# exact: round up when v > ((2 Y + 1) 2^-53)^3, i.e. scaled 2^107 >')
    g.e('# (2 Y + 1)^3 (cbrt v is never a midpoint): the borrow of their difference')
    g.e('if %s == 1' % pi)
    g.e('    significand = Math.quotient(%s, 4096) + 0x0010_0000_0000_0000' % pf[0])
    g.e('end if')
    g.e('if %s == 0 significand = 0x0010_0000_0000_0000 end if' % pi)
    g.e('midpoint: Word64 = 2 * significand + 1')
    g.e('square_high: Word64, square_low: Word64 = Bits.multiply_wide(midpoint, midpoint)')
    cube = g.mul_small(['square_high', 'square_low'], 'midpoint')
    g.e('target_high: Word64 = Bits.shift_right(scaled, 21)')
    g.e('target_low: Word64 = %s' % shl_low('scaled', 43))
    _, up = g.sub_borrow(cube, ['target_high', 'target_low', '0'])
    g.e('significand = significand + %s' % up)
    g.ind -= 1
    exact_arm = dict(g.cstack[-1][0])
    decided_arm = dict(g.carms[-1][0])
    COSTS['arms'] = (sum(v for k, v in decided_arm.items() if k in g.PRIMS), sum(v for k, v in exact_arm.items() if k in g.PRIMS))
    g.arms_end()
    g.e('end if')
    g.e('pattern: BitPattern = (third_exponent + 1022) * 0x0010_0000_0000_0000 + significand')
    g.e('return bits_to_f64(pattern)')
    g.ind -= 1
    g.e('end cbrt_kernel')
    g.blank()
    COSTS['cbrt'] = g.cost_end()


def main():
    import sys as _sys
    _sys.stdout.reconfigure(encoding='utf-8', newline='\n')   # the kernel is UTF-8 with LF on every platform
    g = G2()
    g.ind = 0
    out = g.lines
    head = '''# cbrt_kernel.brava: the correctly rounded binary64 cbrt (finding #952,
# R-02-FLOAT-REPRO-2, R-17-MATH-12). Generated by
# verification/tools/crmath/gen_cbrt64.py from its bit-exact model
# cbrt64.py; regenerate, do not edit by hand.
#
# Exact integer arithmetic on the Bits wide-word primitives (R-17-BITS-3)
# throughout, no binary64 operation. |x| = v 2^(3q), v = A 2^-52 in
# [1, 8). t ~ v^(-1/3) by Newton, t' = t + t (1 - v t^3) / 3, from a
# 384-entry seed never above v^(-1/3) (relative error below 2^-%.1f), so
# every step approaches from below and its sign test is a formality:
# three steps in one word, t^2, t / 3 and v t formed side by side (#1632).
# Each exact step maps the error e to -(2 e^2 + 4/3 |e|^3 + e^4 / 3) and
# the floored products add at most 5.1 units of 2^-64 (relative), so the
# final error of t is below 2^-%.1f (cbrt64.bound). y = v t^2, one word,
# is then within %d units of 2^-64 of cbrt v (a half unit in the last
# place of the result is 2048 of them). y = (2^52 + Y) 2^-52 + tail 2^-64
# with tail < 4096; the midpoint above Y is at tail = 2048, so a tail more
# than %d from it decides the rounding (the common case); otherwise the
# exact comparison of A 2^107 with (2 Y + 1)^3, the cube of the midpoint
# above Y in units of 2^-159, decides between Y and Y + 1 (Y is within one of the 53-bit significand
# nearest cbrt v). cbrt v is never a midpoint (the cube of an odd 54-bit
# integer has more than 53 significant bits), so the result is the
# correctly rounded cbrt of every argument with no slow path beyond that
# comparison; exact cubes are exact.

package Math is

    use Bits

internal

    type CbrtExponent  is -1100..1100
    type CbrtThird     is -367..367
    type CbrtRest      is 0..2
    type CbrtSeedIndex is 0..383

''' % (int(-float(mp.log(C.SEED_ERR, 2)) * 10) / 10, int(-float(mp.log(C.bound()[0], 2)) * 10) / 10, int(C.bound()[1]) + 1, C.ZIV)
    for line in head.split('\n'):
        out.append(line)
    g.ind = 1
    g.e('# The seed t0 ~ v^(-1/3) for v in [2^rho (1 + f/128), 2^rho (1 + (f+1)/128)),')
    g.e('# index 128 rho + f, as a one-word fraction, rounded down so that it is')
    g.e('# never above v^(-1/3).')
    g.e('function cbrt_seed(i: CbrtSeedIndex) return Word64')
    g.e('    require none')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('word: Word64 = 0')
    g.e('case i is')
    g.ind += 1
    for i, v in enumerate(C.SEED):
        g.e('when %d' % i)
        g.e('    word = %s' % hexw(v))
    g.ind -= 1
    g.e('end case')
    g.e('return word')
    g.ind -= 1
    g.e('end cbrt_seed')
    g.blank()
    kernel(g)
    FNS.emit(out)
    g.ind = 0
    g.e('end Math')
    print('\n'.join(out))
    wide, other, c = COSTS['cbrt']
    decided, exact = COSTS['arms']
    print('cbrt_kernel: %d wide-word primitives (decided by the Ziv test: %d, undecided: %d), %d shifts/bitwise %r' % (
        wide, wide - max(decided, exact) + decided, wide, other, c), file=sys.stderr)


if __name__ == '__main__':
    main()
