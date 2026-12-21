# Brava code generation helpers for the multi-word kernels of findings
# #898 and #952: gen_trig64.G (multiply, add, subtract, shifts of K-word
# numbers named by lists of Word64 variables, the most significant
# first) plus the pieces the exp, log, inverse trigonometric and cbrt
# kernels share. Every product is floored to K words exactly as the
# bit-exact models (wide64.mul) compute it.
import gen_trig64
from gen_trig64 import hexw

MASK = (1 << 64) - 1


def words_of(value, k):
    """The k words of a k-word integer, the most significant first."""
    return [(value >> (64 * (k - 1 - i))) & MASK for i in range(k)]


class G2(gen_trig64.G):
    def const(s, prefix, value, k):
        """Declare k words holding the k-word constant `value`."""
        names = []
        for i, w in enumerate(words_of(value, k)):
            nm = s.fresh(prefix)
            s.e('%s: Word64 = %s' % (nm, hexw(w)))
            names.append(nm)
        return names

    def copy(s, prefix, src):
        names = []
        for v in src:
            nm = s.fresh(prefix)
            s.e('%s: Word64 = %s' % (nm, v))
            names.append(nm)
        return names

    def mul_small_inline(s, a, w):
        """a * w exactly (w one word): len(a) + 1 words."""
        k = len(a)
        his = []
        los = []
        for i in range(k):
            h = s.fresh('mh')
            l = s.fresh('ml')
            s.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (h, l, a[i], w))
            his.append(h)
            los.append(l)
        out = [None] * (k + 1)
        out[k] = los[k - 1]
        carry = '0'
        for i in range(k - 1, 0, -1):
            d = s.fresh('ms')
            c = s.fresh('mc')
            s.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, %s, %s)' % (d, c, los[i - 1], his[i], carry))
            out[i] = d
            carry = c
        d = s.fresh('ms')
        c = s.fresh('mc')
        s.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, 0, %s)' % (d, c, his[0], carry))
        out[0] = d
        return out

    def add_into(s, a, b, dst):
        """dst = a + b (the carry out dropped)."""
        import wide_ops
        k = len(a)
        if wide_ops.has('add', k):
            s.wide_call('add', k, list(a) + list(b), list(dst) + ['_'])
        else:
            out, _ = s.add(a, b)
            s.assign(dst, out)
        return dst

    def add_free(s, a, b):
        """a + b where the sum is known to fit (the carry out is zero)."""
        out, _ = s.add(a, b)
        return out

    def is_zero(s, a):
        return ' and '.join('%s == 0' % w for w in a)

    def less(s, a, b):
        """Boolean expression a < b (unsigned, equal lengths)."""
        k = len(a)
        terms = []
        for i in range(k):
            eq = ' and '.join('%s == %s' % (a[t], b[t]) for t in range(i))
            lt = '%s < %s' % (a[i], b[i])
            terms.append('(%s and %s)' % (eq, lt) if eq else lt)
        return '(' + ' or '.join(terms) + ')'

    def shift_right_words_inline(s, a, amount, amount_type_max):
        """In place: a = a >> amount for 0 <= amount <= amount_type_max
        (any size; zero when amount >= 64 len(a)). `amount` is a
        variable of an integer range type."""
        k = len(a)
        u = 64 * k
        s.e('if %s >= %d' % (amount, u))
        s.ind += 1
        for w in a:
            s.e('%s = 0' % w)
        s.ind -= 1
        s.e('else')
        s.ind += 1
        if k > 1:
            ws = s.fresh('word_shift')
            s.e('%s: WordCount = WordCount(Math.quotient(%s, 64))' % (ws, amount))
            for step in range(1, k):
                s.e('if %s == %d' % (ws, step))
                s.ind += 1
                for i in range(k - 1, -1, -1):
                    src = i - step
                    s.e('%s = %s' % (a[i], a[src] if src >= 0 else '0'))
                s.ind -= 1
                s.e('end if')
        bs = s.fresh('bit_shift')
        s.e('%s: WordShift = WordShift(Math.remainder(%s, 64))' % (bs, amount))
        s.e('if %s > 0' % bs)
        s.ind += 1
        s.shift_right_var(a, bs)
        s.ind -= 1
        s.e('end if')
        s.ind -= 1
        s.e('end if')

    def round_return(s, res, e2, eps, negative, undecided, subnormal=False, e2_min=-1021):
        """Return the binary64 nearest res 2^-64K 2^e2 (res normalised; e2
        an integer variable), negated when `negative` (a Boolean
        expression or None). eps: the Ziv bound in units of res's last
        place (an integer or a Word64 variable name), or None on the slow
        path (round to nearest; the value is never a midpoint). With
        `subnormal`, e2 may be below -1021: res is shifted right first
        (at most 53 bits) and the exponent field is zero."""
        k = len(res)
        fp = s.fresh('field_part')
        s.e('%s: FieldPart = 0' % fp)
        if subnormal:
            s.e('# below 2^-1075 (half the least subnormal): rounds to zero')
            s.e('if %s < -1074 return 0.0 end if' % e2)
            s.e('if %s < -1021' % e2)
            s.ind += 1
            sh = s.fresh('denormal_shift')
            s.e('%s: WordShift = 53' % sh)
            s.e('if %s >= -1074 %s = -1021 - %s end if' % (e2, sh, e2))
            s.e('if %s > 0' % sh)
            s.ind += 1
            s.shift_right_var(res, sh)
            s.ind -= 1
            s.e('end if')
            s.ind -= 1
            s.e('else')
            s.ind += 1
            s.e('if %s <= 1025 %s = 1021 + %s end if' % (e2, fp, e2))
            s.ind -= 1
            s.e('end if')
        else:
            s.e('if %s >= -1021 and %s <= 1025 %s = 1021 + %s end if' % (e2, e2, fp, e2))
        tt = s.fresh('tail_top')
        ru = s.fresh('round_up')
        s.e('%s: Word64 = Math.remainder(%s, 2048)' % (tt, res[0]))
        s.e('%s: CarryBit = 0' % ru)
        s.e('if %s > 0x400 %s = 1 end if' % (tt, ru))
        lower = res[1:]
        if eps is not None and not lower:
            # One word: the whole tail is the 11 bits tt (units of its last
            # place); undecided within eps of the midpoint 0x400.
            s.e('# Ziv test: the value is within %s units of its last place of the' % eps)
            s.e('# exact one; the rounding is decided when no value that close is a')
            s.e('# midpoint.')
            s.e('if %s >= 0x400 - %s and %s <= 0x400 + %s return %s end if' % (tt, eps, tt, eps, undecided))
        elif eps is not None:
            s.e('# Ziv test: the value is within %s units of its last place of the' % eps)
            s.e('# exact one; the rounding is decided when no value that close is a')
            s.e('# midpoint.')
            s.e('if %s == 0x400' % tt)
            s.ind += 1
            above = ' or '.join(['%s > 0' % w for w in lower[:-1]] + ['%s > %s' % (lower[-1], eps)])
            s.e('if not (%s) return %s end if' % (above, undecided))
            s.e('%s = 1' % ru)
            s.ind -= 1
            s.e('end if')
            s.e('if %s == 0x3FF' % tt)
            s.ind += 1
            below = ' and '.join(['%s == 0xFFFF_FFFF_FFFF_FFFF' % w for w in lower[:-1]] +
                                 ['%s >= 0xFFFF_FFFF_FFFF_FFFF - %s' % (lower[-1], eps)])
            s.e('if %s return %s end if' % (below, undecided))
            s.ind -= 1
            s.e('end if')
        else:
            s.e('if %s == 0x400' % tt)
            s.ind += 1
            s.e('if %s %s = 1 end if' % (' or '.join('%s > 0' % w for w in lower), ru))
            s.ind -= 1
            s.e('end if')
        pt = s.fresh('pattern')
        s.e('%s: BitPattern = %s * 0x0010_0000_0000_0000 + Math.quotient(%s, 2048) + %s' % (pt, fp, res[0], ru))
        if negative is not None:
            s.e('if %s %s = %s + 0x8000_0000_0000_0000 end if' % (negative, pt, pt))
        s.e('return bits_to_f64(%s)' % pt)

    def table_functions(s, name, entries, master_k, index_type, comment):
        """word_w(i) functions: word w (1 = most significant) of entry i,
        entries master_k-word integers."""
        for w in range(1, master_k + 1):
            s.e('# Word %d (1 = most significant) of %s.' % (w, comment))
            s.e('function %s_%d(i: %s) return Word64' % (name, w, index_type))
            s.e('    require none')
            s.e('    ensure none')
            s.e('is')
            s.ind += 1
            s.e('word: Word64 = 0')
            s.e('case i is')
            s.ind += 1
            for i, v in entries:
                s.e('when %d' % i)
                s.e('    word = %s' % hexw((v >> (64 * (master_k - w))) & MASK))
            s.ind -= 1
            s.e('end case')
            s.e('return word')
            s.ind -= 1
            s.e('end %s_%d' % (name, w))
            s.blank()

    def lookup(s, prefix, name, index, k):
        names = []
        for w in range(1, k + 1):
            nm = s.fresh(prefix)
            s.e('%s: Word64 = %s_%d(%s)' % (nm, name, w, index))
            names.append(nm)
        return names

    # ── cost accounting: primitive counts per generated function, the
    #    maximum over the arms of each exclusive branch, loop bodies times
    #    their trip count ─────────────────────────────────────────────────
    PRIMS = ('Bits.multiply_wide(', 'Bits.add_with_carry(', 'Bits.subtract_with_borrow(',
             'Bits.leading_zeros(')
    OTHER = ('Bits.shift_left(', 'Bits.shift_right(', 'Bits.bit_or(', 'Bits.bit_and(')

    def cost_begin(s):
        s.cstack = [[{}, 1]]          # [counter, multiplier]
        s.carms = []

    def e(s, line):
        gen_trig64.G.e(s, line)
        if getattr(s, 'cstack', None):
            c, m = s.cstack[-1]
            for p in s.PRIMS + s.OTHER:
                n = line.count(p)
                if n:
                    c[p] = c.get(p, 0) + n * m

    def loop_begin(s, trips):
        s.cstack.append([{}, s.cstack[-1][1] * trips])

    def loop_end(s):
        c, _ = s.cstack.pop()
        p = s.cstack[-1][0]
        for key, v in c.items():
            p[key] = p.get(key, 0) + v

    def arms_begin(s):
        s.carms.append([])
        s.cstack.append([{}, s.cstack[-1][1]])

    def arm_next(s):
        c, m = s.cstack.pop()
        s.carms[-1].append(c)
        s.cstack.append([{}, m])

    def arms_end(s):
        c, _ = s.cstack.pop()
        arms = s.carms.pop() + [c]
        best = max(arms, key=lambda a: sum(v for kk, v in a.items() if kk in s.PRIMS))
        p = s.cstack[-1][0]
        for key, v in best.items():
            p[key] = p.get(key, 0) + v

    def cost_end(s):
        c = s.cstack[0][0]
        s.cstack = None
        wide = sum(c.get(p, 0) for p in s.PRIMS)
        other = sum(c.get(p, 0) for p in s.OTHER)
        return wide, other, c

    def sub_borrow_inline(s, a, b):
        """a - b (mod 2^64K) and the final borrow (1 when a < b)."""
        k = len(a)
        out = [None] * k
        borrow = '0'
        for i in range(k - 1, -1, -1):
            d = s.fresh('sd')
            br = s.fresh('sb')
            s.e('%s: Word64, %s: CarryBit = Bits.subtract_with_borrow(%s, %s, %s)' % (d, br, a[i], b[i], borrow))
            out[i] = d
            borrow = br
        return out, borrow
