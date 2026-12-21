# Generates standard_source/Math/trig_kernels.brava from the bit-exact
# model trig64.py (same constants, same operations): the correctly
# rounded binary64 sin, cos and tan kernels of finding #898.
# Regenerate, do not edit the output by hand:
#   python verification/tools/crmath/gen_trig64.py standard_source/Math/trig_kernels.brava
import sys
import trig64 as T

MASK = (1 << 64) - 1


def hexw(v):
    s = '%016X' % v
    return '0x' + '_'.join(s[i:i + 4] for i in range(0, 16, 4))


def shl_low(x, k, g=None):
    """The low 64 bits of x << k (Word64 x, 0 <= k <= 63). shift_left
    panics RangeOverflow on a lost set bit (library/bits.md 17.4a), so the
    bits that leave the word are masked off first, explicitly; the model
    keeps the low word. A computed amount's mask is all ones shifted
    right by it; the amount, the mask and the masked word are bound to
    variables first (emitted through g), so the proof relates them:
    mask * 2 ** k <= 2 ** 64 - 1 (shift_right's ensure) and the masked
    word is at most the mask (bit_and's), R-17-BITS-4/5, finding #991."""
    if isinstance(k, int) or str(k).isdigit():
        mask = hexw((1 << (64 - int(k))) - 1)
        return 'Bits.shift_left(Bits.bit_and(%s, %s), %s)' % (x, mask, k)
    n = str(k)
    if not n.isidentifier():
        n = g.fresh_sh('sh_amount')
        g.e('%s: WordShift = %s' % (n, k))
    ones = g.fresh_sh('sh_ones')
    mask = g.fresh_sh('sh_mask')
    low = g.fresh_sh('sh_low')
    g.e('%s: Word64 = 0xFFFF_FFFF_FFFF_FFFF' % ones)
    g.e('%s: Word64 = Bits.shift_right(%s, %s)' % (mask, ones, n))
    g.e('%s: Word64 = Bits.bit_and(%s, %s)' % (low, x, mask))
    return 'Bits.shift_left(%s, %s)' % (low, n)


class G:
    def __init__(s):
        s.lines = []
        s.n = 0
        s.ind = 1

    def fresh(s, p):
        s.n += 1
        return '%s_%d' % (p, s.n)

    def fresh_sh(s, p):
        """A name of its own numbering, so the other names stay as they were."""
        s.shn = getattr(s, 'shn', 0) + 1
        return '%s_%d' % (p, s.shn)

    def e(s, line):
        s.lines.append('    ' * s.ind + line)

    def blank(s):
        s.lines.append('')

    # ── multi-word helpers; a number is a list of K word names, the most
    #    significant first ───────────────────────────────────────────────
    def decl_words(s, prefix, k, init='0'):
        names = ['%s_%d' % (prefix, i + 1) for i in range(k)]
        for nm in names:
            s.e('%s: Word64 = %s' % (nm, init))
        return names

    def assign(s, dst, src):
        for d, v in zip(dst, src):
            if d != v:
                s.e('%s = %s' % (d, v))

    def mul_trunc_inline(s, a, b):
        """floor(a b / 2^64K): the top K words of the 2K-word product."""
        k = len(a)
        al = a[::-1]
        bl = b[::-1]   # least significant first
        hi = {}
        lo = {}
        for i in range(k):
            for j in range(k):
                h = s.fresh('ph')
                l = s.fresh('pl')
                s.e('%s: Word64, %s: Word64 = Bits.multiply_wide(%s, %s)' % (h, l, al[i], bl[j]))
                hi[i, j] = h
                lo[i, j] = l
        acc = ['0', '0', '0']   # carries into the current column (lo, mid, hi)
        out = []
        for col in range(2 * k):
            terms = [lo[i, j] for i in range(k) for j in range(k) if i + j == col]
            terms += [hi[i, j] for i in range(k) for j in range(k) if i + j == col - 1]
            c0, c1, c2 = acc
            for t in terms:
                if c0 == '0':
                    c0 = t
                    continue
                x = s.fresh('cs')
                cy = s.fresh('cc')
                s.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, %s, 0)' % (x, cy, c0, t))
                c0 = x
                y = s.fresh('cs')
                cy2 = s.fresh('cc')
                s.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, 0, %s)' % (y, cy2, c1, cy))
                c1 = y
                z = s.fresh('cs')
                cy3 = s.fresh('cc')
                s.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, 0, %s)' % (z, cy3, c2, cy2))
                c2 = z
            out.append(c0)
            acc = [c1, c2, '0']
        top = out[k:][::-1]
        res = []
        for v in top:
            if v == '0':
                nm = s.fresh('pz')
                s.e('%s: Word64 = 0' % nm)
                res.append(nm)
            else:
                res.append(v)
        return res

    def sub_inline(s, a, b, dst=None):
        """a - b (mod 2^64K): borrow chain from the least significant word."""
        k = len(a)
        out = [None] * k
        borrow = '0'
        for i in range(k - 1, -1, -1):
            d = s.fresh('sd')
            br = s.fresh('sb')
            s.e('%s: Word64, %s: CarryBit = Bits.subtract_with_borrow(%s, %s, %s)' % (d, br, a[i], b[i], borrow))
            out[i] = d
            borrow = br
        if dst:
            s.assign(dst, out)
            return dst
        return out

    def add_inline(s, a, b):
        """a + b and its carry out."""
        k = len(a)
        out = [None] * k
        carry = '0'
        for i in range(k - 1, -1, -1):
            d = s.fresh('ad')
            cy = s.fresh('ac')
            s.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, %s, %s)' % (d, cy, a[i], b[i], carry))
            out[i] = d
            carry = cy
        return out, carry

    def shift_left_var_inline(s, a, amount, extra=None):
        """In place: a = a << amount (1 <= amount <= 63 on this path), the
        bits of word `extra` (or zero) shifted in at the bottom."""
        k = len(a)
        if str(amount).isdigit():
            # a literal amount: the model keeps the top word below
            # 2 ** (64 - amount); the guard states it (finding #991)
            s.e('if %s > %s panic "Math: a shifted top word loses a bit" end if'
                % (a[0], hexw(MASK >> int(amount))))
        for i in range(k):
            nxt = a[i + 1] if i + 1 < k else extra
            # the top word loses no set bit (the caller's bound); a lower
            # word hands its top bits to the word above
            up = 'Bits.shift_left(%s, %s)' % (a[i], amount) if i == 0 else shl_low(a[i], amount, s)
            if nxt is None:
                s.e('%s = %s' % (a[i], up))
            else:
                s.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 64 - %s))'
                    % (a[i], up, nxt, amount))

    def shift_right_var_inline(s, a, amount):
        k = len(a)
        for i in range(k - 1, -1, -1):
            if i == 0:
                s.e('%s = Bits.shift_right(%s, %s)' % (a[i], a[i], amount))
            else:
                s.e('%s = Bits.bit_or(Bits.shift_right(%s, %s), %s)'
                    % (a[i], a[i], amount, shl_low(a[i - 1], '64 - %s' % amount, s)))

    def normalise_inline(s, a, shift_var, shift_type='WordShift'):
        """Shift a left until its top bit is set; shift_var gets the count."""
        lz = s.fresh('lead')
        s.e('%s: Word64BitCount = Bits.leading_zeros(%s)' % (lz, a[0]))
        s.e('# The top word is not zero (the value is at least 1/4), so the')
        s.e('# count is below 64.')
        s.e('if %s > 63 panic "Math: a normalised top word is zero" end if' % lz)
        s.e('%s = %s(%s)' % (shift_var, shift_type, lz))
        s.e('if %s > 0' % lz)
        s.ind += 1
        s.shift_left_var(a, lz)
        s.ind -= 1
        s.e('end if')

    # ── the K-word steps (K = 2..6) are calls of the functions of
    #    wide_words.brava (wide_ops.py); a K = 1 step stays inline ──────────
    def charge(s, kind, k):
        """Add the primitive cost of one call of wide_<kind>_<k> to the open counter."""
        if getattr(s, 'cstack', None):
            import wide_ops
            c, m = s.cstack[-1]
            for key, v in wide_ops.cost_of(kind, k).items():
                c[key] = c.get(key, 0) + v * m

    def wide_call(s, kind, k, args, lhs):
        """lhs = wide_<kind>_<k>(args); lhs entries are `name: Type` declarations
        or existing names (or '_')."""
        import wide_ops
        s.charge(kind, k)
        s.e('%s = %s(%s)' % (', '.join(lhs), wide_ops.fname(kind, k), ', '.join(args)))

    def wide_fresh(s, prefix, n, ty='Word64'):
        names = [s.fresh(prefix) for _ in range(n)]
        return names, ['%s: %s' % (nm, ty) for nm in names]

    def mul_trunc(s, a, b):
        import wide_ops
        k = len(a)
        if not wide_ops.has('multiply', k):
            return s.mul_trunc_inline(a, b)
        names, decl = s.wide_fresh('pr', k)
        s.wide_call('multiply', k, list(a) + list(b), decl)
        return names

    def add(s, a, b):
        import wide_ops
        k = len(a)
        if not wide_ops.has('add', k):
            return s.add_inline(a, b)
        names, decl = s.wide_fresh('ad', k)
        cy = s.fresh('ac')
        s.wide_call('add', k, list(a) + list(b), decl + ['%s: CarryBit' % cy])
        return names, cy

    def sub_borrow(s, a, b):
        """a - b (mod 2^64K) and the final borrow (1 when a < b)."""
        import wide_ops
        k = len(a)
        if not wide_ops.has('subtract', k):
            return s.sub_borrow_inline(a, b)
        names, decl = s.wide_fresh('sd', k)
        br = s.fresh('sb')
        s.wide_call('subtract', k, list(a) + list(b), decl + ['%s: CarryBit' % br])
        return names, br

    def sub(s, a, b, dst=None):
        import wide_ops
        k = len(a)
        if not wide_ops.has('subtract', k):
            return s.sub_inline(a, b, dst)
        if dst:
            s.wide_call('subtract', k, list(a) + list(b), list(dst) + ['_'])
            return dst
        out, _ = s.sub_borrow(a, b)
        return out

    def mul_small(s, a, w):
        """a * w exactly (w one word): len(a) + 1 words."""
        import wide_ops
        k = len(a)
        if not wide_ops.has('multiply_word', k):
            return s.mul_small_inline(a, w)
        names, decl = s.wide_fresh('ms', k + 1)
        s.wide_call('multiply_word', k, list(a) + [w], decl)
        return names

    def normalise(s, a, shift_var):
        """Shift a left until its top bit is set; shift_var gets the count."""
        import wide_ops
        k = len(a)
        if not wide_ops.has('normalise', k):
            return s.normalise_inline(a, shift_var)
        s.wide_call('normalise', k, list(a), list(a) + [shift_var])

    def shift_right_var(s, a, amount):
        """In place: a = a >> amount (1 <= amount <= 63)."""
        import wide_ops
        k = len(a)
        if not wide_ops.has('shift_right', k):
            return s.shift_right_var_inline(a, amount)
        s.wide_call('shift_right', k, list(a) + [amount], list(a))

    def shift_left_one_new(s, a):
        """a << 1 as new words (the top word loses no set bit)."""
        import wide_ops
        k = len(a)
        if not wide_ops.has('shift_left_one', k):
            names = s.copy('sl', a)
            s.shift_left_var_inline(names, '1')
            return names
        names, decl = s.wide_fresh('sl', k)
        s.wide_call('shift_left_one', k, list(a), decl)
        return names

    def shift_left_var(s, a, amount, extra=None):
        import wide_ops
        k = len(a)
        if str(amount) != '1' or extra is not None or not wide_ops.has('shift_left_one', k):
            return s.shift_left_var_inline(a, amount, extra)
        s.wide_call('shift_left_one', k, list(a), list(a))


def coefficient_functions(g, name, table, count):
    for w in range(1, T.MASTER_K + 1):
        g.e('# Word %d (1 = most significant) of 1/%s, %d-word fixed point.'
            % (w, '(2j+1)!' if name == 'sine' else '(2j)!', T.MASTER_K))
        g.e('function %s_coefficient_%d(j: TermIndex) return Word64' % (name, w))
        g.e('    require j <= %d' % count)
        g.e('    ensure none')
        g.e('is')
        g.ind += 1
        g.e('word: Word64 = 0')
        g.e('case j is')
        for j in range(1, T.NMAX_S + 1):
            g.ind += 1
            g.e('when %d' % j)
            v = (table[j] >> (64 * (T.MASTER_K - w))) & MASK if j <= count else 0
            g.ind += 1
            g.e('word = %s' % hexw(v))
            g.ind -= 2
        g.e('end case')
        g.e('return word')
        g.ind -= 1
        g.e('end %s_coefficient_%d' % (name, w))
        g.blank()


def series(g, z, k, name, nt, rho=None):
    """Horner over the coefficient words: returns z P(z) (sine: rho - rho z
    P(z), i.e. S; cosine: z P(z), i.e. E)."""
    acc = ['%s_acc_%d' % (name, i + 1) for i in range(k)]
    for i, a in enumerate(acc):
        g.e('%s: Word64 = %s_coefficient_%d(%d)' % (a, name, i + 1, nt))
    g.e('for term in 1..%d step -1' % (nt - 1))
    g.ind += 1
    p = g.mul_trunc(z, acc)
    cw = []
    for i in range(k):
        c = g.fresh('cw')
        g.e('%s: Word64 = %s_coefficient_%d(term)' % (c, name, i + 1))
        cw.append(c)
    g.sub(cw, p, dst=acc)
    g.ind -= 1
    g.e('end for')
    return g.mul_trunc(z, acc)


def kernel(g, k, n, decide):
    u = 64 * k
    fname = 'trig_kernel_%d' % k
    eps = {'sin': T.EPS['sin'], 'tan': T.EPS['tan']}
    g.e('# sin, cos or tan of a, %d-bit evaluation (K = %d words), %d-word' % (u, k, n))
    g.e('# reduction window; the pattern of the nearest binary64, signed by the')
    if decide:
        g.e('# quadrant, or UNDECIDED when the Ziv test cannot decide it.')
    else:
        g.e('# quadrant (the slow path rounds its value to nearest).')
    g.e('function %s(a: Real64, kind: TrigKind) return Real64' % fname)
    g.e('    require a >= 7.450580596923828e-09')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('bits: Word64 = f64_to_bits(a)')
    g.e('field: ExponentField = Math.remainder(Bits.shift_right(bits, 52), 2048)')
    g.e('mantissa: Word64 = Bits.bit_or(Bits.bit_and(bits, 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)')
    rho = g.decl_words('rho', k)
    g.e('shift_h: HalfShift = 0')
    g.e('quadrant: Quadrant = 0')
    g.e('folded: Boolean = FALSE')
    g.e('if bits <= 0x3FE9_21FB_5444_2D18')
    g.ind += 1
    g.e('# a <= pi/4 (the binary64 below it) is the reduced argument itself:')
    g.e('# a = (mantissa 2^-53) 2^-(1022 - field), 2^-27 <= a < 1.')
    g.e('near_field: ExponentField = field')
    g.e('if near_field < 996 near_field = 996 end if')
    g.e('if near_field > 1022 near_field = 1022 end if')
    g.e('%s = Bits.shift_left(mantissa, 11)' % rho[0])
    g.e('shift_h = 1022 - near_field')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.e('# Payne-Hanek: a = mantissa 2^e, e = field - 1075 in -53..971 (a > pi/4,')
    g.e('# finite). The window of 2/pi from bit e - 1 (virtual bit e + 63)')
    g.e('# times the mantissa, modulo 2^%d, is a 2/pi mod 4 with %d fraction' % (64 * n, 64 * n - 2))
    g.e('# bits, too small by less than 2^%d.' % (55 - 64 * n))
    g.e('far_field: ExponentField = field')
    g.e('if far_field < 1022 far_field = 1022 end if')
    g.e('if far_field > 2046 far_field = 2046 end if')
    g.e('window_bit: WindowBit = far_field - 1013')
    g.e('word_index: WindowWord = WindowWord(Math.quotient(window_bit, 64))')
    g.e('bit_offset: WordShift = WordShift(Math.remainder(window_bit, 64))')
    tw = []
    for j in range(n + 1):
        nm = 'table_%d' % j
        g.e('%s: Word64 = two_over_pi_word(word_index + %d)' % (nm, j))
        tw.append(nm)
    win = []
    for j in range(n):
        nm = 'window_%d' % (j + 1)
        g.e('%s: Word64 = %s' % (nm, tw[j]))
        win.append(nm)
    g.e('if bit_offset > 0')
    g.ind += 1
    for j in range(n):
        g.e('%s = Bits.bit_or(%s, Bits.shift_right(%s, 64 - bit_offset))'
            % (win[j], shl_low(tw[j], 'bit_offset', g), tw[j + 1]))
    g.ind -= 1
    g.e('end if')
    his = []
    los = []
    for j in range(n):
        h = 'mh_%d' % (j + 1)
        l = 'ml_%d' % (j + 1)
        g.e('%s: Word64, %s: Word64 = Bits.multiply_wide(mantissa, %s)' % (h, l, win[j]))
        his.append(h)
        los.append(l)
    red = [None] * n
    red[n - 1] = los[n - 1]
    carry = '0'
    for j in range(n - 2, -1, -1):
        r = 'red_%d' % (j + 1)
        c = 'rc_%d' % (j + 1)
        g.e('%s: Word64, %s: CarryBit = Bits.add_with_carry(%s, %s, %s)' % (r, c, los[j], his[j + 1], carry))
        red[j] = r
        carry = c
    g.e('quadrant = Math.remainder(Bits.shift_right(%s, 62), 4)' % red[0])
    fr = ['frac_%d' % (j + 1) for j in range(n)]
    g.e('%s: Word64 = Bits.bit_and(%s, 0x3FFF_FFFF_FFFF_FFFF)' % (fr[0], red[0]))
    for j in range(1, n):
        g.e('%s: Word64 = %s' % (fr[j], red[j]))
    g.e('if Bits.bit_and(%s, 0x2000_0000_0000_0000) <> 0' % red[0])
    g.ind += 1
    g.e('# fraction >= 1/2: take 1 - fraction (r < 0) in the next quadrant')
    quarter = ['0x4000_0000_0000_0000'] + ['0'] * (n - 1)
    g.sub(quarter, fr, dst=fr)
    g.e('quadrant = Math.remainder(quadrant + 1, 4)')
    g.e('folded = TRUE')
    g.ind -= 1
    g.e('end if')
    g.e('# |fraction| >= 2^-61.54 for every binary64 above pi/4 (the')
    g.e('# continued-fraction bound of trig64_reduction_bound.py), so its top')
    g.e('# word is not zero and has 2..63 leading zeros.')
    g.e('lead_zeros: Word64BitCount = Bits.leading_zeros(%s)' % fr[0])
    g.e('if lead_zeros < 2 or lead_zeros > 63 panic "Math: a reduced fraction outside 2 ** -64..2 ** -2" end if')
    g.e('norm_shift: NormShift = NormShift(lead_zeros)')
    phi = ['phi_%d' % (i + 1) for i in range(k)]
    for i in range(k):
        up = 'Bits.shift_left(%s, lead_zeros)' % fr[i] if i == 0 else shl_low(fr[i], 'norm_shift', g)
        g.e('%s: Word64 = Bits.bit_or(%s, Bits.shift_right(%s, 64 - norm_shift))'
            % (phi[i], up, fr[i + 1]))
    g.e('# phi in [1/2, 1), fraction = phi 2^-(norm_shift - 2); t = phi pi/4.')
    cpi = [hexw((T.PIO4[k] >> (64 * (k - 1 - i))) & MASK) for i in range(k)]
    cn = []
    for i in range(k):
        nm = 'pio4_%d' % (i + 1)
        g.e('%s: Word64 = %s' % (nm, cpi[i]))
        cn.append(nm)
    t = g.mul_trunc(phi, cn)
    g.e('if %s >= 0x8000_0000_0000_0000' % t[0])
    g.ind += 1
    g.e('# r = t 2^-(norm_shift - 3); t >= 1/2 needs norm_shift >= 3')
    g.assign(rho, t)
    g.e('if norm_shift >= 3 shift_h = norm_shift - 3 end if')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.e('# r = (2 t) 2^-(norm_shift - 2)')
    g.assign(rho, t)
    g.shift_left_var(rho, '1')
    g.e('shift_h = norm_shift - 2')
    g.ind -= 1
    g.e('end if')
    g.ind -= 1
    g.e('end if')
    g.e('# r = rho 2^-shift_h, rho in [1/2, 1); z = r^2 = rho^2 2^-(2 shift_h).')
    sq = g.mul_trunc(rho, rho)
    z = ['z_%d' % (i + 1) for i in range(k)]
    for i in range(k):
        g.e('%s: Word64 = %s' % (z[i], sq[i]))
    g.e('double_shift: DoubleShift = 2 * shift_h')
    g.e('if double_shift >= 64')
    g.ind += 1
    for i in range(k - 1, 0, -1):
        g.e('%s = %s' % (z[i], z[i - 1]))
    g.e('%s = 0' % z[0])
    g.ind -= 1
    g.e('end if')
    g.e('bit_shift: WordShift = WordShift(Math.remainder(double_shift, 64))')
    g.e('if bit_shift > 0')
    g.ind += 1
    g.shift_right_var(z, 'bit_shift')
    g.ind -= 1
    g.e('end if')
    g.e('odd: Boolean = Math.remainder(quadrant, 2) == 1')
    g.e('need_sine: Boolean = TRUE')
    g.e('need_cosine: Boolean = TRUE')
    g.e('if kind == TrigKind.Sine')
    g.e('    need_sine = not odd')
    g.e('    need_cosine = odd')
    g.e('end if')
    g.e('if kind == TrigKind.Cosine')
    g.e('    need_sine = odd')
    g.e('    need_cosine = not odd')
    g.e('end if')
    sine = g.decl_words('sine', k)
    cosine = g.decl_words('cosine', k)
    g.e('if need_sine')
    g.ind += 1
    g.e('# sin r = rho (1 - z P(z)) 2^-shift_h, P the Taylor series of')
    g.e('# (1 - sin r / r) / z to term %d' % T.NS[k])
    d = series(g, z, k, 'sine', T.NS[k])
    sp = g.mul_trunc(rho, d)
    g.sub(rho, sp, dst=sine)
    g.ind -= 1
    g.e('end if')
    g.e('if need_cosine')
    g.ind += 1
    g.e('# cos r = 1 - z Q(z), Q the Taylor series of (1 - cos r) / z to')
    g.e('# term %d; z Q(z) > 0 (r >= 2^-62), so 1 - z Q(z) < 1' % T.NC[k])
    ee = series(g, z, k, 'cosine', T.NC[k])
    zero = ['0'] * k
    g.sub(zero, ee, dst=cosine)
    g.e('if %s' % ' and '.join('%s == 0' % c for c in cosine))
    g.ind += 1
    for c in cosine:
        g.e('%s = 0xFFFF_FFFF_FFFF_FFFF' % c)
    g.ind -= 1
    g.e('end if')
    g.ind -= 1
    g.e('end if')
    res = g.decl_words('result', k)
    g.e('result_shift: ResultShift = 0')
    g.e('negative: Boolean = FALSE')
    g.e('lead_shift: ResultShift = 0')
    g.e('if kind == TrigKind.Tangent')
    g.ind += 1
    g.e('# tan r = sin r / cos r (quadrant even) or -cos r / sin r (odd)')
    num = g.decl_words('numerator', k)
    den = g.decl_words('denominator', k)
    g.e('numerator_shift: ResultShift = ResultShift(shift_h)')
    g.e('denominator_shift: ResultShift = 0')
    g.e('if odd')
    g.ind += 1
    g.assign(num, cosine)
    g.assign(den, sine)
    g.e('numerator_shift = 0')
    g.e('denominator_shift = ResultShift(shift_h)')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.assign(num, sine)
    g.assign(den, cosine)
    g.ind -= 1
    g.e('end if')
    g.e('negative = folded xor odd')
    g.normalise(num, 'lead_shift')
    g.e('numerator_shift = numerator_shift + lead_shift')
    g.normalise(den, 'lead_shift')
    g.e('denominator_shift = denominator_shift + lead_shift')
    g.e('# Newton reciprocal: y ~ 1 / (2 d), d = denominator 2^-%d in [1/2, 1),' % u)
    g.e('# seeded by the binary64 quotient 1 / d0 (d0 the top 53 bits of d,')
    g.e('# |1 - 2 d y| < 2^-51), %d steps (the error squares each step).' % (2 if k == 2 else 3))
    g.e('d_top: BitPattern = Bits.bit_and(Bits.shift_right(%s, 11), 0x000F_FFFF_FFFF_FFFF)' % den[0])
    g.e('d_seed: Real64 = bits_to_f64(Bits.bit_or(d_top, 0x3FE0_0000_0000_0000))')
    g.e('# d0 in [1/2, 1) by its pattern; the narrowing states it.')
    g.e('if d_seed < 0.5 d_seed = 0.5 end if')
    g.e('if d_seed > ONE_BELOW d_seed = ONE_BELOW end if')
    g.e('y_seed: Real64 = 1.0 / d_seed')
    g.e('y_top: Word64 = 0x001F_FFFF_FFFF_FFFF')
    g.e('if y_seed < 2.0')
    g.e('    y_top = Bits.bit_or(Bits.bit_and(f64_to_bits(y_seed), 0x000F_FFFF_FFFF_FFFF), 0x0010_0000_0000_0000)')
    g.e('end if')
    y = g.decl_words('recip', k)
    g.e('%s = Bits.shift_left(y_top, 11)' % y[0])
    half = ['0x8000_0000_0000_0000'] + ['0'] * (k - 1)
    for step in range(2 if k == 2 else 3):
        p = g.mul_trunc(den, y)
        cond = '%s < 0x8000_0000_0000_0000 or (%s == 0x8000_0000_0000_0000 and %s)' % (
            p[0], p[0], ' and '.join('%s == 0' % w for w in p[1:]))
        g.e('if %s' % cond)
        g.ind += 1
        g.e('# 2 d y <= 1: y = y + 2 y (1/2 - d y)')
        dlt = g.sub(half, p)
        corr = g.mul_trunc(y, dlt)
        cw = ['cr_%d_%d' % (step, i + 1) for i in range(k)]
        for i in range(k):
            g.e('%s: Word64 = %s' % (cw[i], corr[i]))
        g.shift_left_var(cw, '1')
        sm, cy = g.add(y, cw)
        g.assign(y, sm)
        g.e('if %s == 1' % cy)
        g.ind += 1
        g.e('# y stays below 1 (it approaches 1 / (2 d) <= 1 from below)')
        for w in y:
            g.e('%s = 0xFFFF_FFFF_FFFF_FFFF' % w)
        g.ind -= 1
        g.e('end if')
        g.ind -= 1
        g.e('else')
        g.ind += 1
        g.e('# 2 d y > 1: y = y - 2 y (d y - 1/2)')
        dlt = g.sub(p, half)
        corr = g.mul_trunc(y, dlt)
        cw = ['cs_%d_%d' % (step, i + 1) for i in range(k)]
        for i in range(k):
            g.e('%s: Word64 = %s' % (cw[i], corr[i]))
        g.shift_left_var(cw, '1')
        g.sub(y, cw, dst=y)
        g.ind -= 1
        g.e('end if')
    qm = g.mul_trunc(num, y)
    g.assign(res, qm)
    g.e('# num / den = 2 q 2^(denominator_shift - numerator_shift)')
    g.e('result_shift = numerator_shift - denominator_shift - 1')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.e('if need_sine')
    g.ind += 1
    g.assign(res, sine)
    g.e('result_shift = ResultShift(shift_h)')
    g.ind -= 1
    g.e('else')
    g.ind += 1
    g.assign(res, cosine)
    g.ind -= 1
    g.e('end if')
    g.e('if kind == TrigKind.Sine')
    g.e('    negative = (quadrant >= 2) xor (folded and (not odd))')
    g.e('else')
    g.e('    negative = (quadrant == 1 or quadrant == 2) xor (folded and odd)')
    g.e('end if')
    g.ind -= 1
    g.e('end if')
    g.normalise(res, 'lead_shift')
    g.e('result_shift = result_shift + lead_shift')
    g.e('# Round result 2^-%d 2^-result_shift (result normalised) to 53 bits:' % u)
    g.e('# the low 11 bits of the top word and the %d words below are the' % (k - 1))
    g.e('# tail; the midpoint is 0x400 followed by zeros.')
    g.e('tail_top: Word64 = Math.remainder(%s, 2048)' % res[0])
    lower = res[1:]
    g.e('round_up: CarryBit = 0')
    g.e('if tail_top > 0x400 round_up = 1 end if')
    if decide:
        e = T.EPS['sin']
        g.e('# Ziv test: the value is within EPS units of its last place of the')
        g.e('# exact one (%d for sin and cos, %d for tan, the bound of the' % (T.EPS['sin'], T.EPS['tan']))
        g.e('# evaluation); the rounding is decided when no value that close is')
        g.e('# a midpoint.')
        g.e('eps: Word64 = %d' % T.EPS['sin'])
        g.e('if kind == TrigKind.Tangent eps = %d end if' % T.EPS['tan'])
        g.e('if tail_top == 0x400')
        g.ind += 1
        above = ' or '.join(['%s > 0' % w for w in lower[:-1]] + ['%s > eps' % lower[-1]])
        g.e('if not (%s) return UNDECIDED end if' % above)
        g.e('round_up = 1')
        g.ind -= 1
        g.e('end if')
        g.e('if tail_top == 0x3FF')
        g.ind += 1
        below = ' and '.join(['%s == 0xFFFF_FFFF_FFFF_FFFF' % w for w in lower[:-1]] +
                             ['%s >= 0xFFFF_FFFF_FFFF_FFFF - eps' % lower[-1]])
        g.e('if %s return UNDECIDED end if' % below)
        g.ind -= 1
        g.e('end if')
    else:
        g.e('if tail_top == 0x400')
        g.ind += 1
        above = ' or '.join('%s > 0' % w for w in lower)
        g.e('if %s round_up = 1 end if' % above)
        g.ind -= 1
        g.e('end if')
    g.e('# The pattern of (top 53 bits + round_up) 2^-(53 + result_shift); a')
    g.e('# carry out of the 53 bits moves into the exponent field.')
    g.e('pattern: BitPattern = (1021 - result_shift) * 0x0010_0000_0000_0000 + Math.quotient(%s, 2048) + round_up' % res[0])
    g.e('if negative pattern = pattern + 0x8000_0000_0000_0000 end if')
    g.e('return bits_to_f64(pattern)')
    g.ind -= 1
    g.e('end %s' % fname)
    g.blank()


def main():
    g = G()
    g.ind = 0
    out = g.lines
    head = '''# trig_kernels.brava: the correctly rounded binary64 sin, cos and tan
# (finding #898, R-02-FLOAT-REPRO-2, R-17-MATH-12). Generated by
# verification/tools/crmath/gen_trig64.py from its bit-exact model
# trig64.py; regenerate, do not edit by hand.
#
# Exact multi-word integer arithmetic on the Bits wide-word primitives
# (R-17-BITS-3) throughout; a binary64 operation only seeds tan's
# reciprocal. For a = |x| >= 2^-27:
#
# Reduction. a <= pi/4 is used as is. Otherwise a = m 2^e (Payne-Hanek):
# the window of 2/pi from bit e - 1 (the table below: %d words, bits
# 1..%d) times m modulo 2^64N gives a 2/pi mod 4 to 2^(55 - 64N); its two
# integer bits are the quadrant, the fraction f is folded to |f| <= 1/2
# and normalised (|f| >= 2^-61.54 for every binary64, so at most 63
# leading zeros), and r = f pi/2 = rho 2^-h with rho in [1/2, 1).
#
# Evaluation in K-word fixed point (every product floored to K words):
# sin r = rho (1 - z P(z)) 2^-h and cos r = 1 - z Q(z), z = r^2 <= 0.617,
# P and Q the Taylor series to their %d-th (K = 2) / %d-th (K = 4)
# terms by Horner, the dropped terms below 2^-(64K + 8); tan r is
# sin r / cos r (or -cos r / sin r) through a Newton reciprocal.
#
# Error (in units of the normalised result's last place, 2^-64K
# relative): reduction below 2^-11 (2^(117 - 64N) relative, N = 4 for
# K = 2, N = 6 for K = 4), each floored product 1, the Horner recurrence
# contracts by z <= 0.62: sin, cos at most 16 units, tan at most 140
# (measured: 3.2 and 5.3, trig64_errors.py). The Ziv test takes 128 and
# 512 units.
#
# Rounding. The fast kernel (K = 2) rounds when no value within its error
# bound is a binary64 midpoint, else returns UNDECIDED; the slow kernel
# (K = 4, relative error below 2^-245) rounds its value to nearest. The
# exact value is never a midpoint (sin, cos, tan of a nonzero binary64
# are transcendental), and the fast path's 2^-121 decides every argument
# except those within 2^-68 binary64 ulp of a midpoint.
#
# Worst-case cost (fixed sequences, the Horner loops of fixed trip
# count), in wide-word primitives: trig_kernel_2 463 (sin, cos) or 1,019
# (tan), trig_kernel_4 3,307 or 7,387; tan adds one binary64 division per
# kernel. Measured (x64, 2026-11-26): 91 ns (sin, cos) and 176 ns (tan)
# on the fast path, 0.5 us and 1.0 us on the slow path.

package Math is

    use Bits

internal

    # Which function a kernel computes.
    type TrigKind is (Sine, Cosine, Tangent)

    # The fast kernel's answer when its Ziv test cannot decide (no sin,
    # cos or tan of a binary64 in the library's domains is this large).
    UNDECIDED: Real64 = 1.0e300

    type ExponentField is 0..2047
    # WindowBit starts at 0: Math.quotient / remainder (window_bit, 64) is
    # typed by it (§17.4), so it holds the divisor 64 and the results too.
    type WindowBit     is 0..1033
    type WindowWord    is 0..16
    type TableIndex    is 0..22
    type WordShift     is 0..63
    type NormShift     is 2..63
    type HalfShift     is 0..61
    type DoubleShift   is 0..122
    type ResultShift   is -256..255
    type Quadrant      is 0..3
    type TermIndex     is 1..%d

''' % (T.TABLE_WORDS - 1, 64 * (T.TABLE_WORDS - 1), T.NS[2], T.NS[4], T.NMAX_S)
    for line in head.split('\n'):
        out.append(line)
    g.ind = 1
    g.e('# Word i of 2/pi: word 0 is zero (bits -63..0), word i >= 1 holds bits')
    g.e('# 64(i - 1) + 1 .. 64 i after the binary point.')
    g.e('function two_over_pi_word(i: TableIndex) return Word64')
    g.e('    require none')
    g.e('    ensure none')
    g.e('is')
    g.ind += 1
    g.e('word: Word64 = 0')
    g.e('case i is')
    for i in range(T.TABLE_WORDS):
        g.e('    when %d' % i)
        g.e('        word = %s' % hexw(T.TABLE[i]))
    g.e('end case')
    g.e('return word')
    g.ind -= 1
    g.e('end two_over_pi_word')
    g.blank()
    coefficient_functions(g, 'sine', T.SIN_COEF, T.NMAX_S)
    coefficient_functions(g, 'cosine', T.COS_COEF, T.NMAX_C)
    kernel(g, 2, 4, True)
    kernel(g, 4, 6, False)
    g.ind = 0
    g.e('end Math')
    print('\n'.join(out))


if __name__ == '__main__':
    assert T.NMAX_S == T.NMAX_C
    main()
