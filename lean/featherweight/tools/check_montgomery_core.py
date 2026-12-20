"""Check NetMontgomery's limb arithmetic against the Lean model.

The checker reads standard_source/NetMontgomery/net_montgomery.brava and
standard_source/NetP256/net_p256.brava. For each loop of multiply_words,
add_mod, subtract_words, reduce, residue_subtract, to_bytes and zero_mask
it

* requires the function's statements to be exactly the listed ones, so a
  change to the loop structure (order, indices, bounds) fails the check;
* translates the arithmetic of the limb step from the source text into a
  Lean term over Nat and writes a theorem that the term is the step of
  the Lean definition in NetCrypto/P256Words.lean (mulRow, row, addLoop,
  subLoop, maskedLimb, reduce, residueSubtract; octetsOf, select and
  zeroMask in NetCrypto/P256Encode.lean).

It also checks the constants these bodies use (OCTET_BITS = 8,
LIMB_BYTES = 4, LIMB_BITS, LIMB_RADIX = 2^32, OCTET_MASK = 255,
WORD_BITS = 32, WORD_RADIX = 2^32).

The loop structure itself (one limb per iteration, from the low limb up,
over the fitted width) is the part the pinned statements fix and a reader
checks once against the Lean recursion.

Usage: python check_montgomery_core.py MONTGOMERY.brava P256.brava OUT.lean
then:  lake env lean OUT.lean   (from lean/featherweight)
"""
import argparse
import re
from pathlib import Path

from check_p256_core import body, require, statements

PINNED = {
    "multiply_words": [
        "modulus_words: List(ModWord) = fit_words(ring.modulus, limb_count)",
        "left_words: List(ModWord) = fit_words(lhs, limb_count)",
        "right_words: List(ModWord) = fit_words(rhs, limb_count)",
        "mutable result: List(ModWord) = zero_words(limb_count)",
        "upper_limb: CarryBit = 0",
        "for row in 1..limb_count",
        "invariant count(result) == limb_count",
        "invariant count(right_words) == limb_count",
        "invariant count(left_words) == limb_count",
        "invariant count(modulus_words) == limb_count",
        "outer: ModWord = right_words[row]",
        "carry: ModWord = ZERO",
        "for column in 1..limb_count",
        "invariant count(result) == limb_count",
        "invariant count(left_words) == limb_count",
        "total: Word64 = Word64(left_words[column] * outer) + Word64(result[column]) + Word64(carry)",
        "result[column] = low_word(total)",
        "carry = high_word(total)",
        "end for",
        "extra: Word64 = Word64(upper_limb) + Word64(carry)",
        "reduction_factor: ModWord = low_word(Word64(result[1] * ring.factor))",
        "carry = ZERO",
        "for column in 1..limb_count",
        "invariant count(result) == limb_count",
        "invariant count(modulus_words) == limb_count",
        "total: Word64 = Word64(reduction_factor * modulus_words[column]) + Word64(result[column]) + Word64(carry)",
        "if column > 1",
        "result[column - 1] = low_word(total)",
        "end if",
        "carry = high_word(total)",
        "end for",
        "combined: Word64 = extra + Word64(carry)",
        "result[limb_count] = low_word(combined)",
        "upper_limb = CarryBit(bit_and(shift_right(combined, LIMB_BITS), Word64(1)))",
        "end for",
        "frozen: List(ModWord) = result",
        "return reduce(frozen, modulus_words, upper_limb, limb_count)",
    ],
    "add_mod": [
        "carry: CarryBit = 0",
        "mutable words: List(ModWord) = List()",
        "while count(words) < width invariant count(words) <= width",
        "index: ElementCount = ElementCount(count(words) + 1)",
        "sum: Word64 = limb_at(a, index) + limb_at(b, index) + carry",
        "words = append(words, low_word(sum))",
        "carry = CarryBit(shift_right(sum, LIMB_BITS))",
        "end while",
        "frozen: List(ModWord) = words",
        "return reduce(frozen, modulus, carry, width)",
    ],
    "subtract_words": [
        "borrow = 0",
        "mutable words: List(ModWord) = List()",
        "while count(words) < width invariant count(words) <= width",
        "index: ElementCount = ElementCount(count(words) + 1)",
        "difference: Word64 = LIMB_RADIX + limb_at(a, index) - limb_at(b, index) - borrow",
        "borrow = CarryBit(1 - shift_right(difference, LIMB_BITS))",
        "words = append(words, low_word(difference))",
        "end while",
        "frozen: List(ModWord) = words",
        "return frozen",
    ],
    "reduce": [
        "mutable borrow: CarryBit = 0",
        "difference: List(ModWord) = subtract_words(value, modulus, width, mutable borrow)",
        "use_difference: CarryBit = bit_or(high, CarryBit(1 - borrow))",
        "mutable words: List(ModWord) = List()",
        "while count(words) < width invariant count(words) <= width",
        "index: ElementCount = ElementCount(count(words) + 1)",
        "changed: ModWord = ModWord(bit_xor(limb_at(value, index), limb_at(difference, index)) * use_difference)",
        "words = append(words, bit_xor(limb_at(value, index), changed))",
        "end while",
        "frozen: List(ModWord) = words",
        "return frozen",
    ],
    "residue_subtract": [
        "mutable borrow: CarryBit = 0",
        "difference: List(ModWord) = subtract_words(left, right, ring.width, mutable borrow)",
        "mutable output: List(ModWord) = List()",
        "carry: CarryBit = 0",
        "width: WordCount = ring.width",
        "modulus: List(ModWord) = ring.modulus",
        "while count(output) < width invariant count(output) <= width",
        "index: ElementCount = ElementCount(count(output) + 1)",
        "sum: Word64 = Word64(limb_at(difference, index)) + Word64(limb_at(modulus, index) * borrow) + carry",
        "output = append(output, low_word(sum))",
        "carry = CarryBit(shift_right(sum, LIMB_BITS))",
        "end while",
        "frozen: List(ModWord) = output",
        "return frozen",
    ],
}

PINNED["to_bytes"] = [
    "if count(value) <> ring.width or size < 0 or size > ring.width * LIMB_BYTES",
    "return NONE",
    "end if",
    "words: List(ModWord) = multiply_words(ring, value, ring.raw_one, ring.width)",
    "mutable little: List(Byte) = List()",
    "for word in words",
    "for i in 0..LIMB_BYTES - 1",
    "little = append(little, Byte(bit_and(shift_right(word, i * OCTET_BITS), OCTET_MASK)))",
    "end for",
    "end for",
    "padded: List(Byte) = little",
    "mutable ordered: List(Byte) = List()",
    "mutable excess: Byte = 0",
    "for i in 0..count(padded) - 1",
    "found: @Byte = get(padded, count(padded) - i)",
    "if not found?",
    "return NONE",
    "end if",
    "octet: Byte = found",
    "if i >= count(padded) - size",
    "ordered = append(ordered, octet)",
    "else",
    "excess = bit_or(excess, octet)",
    "end if",
    "end for",
    "if excess <> 0",
    "return NONE",
    "end if",
    "frozen: List(Byte) = ordered",
    "return frozen",
]

# The ring setup (finding #2220) and the functions the RSA and ECDSA
# paths call around the limb loops. Their models are in
# NetCrypto/MontgomeryRing.lean and NetCrypto/MontgomeryImpl.lean.
PINNED["montgomery"] = [
    "if count(modulus) == 0 or count(modulus) > MAX_MODULUS_BYTES or modulus[1] == 0",
    "return NONE",
    "end if",
    "width: WordCount = WordCount(Math.quotient(count(modulus) + LIMB_BYTES - 1, LIMB_BYTES))",
    "words: List(ModWord) = decode_words(modulus, width)",
    "low: ModWord = words[1]",
    "if bit_and(low, ONE) == 0 or (width == 1 and low <= ONE)",
    "return NONE",
    "end if",
    "factor: ModWord = negative_inverse(low)",
    "raw_one: List(ModWord) = decode_words(List(ONE_OCTET), width)",
    "mutable mont_one: List(ModWord) = zero_words(width)",
    "mont_one[width] = ONE",
    "for _ in 1..LIMB_BITS",
    "invariant count(mont_one) == width",
    "mont_one = add_mod(mont_one, mont_one, words, width)",
    "end for",
    "two: List(ModWord) = add_mod(mont_one, mont_one, words, width)",
    "provisional: Montgomery = Montgomery(words, factor, raw_one, mont_one, mont_one, width)",
    "radix_bits: Word64 = Word64(width * LIMB_BITS)",
    "radix_power: List(Byte) = List(Byte(shift_right(radix_bits, OCTET_BITS)), "
    "Byte(bit_and(radix_bits, Word64(OCTET_MASK))))",
    "squared_radix: List(ModWord) = power_words(provisional, two, radix_power)",
    "return Montgomery(words, factor, raw_one, mont_one, squared_radix, width)",
]
PINNED["negative_inverse"] = [
    "estimate: ModWord = ONE",
    "for _ in 1..INVERSE_REFINEMENTS",
    "low_product: ModWord = low_word(Word64(low * estimate))",
    "correction: ModWord = low_word(Word64(LIMB_RADIX + 2 - low_product))",
    "estimate = low_word(Word64(estimate * correction))",
    "end for",
    "return low_word(Word64(LIMB_RADIX - estimate))",
]
PINNED["zero_words"] = [
    "mutable words: List(ModWord) = List()",
    "while count(words) < size invariant count(words) <= size",
    "words = append(words, ZERO)",
    "end while",
    "frozen: List(ModWord) = words",
    "return frozen",
]
PINNED["decode_words"] = [
    "length: ElementCount = count(bytes)",
    "mutable words: List(ModWord) = List()",
    "index: ElementCount = 0",
    "while index < width",
    "invariant index <= width",
    "invariant count(words) == index",
    "word: ModWord = ZERO",
    "for j in 0..LIMB_BYTES - 1",
    "from_end: ElementCount = ElementCount(index * LIMB_BYTES + j)",
    "if from_end < length",
    "word = bit_or(word, shift_left(ModWord(bytes[length - from_end]), j * OCTET_BITS))",
    "end if",
    "end for",
    "words = append(words, word)",
    "index += 1",
    "end while",
    "frozen: List(ModWord) = words",
    "return frozen",
]
PINNED["from_bytes"] = [
    "if count(value) > ring.width * LIMB_BYTES",
    "return NONE",
    "end if",
    "words: List(ModWord) = decode_words(value, ring.width)",
    "mutable borrow: CarryBit = 0",
    "_ = subtract_words(words, ring.modulus, ring.width, mutable borrow)",
    "if borrow == 0",
    "return NONE",
    "end if",
    "return multiply_words(ring, words, ring.squared_radix, ring.width)",
]
PINNED["power_words"] = [
    "width: WordCount = ring.width",
    "result: List(ModWord) = residue_one(ring)",
    "for octet in exponent",
    "invariant count(result) == width",
    "for i in 0..OCTET_BITS - 1",
    "invariant count(result) == width",
    "result = multiply_words(ring, result, result, width)",
    "bit: Byte = bit_and(shift_right(octet, OCTET_BITS - 1 - i), Byte(1))",
    "if bit == 1",
    "result = multiply_words(ring, result, base, width)",
    "end if",
    "end for",
    "end for",
    "return result",
]
PINNED["power_from_bytes"] = [
    "residue: @List(ModWord) = from_bytes(ring, encoded)",
    "if not residue?",
    "return NONE",
    "end if",
    "return power_words(ring, residue, exponent)",
]
PINNED["residue_power"] = ["return power_words(ring, base, exponent)"]
PINNED["residue_one"] = ["width: WordCount = ring.width", "return fit_words(ring.one, width)"]
PINNED["multiply"] = ["limb_count: WordCount = ring.width", "return multiply_words(ring, lhs, rhs, limb_count)"]

# The constructor assigns its parameters to the fields in this order.
CONSTRUCTOR = """        constructor Montgomery(words: List(ModWord), inverse_factor: ModWord, unit: List(ModWord),
                               mont_unit: List(ModWord), rr: List(ModWord), width_words: WordCount)
            require none is
            modulus = words
            width = width_words
            factor = inverse_factor
            raw_one = unit
            one = mont_unit
            squared_radix = rr
        end Montgomery
"""

PINNED_P256 = {
    "zero_mask": [
        "aggregate: ModWord = 0",
        "for word in value",
        "aggregate = bit_or(aggregate, word)",
        "end for",
        "inverted: Word64 = Word64(WORD_RADIX - aggregate)",
        "return CarryBit(shift_right(inverted, WORD_BITS))",
    ],
}

CONSTANTS = [
    ("montgomery", r"\n\s*OCTET_BITS = 8\n"),
    ("montgomery", r"\n\s*LIMB_BYTES = 4\n"),
    ("montgomery", r"\n\s*LIMB_BITS = LIMB_BYTES \* OCTET_BITS\n"),
    ("montgomery", r"\n\s*LIMB_RADIX: Word64 = 2 \*\* LIMB_BITS\n"),
    ("montgomery", r"\n\s*OCTET_MASK: ModWord = 255\n"),
    ("montgomery", r"\n\s*MAX_MODULUS_BYTES = 1024\n"),
    ("montgomery", r"\n\s*INVERSE_REFINEMENTS = 5\n"),
    ("montgomery", r"\n\s*ONE: ModWord = 1\n"),
    ("montgomery", r"\n\s*ZERO: ModWord = 0\n"),
    ("montgomery", r"\n\s*ONE_OCTET: Byte = 1\n"),
    ("montgomery", r"\n\s*type WordCount is 1\.\.256\n"),
    ("p256", r"\n\s*WORD_BITS = 32\n"),
    ("p256", r"\n\s*WORD_RADIX: Word64 = 2 \*\* WORD_BITS\n"),
]

TOKEN = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_.]*|[0-9]+|[-+*(),\[\]])")


def tokens(text):
    out, pos = [], 0
    text = text.strip()
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m, f"cannot read {text[pos:]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


class Translate:
    """Source expression -> Lean Nat term. names maps source reads to Lean names."""
    UNARY = {"Word64": "{}", "ModWord": "{}", "CarryBit": "{}", "Byte": "{}", "WordCount": "{}",
             "low_word": "({} % radix)", "high_word": "({} / radix)"}
    BINARY = {"bit_and": "({} &&& {})", "bit_or": "({} ||| {})", "bit_xor": "({} ^^^ {})",
              "Math.quotient": "({} / {})"}

    def __init__(self, text, names):
        self.toks, self.i, self.names = tokens(text), 0, names

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def take(self, want=None):
        tok = self.peek()
        require(tok is not None and (want is None or tok == want), f"expected {want}, got {tok}")
        self.i += 1
        return tok

    def run(self):
        term = self.sum()
        require(self.peek() is None, f"trailing {self.toks[self.i:]}")
        return term

    def sum(self):
        term = self.product()
        while self.peek() in ("+", "-"):
            op = self.take()
            term = f"({term} {op} {self.product()})"
        return term

    def product(self):
        term = self.atom()
        while self.peek() == "*":
            self.take()
            term = f"({term} * {self.atom()})"
        return term

    def args(self):
        self.take("(")
        out = [self.sum()]
        while self.peek() == ",":
            self.take()
            out.append(self.sum())
        self.take(")")
        return out

    def atom(self):
        tok = self.take()
        if tok == "(":
            term = self.sum()
            self.take(")")
            return term
        if tok.isdigit():
            return tok
        if tok == "LIMB_RADIX":
            return "radix"
        if tok == "LIMB_BITS" and "LIMB_BITS" not in self.names:
            return "32"
        if tok == "LIMB_BYTES" and "LIMB_BYTES" not in self.names:
            return "4"
        if tok == "count" and self.peek() == "(":
            (arg,) = self.args()
            require(arg == "bytes", f"count of {arg}")
            return "len"
        if tok in self.UNARY and self.peek() == "(":
            (arg,) = self.args()
            return self.UNARY[tok].format(arg)
        if tok in self.BINARY:
            a, b = self.args()
            return self.BINARY[tok].format(a, b)
        if tok == "shift_right":
            self.take("(")
            arg = self.sum()
            self.take(",")
            amount = self.take()
            if amount == "LIMB_BITS":
                self.take(")")
                return f"({arg} / radix)"
            require(amount == "OCTET_BITS", f"shift by {amount}")
            if self.peek() == ")":
                self.take(")")
                return f"({arg} >>> 8)"
            rest = "8"
            while self.peek() != ")":
                op = self.take()
                require(op == "-", f"shift amount operator {op}")
                rest = f"({rest} - {self.atom()})"
            self.take(")")
            return f"({arg} >>> {rest})"
        if tok == "limb_at":
            self.take("(")
            xs = self.take()
            self.take(",")
            self.take("index")
            self.take(")")
            key = f"limb_at({xs})"
        elif self.peek() == "[":
            self.take("[")
            idx = self.take()
            self.take("]")
            key = f"{tok}[{idx}]"
        else:
            key = tok
        require(key in self.names, f"unmapped read {key}")
        return self.names[key]


def rhs(stmt):
    return stmt.split(" = ", 1)[1]


def tr(stmt, names):
    return Translate(rhs(stmt), names).run()


def pinned(source, table):
    got = {}
    for name, want in table.items():
        have = statements(body(source, name))
        require(have == want, f"{name}: statements differ from the pinned list:\n"
                + "\n".join(f"  {h!r}" for h in have))
        got[name] = have
    return got


def setup_theorems(got):
    """The ring setup, negative_inverse and power_words, translated."""
    ni = got["negative_inverse"]
    lp = tr(ni[2], {"low": "low", "estimate": "e"})
    co = tr(ni[3], {"low_product": "lp"})
    es = tr(ni[4], {"estimate": "e", "correction": "c"})
    require(ni[6].startswith("return "), "negative_inverse: result")
    fin = Translate(ni[6][len("return "):], {"estimate": "e"}).run()
    mg = got["montgomery"]
    rb = tr(mg[19], {"width": "w"})
    rp = rhs(mg[20])
    require(rp.startswith("List(") and rp.endswith(")"), "montgomery: radix_power")
    parts = [t.strip() for t in rp[len("List("):-1].split(", Byte(")]
    require(len(parts) == 2, "montgomery: two octets of radix_power")
    hi = Translate(parts[0], {"radix_bits": "rb"}).run()
    lo = Translate("Byte(" + parts[1], {"radix_bits": "rb", "OCTET_MASK": "255"}).run()
    wd = tr(mg[3], {"modulus": "bytes"})
    pw = got["power_words"]
    bit = tr(pw[7], {"octet": "o", "i": "i"})
    return f"""
-- negative_inverse: five refinements (INVERSE_REFINEMENTS = 5) of the
-- translated step from one, then the translated negation
theorem negative_inverse_src (low : Nat) :
    negativeInverse low = (fun e => {fin}) ((List.range 5).foldl (fun e _ =>
      (fun lp => (fun c => {es}) ({co})) ({lp})) 1) := rfl
-- montgomery: width = ceil(count / LIMB_BYTES); the exponent octets of
-- squared_radix are the translated radix_power of radix_bits = width * LIMB_BITS
theorem montgomery_width_src (len : Nat) : (len + 4 - 1) / 4 = {wd} := rfl
theorem montgomery_radix_power_src (w : Nat) :
    MontgomeryRing.radixPower w = [(fun rb => {hi}) ({rb}), (fun rb => {lo}) ({rb})] := rfl
-- mont_one: zero_words(width) with limb `width` (1-based) set to ONE
theorem montgomery_leading_src (w : Nat) (hw : 0 < w) :
    MontgomeryRing.leading w = (zeros w).set (w - 1) 1 := MontgomeryRing.leading_set w hw
-- power_words: bit i of an octet, MSB first, is octetBits
theorem power_words_bit_src (o : Nat) :
    (List.range 8).map (fun i => (fun b => b == 1) ({bit})) = octetBits o := rfl
"""


def generate(source, p256):
    for which, pattern in CONSTANTS:
        require(re.search(pattern, source if which == "montgomery" else p256), f"constant {pattern} not found")
    require(CONSTRUCTOR in source, "Montgomery constructor: fields differ from the pinned assignment")
    got = pinned(source, PINNED)
    zm = pinned(p256, PINNED_P256)["zero_mask"]
    require(rhs(zm[2]) == "bit_or(aggregate, word)", "zero_mask: aggregate")
    require(rhs(zm[4]) == "Word64(WORD_RADIX - aggregate)"
            and zm[5] == "return CarryBit(shift_right(inverted, WORD_BITS))", "zero_mask: result")
    mask = Translate("CarryBit(shift_right(Word64(WORD_RADIX - aggregate), LIMB_BITS))",
                     {"WORD_RADIX": "radix", "aggregate": "g"}).run()
    cut = Translate(rhs(got["to_bytes"][7])[len("append(little, "):-1]
                    .replace("shift_right(word, i * OCTET_BITS)", "SHIFTED"),
                    {"SHIFTED": "s", "OCTET_MASK": "255"}).run()
    mw, am, sw, rd, rs = (got[k] for k in ("multiply_words", "add_mod", "subtract_words", "reduce",
                                           "residue_subtract"))
    t1 = tr(mw[15], {"left_words[column]": "l", "outer": "outer", "result[column]": "r", "carry": "c"})
    t2 = tr(mw[25], {"reduction_factor": "outer", "modulus_words[column]": "l",
                     "result[column]": "r", "carry": "c"})
    low = tr("x = low_word(total)", {"total": "t"})
    high = tr("x = high_word(total)", {"total": "t"})
    require(rhs(mw[16]) == "low_word(total)" and rhs(mw[17]) == "high_word(total)"
            and rhs(mw[27]) == "low_word(total)" and rhs(mw[29]) == "high_word(total)",
            "multiply_words: limb and carry of a step")
    extra = tr(mw[19], {"upper_limb": "u", "carry": "c"})
    factor = tr(mw[20], {"result[1]": "h", "ring.factor": "factor"})
    combined = tr(mw[31], {"extra": "e", "carry": "c"})
    upper = tr(mw[33], {"combined": "k"})
    add_sum = tr(am[4], {"limb_at(a)": "a", "limb_at(b)": "b", "carry": "c"})
    add_carry = tr(am[6], {"sum": "s"})
    require(rhs(am[5]) == "append(words, low_word(sum))", "add_mod: limb of a step")
    sub_diff = tr(sw[4], {"limb_at(a)": "a", "limb_at(b)": "b", "borrow": "c"})
    sub_borrow = tr(sw[5], {"difference": "d"})
    require(rhs(sw[6]) == "append(words, low_word(difference))", "subtract_words: limb of a step")
    use = tr(rd[2], {"high": "h", "borrow": "c"})
    changed = tr(rd[6], {"limb_at(value)": "v", "limb_at(difference)": "d", "use_difference": "w"})
    require(rhs(rd[7]).startswith("append(words, ") and rhs(rd[7]).endswith(")"), "reduce: limb of a step")
    masked = tr("x = " + rhs(rd[7])[len("append(words, "):-1], {"limb_at(value)": "v", "changed": "g"})
    rs_sum = tr(rs[8], {"limb_at(difference)": "a", "limb_at(modulus)": "m", "borrow": "w", "carry": "c"})
    rs_carry = tr(rs[10], {"sum": "s"})
    require(rhs(rs[9]) == "append(output, low_word(sum))", "residue_subtract: limb of a step")
    setup = setup_theorems(got)
    return f"""import NetCrypto.MontgomeryImpl
/-! Generated by tools/check_montgomery_core.py from net_montgomery.brava.
Each theorem states that the arithmetic of a source limb step, translated
from the source text, is the step of the Lean definition. -/
namespace NetCrypto.MontgomerySource
open NetCrypto.P256Words NetCrypto.P256Encode NetCrypto.P256Domain NetCrypto.P256Scalar
local notation "radix" => (4294967296 : Nat)

-- multiply_words, multiply pass: total, its low limb and carry are mulRow's step
theorem multiply_step (l outer r c : Nat) :
    mulRow [l] outer [r] c = ([(fun t => {low}) ({t1})], (fun t => {high}) ({t1})) := by
  simp [mulRow]
-- multiply_words, reduction pass: the same step on the modulus limbs
theorem reduce_step (l outer r c : Nat) :
    mulRow [l] outer [r] c = ([(fun t => {low}) ({t2})], (fun t => {high}) ({t2})) := by
  simp only [mulRow]; grind
-- multiply_words, row: extra, reduction factor, combined top limb, upper limb
theorem row_parts (u c e h factor k : Nat) :
    {extra} = u + c ∧ {factor} = (h * factor) % radix ∧ {combined} = e + c ∧
      {upper} = (k / radix) &&& 1 := ⟨rfl, rfl, rfl, rfl⟩
-- add_mod: addLoop's step
theorem add_step (a b c : Nat) :
    addLoop [a] [b] c = ([(fun s => s % radix) ({add_sum})], (fun s => {add_carry}) ({add_sum})) := by
  simp [addLoop]
-- subtract_words: subLoop's step
theorem subtract_step (a b c : Nat) :
    subLoop [a] [b] c = ([(fun d => d % radix) ({sub_diff})], (fun d => {sub_borrow}) ({sub_diff})) := by
  simp [subLoop]
-- reduce: the selection bit and the masked limb
theorem reduce_parts (h c v d w : Nat) :
    {use} = h ||| (1 - c) ∧ (fun g => {masked}) ({changed}) = maskedLimb v d w := ⟨rfl, rfl⟩
-- residue_subtract: addLoop's step on the difference and the masked modulus limb
theorem residue_subtract_step (a m w c : Nat) :
    addLoop [a] [m * w] c = ([(fun s => s % radix) ({rs_sum})], (fun s => {rs_carry}) ({rs_sum})) := by
  simp [addLoop]

-- zero_mask: the OR of the limbs, then the bit above 32 of 2^32 - aggregate
-- (WORD_BITS = 32, read as the 32-bit shift)
theorem zero_mask_step (ws : List Nat) :
    (fun g => {mask}) (orAll ws) = zeroMask ws := rfl
-- to_bytes: octet i of a limb (i in 0..3) is the limb shifted by 8 i, masked to 8 bits
theorem to_bytes_octet (w : Nat) :
    [0, 1, 2, 3].map (fun i => (fun s => {cut}) (w >>> (i * 8))) = octetsOf w := rfl
{setup}
end NetCrypto.MontgomerySource
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path, help="net_montgomery.brava")
    parser.add_argument("p256", type=Path, help="net_p256.brava")
    parser.add_argument("proof", type=Path)
    parser.add_argument("--compare", action="store_true",
                        help="fail unless PROOF already holds exactly the generated text")
    args = parser.parse_args()
    source = args.source.read_text(encoding="utf-8").replace("\r\n", "\n")
    p256 = args.p256.read_text(encoding="utf-8").replace("\r\n", "\n")
    text = generate(source, p256)
    if args.compare:
        have = args.proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{args.proof} differs from the text the sources generate")
        print(f"{args.proof} matches the sources")
        return
    args.proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {args.proof}")


if __name__ == "__main__":
    main()
