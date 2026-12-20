"""Check the Brava Field25519 and NetEd25519 sources against the Lean models
NetCrypto/Field25519Impl.lean and NetCrypto/Ed25519Impl.lean.

The checker reads

  standard_source/Field25519/field_25519.brava  (Field25519Impl)
  standard_source/NetEd25519/net_ed25519.brava  (Ed25519Impl)

and works as tools/check_tls_crypto.py does (whose helpers it imports,
with the `and`/`or`/`not` and `if`/`else` extensions of
tools/check_aes_gcm.py): for every modelled function it requires the
statements to match a pinned list (the exact text, or `~PREFIX` when the
rest of the statement is translated), translates the arithmetic into a
Lean term over Nat with the package constants replaced by their values,
and writes a theorem that the Lean model definition equals the translation
(`rfl`). The loop skeletons (`List.range'` folds, `loopWhile` fuel, the
`case` of fold_top, the early-return scan of canonical_scalar) are pinned
and checked once by a reader against the Lean definitions.

The curve constants of NetEd25519 (BASEPOINT, CURVE_D, SQRT_MINUS_ONE,
ORDER) are copied from the source into theorems that the Lean model
constants equal them.

Usage: python check_ed25519.py REPO_ROOT OUT.lean [--compare]
The generated file is kept as NetCrypto/Ed25519Source.lean; `--compare`
fails when the sources no longer generate exactly that file.
"""
import argparse
import re
from pathlib import Path

import check_tls_crypto as base
from check_tls_crypto import Section, body, constants, pinned, require, statements, theorem
import check_aes_gcm as gcm
from check_aes_gcm import GcmExpr, GcmRun, loop, ret

base.CONVERSIONS.update({"FieldLimb", "FieldValue"})


def rng(header, const):
    """`for v in A..B [invariant ...]`, A and B constant expressions."""
    m = re.fullmatch(r"for \w+ in (.+?)\.\.(.+?)(?: invariant .*)?", header)
    require(m, f"loop header {header!r}")

    def value(text):
        names = set(re.findall(r"[A-Z][A-Z0-9_]*", text))
        return eval(text, {"__builtins__": {}}, {n: const(n) for n in names})

    a, b = value(m.group(1)), value(m.group(2))
    return f"(List.range' {a} {b - a + 1})"


def expr(text, env, sec):
    return GcmExpr(text, env, sec).run()


def rhs(stmt):
    return stmt.split(" = ", 1)[1]


# --------------------------------------------------------------- Field25519

FIELD_CALLS = {"limb_at": "limbAt", "field_constant": "fieldConstant", "decode_fixed_field": "decodeFixed",
               "decode_field": "decodeField", "encode_field": "encodeField", "field_add": "fieldAdd",
               "field_subtract": "fieldSubtract", "field_multiply": "fieldMultiply", "field_square": "fieldSquare",
               "field_inverse": "fieldInverse", "carry_limbs": "carryLimbs", "fold_top": "foldTop"}


def field_section(src):
    const = constants(src)
    sec = Section(const, FIELD_CALLS, fields={"limbs": "limbs"})
    out = []
    lt = pinned(src, "limb_at", ["item: @Word64 = get(value.limbs, index)", "if item?", "word: Word64 = item",
                                 "return FieldLimb(bit_and(word, LIMB_MASK))", "end if", "return ZERO_LIMB"])
    some = expr(rhs("x = " + lt[3][len("return "):]), {"word": "word"}, sec)
    out.append(f"theorem limb_at_src (v : List Nat) (index : Nat) :\n    limbAt v index =\n"
               f"      (match v[index - 1]? with | some word => {some} | none => {const('ZERO_LIMB')}) := rfl\n")
    fc = pinned(src, "field_constant", ["~return FieldValue(List("])
    out.append(theorem("field_constant_src", "(value : Nat)", "fieldConstant value", ret(fc, {"value": "value"}, sec)))
    dfd = pinned(src, "decode_field", ["if count(bytes) <> FIELD_BYTES", "return NONE", "end if",
                                       "return decode_fixed_field(bytes)"])
    out.append(theorem("decode_field_src", "(bytes : List Nat)", "decodeField bytes",
                       ret(dfd, {"bytes": "bytes"}, sec, some=True)))
    dx = pinned(src, "decode_fixed_field", ["mutable limbs: List(Word64) = List()", "for i in 0..LIMBS - 1",
                                            "~location: ElementCount = ", "~value: FieldLimb = ", "if i == LIMBS - 1",
                                            "~value = ", "end if", "~limbs = ", "end for",
                                            "frozen: List(Word64) = limbs", "return FieldValue(frozen)"])
    step = loop(dx[2:8], {"bytes": "bytes", "limbs": "limbs", "i": "i"}, sec, ["limbs"])
    out.append(theorem("decode_step_src", "(bytes limbs : List Nat) (i : Nat)", "decodeStep bytes limbs i", step))
    out.append(theorem("decode_fixed_field_src", "(bytes : List Nat)", "decodeFixed bytes",
                       f"{rng(dx[1], const)}.foldl (decodeStep bytes) []"))
    # the while loops that append one limb per iteration
    head = "while count({0}) < LIMBS invariant count({0}) <= LIMBS"
    fa = pinned(src, "field_add", ["mutable sum: List(Word64) = List()", head.format("sum"),
                                   "~index: ElementCount = ", "~sum = ", "end while", "return carry_limbs(sum)"])
    step = loop(fa[2:4], {"left": "left", "right": "right", "sum": "sum"}, sec, ["sum"])
    out.append(theorem("add_step_src", "(left right sum : List Nat)", "addStep left right sum", step))
    cond = expr("count(sum) < LIMBS", {"sum": "sum"}, sec)
    out.append(theorem("field_add_src", "(left right : List Nat)", "fieldAdd left right",
                       f"carryLimbs (loopWhile (fun sum => decide {cond}) (addStep left right) "
                       f"{const('LIMBS')} [])"))
    fs = pinned(src, "field_subtract", ["mutable difference: List(Word64) = List()", "~low: Word64 = ",
                                        "~difference = append(difference, ", head.format("difference"),
                                        "~index: ElementCount = ", "~difference = ", "end while",
                                        "return carry_limbs(difference)"])
    step = loop(fs[4:6], {"left": "left", "right": "right", "difference": "difference"}, sec, ["difference"])
    out.append(theorem("sub_step_src", "(left right difference : List Nat)", "subStep left right difference", step))
    r = GcmRun({"left": "left", "right": "right"}, sec)
    r.run(fs[0:3])
    cond = expr("count(difference) < LIMBS", {"difference": "difference"}, sec)
    out.append(theorem("field_subtract_src", "(left right : List Nat)", "fieldSubtract left right",
                       r.wrap(f"carryLimbs (loopWhile (fun difference => decide {cond}) (subStep left right) "
                              f"{const('LIMBS')} {r.env['difference']})")))
    fm = pinned(src, "field_multiply", [
        "~mutable product: List(Word64) = List(", "for i in 1..LIMBS invariant count(product) == LIMBS",
        "~first: FieldLimb = ", "for j in 1..LIMBS invariant count(product) == LIMBS", "~second: FieldLimb = ",
        "~index: ElementCount = ", "~term: Word64 = ", "if index > LIMBS", "~index = ", "~term = ", "end if",
        "~product[index] = ", "end for", "end for", "return carry_limbs(product)"])
    step = loop(fm[4:12], {"right": "right", "first": "first", "i": "i", "j": "j", "product": "product"}, sec,
                ["product"])
    out.append(theorem("mul_cell_src", "(right : List Nat) (first i : Nat) (product : List Nat) (j : Nat)",
                       "mulCell right first i product j", step))
    r = GcmRun({"left": "left", "i": "i"}, sec)
    r.run(fm[2:3])
    out.append(theorem("mul_row_src", "(left right product : List Nat) (i : Nat)", "mulRow left right product i",
                       r.wrap(f"{rng(fm[3], const)}.foldl (mulCell right {r.env['first']} i) product")))
    init = expr(rhs(fm[0]), {}, sec)
    out.append(theorem("field_multiply_src", "(left right : List Nat)", "fieldMultiply left right",
                       f"carryLimbs ({rng(fm[1], const)}.foldl (mulRow left right) {init})"))
    sq = pinned(src, "field_square", ["return field_multiply(value, value)"])
    out.append(theorem("field_square_src", "(value : List Nat)", "fieldSquare value", ret(sq, {"value": "value"}, sec)))
    fi = pinned(src, "field_inverse", ["~LOW_EXPONENT: Byte = ", "result: FieldValue = field_constant(1)",
                                       "for step in 0..FIELD_BITS - 1", "~bit: ElementCount = ",
                                       "result = field_square(result)", "~if bit >= OCTET_BITS or ",
                                       "result = field_multiply(result, value)", "end if", "end for",
                                       "return result"])
    low = int(rhs(fi[0]).replace("_", ""), 0)
    step = loop(fi[3:8], {"value": "value", "result": "result", "step": "step", "LOW_EXPONENT": str(low)}, sec,
                ["result"])
    out.append(theorem("inv_step_src", "(value result : List Nat) (step : Nat)", "invStep value result step", step))
    out.append(theorem("field_inverse_src", "(value : List Nat)", "fieldInverse value",
                       f"{rng(fi[2], const)}.foldl (invStep value) {expr(rhs(fi[1]), {}, sec)}"))
    sw = pinned(src, "swap_fields", ["mutable first: List(Word64) = List()", "mutable second: List(Word64) = List()",
                                     "~mask: FieldLimb = ", "for i in 1..LIMBS", "~difference: FieldLimb = ",
                                     "~first = ", "~second = ", "end for", "left_value: List(Word64) = first",
                                     "right_value: List(Word64) = second",
                                     "return FieldValue(left_value), FieldValue(right_value)"])
    step = loop(sw[4:7], {"left": "left", "right": "right", "mask": "mask", "i": "i", "first": "st.1",
                          "second": "st.2"}, sec, ["first", "second"])
    out.append(theorem("swap_step_src", "(left right : List Nat) (mask : Nat) (st : List Nat × List Nat) (i : Nat)",
                       "swapStep left right mask st i", step))
    r = GcmRun({"flag": "flag"}, sec)
    r.run(sw[2:3])
    out.append(theorem("swap_fields_src", "(left right : List Nat) (flag : Nat)", "swapFields left right flag",
                       r.wrap(f"{rng(sw[3], const)}.foldl (swapStep left right {r.env['mask']}) ([], [])")))
    ft = pinned(src, "fold_top", ["mutable folded: List(Word64) = List()", head.format("folded"),
                                  "~index: ElementCount = ", "~word: FieldLimb = ", "case index is", "when 1",
                                  "~folded = ", "when LIMBS", "~folded = ", "when others", "~folded = ", "end case",
                                  "end while", "return carry_limbs(folded)"])
    r = GcmRun({"value": "value", "folded": "folded"}, sec)
    r.run(ft[2:4])
    arms = [expr(rhs(ft[k]), r.env, sec) for k in (6, 8, 10)]
    out.append(theorem("fold_step_src", "(value folded : List Nat)", "foldStep value folded",
                       r.wrap(f"(if {r.env['index']} = 1 then {arms[0]} else if {r.env['index']} = "
                              f"{const('LIMBS')} then {arms[1]} else {arms[2]})")))
    cond = expr("count(folded) < LIMBS", {"folded": "folded"}, sec)
    out.append(theorem("fold_top_src", "(value : List Nat)", "foldTop value",
                       f"carryLimbs (loopWhile (fun folded => decide {cond}) (foldStep value) {const('LIMBS')} [])"))
    cl = pinned(src, "carry_limbs", [
        "~CARRY_PASSES: Byte = ", "mutable digits: List(Word64) = words",
        "for _ in 1..CARRY_PASSES invariant count(digits) == LIMBS",
        "for i in 1..LIMBS - 1 invariant count(digits) == LIMBS", "~carry: Word64 = ", "~digits[i] = ",
        "~digits[i + 1] = ", "end for", "~carry: Word64 = ", "~digits[LIMBS] = ", "~digits[1] = ", "end for",
        "mutable result: List(Word64) = List()", "for word in digits", "~result = ", "end for",
        "frozen: List(Word64) = result", "return FieldValue(frozen)"])
    passes = int(rhs(cl[0]))
    step = loop(cl[4:7], {"digits": "digits", "i": "i"}, sec, ["digits"])
    out.append(theorem("carry_step_src", "(digits : List Nat) (i : Nat)", "carryStep digits i", step))
    top = loop(cl[8:11], {"digits": "digits"}, sec, ["digits"])
    out.append(theorem("carry_round_src", "(digits : List Nat)", "carryRound digits",
                       f"(let digits := {rng(cl[3], const)}.foldl carryStep digits; {top})"))
    fin = loop(cl[14:15], {"result": "result", "word": "word"}, sec, ["result"])
    local = lambda n: passes if n == "CARRY_PASSES" else const(n)
    out.append(theorem("carry_limbs_src", "(words : List Nat)", "carryLimbs words",
                       f"(let digits := {rng(cl[2], local)}.foldl (fun digits _ => carryRound digits) words; "
                       f"digits.foldl (fun result word => {fin}) [])"))
    en = pinned(src, "encode_field", [
        "folded: FieldValue = fold_top(fold_top(value))", "~reduced: FieldValue = ", "~above_prime: CarryBit = ",
        "chosen: FieldValue, unused: FieldValue = swap_fields(folded, reduced, above_prime)",
        "mutable bytes: List(Byte) = List()", "for i in 1..LIMBS", "~limb: FieldLimb = ", "if i == LIMBS",
        "~limb = ", "end if", "~bytes = ", "~bytes = ", "end for", "frozen: List(Byte) = bytes", "return frozen"])
    step = loop(en[6:12], {"chosen": "chosen", "bytes": "bytes", "i": "i"}, sec, ["bytes"])
    out.append(theorem("encode_step_src", "(chosen bytes : List Nat) (i : Nat)", "encodeStep chosen bytes i", step))
    r = GcmRun({"value": "value"}, sec)
    r.run(en[0:3])
    out.append(theorem("encode_field_src", "(value : List Nat)", "encodeField value",
                       r.wrap(f"let chosen := (swapFields {r.env['folded']} {r.env['reduced']} "
                              f"{r.env['above_prime']}).1; {rng(en[5], const)}.foldl (encodeStep chosen) []")))
    out.append(f"theorem field_constants : ({const('LIMBS')} : Nat) = limbCount ∧ "
               f"({const('LIMB_RADIX')} : Nat) = radix ∧ ({const('FIELD_BITS')} : Nat) = fieldBits ∧ "
               f"({const('PRIME_DIFFERENCE')} : Nat) = topDifference ∧ "
               f"({const('TWO_PRIME_DIFFERENCE')} : Nat) = foldFactor ∧ ({const('FIELD_BYTES')} : Nat) = 32 := by "
               f"decide\n")
    return ("section Field\nopen NetCrypto.Field25519 NetCrypto.Field25519Impl\n\n" + "\n".join(out)
            + "\nend Field\n")


# ----------------------------------------------------------------- NetEd25519

class EdExpr(GcmExpr):
    """Optional variables (`x?` tests, narrowed reads), `not x?`, the
    EdwardsPoint constructor and the Digest of `sha_512`."""

    def negation(self):
        if self.peek() == "not" and self.peek(2) == "?":
            self.take()
            return f"(!{self.atom()})"
        return super().negation()

    def atom(self):
        tok = self.peek()
        if tok is not None and self.env.get("?" + tok):
            self.take()
            if self.peek() == "?":
                self.take()
                return f"{self.env[tok]}.isSome"
            return f"({self.env[tok]}.getD default)"
        return super().atom()

    def read(self, name):
        if name.endswith(".bytes"):
            return self.read(name[:-len(".bytes")])
        return super().read(name)

    def call(self, name, args):
        if name == "EdwardsPoint":
            named = dict(a for a in args if isinstance(a, tuple))
            require(list(named) == ["x_coordinate", "y_coordinate", "z_coordinate", "xy_coordinate"] and
                    len(args) == 4, "EdwardsPoint(x_coordinate, y_coordinate, z_coordinate, xy_coordinate)")
            return "(⟨" + ", ".join(named.values()) + "⟩ : EdPoint)"
        return super().call(name, args)


OPTIONAL_DECL = re.compile(r"^([a-z_][a-z0-9_]*): @[A-Za-z0-9]+ = (.+)$")


class EdRun(GcmRun):
    """GcmRun with EdExpr, optional declarations, and update blocks that
    return (the rest of the body is then run in both branches)."""

    def expr(self, text):
        return EdExpr(text, self.env, self.sec).run()

    def child(self):
        return EdRun(self.env, self.sec, self.fresh, self.some)

    def returns(self, text):
        if text == "NONE":
            return "none"
        term = self.expr(text)
        return f"(some {term})" if self.some else term

    def run(self, stmts):
        i = 0
        while i < len(stmts):
            s = stmts[i]
            m = OPTIONAL_DECL.fullmatch(s)
            if m:
                self.bind(m.group(1), self.expr(m.group(2)))
                self.env["?" + m.group(1)] = True
                i += 1
                continue
            if s.startswith("if "):
                inner, j = self.block(stmts, i + 1)
                if not isinstance(inner, tuple) and any(x.startswith("return ") for x in inner) \
                        and not inner[-1].startswith("return "):
                    taken = self.child().run(inner + stmts[j:])
                    rest = self.child().run(stmts[j:])
                    require(taken is not None and rest is not None, "an if/return chain must end in return")
                    return self.wrap(f"(if {self.expr(s[3:])} then {taken} else {rest})")
                if not isinstance(inner, tuple) and inner and inner[-1].startswith("return "):
                    taken = self.child().run(inner)
                    rest = self.child().run(stmts[j:])
                    require(rest is not None, "an if/return chain must end in return")
                    return self.wrap(f"(if {self.expr(s[3:])} then {taken} else {rest})")
            if s.startswith("return "):
                require(i == len(stmts) - 1, "return before the end of a block")
                return self.wrap(self.returns(s[len("return "):]))
            if not s.startswith("if "):
                require(GcmRun.run(self, [s]) is None, "statement")
                i += 1
                continue
            # an update block (no return): GcmRun's
            inner, j = self.block(stmts, i + 1)
            require(GcmRun.run(self, stmts[i:j]) is None, "update block")
            i = j
        return None


def ed_ret(stmts, env, sec, some=False):
    term = EdRun(env, sec, some=some).run(stmts)
    require(term is not None, "no return")
    return term


def ed_loop(stmts, env, sec, state):
    r = EdRun(env, sec)
    require(r.run(stmts) is None, "return inside a loop body")
    out = [r.env[v] for v in state]
    return r.wrap(out[0] if len(out) == 1 else "(" + ", ".join(out) + ")")


ED_CALLS = dict(FIELD_CALLS, canonical_scalar="canonicalScalar", decode_point="decodePoint",
                sqrt_candidate="sqrtCandidate", identity="identity", add_points="addPoints",
                multiply_point="multiplyPoint", cofactor="cofactor", point_matches="pointMatches",
                field_matches="fieldMatches", sha_512="Sha512Impl.sha512Bytes")
ED_LISTS = {"BASEPOINT": "basepoint", "CURVE_D": "curveD", "SQRT_MINUS_ONE": "sqrtMinusOne", "ORDER": "order"}


def ed_section(src, field_src):
    raw = constants(src, field_src)

    def const(name):
        if name == "MAX_LENGTH":
            return 2 ** 32
        if name in ED_LISTS:
            return ED_LISTS[name]
        return raw(name)

    sec = Section(const, ED_CALLS, fields={"x_coordinate": "x", "y_coordinate": "y", "z_coordinate": "z",
                                           "xy_coordinate": "t"})
    out = []
    for name, lean in ED_LISTS.items():
        m = re.search(r"^    " + name + r": List\(Byte\) = List\((.*?)\)$", src, re.M | re.S)
        require(m, f"constant {name}")
        values = [int(v.strip(), 0) for v in m.group(1).replace("\n", " ").split(",")]
        require(len(values) == 32, f"{name} has 32 octets")
        out.append(f"theorem {lean}_src : {lean} = [{', '.join(map(str, values))}] := rfl\n")
    out.append(f"theorem max_length : ({const('MAX_LENGTH')} : Nat) = maxLength := rfl\n")
    cs = pinned(src, "canonical_scalar", ["if count(bytes) <> FIELD_BYTES", "return FALSE", "end if",
                                          "for i in 0..FIELD_BYTES - 1", "~offset: ElementCount = ",
                                          "if bytes[offset] <> ORDER[offset]", "~return ", "end if", "end for",
                                          "return FALSE"])
    r = EdRun({"bytes": "bytes", "i": "i"}, sec)
    r.run(cs[4:5])
    cond, result = r.expr(cs[5][3:]), r.expr(cs[6][len("return "):])
    out.append(theorem("scan_step_src", "(bytes : List Nat) (st : Option Bool) (i : Nat)", "scanStep bytes st i",
                       f"(match st with | some r => some r | none => {r.wrap(f'(if {cond} then some {result} else none)')})"))
    head = ed_ret(cs[0:3] + ["return TRUE"], {"bytes": "bytes"}, sec)
    require(head.endswith(" then false else true)"), "canonical_scalar length test")
    out.append(theorem("canonical_scalar_src", "(bytes : List Nat)", "canonicalScalar bytes",
                       head[:-len("true)")] + f"(({rng(cs[3], const)}.foldl (scanStep bytes) none).getD false))"))
    fm = pinned(src, "field_matches", ["return encode_field(left) == encode_field(right)"])
    out.append(theorem("field_matches_src", "(left right : List Nat)", "fieldMatches left right",
                       f"({ed_ret(fm, {'left': 'left', 'right': 'right'}, sec)} : Bool)",
                       "by unfold fieldMatches; rfl"))
    sq = pinned(src, "sqrt_candidate", ["result: FieldValue = square", "for _ in 2..SQRT_EXPONENT_BITS - 1",
                                        "result = field_multiply(field_square(result), square)", "end for",
                                        "return field_square(result)"])
    step = ed_loop(sq[2:3], {"result": "result", "square": "square"}, sec, ["result"])
    fin = ed_ret(sq[4:5], {"result": "result_0"}, sec)
    out.append(theorem("sqrt_candidate_src", "(square : List Nat)", "sqrtCandidate square",
                       f"(let result_0 := {rng(sq[1], const)}.foldl (fun result _ => {step}) square; {fin})"))
    dp = pinned(src, "decode_point", [
        "if count(bytes) <> FIELD_BYTES", "return NONE", "end if", "last: Byte = bytes[FIELD_BYTES]",
        "sign: Byte = shift_right(last, SIGN_BIT)",
        "ordinate: List(Byte) = left(bytes, FIELD_BYTES - 1) & List(bit_and(last, SIGN_CLEAR_MASK))",
        "ordinate_value: @FieldValue = decode_field(ordinate)",
        "if not ordinate_value? or encode_field(ordinate_value) <> ordinate", "return NONE", "end if",
        "one: FieldValue = field_constant(1)", "zero: FieldValue = field_constant(0)",
        "yy: FieldValue = field_square(ordinate_value)", "numerator: FieldValue = field_subtract(yy, one)",
        "denominator: FieldValue = field_add(field_multiply(parameter, yy), one)",
        "square: FieldValue = field_multiply(numerator, field_inverse(denominator))",
        "candidate: FieldValue = sqrt_candidate(square)", "if not field_matches(field_square(candidate), square)",
        "candidate = field_multiply(candidate, root_minus_one)",
        "if not field_matches(field_square(candidate), square)", "return NONE", "end if", "end if",
        "if sign == 1 and field_matches(candidate, zero)", "return NONE", "end if",
        "candidate_bytes: List(Byte) = encode_field(candidate)", "if count(candidate_bytes) <> FIELD_BYTES",
        "return NONE", "end if", "if bit_and(candidate_bytes[1], ONE_OCTET) <> sign",
        "candidate = field_subtract(zero, candidate)", "end if",
        "return EdwardsPoint(x_coordinate = candidate, y_coordinate = ordinate_value, z_coordinate = one, "
        "xy_coordinate = field_multiply(candidate, ordinate_value))"])
    out.append(theorem("decode_point_src", "(bytes parameter root_minus_one : List Nat)",
                       "decodePoint bytes parameter root_minus_one",
                       ed_ret(dp, {"bytes": "bytes", "parameter": "parameter", "root_minus_one": "root_minus_one"},
                              sec, some=True)))
    idn = pinned(src, "identity", ["zero: FieldValue = field_constant(0)", "one: FieldValue = field_constant(1)",
                                   "return EdwardsPoint(x_coordinate = zero, y_coordinate = one, z_coordinate = one, "
                                   "xy_coordinate = zero)"])
    out.append(theorem("identity_src", "", "identity", ed_ret(idn, {}, sec)))
    ap = pinned(src, "add_points", [
        "minus: FieldValue = field_multiply(field_subtract(left.y_coordinate, left.x_coordinate), "
        "field_subtract(right.y_coordinate, right.x_coordinate))",
        "plus: FieldValue = field_multiply(field_add(left.y_coordinate, left.x_coordinate), "
        "field_add(right.y_coordinate, right.x_coordinate))",
        "xy_product: FieldValue = field_multiply(twice_d, field_multiply(left.xy_coordinate, right.xy_coordinate))",
        "depth: FieldValue = field_multiply(left.z_coordinate, right.z_coordinate)",
        "doubled: FieldValue = field_add(depth, depth)", "difference: FieldValue = field_subtract(plus, minus)",
        "near: FieldValue = field_subtract(doubled, xy_product)", "far: FieldValue = field_add(doubled, xy_product)",
        "sum: FieldValue = field_add(plus, minus)",
        "return EdwardsPoint(x_coordinate = field_multiply(difference, near), y_coordinate = field_multiply(far, sum), "
        "z_coordinate = field_multiply(near, far), xy_coordinate = field_multiply(difference, sum))"])
    out.append(theorem("add_points_src", "(left right : EdPoint) (twice_d : List Nat)", "addPoints left right twice_d",
                       ed_ret(ap, {"left": "left", "right": "right", "twice_d": "twice_d"}, sec)))
    mp = pinned(src, "multiply_point", [
        "result: EdwardsPoint = identity()", "multiple: EdwardsPoint = base", "for octet in scalar",
        "bits: Byte = octet", "for _ in 1..OCTET_BITS", "if bit_and(bits, ONE_OCTET) == ONE_OCTET",
        "result = add_points(result, multiple, twice_d)", "end if", "multiple = add_points(multiple, multiple, twice_d)",
        "bits = shift_right(bits, 1)", "end for", "end for", "return result"])
    step = ed_loop(mp[5:10], {"result": "st.1", "multiple": "st.2.1", "bits": "st.2.2", "twice_d": "twice_d"}, sec,
                   ["result", "multiple", "bits"])
    out.append(theorem("mul_bit_src", "(twice_d : List Nat) (st : EdPoint × EdPoint × Nat) (k : Nat)",
                       "mulBit twice_d st k", step))
    out.append(theorem("mul_octet_src", "(twice_d : List Nat) (st : EdPoint × EdPoint) (octet : Nat)",
                       "mulOctet twice_d st octet",
                       f"(let r := {rng(mp[4], const)}.foldl (mulBit twice_d) (st.1, st.2, octet); (r.1, r.2.1))"))
    out.append(theorem("multiply_point_src", "(base : EdPoint) (scalar twice_d : List Nat)",
                       "multiplyPoint base scalar twice_d",
                       f"(scalar.foldl (mulOctet twice_d) ({expr(mp[0].split(' = ', 1)[1], {}, sec)}, base)).1"))
    cf = pinned(src, "cofactor", ["result: EdwardsPoint = point", "for _ in 1..COFACTOR_DOUBLINGS",
                                  "result = add_points(result, result, twice_d)", "end for", "return result"])
    step = ed_loop(cf[2:3], {"result": "result", "twice_d": "twice_d"}, sec, ["result"])
    out.append(theorem("cofactor_src", "(point : EdPoint) (twice_d : List Nat)", "cofactor point twice_d",
                       f"{rng(cf[1], const)}.foldl (fun result _ => {step}) point"))
    pm = pinned(src, "point_matches", [
        "return field_matches(field_multiply(left.x_coordinate, right.z_coordinate), "
        "field_multiply(right.x_coordinate, left.z_coordinate)) and "
        "field_matches(field_multiply(left.y_coordinate, right.z_coordinate), "
        "field_multiply(right.y_coordinate, left.z_coordinate))"])
    out.append(theorem("point_matches_src", "(left right : EdPoint)", "pointMatches left right",
                       f"({ed_ret(pm, {'left': 'left', 'right': 'right'}, sec)} : Bool)",
                       "by unfold pointMatches; rfl"))
    ve = pinned(src, "verify_ed25519", [
        "if count(public_key) <> FIELD_BYTES or count(signature) <> SIGNATURE_BYTES or "
        "count(message) > MAX_LENGTH - SIGNATURE_BYTES", "return FALSE", "end if",
        "scalar: List(Byte) = right(signature, FIELD_BYTES)", "if not canonical_scalar(scalar)", "return FALSE",
        "end if", "parameter: @FieldValue = decode_field(CURVE_D)", "root: @FieldValue = decode_field(SQRT_MINUS_ONE)",
        "if not parameter? or not root?", "return FALSE", "end if", "encoded_r: List(Byte) = left(signature, FIELD_BYTES)",
        "base: @EdwardsPoint = decode_point(BASEPOINT, parameter, root)",
        "signer: @EdwardsPoint = decode_point(public_key, parameter, root)",
        "nonce: @EdwardsPoint = decode_point(encoded_r, parameter, root)",
        "if not base? or not signer? or not nonce?", "return FALSE", "end if",
        "twice_d: FieldValue = field_add(parameter, parameter)",
        "strong_signer: EdwardsPoint = cofactor(signer, twice_d)",
        "strong_nonce: EdwardsPoint = cofactor(nonce, twice_d)",
        "if point_matches(strong_signer, identity()) or point_matches(strong_nonce, identity())", "return FALSE",
        "end if", "challenge: Digest = sha_512(encoded_r & public_key & message)",
        "left: EdwardsPoint = cofactor(multiply_point(base, scalar, twice_d), twice_d)",
        "right: EdwardsPoint = add_points(strong_nonce, multiply_point(strong_signer, challenge.bytes, twice_d), "
        "twice_d)", "return point_matches(left, right)"])
    out.append(theorem("verify_ed25519_src", "(public_key message signature : List Nat)",
                       "verifyEd25519 public_key message signature",
                       ed_ret(ve, {"public_key": "public_key", "message": "message", "signature": "signature"}, sec)))
    pk = pinned(src, "ed25519_public_key_valid", [
        "parameter: @FieldValue = decode_field(CURVE_D)", "root: @FieldValue = decode_field(SQRT_MINUS_ONE)",
        "if not parameter? or not root?", "return FALSE", "end if",
        "signer: @EdwardsPoint = decode_point(public_key, parameter, root)", "if not signer?", "return FALSE",
        "end if", "twice_d: FieldValue = field_add(parameter, parameter)",
        "return not point_matches(cofactor(signer, twice_d), identity())"])
    out.append(theorem("ed25519_public_key_valid_src", "(public_key : List Nat)", "publicKeyValid public_key",
                       ed_ret(pk, {"public_key": "public_key"}, sec)))
    return ("section Ed\nopen NetCrypto.Field25519Impl NetCrypto.Ed25519Impl\n\n" + "\n".join(out) + "\nend Ed\n")


# -------------------------------------------------------------------- driver

HEADER = """import NetCrypto.Ed25519Impl
/-! Generated by tools/check_ed25519.py from the Brava sources of
Field25519 and NetEd25519. Each theorem states that a Lean model
definition is the translation of the source text (package constants
replaced by their values). -/
namespace NetCrypto.Ed25519Source
set_option linter.unusedVariables false
"""


def generate(root):
    read = lambda rel: (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")
    field_src = gcm.strip_comments(read("standard_source/Field25519/field_25519.brava"))
    ed_src = gcm.strip_comments(read("standard_source/NetEd25519/net_ed25519.brava"))
    parts = [HEADER, field_section(field_src), ed_section(ed_src, field_src)]
    parts.append("end NetCrypto.Ed25519Source\n")
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("root", type=Path, help="the repository root")
    parser.add_argument("proof", type=Path)
    parser.add_argument("--compare", action="store_true",
                        help="do not write: fail unless PROOF is exactly what the sources generate")
    args = parser.parse_args()
    text = generate(args.root)
    if args.compare:
        have = args.proof.read_text(encoding="utf-8") if args.proof.exists() else ""
        require(have == text, f"{args.proof} is not what the sources generate: regenerate it")
        print(f"{args.proof} matches the sources")
        return
    args.proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {args.proof}")


if __name__ == "__main__":
    main()
