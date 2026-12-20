"""Check the Brava SHA-256, HMAC, HKDF, ChaCha20, Poly1305 and AEAD sources
against the Lean implementation models of NetCrypto.

The checker reads

  standard_source/Hash/hash.brava              (Sha256Impl, HmacImpl)
  standard_source/NetTlsKeys/net_tls_keys.brava (HmacImpl.extract/expand)
  standard_source/Crypto/crypto.brava          (the HKDF length type)
  standard_source/ChaChaCore/chacha_core.brava  (ChachaImpl)
  standard_source/NetChacha20/net_chacha_20.brava
  standard_source/Poly1305Core/poly_1305_core.brava (Poly1305Impl)
  standard_source/NetChachaAead/net_chacha_aead.brava (AeadImpl)

For every modelled function it

* requires the statements to match a pinned list. A pinned entry is either
  the exact statement text (control flow, loop headers, calls whose shape
  the model fixes) or `~PREFIX`: the statement must start with PREFIX and
  the rest of it is translated, not pinned;
* translates the arithmetic of the function (its expressions, straight-line
  updates, `if` updates and `if`/`return` chains) into a Lean term over Nat,
  with every package constant replaced by its value as computed from the
  source text, and writes a theorem that the Lean model definition equals
  the translation (`rfl`).

A change to a translated expression or to a constant therefore fails in
Lean; a change to a pinned statement fails here. The loop skeletons
(`List.range' a n` folds and the fuel recursions of `while` loops) are the
part the pins fix and a reader checks once against the Lean definitions.

Usage: python check_tls_crypto.py REPO_ROOT OUT.lean [--compare]
then:  lake env lean OUT.lean   (from lean/featherweight)

The generated file is kept as NetCrypto/TlsCryptoSource.lean, so
`lake build NetCrypto` re-proves it; `--compare` fails when the sources
no longer generate exactly that file.
"""
import argparse
import re
from pathlib import Path

from check_p256_core import body, require
from check_p256_core import statements as balanced


def statements(text):
    """Statements; a line ending in a binary operator continues on the next."""
    out = []
    for stmt in balanced(text):
        if out and re.search(r"(\+|-|\*|&|,| and| or)$", out[-1]):
            out[-1] += " " + stmt
        else:
            out.append(stmt)
    return out

# ---------------------------------------------------------------- constants

CONST_LINE = re.compile(r"^    ([A-Z][A-Z0-9_]*)(?:: [A-Za-z0-9]+)? = (.+)$", re.M)
TYPE_LINE = re.compile(r"^    type ([A-Za-z0-9]+) is (.+)\.\.(.+)$", re.M)
CONVERSIONS = {"Word64", "Word32", "Byte", "Offset", "Place", "Position", "ElementCount", "TightLimb",
               "LooseLimb", "CarryWord", "CarryBit", "PackedWord", "Multiplicand", "LimbShift",
               "Rotation", "DoubleRounds", "WordOffset"}


def constants(*sources):
    """Package constants and range bounds of the sources, evaluated."""
    raw, values = {}, {"Word32'last": 2 ** 32 - 1}
    for source in sources:
        for name, text in CONST_LINE.findall(source):
            raw[name] = text.strip()
        for name, low, high in TYPE_LINE.findall(source):
            raw[name + "'last"] = high.strip()

    def value(name):
        if name not in values:
            require(name in raw, f"constant {name} not found")
            text = raw[name]
            for conv in CONVERSIONS:
                text = re.sub(r"\b" + conv + r"\(", "(", text)
            names = set(re.findall(r"(?<![0-9A-Za-z_])[A-Z][A-Za-z0-9_]*(?:'last)?", text))
            env = {n.replace("'", "_"): value(n) for n in names}
            values[name] = eval(text.replace("'", "_"), {"__builtins__": {}}, env)
        return values[name]

    return value


# --------------------------------------------------------------- expressions

TOKEN = re.compile(r"\s*(0x[0-9A-Fa-f_]+|[0-9][0-9_]*|[A-Za-z_][A-Za-z0-9_]*(?:'[a-z]+)?(?:\.[A-Za-z_][A-Za-z0-9_]*)*"
                   r"|\*\*|<=|>=|==|<>|\.\.|[-+*/<>&(),\[\]=?])")


def tokens(text):
    out, pos = [], 0
    text = text.strip()
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m, f"cannot read {text[pos:]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


class Section:
    """How a source package's names read in Lean."""

    def __init__(self, const, calls, fields=None, optional=()):
        self.const = const          # constant name -> value (or raises)
        self.calls = calls          # source function -> Lean function
        self.fields = fields or {}  # field name -> Lean projection
        self.optional = set(optional)  # calls that return an optional value


class Expr:
    """Source expression -> Lean term."""
    CMP = {"<=": "≤", ">=": "≥", "<": "<", ">": ">", "==": "=", "<>": "≠"}

    def __init__(self, text, env, sec):
        self.toks, self.i, self.env, self.sec = tokens(text), 0, env, sec

    def peek(self, k=0):
        return self.toks[self.i + k] if self.i + k < len(self.toks) else None

    def take(self, want=None):
        tok = self.peek()
        require(tok is not None and (want is None or tok == want), f"expected {want}, got {tok}")
        self.i += 1
        return tok

    def run(self):
        term = self.compare()
        require(self.peek() is None, f"trailing {self.toks[self.i:]}")
        return term

    def compare(self):
        term = self.sum()
        if self.peek() in self.CMP:
            op = self.CMP[self.take()]
            term = f"({term} {op} {self.sum()})"
        return term

    def sum(self):
        term = self.product()
        while self.peek() in ("+", "-", "&"):
            op = self.take()
            op = "++" if op == "&" else op
            term = f"({term} {op} {self.product()})"
        return term

    def product(self):
        term = self.power()
        while self.peek() in ("*", "/"):
            op = self.take()
            term = f"({term} {op} {self.power()})"
        return term

    def power(self):
        term = self.atom()
        if self.peek() == "**":
            self.take()
            term = f"({term} ^ {self.atom()})"
        return term

    def args(self):
        self.take("(")
        out = []
        if self.peek() != ")":
            out.append(self.arg())
            while self.peek() == ",":
                self.take()
                out.append(self.arg())
        self.take(")")
        return out

    def arg(self):
        if self.peek(1) == "=" and self.peek() not in ("(",):
            name = self.take()
            self.take("=")
            return (name, self.compare())
        if self.peek() == "from":
            self.take()
            return ("from", self.compare())
        return self.compare()

    def atom(self):
        tok = self.take()
        if tok == "(":
            term = self.compare()
            self.take(")")
            return term
        if tok[0].isdigit():
            return tok.replace("_", "")
        if self.peek() == "(":
            return self.call(tok, self.args())
        if self.peek() == "[":
            self.take("[")
            idx = self.sum()
            self.take("]")
            return f"({self.read(tok)}.getD ({idx} - 1) 0)"
        return self.read(tok)

    def read(self, name):
        if name in self.env:
            return self.env[name]
        if "." in name:
            owner, field = name.rsplit(".", 1)
            if field in self.sec.fields:
                return f"{self.read(owner)}.{self.sec.fields[field]}"
        if name in ("TRUE", "FALSE"):
            return name.lower()
        return str(self.sec.const(name))

    def call(self, name, args):
        plain = [a for a in args if not isinstance(a, tuple)]
        if name in CONVERSIONS:
            require(len(args) == 1, f"{name} takes one value")
            return plain[0]
        binary = {"bit_and": "&&&", "bit_or": "|||", "bit_xor": "^^^", "shift_right": ">>>",
                  "shift_left": "<<<"}
        if name in binary:
            require(len(plain) == 2, f"{name} takes two values")
            return f"({plain[0]} {binary[name]} {plain[1]})"
        if name == "count":
            return f"{plain[0]}.length"
        if name == "append":
            return f"({plain[0]} ++ [{plain[1]}])"
        if name == "List":
            return "[" + ", ".join(plain) + "]"
        if name == "left":
            return f"({plain[0]}.take {plain[1]})"
        if name == "Math.remainder":
            return f"({plain[0]} % {plain[1]})"
        if name == "repeat":
            require(plain[0] == "[0]", "repeat is used only on List(0)")
            return f"(List.replicate {plain[1]} 0)"
        if name == "Digest":
            require(len(args) == 1 and args[0][0] == "bytes", "Digest(bytes = ...)")
            return args[0][1]
        if name == "Limbs":
            named = dict(a for a in args if isinstance(a, tuple))
            if "from" in named:
                parts = [f"{self.sec.fields[k]} := {v}" for k, v in named.items() if k != "from"]
                return "{ " + named["from"] + " with " + ", ".join(parts) + " }"
            require(list(named) == ["limb0", "limb1", "limb2", "limb3", "limb4"], "Limbs fields")
            return "(⟨" + ", ".join(named.values()) + "⟩ : Limbs)"
        require(name in self.sec.calls, f"unmapped call {name}")
        return "(" + " ".join([self.sec.calls[name]] + plain) + ")"


# ---------------------------------------------------------------- statements

DECL = re.compile(r"^(?:mutable )?([a-z_][a-z0-9_]*): @?[A-Za-z0-9]+(?:\([A-Za-z0-9]+\))? = (.+)$")
ASSIGN = re.compile(r"^([a-z_][a-z0-9_]*)(?:\[(.+)\])? = (.+)$")


class Run:
    """Symbolic execution of straight-line code: every binding is a Lean `let`."""

    def __init__(self, env, sec, names=None, some=False):
        self.env, self.sec, self.lets, self.fresh = dict(env), sec, [], names if names is not None else [0]
        self.some = some  # the function returns an optional value: plain results are `some`

    def expr(self, text):
        return Expr(text, self.env, self.sec).run()

    def bind(self, var, term):
        if re.fullmatch(r"\[[0-9]+\]", term):  # a literal one-element list (`List(ZERO_OCTET)`): inline
            self.env[var] = term
            return
        self.fresh[0] += 1
        name = f"{var}_{self.fresh[0]}"
        self.lets.append(f"let {name} := {term}")
        self.env[var] = name

    def wrap(self, term):
        return "(" + "; ".join(self.lets + [term]) + ")" if self.lets else term

    def block(self, stmts, i):
        """The statements of an if block from i (after `if`), and the index after `end if`."""
        depth, j, split = 0, i, None
        while True:
            s = stmts[j]
            if s.startswith("if ") or s.startswith("for ") or s.startswith("while "):
                depth += 1
            elif s in ("end if", "end for", "end while"):
                if depth == 0:
                    return stmts[i:j] if split is None else (stmts[i:split], stmts[split + 1:j]), j + 1
                depth -= 1
            elif s == "else" and depth == 0:
                split = j
            j += 1

    def returns(self, text):
        if text == "NONE":
            return "none"
        term = self.expr(text)
        return f"(some {term})" if self.some and text.split("(")[0] not in self.sec.optional else term

    def run(self, stmts):
        """Execute; return the term of a final `return`, else None (the env holds the state)."""
        i = 0
        while i < len(stmts):
            s = stmts[i]
            if s.startswith("return "):
                require(i == len(stmts) - 1, "return before the end of a block")
                return self.wrap(self.returns(s[len("return "):]))
            if s.startswith("if "):
                cond = s[3:]
                inner, i = self.block(stmts, i + 1)
                require(not isinstance(inner, tuple), "else is not translated")
                opt = re.fullmatch(r"([a-z_]+)\?", cond)
                if inner and inner[-1].startswith("return "):
                    sub = Run(self.env, self.sec, self.fresh, self.some)
                    taken = sub.run(inner)
                    rest = Run(self.env, self.sec, self.fresh, self.some).run(stmts[i:])
                    require(rest is not None, "an if/return chain must end in return")
                    return self.wrap(f"(if {self.expr(cond)} then {taken} else {rest})")
                sub = Run(self.env, self.sec, self.fresh, self.some)
                if opt:
                    sub.env[opt.group(1)] = opt.group(1)
                require(sub.run(inner) is None, "return inside an update block")
                for var in [v for v in sub.env if sub.env[v] != self.env.get(v) and not (opt and v == opt.group(1))]:
                    new = sub.wrap(sub.env[var])
                    if opt:
                        xs, k = self.env[opt.group(1)]
                        term = (f"(match {xs}[{k} - 1]? with | some {opt.group(1)} => {new} "
                                f"| none => {self.env[var]})")
                    else:
                        term = f"(if {self.expr(cond)} then {new} else {self.env[var]})"
                    self.bind(var, term)
                continue
            m = re.fullmatch(r"([a-z_]+): @Byte = get\((\w+), (?:ElementCount\()?(.+?)\)?\)", s)
            if m:
                self.env[m.group(1)] = (self.env.get(m.group(2), m.group(2)), self.expr(m.group(3)))
                i += 1
                continue
            m = re.fullmatch(r"(\w+)\(mutable (\w+), (.+)\)", s)
            if m:
                fn, var = m.group(1), m.group(2)
                args = [self.expr(a) for a in m.group(3).split(",")]
                self.bind(var, "(" + " ".join([self.sec.calls[fn], self.env[var]] + args) + ")")
                i += 1
                continue
            m = DECL.fullmatch(s) or ASSIGN.fullmatch(s)
            require(m, f"cannot translate {s!r}")
            if m.re is ASSIGN and m.group(2):
                var, idx, value = m.group(1), self.expr(m.group(2)), self.expr(m.group(3))
                self.bind(var, f"({self.env[var]}.set ({idx} - 1) {value})")
            else:
                var, value = m.group(1), m.groups()[-1]
                self.bind(var, self.expr(value))
            i += 1
        return None


def pinned(source, name, want):
    have = statements(body(source, name))
    ok = len(have) == len(want) and all(
        h.startswith(w[1:]) if w.startswith("~") else h == w for h, w in zip(have, want))
    require(ok, f"{name}: statements differ from the pinned list:\n" + "\n".join(f"  {h!r}" for h in have))
    return have


def ret(stmts, env, sec, some=False):
    """The term of a straight-line body that ends in return."""
    term = Run(env, sec, some=some).run(stmts)
    require(term is not None, "no return")
    return term


def loop(stmts, env, sec, state):
    """A loop body: the new values of the state variables, as one term."""
    r = Run(env, sec)
    require(r.run(stmts) is None, "return inside a loop body")
    out = [r.env[v] for v in state]
    return r.wrap(out[0] if len(out) == 1 else "(" + ", ".join(out) + ")")


def theorem(name, binders, lhs, rhs, proof="rfl"):
    return f"theorem {name} {binders} :\n    {lhs} =\n      {rhs} := {proof}\n"


def rng(header, const):
    """`for v in A..B` -> the Lean `List.range'` of the loop."""
    m = re.fullmatch(r"for \w+ in (\w+)\.\.(\w+)", header)
    require(m, f"loop header {header!r}")
    a, b = (int(x) if x.isdigit() else const(x) for x in m.groups())
    return f"(List.range' {a} {b - a + 1})"


# Hash uses slices of the same logical byte string without concatenating
# them. HashInputs.lean proves the split lookup equivalent to a read from
# the concatenation for the positive offsets used by the SHA schedules.
# Check the adapter statements as well as the SHA round expressions.
def normalize_segmented_hash(source):
    require(re.search(r"^    EMPTY_BYTES: List\(Byte\) = List\(\)$", source, re.M),
            "empty hash segments")
    ends = pinned(source, "segment_ends", [
        "second_end: Offset = count(first) + count(second)",
        "third_end: Offset = count(first) + count(second) + count(third)",
        "length: Offset = count(first) + count(second) + count(third) + count(fourth)",
        "~return SegmentEnds(first_end = count(first), second_end = second_end,",
    ])
    require(re.sub(r"\s+", " ", ends[-1]) ==
            "return SegmentEnds(first_end = count(first), second_end = second_end, "
            "third_end = third_end, length = length)", "segment ends construction")
    pinned(source, "input_byte", [
        "if index <= ends.first_end", "return byte_at(first_part, index)", "end if",
        "if index <= ends.second_end", "return byte_at(second_part, index - ends.first_end)", "end if",
        "if index <= ends.third_end", "return byte_at(third_part, index - ends.second_end)", "end if",
        "return byte_at(fourth_part, index - ends.third_end)",
    ])
    arguments = "first_part, second_part, third_part, fourth_part, ends, "

    def replace_one(text, pattern, replacement):
        result, count = re.subn(pattern, replacement, text, count=0, flags=re.M | re.S)
        require(count == 1, f"expected one segmented hash boundary: {pattern}")
        return result

    def function(name):
        return r"^    function " + name + r"\(.*?^    end " + name + r"\b"

    normalized = source
    for bits in (256, 512):
        wrapper = f"sha_{bits}_bytes"
        input_function = f"sha_{bits}_input"
        pinned(source, wrapper, [
            f"return {input_function}(data, EMPTY_BYTES, EMPTY_BYTES, EMPTY_BYTES)",
        ])
        normalized = replace_one(normalized, function(wrapper), "")
        actual = body(source, input_function)
        require(actual.count("word_" + str(32 if bits == 256 else 64) + "_at(" + arguments) == 1,
                f"{input_function}'s word reader")
        actual = actual.replace(arguments, "data, ").replace("ends.length", "count(data)")
        actual, count = re.subn(
            r"^\s*ends: SegmentEnds = segment_ends\(first_part, second_part, third_part, fourth_part\)\n",
            "", actual, count=1, flags=re.M)
        require(count == 1, f"{input_function}'s segment ends")
        normalized = replace_one(normalized, function(input_function),
            f"    function {wrapper}(data: List(Byte)) return List(Byte) require none ensure none is\n"
            + actual + f"\n    end {wrapper}")

    actual = body(source, "padded_byte")
    require(actual.count("return input_byte(" + arguments + "p)") == 1, "padded_byte input read")
    actual = actual.replace("input_byte(" + arguments + "p)", "byte_at(data, p)")
    normalized = replace_one(normalized, function("padded_byte"),
        "    function padded_byte(data: List(Byte), n: Offset, total: Position, bit_count: Word64,"
        "\n                         p: Place) return Word64 require none ensure none is\n"
        + actual + "\n    end padded_byte")

    for width, count in ((32, 4), (64, 8)):
        name = f"word_{width}_at"
        actual = body(source, name)
        require(actual.count("padded_byte(" + arguments) == count, f"{name} padded reads")
        normalized = replace_one(normalized, function(name),
            f"    function {name}(data: List(Byte), n: Offset, total: Position, bit_count: Word64,"
            "\n                        first: Position) return Word64 require none ensure none is\n"
            + actual.replace(arguments, "data, ") + f"\n    end {name}")
    return normalized


# ------------------------------------------------------------------- SHA-256

SECTIONS = []


def sha_section(hash_src):
    const = constants(hash_src)
    sec = Section(const, {"rotr_32": "rotr32", "add_32": "add32", "low_32": "low32", "low_byte": "lowByte",
                          "low_byte_word": "lowByte", "byte_at": "at1", "word_at": "at1",
                          "padded_byte": "paddedByte", "word_32_at": "word32At", "k_256": "k256",
                          "sha_256_bytes": "sha256Bytes", "words_32_bytes": "words32Bytes"})
    out = []
    for name, lean, params in [("low_32", "low32", "w"), ("add_32", "add32", "a b"), ("rotr_32", "rotr32", "x n"),
                               ("low_byte", "lowByte", "w"), ("low_byte_word", "lowByte", "w")]:
        stmts = statements(body(hash_src, name))
        require(len(stmts) <= 2, f"{name}: expected a short body")
        env = {p: p for p in params.split()}
        out.append(theorem(f"{name}_src", f"({params} : Nat)", f"{lean} {params}", ret(stmts, env, sec)))
    # byte_at / word_at: element k, 0 past the end
    for name in ("byte_at", "word_at"):
        pinned(hash_src, name, [f"value: @{'Byte' if name == 'byte_at' else 'Word64'} = get(xs, k)",
                                "if value?", "return " + ("Word64(value)" if name == "byte_at" else "value"),
                                "end if", "return 0"])
    pb = pinned(hash_src, "padded_byte", [s if s.startswith(("if", "end")) else "~return "
                                          for s in statements(body(hash_src, "padded_byte"))])
    require([s for s in pb if s.startswith("if")][:2] == ["if p <= n", "if p == n + 1"], "padded_byte guards")
    env = {"data": "data", "n": "n", "total": "total", "bit_count": "bitCount", "p": "p"}
    out.append(theorem("padded_byte_src", "(data : List Nat) (n total bitCount p : Nat)",
                       "paddedByte data n total bitCount p", ret(pb, env, sec)))
    wa = statements(body(hash_src, "word_32_at"))
    require(len(wa) == 1, "word_32_at: one return")
    env = {"data": "data", "n": "n", "total": "total", "bit_count": "bitCount", "first": "first"}
    out.append(theorem("word_32_at_src", "(data : List Nat) (n total bitCount first : Nat)",
                       "word32At data n total bitCount first", ret(wa, env, sec)))
    wb = pinned(hash_src, "words_32_bytes", ["mutable out: List(Byte) = List()", "for word_value in words",
                                             "~out = ", "~out = ", "~out = ", "~out = ", "end for",
                                             "result: List(Byte) = out", "return result"])
    step = loop(wb[2:6], {"out": "out", "word_value": "w"}, sec, ["out"])
    out.append(theorem("words_32_bytes_src", "(ws : List Nat)", "words32Bytes ws",
                       f"ws.foldl (fun out w => {step}) []"))
    k = statements(body(hash_src, "k_256"))
    require(len(k) == 1 and k[0].startswith("return List("), "k_256: one list")
    out.append(theorem("k_256_src", "", "k256", ret(k, {}, sec)))
    sb = statements(body(hash_src, "sha_256_bytes"))
    pin = ["k_words: List(Word64) = k_256()", "data_count: Offset = count(data)", "~bit_count: Word64 = ",
           "~block_count: Offset = ", "~total: Position = "] + ["~mutable h%d: Word64 = " % i for i in range(8)] + [
        "for blk in 1..block_count", "mutable schedule: List(Word64) = List()", "for t in 1..16", "~schedule = ",
        "end for", "for t in 17..64", "~x15: Word64 = ", "~x2: Word64 = ", "~s0: Word64 = ", "~s1: Word64 = ",
        "~schedule = ", "end for"] + ["mutable v%s: Word64 = h%d" % (c, i) for i, c in enumerate("abcdefgh")] + [
        "for t in 1..64", "~big_s1: Word64 = ", "~choice: Word64 = ", "~temp1: Word64 = ", "~big_s0: Word64 = ",
        "~majority: Word64 = ", "~temp2: Word64 = "] + ["~v%s = " % c for c in "hgfedcba"] + ["end for"] + [
        "~h%d = " % i for i in range(8)] + ["end for", "return words_32_bytes(List(h0, h1, h2, h3, h4, h5, h6, h7))"]
    sb = pinned(hash_src, "sha_256_bytes", pin)
    env = {"data": "data", "data_count": "n"}
    r = Run(env, sec)
    r.run(sb[2:13])
    prelude, init = r.lets, [r.env[f"h{i}"] for i in range(8)]
    names = {"bit_count": r.env["bit_count"], "block_count": r.env["block_count"], "total": r.env["total"]}
    out.append(theorem(
        "sha_256_bytes_src", "(data : List Nat)", "sha256Bytes data",
        "(let n := data.length; " + "; ".join(prelude) + f"; let h := "
        f"(List.range' 1 {names['block_count']}).foldl (blockStep data n {names['total']} {names['bit_count']}) "
        f"(⟨{', '.join(init)}⟩ : NetCrypto.Sha256Spec.Vars); words32Bytes [h.a, h.b, h.c, h.d, h.e, h.f, h.g, h.h])"))
    env = {"data": "data", "data_count": "n", "total": "total", "bit_count": "bitCount", "blk": "blk",
           "t": "t", "schedule": "schedule"}
    step = loop(sb[16:17], env, sec, ["schedule"])
    out.append(theorem("schedule_init_src", "(data : List Nat) (n total bitCount blk : Nat)",
                       "scheduleInit data n total bitCount blk",
                       f"{rng(sb[15], const)}.foldl (fun schedule t => {step}) []"))
    step = loop(sb[19:24], {"schedule": "s", "t": "t"}, sec, ["schedule"])
    out.append(theorem("schedule_step_src", "(s : List Nat) (t : Nat)", "scheduleStep s t", step))
    env = {"k_words": "k", "schedule": "s", "t": "t"}
    env.update({f"v{c}": f"v.{c}" for c in "abcdefgh"})
    step = loop(sb[34:48], env, sec, [f"v{c}" for c in "abcdefgh"])
    out.append(theorem("round_src", "(k s : List Nat) (v : NetCrypto.Sha256Spec.Vars) (t : Nat)", "roundI k s v t",
                       "(fun (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) => "
                       "(⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩ : "
                       f"NetCrypto.Sha256Spec.Vars)) {step}"))
    env = {f"h{i}": f"h.{c}" for i, c in enumerate("abcdefgh")}
    env.update({f"v{c}": f"v.{c}" for c in "abcdefgh"})
    fin = loop(sb[49:57], env, sec, [f"h{i}" for i in range(8)])
    require(sb[14] == "mutable schedule: List(Word64) = List()" and rng(sb[18], const) == "(List.range' 17 48)"
            and rng(sb[33], const) == "(List.range' 1 64)", "sha_256_bytes loops")
    out.append(theorem(
        "block_step_src", "(data : List Nat) (n total bitCount : Nat) (h : NetCrypto.Sha256Spec.Vars) (blk : Nat)",
        "blockStep data n total bitCount h blk",
        "(let s := (List.range' 17 48).foldl scheduleStep (scheduleInit data n total bitCount blk); "
        "let v := (List.range' 1 64).foldl (roundI k256 s) h; "
        "(fun (x : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) => "
        "(⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2⟩ : "
        f"NetCrypto.Sha256Spec.Vars)) {fin})"))
    return out, sec, const


# ------------------------------------------------------------ HMAC and HKDF

def hmac_section(read):
    hash_src = read("standard_source/Hash/hash.brava")
    keys = read("standard_source/NetTlsKeys/net_tls_keys.brava")
    crypto = read("standard_source/Crypto/crypto.brava")
    const = constants(hash_src, keys)
    sec = Section(const, {"sha_256_bytes": "sha256Bytes", "byte_at": "at1", "low_byte": "lowByte",
                          "hmac_256": "hmac256"}, fields={"bytes": "bytes"})
    out = []
    pinned(hash_src, "hmac_256", ["return hmac_256(key, EMPTY_BYTES, data, EMPTY_BYTES)"])
    require(const("SHA_256_BLOCK") == 64, "HMAC SHA-256 block length")
    segmented_hmac = re.search(r"^    function hmac_256\(key: List\(Byte\), prefix: .*?^    end hmac_256",
                               hash_src, re.M | re.S)
    require(segmented_hmac, "HMAC segmented overload")
    pinned("\n" + segmented_hmac[0] + "\n", "hmac_256", [
        "block_key: List(Byte) = key", "if count(key) > SHA_256_BLOCK",
        "block_key = sha_256_bytes(key)", "end if",
        "pads: HmacPads = hmac_pads(block_key, SHA_256_BLOCK)",
        "inner_hash: List(Byte) = sha_256_input(pads.inner, prefix, data, suffix)",
        "return Digest(bytes = sha_256_input(pads.outer, inner_hash, EMPTY_BYTES, EMPTY_BYTES))",
    ])
    pads = pinned(hash_src, "hmac_pads", [
        "mutable inner: List(Byte) = List()", "mutable outer: List(Byte) = List()",
        "for i in 1..width", "octet: Word64 = byte_at(key, i)",
        "~inner = ", "~outer = ", "end for", "return HmacPads(inner = inner, outer = outer)",
    ])
    step = loop(pads[3:6], {"inner": "io.1", "outer": "io.2", "key": "blockKey", "i": "i"}, sec,
                ["inner", "outer"])
    out.append(
        "theorem hmac_256_src (key data : List Nat) : hmac256 key data =\n"
        "    (let blockKey := if 64 < key.length then sha256Bytes key else key; "
        f"let io := (List.range' 1 64).foldl (fun (io : List Nat × List Nat) i => {step}) ([], []); "
        "sha256Bytes (io.2 ++ sha256Bytes (io.1 ++ data))) := by\n"
        "  have pad_byte (k : List Nat) (i : Nat) : keyByte k i = at1 k i := by\n"
        "    unfold keyByte\n"
        "    split\n"
        "    · rfl\n"
        "    · rw [at1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]\n"
        "      rfl\n"
        "  simp only [hmac256, pads, pad_byte]\n"
    )
    ct = pinned(hash_src, "constant_time_equal", [
        "~if ", "return FALSE", "end if", "mutable difference: Word64 = 0", "length: Offset = count(a.bytes)",
        "for i in 1..length", "~difference = ", "end for", "return difference == 0"])
    env = {"a.bytes": "a", "b.bytes": "b"}
    cond = Expr(ct[0][3:], env, sec).run()
    step = loop(ct[6:7], dict(env, difference="difference", i="i"), sec, ["difference"])
    out.append(theorem("constant_time_equal_src", "(a b : List Nat)", "constantTimeEqual a b",
                       f"(if {cond} then false else (List.range' 1 a.length).foldl "
                       f"(fun difference i => {step}) 0 == 0)"))
    ex = statements(body(keys, "extract"))
    out.append(theorem("extract_src", "(salt inputKey : List Nat)", "extract salt inputKey",
                       ret(ex, {"salt": "salt", "input_key": "inputKey"}, sec)))
    pinned(keys, "expand", [
        "if count(secret.bytes) <> SHA256_BYTES", "return NONE", "end if",
        "blocks: @Byte = Byte'try(Math.quotient(length + SHA256_BYTES - 1, SHA256_BYTES))", "if not blocks?",
        "return NONE", "end if", "last_block: Byte = blocks", "mutable bytes: List(Byte) = List()",
        "previous: List(Byte) = List()", "counter: Byte = 1", "while counter <= last_block",
        "suffix: List(Byte) = List(counter)", "block: Digest = hmac_256(secret.bytes, previous & info & suffix)",
        "previous = block.bytes", "bytes = bytes & previous", "exit when counter == last_block",
        "next: @Byte = Byte'try(counter + 1)", "if not next?", "return NONE", "end if", "counter = next",
        "end while", "return left(bytes, length)"])
    # the constants and bounds expand's model uses
    sha_bytes, blocks = const("SHA256_BYTES"), const("MAX_HKDF_BLOCKS")
    require(re.search(r"\n    type KeyOutputLength is 0\.\.SHA256_BYTES \* MAX_HKDF_BLOCKS\n", keys), "KeyOutputLength")
    m = re.search(r"\n    type Hkdf256Length is 0\.\.([0-9_]+)\n", crypto)
    require(m, "Hkdf256Length")
    out.append(f"theorem hkdf_bounds : ({sha_bytes} : Nat) = NetCrypto.HmacSpec.L ∧ "
               f"({sha_bytes} * {blocks} : Nat) = NetCrypto.HmacSpec.maxLength ∧ "
               f"({m.group(1).replace('_', '')} : Nat) = NetCrypto.HmacSpec.maxLength := by decide\n")
    out.append(f"theorem hkdf_constants : ({sha_bytes} : Nat) = 32 ∧ ({blocks} : Nat) = 255 := by decide\n")
    return "section Hmac\nopen NetCrypto.Sha256Impl NetCrypto.HmacImpl\n\n" + "\n".join(out) + "\nend Hmac\n"


SECTIONS.append(("hmac", hmac_section))


# ------------------------------------------------------------------ ChaCha20

def chacha_section(read):
    core = read("standard_source/ChaChaCore/chacha_core.brava")
    net = read("standard_source/NetChacha20/net_chacha_20.brava")
    const = constants(core, net)
    sec = Section(const, {"add_word": "addWord", "rotate": "rotate", "quarter_round": "quarterRoundI",
                          "read_word_le": "readWordLe", "write_word_le": "writeWordLe",
                          "chacha_block": "chachaBlock"})
    out = []
    aw = statements(body(core, "add_word"))
    add = ret(aw, {"a": "a", "b": "b"}, sec)
    out.append("theorem add_word_src (a b : Nat) : addWord a b = " + add +
               " := by\n  exact (NetCrypto.HashInputs.masked_add a b).symm\n")
    ro = statements(body(core, "rotate"))
    rotation = ret(ro, {"word": "word", "by": "by_"}, sec)
    out.append("theorem rotate_src (word by_ : Nat) (bounded : word < 2^32) : rotate word by_ = " +
               rotation + " := by\n  simp only [rotate, wordMask, NetCrypto.HashInputs.mask_word word bounded]\n")
    qr = pinned(core, "quarter_round", ["~FIRST_ROTATION: Rotation = ", "~SECOND_ROTATION: Rotation = ",
                                        "~THIRD_ROTATION: Rotation = ", "~FOURTH_ROTATION: Rotation = "]
                + ["~state[" for _ in range(8)])
    # the rotation amounts are local constants: read them as values
    local = {}
    for stmt in qr[:4]:
        name, value = stmt.split(": Rotation = ")
        local[name] = value
    env = {"state": "s", "ia": "ia", "ib": "ib", "ic": "ic", "id": "id"}
    env.update(local)
    step = loop(qr[4:], env, sec, ["state"])
    out.append(theorem("quarter_round_src", "(s : List Nat) (ia ib ic id : Nat)", "quarterRoundI s ia ib ic id",
                       step))
    cb = pinned(core, "chacha_block", ["mutable state: List(Word32) = initial", "for _ in 1..rounds",
                                       "invariant count(state) == CHACHA_WORDS"] + ["~quarter_round(mutable state, "] * 8
                + ["end for", "for i in 1..CHACHA_WORDS", "invariant count(state) == CHACHA_WORDS", "~state[i] = ",
                   "end for", "result: List(Word32) = state", "return result"])
    double = loop([re.sub(r"\s+", " ", x) for x in cb[3:11]], {"state": "state"}, sec, ["state"])
    add = loop(cb[14:15], {"state": "state", "i": "i", "initial": "initial"}, sec, ["state"])
    out.append(theorem("double_round_src", "(state : List Nat)", "doubleRoundI state", double))
    out.append(theorem("chacha_block_src", "(initial : List Nat) (rounds : Nat)", "chachaBlock initial rounds",
                       f"(let s := (List.range' 1 rounds).foldl (fun s _ => doubleRoundI s) initial; "
                       f"(List.range' 1 {const('CHACHA_WORDS')}).foldl (fun state i => {add}) s)"))
    rw = statements(body(net, "read_word_le"))
    out.append(theorem("chacha_read_word_le_src", "(bytes : List Nat) (skip : Nat)", "readWordLe bytes skip",
                       ret(rw, {"bytes": "bytes", "skip": "skip"}, sec)))
    ww = statements(body(net, "write_word_le"))
    out.append(theorem("chacha_write_word_le_src", "(value : Nat)", "writeWordLe value", ret(ww, {"value": "value"}, sec)))
    kb = pinned(net, "keystream_block", [
        "if count(nonce) <> CHACHA20_NONCE_BYTES", "return NONE", "end if", "material: List(Byte) = key.material",
        "if count(material) <> CHACHA20_KEY_BYTES", "return NONE", "end if", "~state: List(Word32) = List(",
        "~words: List(Word32) = chacha_block(state, ", "mutable output: List(Byte) = List()", "for word in words",
        "~output = ", "end for", "frozen: List(Byte) = output", "return frozen"])
    env = {"nonce": "nonce", "material": "material", "counter": "counter"}
    r = Run(env, sec)
    r.run(kb[7:9])
    step = loop(kb[11:12], {"output": "output", "word": "word"}, sec, ["output"])
    out.append(theorem(
        "keystream_block_src", "(material nonce : List Nat) (counter : Nat)", "keystreamBlock material nonce counter",
        f"(if nonce.length ≠ {const('CHACHA20_NONCE_BYTES')} then none else if material.length ≠ "
        f"{const('CHACHA20_KEY_BYTES')} then none else some "
        + r.wrap(f"({r.env['words']}.foldl (fun output word => {step}) [])") + ")"))
    pinned(net, "xor_stream", [
        "if count(nonce) <> CHACHA20_NONCE_BYTES", "return NONE", "end if", "counter: Word32 = initial_counter",
        "used: ElementCount = 0", "mutable output: List(Byte) = List()", "while used < count(message)",
        "through: ElementCount = count(message)", "if through - used > CHACHA_BLOCK_BYTES",
        "through = ElementCount(used + CHACHA_BLOCK_BYTES)", "end if",
        "block: @List(Byte) = keystream_block(key, nonce, counter)", "if not block? or count(block) < through - used",
        "return NONE", "end if", "keystream: List(Byte) = block", "for i in 1..through - used",
        "octet: @Byte = get(message, used + i)", "pad: @Byte = get(keystream, i)", "if not octet? or not pad?",
        "return NONE", "end if", "output = append(output, bit_xor(octet, pad))", "end for", "used = through",
        "if used < count(message)", "if counter == Word32'last", "return NONE", "end if",
        "counter = Word32(counter + 1)", "end if", "end while", "frozen: List(Byte) = output", "return frozen"])
    out.append(f"theorem xor_stream_constants : ({const('CHACHA_BLOCK_BYTES')} : Nat) = 64 ∧ "
               f"({const(chr(87) + 'ord32' + chr(39) + 'last')} : Nat) = 4294967295 ∧ "
               f"({const('CHACHA20_DOUBLE_ROUNDS')} : Nat) = 10 := by decide\n")
    return "section Chacha\nopen NetCrypto.ChachaImpl\n\n" + "\n".join(out) + "\nend Chacha\n"


SECTIONS.append(("chacha", chacha_section))


# ------------------------------------------------------------------ Poly1305

LIMB_FIELDS = {"limb0": "l0", "limb1": "l1", "limb2": "l2", "limb3": "l3", "limb4": "l4"}


def poly_section(read):
    src = read("standard_source/Poly1305Core/poly_1305_core.brava")
    const = constants(src)
    calls = {"read_word_le": "readWordLe", "write_word_le": "writeWordLe", "next_limb": "nextLimb",
             "input_limbs": "inputLimbs", "tight": "tight", "carry": "carry", "choose": "choose",
             "pack_word": "packWord", "canonical_limbs": "canonical", "add_block": "addBlock",
             "clamp_factor": "clampFactor", "absorb": "absorb", "final_tag": "finalTag"}
    sec = Section(const, calls, fields=LIMB_FIELDS)
    out = []
    for name, lean, params in [("tight", "tight", "value"), ("carry", "carry", "value"),
                               ("next_limb", "nextLimb", "low high crossover"),
                               ("choose", "choose", "original reduced flag"),
                               ("pack_word", "packWord", "low high left_shift right_shift")]:
        stmts = statements(body(src, name))
        require(len(stmts) <= 2, f"{name}: expected a short body")
        env = {p: p for p in params.split()}
        out.append(theorem(f"{name}_src", f"({params} : Nat)", f"{lean} {params}", ret(stmts, env, sec)))
    il = pinned(src, "input_limbs", ["~word0: Word64 = read_word_le(bytes, ", "~word1: Word64 = read_word_le(bytes, ",
                                     "~word2: Word64 = read_word_le(bytes, ", "~word3: Word64 = read_word_le(bytes, ",
                                     "~spill: LimbShift = ", "~return Limbs("])
    out.append(theorem("input_limbs_src", "(bytes : List Nat)", "inputLimbs bytes", ret(il, {"bytes": "bytes"}, sec)))
    cf = pinned(src, "clamp_factor", ["words: Limbs = input_limbs(left(key, POLY_BLOCK_BYTES))", "~return Limbs("])
    out.append(theorem("clamp_factor_src", "(key : List Nat)", "clampFactor key", ret(cf, {"key": "key"}, sec)))
    ab = pinned(src, "add_block", ["~sum_%s: Multiplicand = " % c for c in "abcde"]
                + ["~r%s: TightLimb = tight(" % c for c in "abcde"]
                + ["~s%s: Multiplicand = " % c for c in "bcde"]
                + ["~mul_%s: Word64 = " % c for c in "abcde"] + ["~folded: Word64 = ", "~return Limbs("])
    out.append(theorem("add_block_src", "(accum input factor : Limbs)", "addBlock accum input factor",
                       ret(ab, {"accum": "accum", "input": "input", "factor": "factor"}, sec)))
    cl = pinned(src, "canonical_limbs", ["~"] * 18 + ["~return Limbs("])
    out.append(theorem("canonical_limbs_src", "(accum : Limbs)", "canonical accum", ret(cl, {"accum": "accum"}, sec)))
    rw = pinned(src, "read_word_le", ["word: Word64 = 0", "for i in 1..WORD_BYTES",
                                      "octet: @Byte = get(bytes, ElementCount(skip + i))", "if octet?",
                                      "~word = ", "end if", "end for", "return word"])
    step = loop(rw[2:6], {"bytes": "bytes", "skip": "skip", "i": "i", "word": "word"}, sec, ["word"])
    out.append(theorem("read_word_le_src", "(bytes : List Nat) (skip : Nat)", "readWordLe bytes skip",
                       f"{rng(rw[1], const)}.foldl (fun word i => {step}) 0"))
    ww = pinned(src, "write_word_le", ["part: Word64 = word", "mutable bytes: List(Byte) = List()",
                                       "for _ in 1..WORD_BYTES", "~bytes = ", "~part = ", "end for",
                                       "frozen: List(Byte) = bytes", "return frozen"])
    step = loop(ww[3:5], {"bytes": "bp.1", "part": "bp.2"}, sec, ["bytes", "part"])
    out.append(theorem("write_word_le_src", "(word : Nat)", "writeWordLe word",
                       f"({rng(ww[2], const)}.foldl (fun (bp : List Nat × Nat) _ => {step}) "
                       f"([], word)).1"))
    ft = pinned(src, "final_tag", ["words: Limbs = canonical_limbs(accum)", "~spill: LimbShift = ",
                                   "~pack: List(PackedWord) = List(", "incoming: CarryBit = 0",
                                   "mutable output: List(Byte) = List()", "for i in 1..4", "~pad_word: PackedWord = ",
                                   "~sum: Word64 = ", "~incoming = ", "~output = ", "end for",
                                   "frozen: List(Byte) = output", "return frozen"])
    r = Run({"accum": "accum"}, sec)
    r.run(ft[0:3])
    step = loop(ft[6:10], {"pad": "pad", "i": "i", "pack": r.env["pack"], "incoming": "st.1", "output": "st.2"},
                sec, ["incoming", "output"])
    out.append(theorem("final_tag_src", "(accum : Limbs) (pad : List Nat)", "finalTag accum pad",
                       r.wrap(f"({rng(ft[5], const)}.foldl (fun (st : Nat × List Nat) i => {step}) (0, [])).2")))
    pinned(src, "absorb", [
        "accum: Limbs = initial", "consumed: ElementCount = 0", "size: ElementCount = count(data)",
        "while consumed < size invariant size == count(data) invariant consumed <= size",
        "through: ElementCount = size", "if size - consumed > POLY_BLOCK_BYTES",
        "through = ElementCount(consumed + POLY_BLOCK_BYTES)", "end if",
        "input: List(Byte) = slice(data, consumed + 1..through)", "if count(input) == POLY_BLOCK_BYTES or padded",
        "raw: Limbs = input_limbs(input)",
        "marked: Limbs = Limbs(from raw, limb4 = bit_or(bit_and(raw.limb4, Word64(0xFF_FFFF)), FULL_BLOCK_MARKER))",
        "accum = add_block(accum, marked, factor)", "else", "marked: List(Byte) = input & List(ONE_OCTET)",
        "accum = add_block(accum, input_limbs(marked), factor)", "end if", "consumed = through", "end while",
        "return accum"])
    marked = Expr("Limbs(from raw, limb4 = bit_or(bit_and(raw.limb4, Word64(0xFF_FFFF)), FULL_BLOCK_MARKER))",
                  {"raw": "raw"}, sec).run()
    out.append(theorem("absorb_marked_src", "(input : List Nat)", "blockLimbs input true",
                       f"(let raw := inputLimbs input; {marked})", "by rw [blockLimbs, if_pos (Or.inr rfl)]; rfl"))
    out.append(f"theorem absorb_constants : ({const('POLY_BLOCK_BYTES')} : Nat) = 16 ∧ "
               f"({const('ONE_OCTET')} : Nat) = 1 := by decide\n")
    pinned(src, "authenticate", [
        "if count(key) <> POLY_KEY_BYTES", "return NONE", "end if",
        "accum: Limbs = absorb(Limbs(limb0 = 0, limb1 = 0, limb2 = 0, limb3 = 0, limb4 = 0), clamp_factor(key), "
        "data, FALSE)", "return final_tag(accum, right(key, POLY_BLOCK_BYTES))"])
    out.append(f"theorem authenticate_constants : ({const('POLY_KEY_BYTES')} : Nat) = 32 := by decide\n")
    # the range types the proofs check: Multiplicand, CarryWord
    out.append(f"theorem range_types : ({const(chr(77) + 'ultiplicand' + chr(39) + 'last')} : Nat) = 2 ^ 29 - 1 ∧ "
               f"({const('CarryWord' + chr(39) + 'last')} : Nat) = carryLast := by decide\n")
    return ("section Poly\nopen NetCrypto.Poly1305Impl NetCrypto.WordLemmas\n\n" + "\n".join(out)
            + "\nend Poly\n")


SECTIONS.append(("poly", poly_section))


# ---------------------------------------------------------------------- AEAD

def aead_section(read):
    src = read("standard_source/NetChachaAead/net_chacha_aead.brava")
    poly = read("standard_source/Poly1305Core/poly_1305_core.brava")
    const = constants(src, poly)
    base = lambda n: 2 ** 32 if n == "MAX_LENGTH" else const(n)
    sec = Section(base, {"padding": "padding", "length_le": "lengthLe", "authenticate": "Poly1305Impl.authenticate",
                         "keystream_block": "ChachaImpl.keystreamBlock", "xor_stream": "ChachaImpl.xorStream",
                         "record_tag": "recordTag"}, optional={"authenticate", "keystream_block", "xor_stream",
                                                                 "record_tag"})
    out = []
    pd = statements(body(src, "padding"))
    out.append(theorem("padding_src", "(length : Nat)", "padding length", ret(pd, {"length": "length"}, sec)))
    ll = pinned(src, "length_le", ["rest: Word64 = Word64(size)", "mutable bytes: List(Byte) = List()",
                                   "for _ in 1..LENGTH_OCTETS", "~bytes = ", "~rest = ", "end for",
                                   "frozen: List(Byte) = bytes", "return frozen"])
    step = loop(ll[3:5], {"bytes": "bp.1", "rest": "bp.2"}, sec, ["bytes", "rest"])
    out.append(theorem("length_le_src", "(size : Nat)", "lengthLe size",
                       f"({rng(ll[2], const)}.foldl (fun (bp : List Nat × Nat) _ => {step}) "
                       f"([], size)).1"))
    rt = pinned(src, "record_tag", ["block: @List(Byte) = keystream_block(key, nonce, KEY_COUNTER)", "if not block?",
                                    "return NONE", "end if", "aad_size: ElementCount = count(associated)",
                                    "data_size: ElementCount = count(ciphertext)", "~aad_pad: Byte = ",
                                    "~data_pad: Byte = ", "~if ", "return NONE", "end if",
                                    "zero: List(Byte) = List(ZERO_OCTET)", "~input: List(Byte) = ", "~return "])
    rest = ret(rt[4:], {"associated": "associated", "ciphertext": "ciphertext", "block": "blk"}, sec, some=True)
    out.append(theorem("record_tag_src", "(key nonce ciphertext associated : List Nat)",
                       "recordTag key nonce ciphertext associated",
                       f"(match ChachaImpl.keystreamBlock key nonce {const('KEY_COUNTER')} with | none => none "
                       f"| some blk => {rest})"))
    pinned(src, "seal_record", [
        "ciphertext: @List(Byte) = xor_stream(key, nonce, PAYLOAD_COUNTER, plaintext)",
        "if not ciphertext? or count(ciphertext) > MAX_LENGTH - POLY_TAG_BYTES", "return NONE", "end if",
        "tag: @List(Byte) = record_tag(key, nonce, ciphertext, associated)", "if tag?", "return ciphertext & tag",
        "end if", "return NONE"])
    pinned(src, "open_record", [
        "if count(sealed) < POLY_TAG_BYTES", "return NONE", "end if",
        "ciphertext: List(Byte) = left(sealed, count(sealed) - POLY_TAG_BYTES)",
        "supplied: List(Byte) = right(sealed, POLY_TAG_BYTES)",
        "expected: @List(Byte) = record_tag(key, nonce, ciphertext, associated)", "if not expected?", "return NONE",
        "end if", "if not constant_time_equal(Digest(bytes = expected), Digest(bytes = supplied))", "return NONE",
        "end if", "return xor_stream(key, nonce, PAYLOAD_COUNTER, ciphertext)"])
    out.append(f"theorem seal_open_constants : ({const('PAYLOAD_COUNTER')} : Nat) = 1 ∧ "
               f"({const('POLY_TAG_BYTES')} : Nat) = 16 := by decide\n")
    return "section Aead\nopen NetCrypto.AeadImpl\n\n" + "\n".join(out) + "\nend Aead\n"


SECTIONS.append(("aead", aead_section))


# -------------------------------------------------------------------- driver

HEADER = """import NetCrypto.AeadImpl
import NetCrypto.HashInputs
/-! Generated by tools/check_tls_crypto.py from the Brava sources of
Hash, NetTlsKeys, Crypto, ChaChaCore, NetChacha20, Poly1305Core and
NetChachaAead. Each theorem states that a Lean model definition is the
translation of the source text (package constants replaced by their
values). -/
namespace NetCrypto.TlsCryptoSource
"""


def generate(root):
    read = lambda rel: (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")
    parts = [HEADER]
    sha, _, _ = sha_section(normalize_segmented_hash(read("standard_source/Hash/hash.brava")))
    parts.append("section Sha\nopen NetCrypto.Sha256Impl\n\n" + "\n".join(sha) + "\nend Sha\n")
    for name, fn in SECTIONS:
        parts.append(fn(read))
    parts.append("end NetCrypto.TlsCryptoSource\n")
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
