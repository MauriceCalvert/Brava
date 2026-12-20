"""Check Hash.to_hex / hex_digit against NetCrypto/HashHex.lean.

The checker reads standard_source/Hash/hash.brava, requires the statements
of to_hex and hex_digit to be the pinned ones (the arithmetic statements by
their left-hand side only, their right-hand side is translated), checks the constants
and range types they use, translates the arithmetic of hex_digit and the
two nibble arguments of to_hex into Lean, and writes
NetCrypto/HashHexSource.lean stating that each translation is the model
(`rfl`).

Usage (from lean/featherweight):
  python tools/check_hash_hex.py ../.. NetCrypto/HashHexSource.lean [--compare]
"""
import re
import sys
from pathlib import Path

from check_p256_core import body, require, statements

HASH = "standard_source/Hash/hash.brava"

PINNED = {
    "to_hex": [
        'mutable text: String = ""',
        "for byte_value in d.bytes",
        "~text = ",
        "end for",
        "result: String = text",
        "return result",
    ],
    "hex_digit": [
        "~nibble: HexNibble = ",
        "~letter: HexLetter = ",
        "~code: HexCode = ",
        "glyph: @CodePoint = CodePoint'code(code)",
        "if glyph?",
        "return List(glyph)",
        "end if",
        'return "0"',
    ],
}

CONSTANTS = {
    r"\n\s*HEX_ZERO = 0x30\n": None,
    r"\n\s*HEX_LETTER_GAP = 39\n": None,
    r"\n\s*type HexNibble is 0\.\.15\n": None,
    r"\n\s*type HexLetter is 0\.\.1\n": None,
    r"\n\s*type HexCode is HEX_ZERO\.\.HEX_ZERO \+ 15 \+ HEX_LETTER_GAP\n": None,
}

TOKEN = re.compile(r"\s*(0x[0-9A-Fa-f_]+|[0-9_]+|[A-Za-z_][A-Za-z0-9_]*|[-+*(),])")
VALUES = {"HEX_ZERO": "48", "HEX_LETTER_GAP": "39"}
CASTS = {"Word64", "HexNibble", "HexLetter", "HexCode"}


class Translate:
    def __init__(self, text, names):
        self.toks, pos = [], 0
        while pos < len(text.strip()):
            m = TOKEN.match(text.strip(), pos)
            require(m, f"cannot read {text[pos:]!r}")
            self.toks.append(m.group(1))
            pos = m.end()
        self.i, self.names = 0, names

    def take(self, want=None):
        tok = self.toks[self.i] if self.i < len(self.toks) else None
        require(tok is not None and (want is None or tok == want), f"expected {want}, got {tok}")
        self.i += 1
        return tok

    def peek(self):
        return self.toks[self.i] if self.i < len(self.toks) else None

    def run(self):
        term = self.sum()
        require(self.peek() is None, "trailing tokens")
        return term

    def sum(self):
        term = self.product()
        while self.peek() == "+":
            self.take()
            term = f"({term} + {self.product()})"
        return term

    def product(self):
        term = self.atom()
        while self.peek() == "*":
            self.take()
            term = f"({term} * {self.atom()})"
        return term

    def two(self):
        self.take("(")
        a = self.sum()
        self.take(",")
        b = self.sum()
        self.take(")")
        return a, b

    def atom(self):
        tok = self.take()
        if tok == "(":
            term = self.sum()
            self.take(")")
            return term
        if tok[0].isdigit():
            return str(int(tok.replace("_", ""), 0))
        if tok in CASTS:
            self.take("(")
            term = self.sum()
            self.take(")")
            return term
        if tok == "bit_and":
            a, b = self.two()
            return f"({a} &&& {b})"
        if tok == "shift_right":
            a, b = self.two()
            return f"({a} >>> {b})"
        if tok in VALUES:
            return VALUES[tok]
        require(tok in self.names, f"unmapped name {tok}")
        return self.names[tok]


def joined(text):
    """statements(), with a line that ends in `&` continued on the next."""
    out = []
    for stmt in statements(text):
        if out and out[-1].endswith("&"):
            out[-1] += " " + stmt
        else:
            out.append(stmt)
    return out


def rhs(stmt):
    return stmt.split(" = ", 1)[1]


def generate(source):
    for pattern in CONSTANTS:
        require(re.search(pattern, source), f"constant {pattern} not found")
    for name, want in PINNED.items():
        have = joined(body(source, name))
        ok = len(have) == len(want) and all(
            h.startswith(w[1:]) if w.startswith("~") else h == w for h, w in zip(have, want))
        require(ok, f"{name}: statements differ from the pinned list:\n"
                + "\n".join(f"  {h!r}" for h in have))
    hd = joined(body(source, "hex_digit"))
    nib = Translate(rhs(hd[0]), {"n": "n"}).run()
    let = Translate(rhs(hd[1]), {"nibble": "nibble"}).run()
    code = Translate(rhs(hd[2]), {"nibble": "nibble", "letter": "letter"}).run()
    step = joined(body(source, "to_hex"))[2]
    m = re.fullmatch(r"text = text & hex_digit\((.*)\) & hex_digit\((.*)\)", step)
    require(m, "to_hex: the step appends two digits")
    high = Translate(m.group(1), {"byte_value": "b"}).run()
    low = Translate(m.group(2), {"byte_value": "b"}).run()
    return f"""import NetCrypto.HashHex
/-! Generated by tools/check_hash_hex.py from hash.brava: the translated
arithmetic of hex_digit and to_hex is the model of NetCrypto/HashHex.lean.
The returned glyph is the code point `code` (`CodePoint'code` of a value in
0x30..0x66, `hexDigit_ranges`); `to_hex` appends the two digits of each
octet in order (pinned). -/
namespace NetCrypto.HashHexSource
open NetCrypto.HashHex

theorem hex_digit_src (n : Nat) :
    hexDigit n = (fun nibble => (fun letter => {code}) ({let})) ({nib}) := rfl
theorem to_hex_src (bytes : List Nat) :
    toHex bytes = bytes.foldl (fun text b => text ++ [hexDigit ({high})] ++ [hexDigit ({low})]) [] := rfl

end NetCrypto.HashHexSource
"""


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    text = generate((root / HASH).read_text(encoding="utf-8").replace("\r\n", "\n"))
    if "--compare" in sys.argv[3:]:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
