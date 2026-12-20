"""Check NetP256's point formulas and curve constants against the Lean model.

The checker reads standard_source/NetP256/net_p256.brava, translates the
straight-line bodies of double_point and add_points into Lean terms over
an abstract field, and writes a Lean file stating that the translations
are the definitions in NetCrypto/P256Points.lean. It also copies the
curve constants and states their values: the prime and order of SEC 2,
the exponents p - 2 and n - 2, and a base point on the curve.

Usage: python check_p256_core.py SOURCE.brava OUT.lean
then:  lake env lean OUT.lean   (from lean/featherweight)

`bravac --emit-core` cannot export NetP256 yet (optional narrowing is
outside the Featherweight core translation), so this checker reads the
source text. It accepts only the statement shapes listed below and fails
on anything else.
"""

import argparse
import re
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def body(source, name):
    match = re.search(r"\n(\s*)function " + name + r"\((.*?)\n\1end " + name + r"\n", source, re.S)
    require(match, f"function {name} not found")
    lines = match.group(2).split("\n")
    # the signature ends with the line that ends in "is"
    end = next((i for i, line in enumerate(lines) if line.rstrip().endswith(" is")), None)
    require(end is not None, f"signature of {name} not found")
    return "\n".join(lines[end + 1:])


def statements(text):
    """Join continuation lines: a statement ends when its parentheses balance."""
    joined, current, depth = [], "", 0
    for line in text.split("\n"):
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        current = (current + " " + stripped).strip()
        depth += stripped.count("(") - stripped.count(")")
        if depth == 0:
            joined.append(current)
            current = ""
    require(current == "", "unbalanced parentheses")
    return joined


TOKEN = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_.]*|\(|\)|,|=)")


def tokenize(text):
    tokens, position = [], 0
    while position < len(text):
        match = TOKEN.match(text, position)
        require(match, f"cannot read {text[position:]!r}")
        tokens.append(match.group(1))
        position = match.end()
    return tokens


class Parser:
    def __init__(self, text, names):
        self.tokens = tokenize(text)
        self.index = 0
        self.names = names

    def peek(self):
        return self.tokens[self.index] if self.index < len(self.tokens) else None

    def take(self, expected=None):
        token = self.peek()
        require(token is not None, "unexpected end of expression")
        require(expected is None or token == expected, f"expected {expected}, found {token}")
        self.index += 1
        return token

    def done(self):
        require(self.index == len(self.tokens), f"trailing input {self.tokens[self.index:]}")

    def arguments(self):
        self.take("(")
        values = [self.expression()]
        while self.peek() == ",":
            self.take(",")
            values.append(self.expression())
        self.take(")")
        return values

    def expression(self):
        token = self.take()
        if self.peek() == "(":
            values = self.arguments()
            binary = {"multiply": "*", "residue_add": "+", "residue_subtract": "-"}
            unary = {"square": "square", "twice": "twice"}
            require(values and values[0] == "RING", f"{token} must take the ring first")
            if token in binary:
                require(len(values) == 3, f"{token} takes two residues")
                return f"({values[1]} {binary[token]} {values[2]})"
            if token in unary:
                require(len(values) == 2, f"{token} takes one residue")
                return f"({unary[token]} {values[1]})"
            raise ValueError(f"unsupported call {token}")
        if token == "ring":
            return "RING"
        fields = {"x_coordinate": "x", "y_coordinate": "y", "z_coordinate": "z"}
        if "." in token:
            owner, field = token.split(".")
            require(owner in self.names and field in fields, f"unsupported field {token}")
            return f"{self.names[owner]}.{fields[field]}"
        require(token in self.names, f"unknown name {token}")
        return self.names[token]


def residue(text, names):
    parser = Parser(text, names)
    value = parser.expression()
    parser.done()
    return value


def lean_name(name):
    parts = name.split("_")
    return parts[0] + "".join(part.capitalize() for part in parts[1:]) + "S"


def point(text, names):
    match = re.fullmatch(r"JacobianPoint\(x_coordinate = (.*), y_coordinate = (.*), z_coordinate = (.*)\)", text)
    require(match, f"not a JacobianPoint literal: {text}")
    return "⟨" + ", ".join(residue(part, names) for part in match.groups()) + "⟩"


DECLARATION = re.compile(r"([a-z_]+): List\(ModWord\) = (.*)")


def translate_double(text):
    names = {"point": "p"}
    lines = []
    for statement in statements(text):
        match = DECLARATION.fullmatch(statement)
        if match:
            name, expression = match.groups()
            names[name] = lean_name(name)
            lines.append(f"  let {names[name]} := {residue(expression, names)}")
            continue
        require(statement.startswith("return "), f"unsupported statement in double_point: {statement}")
        lines.append("  " + point(statement[len("return "):], names))
    return "def doubleSource (p : Jacobian F) : Jacobian F :=\n" + "\n".join(lines) + "\n"


def translate_add(text):
    names = {"left": "l", "right": "r"}
    lines = []
    tail = []
    for statement in statements(text):
        match = DECLARATION.fullmatch(statement)
        if match:
            require(not tail, "residue declarations must precede the selections")
            name, expression = match.groups()
            names[name] = lean_name(name)
            lines.append(f"  let {names[name]} := {residue(expression, names)}")
            continue
        tail.append(statement)
    expected = [
        "ordinary: JacobianPoint = JacobianPoint(x_coordinate = next_x, y_coordinate = next_y, z_coordinate = next_z)",
        "equal: CarryBit = bit_and(zero_mask(difference), zero_mask(rise))",
        "combined: JacobianPoint = choose_point(ring, ordinary, double_point(ring, left), equal)",
        "combined = choose_point(ring, combined, left, zero_mask(right.z_coordinate))",
        "return choose_point(ring, combined, right, zero_mask(left.z_coordinate))",
    ]
    require(tail == expected, "the selections of add_points changed:\n" + "\n".join(tail))
    ordinary = "  ⟨" + ", ".join(names[n] for n in ("next_x", "next_y", "next_z")) + "⟩"
    flags = f"  ({names['difference']}, {names['rise']})"
    return (
        "def addOrdinarySource (l r : Jacobian F) : Jacobian F :=\n" + "\n".join(lines) + "\n" + ordinary + "\n",
        "def addFlagsSource (l r : Jacobian F) : F × F :=\n" + "\n".join(lines) + "\n" + flags + "\n",
    )


def byte_list(source, name):
    match = re.search(r"\n\s*" + name + r": List\(Byte\) = List\((.*?)\)\n", source, re.S)
    require(match, f"constant {name} not found")
    values = [int(item.strip(), 16) for item in match.group(1).replace("\n", " ").split(",")]
    require(all(0 <= value < 256 for value in values), f"{name} has a value outside an octet")
    return values


def lean_list(values):
    return "[" + ", ".join(str(value) for value in values) + "]"


def generate(source):
    double = translate_double(body(source, "double_point"))
    add_ordinary, add_flags = translate_add(body(source, "add_points"))
    constants = {name: byte_list(source, name) for name in
                 ("PRIME", "ORDER", "CURVE_B", "BASE_X", "BASE_Y", "PRIME_MINUS_TWO", "ORDER_MINUS_TWO")}
    return f"""import NetCrypto.P256Protocol

/-! Generated by lean/featherweight/tools/check_p256_core.py from
`standard_source/NetP256/net_p256.brava`. Do not edit. -/
namespace NetCrypto.P256Source

open NetCrypto.P256Points
open NetCrypto.P256Scalar
open NetCrypto.P256Domain
open NetCrypto.P256Protocol

variable {{F : Type}} [Lean.Grind.Field F]

{double}
theorem doubleSource_eq (p : Jacobian F) : doubleSource p = double p := rfl

{add_ordinary}
theorem addOrdinarySource_eq (l r : Jacobian F) : addOrdinarySource l r = addOrdinary l r := rfl

{add_flags}
/-- The source's `difference` and `rise`, which `zero_mask` tests for the
equal-input selection, are the quantities `add` tests. -/
theorem addFlagsSource_eq (l r : Jacobian F) :
    addFlagsSource l r = (addDifference l r, addRise l r) := rfl

def PRIME_S : List Nat := {lean_list(constants["PRIME"])}
def ORDER_S : List Nat := {lean_list(constants["ORDER"])}
def CURVE_B_S : List Nat := {lean_list(constants["CURVE_B"])}
def BASE_X_S : List Nat := {lean_list(constants["BASE_X"])}
def BASE_Y_S : List Nat := {lean_list(constants["BASE_Y"])}
def PRIME_MINUS_TWO_S : List Nat := {lean_list(constants["PRIME_MINUS_TWO"])}
def ORDER_MINUS_TWO_S : List Nat := {lean_list(constants["ORDER_MINUS_TWO"])}

theorem prime_source : PRIME_S = PRIME := rfl
theorem order_source : ORDER_S = ORDER := rfl
theorem curveB_source : bytesValue CURVE_B_S = curveB := by decide +kernel
theorem primeMinusTwo_source : bytesValue PRIME_MINUS_TWO_S + 2 = p := by decide +kernel
theorem orderMinusTwo_source : bytesValue ORDER_MINUS_TWO_S + 2 = n := by decide +kernel
theorem base_on_curve :
    (bytesValue BASE_Y_S ^ 2) % p = (bytesValue BASE_X_S ^ 3 + (p - 3) * bytesValue BASE_X_S + curveB) % p ∧
    bytesValue BASE_X_S < p ∧ bytesValue BASE_Y_S < p := by decide +kernel

end NetCrypto.P256Source
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("source", type=Path, help="net_p256.brava")
    parser.add_argument("proof", type=Path, help="path for the generated Lean file")
    args = parser.parse_args()
    source = args.source.read_text(encoding="utf-8").replace("\r\n", "\n")
    args.proof.write_text(generate(source), encoding="utf-8", newline="\n")
    print(f"wrote {args.proof}")


if __name__ == "__main__":
    main()
