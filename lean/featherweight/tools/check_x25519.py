"""Check the Brava Curve25519 and NetX25519 sources against the Lean model
NetCrypto/X25519Impl.lean.

The checker reads

  standard_source/Curve25519/curve_25519.brava  (the RFC 7748 ladder)
  standard_source/NetX25519/net_x25519.brava    (the TLS wrappers)
  standard_source/Field25519/field_25519.brava  (constants only; the field
                                                 functions are checked by
                                                 tools/check_ed25519.py)

and works as tools/check_ed25519.py does (whose translator it extends with
tuple results `a, b = f(..)`, `return X, Y` and the LadderPoint
constructor): for every modelled function it requires the statements to
match a pinned list (the exact text, or `~PREFIX` when the rest of the
statement is translated), translates the arithmetic into a Lean term with
the package constants replaced by their values, and writes a theorem that
the Lean model definition equals the translation (`rfl`). The loop
skeletons (the ladder's `for i in 0..CURVE_BITS - 1` as a `List.range'`
fold, `x25519_agree`'s `for octet in shared` as a `foldl`) are pinned and
checked once by a reader against the Lean definitions. BASE_POINT and
LADDER_A24 are copied from the source into theorems that the Lean model
constants equal them.

Usage: python check_x25519.py REPO_ROOT OUT.lean [--compare]
The generated file is kept as NetCrypto/X25519Source.lean; `--compare`
fails when the sources no longer generate exactly that file.
"""
import argparse
import re
from pathlib import Path

import check_tls_crypto as base
from check_tls_crypto import Section, body, constants, pinned, require, theorem
import check_aes_gcm as gcm
import check_ed25519 as ed
from check_ed25519 import EdExpr, EdRun, FIELD_CALLS, rng, rhs

base.CONVERSIONS.update({"CarryBit", "ScalarBitIndex"})

TUPLE = re.compile(r"^([a-z_][a-z0-9_]*)(?:: [A-Za-z0-9]+)?, ([a-z_][a-z0-9_]*)(?:: [A-Za-z0-9]+)? = (.+)$")


def split_top(text):
    """Split at the commas outside parentheses."""
    out, depth, cur = [], 0, ""
    for ch in text:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


class XExpr(EdExpr):
    """EdExpr with the LadderPoint constructor."""

    def call(self, name, args):
        if name == "LadderPoint":
            named = dict(a for a in args if isinstance(a, tuple))
            require(list(named) == ["x_coordinate", "z_coordinate"] and len(args) == 2,
                    "LadderPoint(x_coordinate, z_coordinate)")
            return "(⟨" + ", ".join(named.values()) + "⟩ : LadderPoint)"
        return super().call(name, args)


class XRun(EdRun):
    """EdRun with tuple declarations/assignments and tuple returns."""

    def expr(self, text):
        return XExpr(text, self.env, self.sec).run()

    def child(self):
        return XRun(self.env, self.sec, self.fresh, self.some)

    def returns(self, text):
        parts = split_top(text)
        if len(parts) == 1:
            return super().returns(text)
        terms = [self.expr(p) for p in parts]
        term = "(" + ", ".join(terms) + ")"
        return f"(some {term})" if self.some else term

    def run(self, stmts):
        if any(s.startswith("if ") for s in stmts):
            return EdRun.run(self, stmts)
        for k, s in enumerate(stmts):
            m = TUPLE.fullmatch(s)
            if m and not s.startswith("return "):
                a, b = m.group(1), m.group(2)
                self.bind(f"{a}_{b}", self.expr(m.group(3)))
                pair = self.env[f"{a}_{b}"]
                self.env[a], self.env[b] = f"{pair}.1", f"{pair}.2"
                continue
            term = EdRun.run(self, [s])
            if term is not None:
                require(k == len(stmts) - 1, "return before the end of a block")
                return term
        return None


def x_ret(stmts, env, sec, some=False):
    term = XRun(env, sec, some=some).run(stmts)
    require(term is not None, "no return")
    return term


X_CALLS = dict(FIELD_CALLS, swap_fields="swapFields", scalar_bit="scalarBit", swap_points="swapPoints",
               ladder_step="ladderStep", x25519="x25519", x25519_public="x25519Public",
               **{"Curve25519.x25519": "x25519", "Curve25519.x25519_public": "x25519Public"})
X_LISTS = {"BASE_POINT": "basePoint", "LADDER_A24": "ladderA24"}


def curve_section(src, field_src):
    raw = constants(src, field_src)

    def const(name):
        if name in X_LISTS:
            return X_LISTS[name]
        return raw(name)

    sec = Section(const, X_CALLS, fields={"x_coordinate": "x", "z_coordinate": "z"})
    out = []
    for name, lean in X_LISTS.items():
        m = re.search(r"^    " + name + r": List\(Byte\) = List\((.*?)\)$", src, re.M | re.S)
        require(m, f"constant {name}")
        values = [int(v.strip(), 0) for v in m.group(1).replace("\n", " ").split(",")]
        require(len(values) == 32, f"{name} has 32 octets")
        out.append(f"theorem {lean}_src : {lean} = [{', '.join(map(str, values))}] := rfl\n")
    require(re.search(r"^    type ScalarBitIndex is 0\.\.CURVE_BITS - 1$", src, re.M), "ScalarBitIndex")
    require(re.search(r"^    X25519_BYTES = FIELD_BYTES$", src, re.M), "X25519_BYTES")
    sb = pinned(src, "scalar_bit", ["~if position < ", "~return ", "end if", "~if position == ", "~return ",
                                    "end if", "~index: ElementCount = ", "~bit: ElementCount = ",
                                    "~return CarryBit("])
    out.append(theorem("scalar_bit_src", "(scalar : List Nat) (position : Nat)", "scalarBit scalar position",
                       x_ret(sb, {"scalar": "scalar", "position": "position"}, sec)))
    sp = pinned(src, "swap_points", ["~first_x: FieldValue, second_x: FieldValue = ",
                                     "~first_z: FieldValue, second_z: FieldValue = ",
                                     "~return LadderPoint(x_coordinate = "])
    out.append(theorem("swap_points_src", "(left right : LadderPoint) (flag : Nat)", "swapPoints left right flag",
                       x_ret(sp, {"left": "left", "right": "right", "flag": "flag"}, sec)))
    ls = pinned(src, "ladder_step", [
        "~sum_left: FieldValue = ", "~sum_squared: FieldValue = ", "~difference_left: FieldValue = ",
        "~difference_squared: FieldValue = ", "~gap: FieldValue = ", "~sum_right: FieldValue = ",
        "~difference_right: FieldValue = ", "~diagonal: FieldValue = ", "~opposite: FieldValue = ",
        "~first_x: FieldValue = ", "~first_z: FieldValue = ", "~second_x: FieldValue = ", "~second_z: FieldValue = ",
        "~return LadderPoint(x_coordinate = "])
    out.append(theorem("ladder_step_src", "(left right : LadderPoint) (reference factor : List Nat)",
                       "ladderStep left right reference factor",
                       x_ret(ls, {"left": "left", "right": "right", "reference": "reference", "factor": "factor"},
                             sec)))
    xs = pinned(src, "x25519", [
        "~initial: FieldValue = ", "~factor: FieldValue = ", "~left: LadderPoint = ", "~right: LadderPoint = ",
        "~swap: CarryBit = ", "for i in 0..CURVE_BITS - 1", "~position: ScalarBitIndex = ", "~active: CarryBit = ",
        "~left, right = swap_points(", "~swap = ", "~left, right = ladder_step(", "end for",
        "~left, right = swap_points(", "~return encode_field("])
    step = XRun({"left": "st.1", "right": "st.2.1", "swap": "st.2.2", "secret": "secret", "initial": "initial",
                 "factor": "factor", "i": "i"}, sec)
    require(step.run(xs[6:11]) is None, "ladder loop body")
    out.append(theorem("ladder_iter_src",
                       "(secret initial factor : List Nat) (st : LadderPoint × LadderPoint × Nat) (i : Nat)",
                       "ladderIter secret initial factor st i",
                       step.wrap(f"({step.env['left']}, {step.env['right']}, {step.env['swap']})")))
    r = XRun({"secret": "secret", "peer": "peer"}, sec)
    require(r.run(xs[0:5]) is None, "x25519 prelude")
    r.bind("st", f"{rng(xs[5], const)}.foldl (ladderIter secret {r.env['initial']} {r.env['factor']}) "
                 f"({r.env['left']}, {r.env['right']}, {r.env['swap']})")
    st = r.env["st"]
    r.env.update({"left": f"{st}.1", "right": f"{st}.2.1", "swap": f"{st}.2.2"})
    term = r.run(xs[12:14])
    require(term is not None, "x25519 return")
    out.append(theorem("x25519_src", "(secret peer : List Nat)", "x25519 secret peer", term))
    xp = pinned(src, "x25519_public", ["~return x25519("])
    out.append(theorem("x25519_public_src", "(secret : List Nat)", "x25519Public secret",
                       x_ret(xp, {"secret": "secret"}, sec)))
    return ("section Curve\nopen NetCrypto.Field25519Impl NetCrypto.X25519Impl\n\n" + "\n".join(out)
            + "\nend Curve\n")


def net_section(src, field_src):
    const = constants(src, field_src)
    sec = Section(const, X_CALLS)
    out = []
    require(re.search(r"^    X25519_BYTES = FIELD_BYTES$", src, re.M), "X25519_BYTES")
    pub = pinned(src, "x25519_public", ["~if count(secret) <> ", "return NONE", "end if",
                                        "~return Curve25519.x25519_public("])
    out.append(theorem("net_x25519_public_src", "(secret : List Nat)", "netX25519Public secret",
                       x_ret(pub, {"secret": "secret"}, sec, some=True)))
    ag = pinned(src, "x25519_agree", [
        "~if count(secret) <> ", "return NONE", "end if", "~shared: List(Byte) = Curve25519.x25519(",
        "~combined: Byte = ", "for octet in shared", "~combined = ", "end for", "~if combined == ", "return NONE",
        "end if", "return shared"])
    env = {"secret": "secret", "peer": "peer"}
    test = XExpr(ag[0][3:], env, sec).run()
    shared = XExpr(rhs(ag[3]), env, sec).run()
    init = XExpr(rhs(ag[4]), env, sec).run()
    step = XExpr(rhs(ag[6]), {"combined": "combined", "octet": "octet"}, sec).run()
    zero = XExpr(ag[8][3:], {"combined": "combined"}, sec).run()
    out.append(theorem("x25519_agree_src", "(secret peer : List Nat)", "x25519Agree secret peer",
                       f"(if {test} then none else (let shared := {shared}; "
                       f"let combined := shared.foldl (fun combined octet => {step}) {init}; "
                       f"(if {zero} then none else (some shared))))"))
    return ("section Net\nopen NetCrypto.Field25519Impl NetCrypto.X25519Impl\n\n" + "\n".join(out)
            + "\nend Net\n")


HEADER = """import NetCrypto.X25519Impl
/-! Generated by tools/check_x25519.py from the Brava sources of
Curve25519 and NetX25519. Each theorem states that a Lean model definition
is the translation of the source text (package constants replaced by their
values). The field functions are checked by `Ed25519Source.lean`. -/
namespace NetCrypto.X25519Source
set_option linter.unusedVariables false
"""


def generate(root):
    read = lambda rel: (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")
    field_src = gcm.strip_comments(read("standard_source/Field25519/field_25519.brava"))
    curve_src = gcm.strip_comments(read("standard_source/Curve25519/curve_25519.brava"))
    net_src = gcm.strip_comments(read("standard_source/NetX25519/net_x25519.brava"))
    parts = [HEADER, curve_section(curve_src, field_src), net_section(net_src, field_src)]
    parts.append("end NetCrypto.X25519Source\n")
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
