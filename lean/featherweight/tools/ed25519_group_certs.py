"""Generate NetCrypto/Ed25519GroupCerts.lean: ring certificates for the
twisted Edwards group law used by NetCrypto/Ed25519Group.lean.

Each identity holds in every commutative ring. With
    E(x, y) = (1 - d x^2) y^2 - 1 - x^2        (the curve, a = -1)
the generated theorems state

    exists A B,  (1 - d x1^2)^k1 (1 - d x2^2)^k2 * P = E(x1, y1) A + E(x2, y2) B

for a polynomial P built from the fraction form of the addition law
(`FP.add`). On curve points the right side vanishes and the multipliers do
not (`Ed25519Group`), so P = 0. The cofactors A, B are found here by
pseudo-division (sympy); Lean checks the identity with the kernel
normaliser of `NetCrypto.RingCert` (`decide +kernel`), so sympy is not
trusted.

Usage: python ed25519_group_certs.py OUT.lean [--compare]
"""
import sys
from sympy import symbols, expand, Poly, pdiv

SYMS = symbols('x1 y1 x2 y2 d')
x1, y1, x2, y2, d = SYMS
Y1s, Y2s = symbols('Y1 Y2')


class A:
    """Expression tree, rendered as sympy and as a `Lean.Grind.CommRing.Expr`."""

    def __init__(self, op, *args):
        self.op, self.args = op, args

    def __add__(s, o): return A('+', s, o)
    def __sub__(s, o): return A('-', s, o)
    def __mul__(s, o): return A('*', s, o)
    def __pow__(s, k): return A('^', s, k)

    def sym(s):
        a = s.args
        if s.op == 'v': return SYMS[a[0]]
        if s.op == 'n': return a[0]
        if s.op == '+': return a[0].sym() + a[1].sym()
        if s.op == '-': return a[0].sym() - a[1].sym()
        if s.op == '*': return a[0].sym() * a[1].sym()
        return a[0].sym() ** a[1]

    def expr(s):
        a = s.args
        if s.op == 'v': return f"(.var {a[0]})"
        if s.op == 'n': return f"(.num {a[0]})"
        if s.op == '^': return f"(.pow {a[0].expr()} {a[1]})"
        k = {'+': 'add', '-': 'sub', '*': 'mul'}[s.op]
        return f"(.{k} {a[0].expr()} {a[1].expr()})"


V = [A('v', i) for i in range(5)]
X1, Y1, X2, Y2, D = V
ONE = A('n', 1)


def fadd(p, q):
    """`FP.add d p q` (must match the Lean definition below term for term)."""
    xn, xd, yn, yd = p
    xc, xe, yc, ye = q
    return (xn * yc * yd * xe + yn * xc * xd * ye, xd * yd * xe * ye + D * (xn * yn * xc * yc),
            yn * yc * xd * xe + xn * xc * yd * ye, xd * yd * xe * ye - D * (xn * yn * xc * yc))


def curve_f(p):
    """`curveF d p`."""
    xn, xd, yn, yd = p
    return (xd ** 2 - D * xn ** 2) * yn ** 2 - xd ** 2 * yd ** 2 - xn ** 2 * yd ** 2


def curve_e(x, y):
    """`curveE d x y`."""
    return (ONE - D * x ** 2) * y ** 2 - ONE - x ** 2


def poly_ast(e):
    """A polynomial as a balanced sum of monomials (small factors first)."""
    terms = []
    for mon, c in Poly(expand(e), *SYMS).terms():
        m = A('n', abs(int(c)))
        for i, k in enumerate(mon):
            if k:
                m = m * (V[i] ** k if k > 1 else V[i])
        terms.append((int(c) < 0, m))

    def build(ts):
        if len(ts) == 1:
            neg, m = ts[0]
            return (A('n', 0) - m) if neg else m
        h = len(ts) // 2
        return build(ts[:h]) + build(ts[h:])
    return build(terms) if terms else A('n', 0)


def certificate(target):
    """Multiplier exponents and cofactors with m1^k1 m2^k2 target = E1 a + E2 b."""
    poly = expand(target.sym())
    p = Poly(poly, y1, y2)
    py = expand(sum(c * y1 ** (a % 2) * Y1s ** (a // 2) * y2 ** (b % 2) * Y2s ** (b // 2)
                    for (a, b), c in p.terms()))
    m1 = 1 - d * x1 ** 2
    m2 = 1 - d * x2 ** 2
    k1 = max(Poly(py, Y1s).degree(), 1)
    q1, r1 = pdiv(Poly(py, Y1s), Poly(m1 * Y1s - 1 - x1 ** 2, Y1s))
    r1 = r1.as_expr()
    k2 = max(Poly(r1, Y2s).degree(), 1)
    q2, r2 = pdiv(Poly(r1, Y2s), Poly(m2 * Y2s - 1 - x2 ** 2, Y2s))
    if expand(r2.as_expr()) != 0:
        raise SystemExit("not in the curve ideal")
    back = {Y1s: y1 ** 2, Y2s: y2 ** 2}
    q1 = expand(q1.as_expr().subs(back))
    q2 = expand(q2.as_expr().subs(back))
    M1 = ONE - D * X1 ** 2
    M2 = ONE - D * X2 ** 2
    mult = (M1 ** k1) * (M2 ** k2)
    a = (M2 ** k2) * poly_ast(q1)
    b = poly_ast(q2)
    if expand((mult * target).sym() - (curve_e(X1, Y1) * a + curve_e(X2, Y2) * b).sym()) != 0:
        raise SystemExit("certificate check failed")
    return k1, k2, mult, a, b


def theorem(name, doc, target, statement):
    k1, k2, mult, a, b = certificate(target)
    e1, e2 = curve_e(X1, Y1), curve_e(X2, Y2)
    return f"""def {name}_a : Expr := {a.expr()}

def {name}_b : Expr := {b.expr()}

def {name}_lhs : Expr := {(mult * target).expr()}

def {name}_rhs : Expr := .add (.mul {e1.expr()} {name}_a) (.mul {e2.expr()} {name}_b)

theorem {name}_cert : (toPolyK (.sub {name}_lhs {name}_rhs)).beq' (.num 0) = true := by decide +kernel

/-- {doc} -/
theorem {name} (d x1 y1 x2 y2 : α) : ∃ A B : α,
    (1 - d * x1 ^ 2) ^ {k1} * (1 - d * x2 ^ 2) ^ {k2} * ({statement}) =
      curveE d x1 y1 * A + curveE d x2 y2 * B :=
  ⟨{name}_a.denote (ctx5 x1 y1 x2 y2 d), {name}_b.denote (ctx5 x1 y1 x2 y2 d),
    eq_of_cert (ctx5 x1 y1 x2 y2 d) {name}_lhs {name}_rhs {name}_cert⟩
"""


HEADER = """import NetCrypto.RingCert
/-!
Generated by tools/ed25519_group_certs.py. Do not edit.

Ring identities for the twisted Edwards addition law (`a = -1`) in the
fraction form `FP.add`: closure (`closure_cert`) and the medial law
`(P + Q) + (P + Q) = (P + P) + (Q + Q)` (`medial_x_cert`,
`medial_y_cert`), each as a member of the ideal of the two curve equations
times a power of `1 - d x^2`. The kernel checks each identity
(`decide +kernel` on `RingCert.toPolyK`).
-/
namespace NetCrypto.Ed25519GroupCerts
open Lean.Grind Lean.Grind.CommRing NetCrypto.RingCert

set_option maxRecDepth 100000

variable {α : Type} [CommRing α]

/-- An affine point as fractions `x = xn / xd`, `y = yn / yd`. -/
structure FP (α : Type) where
  xn : α
  xd : α
  yn : α
  yd : α

/-- `(x, y)` as fractions over 1. -/
def FP.of (x y : α) : FP α := ⟨x, 1, y, 1⟩

/-- The addition law `x3 = (x1 y2 + y1 x2) / (1 + d x1 x2 y1 y2)`,
`y3 = (y1 y2 + x1 x2) / (1 - d x1 x2 y1 y2)` on fractions. -/
def FP.add (d : α) (p q : FP α) : FP α :=
  ⟨p.xn * q.yn * p.yd * q.xd + p.yn * q.xn * p.xd * q.yd,
   p.xd * p.yd * q.xd * q.yd + d * (p.xn * p.yn * q.xn * q.yn),
   p.yn * q.yn * p.xd * q.xd + p.xn * q.xn * p.yd * q.yd,
   p.xd * p.yd * q.xd * q.yd - d * (p.xn * p.yn * q.xn * q.yn)⟩

/-- The curve `-x^2 + y^2 = 1 + d x^2 y^2`, as `(1 - d x^2) y^2 - 1 - x^2`. -/
def curveE (d x y : α) : α := (1 - d * x ^ 2) * y ^ 2 - 1 - x ^ 2

/-- `curveE` of a fraction point, times `xd^2 yd^2`. -/
def curveF (d : α) (p : FP α) : α := (p.xd ^ 2 - d * p.xn ^ 2) * p.yn ^ 2 - p.xd ^ 2 * p.yd ^ 2 - p.xn ^ 2 * p.yd ^ 2

/-- The variables `x1 y1 x2 y2 d` as `Expr` variables 0-4. -/
def ctx5 (x1 y1 x2 y2 d : α) : Context α :=
  .branch 2 (.branch 1 (.leaf x1) (.leaf y1)) (.branch 3 (.leaf x2) (.branch 4 (.leaf y2) (.leaf d)))

"""


def main():
    out, compare = sys.argv[1], "--compare" in sys.argv
    P = (X1, ONE, Y1, ONE)
    Q = (X2, ONE, Y2, ONE)
    S = fadd(P, Q)
    L = fadd(S, S)
    R = fadd(fadd(P, P), fadd(Q, Q))
    s = "FP.add d (FP.of x1 y1) (FP.of x2 y2)"
    lp = f"FP.add d ({s}) ({s})"
    rp = "FP.add d (FP.add d (FP.of x1 y1) (FP.of x1 y1)) (FP.add d (FP.of x2 y2) (FP.of x2 y2))"
    text = HEADER + "\n".join([
        theorem("closure_cert", "Closure: the sum of two curve points is on the curve.", curve_f(S), f"curveF d ({s})"),
        theorem("medial_x_cert", "Medial law, `x` coordinates (cross-multiplied).", L[0] * R[1] - R[0] * L[1],
                f"({lp}).xn * ({rp}).xd - ({rp}).xn * ({lp}).xd"),
        theorem("medial_y_cert", "Medial law, `y` coordinates (cross-multiplied).", L[2] * R[3] - R[2] * L[3],
                f"({lp}).yn * ({rp}).yd - ({rp}).yn * ({lp}).yd"),
    ]) + "\nend NetCrypto.Ed25519GroupCerts\n"
    if compare:
        with open(out, encoding="utf-8", newline="") as f:
            if f.read() != text:
                raise SystemExit(f"{out} differs from the generated certificates")
        print(f"{out} matches")
        return
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
