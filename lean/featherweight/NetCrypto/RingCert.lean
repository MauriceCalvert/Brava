/-!
# Kernel-checked polynomial identities

`toPolyK` normalises a `Lean.Grind.CommRing.Expr` with the kernel-oriented
operations of the core `grind` ring solver (`combine_k`, `mulConst_k`,
`mulMon_k`), and a multiplication `mulK` and power `powK` written with
recursors, so that `decide +kernel` can check large identities without the
structural-recursion overhead of `Poly.mul` and `Poly.pow`.

`denote_toPolyK`: the normal form denotes the expression, in every
commutative ring. A certificate `(toPolyK (.sub l r)).beq' (.num 0) = true`
therefore proves `l.denote ctx = r.denote ctx` (`eq_of_cert`).
-/
namespace NetCrypto.RingCert
open Lean.Grind Lean.Grind.CommRing

/-- `Poly.mul` with recursors. -/
noncomputable def mulK (p₁ p₂ : Poly) : Poly :=
  Poly.rec (motive := fun _ => Poly → Poly)
    (fun k acc => acc.combine_k (p₂.mulConst_k k))
    (fun k m _ ih acc => ih (acc.combine_k (p₂.mulMon_k k m))) p₁ (.num 0)

/-- `p ^ k` with a recursor. -/
noncomputable def powK (p : Poly) (k : Nat) : Poly :=
  Nat.rec (motive := fun _ => Poly) (.num 1) (fun _ ih => mulK p ih) k

/-- The normal form of an expression. -/
noncomputable def toPolyK (e : Expr) : Poly :=
  Expr.rec (motive := fun _ => Poly)
    (fun k => .num k) (fun k => .num k) (fun k => .num k)
    (fun x => .ofVar x)
    (fun _ ih => ih.mulConst_k (-1))
    (fun _ _ a b => a.combine_k b)
    (fun _ _ a b => a.combine_k (b.mulConst_k (-1)))
    (fun _ _ a b => mulK a b)
    (fun _ k ih => powK ih k)
    e

variable {α : Type} [CommRing α]

theorem mulK_go (ctx : Context α) (p₂ : Poly) :
    ∀ (p₁ acc : Poly), (Poly.rec (motive := fun _ => Poly → Poly)
      (fun k acc => acc.combine_k (p₂.mulConst_k k))
      (fun k m _ ih acc => ih (acc.combine_k (p₂.mulMon_k k m))) p₁ acc).denote ctx =
        acc.denote ctx + p₁.denote ctx * p₂.denote ctx := by
  intro p₁
  induction p₁ with
  | num k =>
    intro acc
    simp [Poly.denote_combine, Poly.denote_mulConst, Poly.denote]
  | add k m p ih =>
    intro acc
    simp only [Poly.combine_k_eq_combine, Poly.mulMon_k_eq_mulMon] at ih ⊢
    rw [ih, Poly.denote_combine, Poly.denote_mulMon]
    simp only [Poly.denote]
    grind

theorem denote_mulK (ctx : Context α) (p₁ p₂ : Poly) : (mulK p₁ p₂).denote ctx = p₁.denote ctx * p₂.denote ctx := by
  unfold mulK
  rw [mulK_go]
  simp [Poly.denote, Ring.intCast_zero, AddCommMonoid.zero_add]

theorem denote_powK (ctx : Context α) (p : Poly) (k : Nat) : (powK p k).denote ctx = p.denote ctx ^ k := by
  induction k with
  | zero => simp [powK, Poly.denote, Ring.intCast_one, Semiring.pow_zero]
  | succ k ih =>
    show (mulK p (powK p k)).denote ctx = _
    rw [denote_mulK, ih, Semiring.pow_succ, CommSemiring.mul_comm]

theorem denote_toPolyK (ctx : Context α) (e : Expr) : (toPolyK e).denote ctx = e.denote ctx := by
  induction e with
  | num k => simp [toPolyK, Poly.denote, Expr.denote, denoteInt_eq]
  | natCast k => simp [toPolyK, Poly.denote, Expr.denote, Ring.intCast_natCast]
  | intCast k => simp [toPolyK, Poly.denote, Expr.denote]
  | var x => simp [toPolyK, Poly.denote_ofVar, Expr.denote]
  | neg a ih =>
    show (Poly.mulConst_k (-1) (toPolyK a)).denote ctx = _
    rw [Poly.mulConst_k_eq_mulConst, Poly.denote_mulConst, ih]
    simp [Expr.denote, Ring.intCast_neg, Ring.intCast_one, Ring.neg_mul, Semiring.one_mul]
  | add a b iha ihb =>
    show ((toPolyK a).combine_k (toPolyK b)).denote ctx = _
    rw [Poly.combine_k_eq_combine, Poly.denote_combine, iha, ihb]; rfl
  | sub a b iha ihb =>
    show ((toPolyK a).combine_k ((toPolyK b).mulConst_k (-1))).denote ctx = _
    rw [Poly.combine_k_eq_combine, Poly.denote_combine, Poly.mulConst_k_eq_mulConst, Poly.denote_mulConst, iha, ihb]
    simp [Expr.denote, Ring.intCast_neg, Ring.intCast_one, Ring.neg_mul, Semiring.one_mul, Ring.sub_eq_add_neg]
  | mul a b iha ihb =>
    show (mulK (toPolyK a) (toPolyK b)).denote ctx = _
    rw [denote_mulK, iha, ihb]; rfl
  | pow a k ih =>
    show (powK (toPolyK a) k).denote ctx = _
    rw [denote_powK, ih]; rfl

/-- A kernel certificate proves the identity. -/
theorem eq_of_cert (ctx : Context α) (l r : Expr) (h : (toPolyK (.sub l r)).beq' (.num 0) = true) :
    l.denote ctx = r.denote ctx := by
  have e := denote_toPolyK ctx (.sub l r)
  rw [Eq.mp (Poly.beq'_eq _ _) h] at e
  have z : (Poly.num 0).denote ctx = (0 : α) := by simp [Poly.denote, Ring.intCast_zero]
  rw [z] at e
  exact AddCommGroup.sub_eq_zero_iff.mp e.symm

end NetCrypto.RingCert
