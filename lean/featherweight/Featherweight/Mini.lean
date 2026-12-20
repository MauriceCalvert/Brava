-- T7 in miniature: range-analysis soundness and no Range_overflow
-- for a one-input language with literals and addition.

namespace Mini

structure Interval where
  lo : Int
  hi : Int

inductive Expr where
  | lit : Int → Expr
  | var : Expr
  | add : Expr → Expr → Expr

def eval (x : Int) : Expr → Int
  | .lit n => n
  | .var => x
  | .add a b => eval x a + eval x b

def bound (inp : Interval) : Expr → Interval
  | .lit n => ⟨n, n⟩
  | .var => inp
  | .add a b => ⟨(bound inp a).lo + (bound inp b).lo, (bound inp a).hi + (bound inp b).hi⟩

theorem sound (h : inp.lo ≤ x ∧ x ≤ inp.hi) (e : Expr) :
    (bound inp e).lo ≤ eval x e ∧ eval x e ≤ (bound inp e).hi := by
  induction e with
  | lit n => simp [bound, eval]
  | var => simpa [bound, eval] using h
  | add a b iha ihb => simp only [bound, eval]; omega

def accepts (inp target : Interval) (e : Expr) : Bool :=
  decide (target.lo ≤ (bound inp e).lo) && decide ((bound inp e).hi ≤ target.hi)

def run (target : Interval) (x : Int) (e : Expr) : Except String Int :=
  if target.lo ≤ eval x e ∧ eval x e ≤ target.hi then .ok (eval x e)
  else .error "Range_overflow"

theorem no_range_overflow (hx : inp.lo ≤ x ∧ x ≤ inp.hi)
    (ha : accepts inp target e = true) :
    run target x e ≠ .error "Range_overflow" := by
  have hs := sound hx e
  simp [accepts] at ha
  unfold run
  split
  · simp
  · exfalso; omega

#eval run ⟨0, 100⟩ 30 (.add .var (.lit 50))
#eval accepts ⟨0, 50⟩ ⟨0, 100⟩ (.add .var (.lit 50))

end Mini
