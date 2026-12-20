import Counted.Model

/-! # List facts the counting proofs use (core Lean only) -/

namespace Counted

theorem flatMap_set_perm {α β} [DecidableEq β] (f : α → List β) :
    ∀ (l : List α) (i : Nat) (x : α) (h : i < l.length),
      ((l.set i x).flatMap f ++ f l[i]).Perm (l.flatMap f ++ f x)
  | [], _, _, h => by simp at h
  | y :: l, 0, x, _ => by
    simp only [List.set_cons_zero, List.flatMap_cons, List.getElem_cons_zero, List.append_assoc]
    exact List.perm_iff_count.mpr fun a => by simp [List.count_append]; omega
  | y :: l, i + 1, x, h => by
    simp only [List.set_cons_succ, List.flatMap_cons, List.getElem_cons_succ, List.append_assoc]
    exact List.Perm.append_left (f y) (flatMap_set_perm f l i x (by simpa using h))

theorem count_append' {α} [BEq α] [LawfulBEq α] (a : α) (l₁ l₂ : List α) :
    (l₁ ++ l₂).count a = l₁.count a + l₂.count a := List.count_append

end Counted
