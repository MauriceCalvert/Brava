/-
Featherweight Brava — theorem T5 (`mutable` changes only speed).
-/
import Featherweight.T5Keep

namespace Core
namespace Deloan

open Core.Proof

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

theorem ss_loop_succ {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    (c : Expr) (invs : List Expr) (body : List Stmt) (hb : BOk p F body) :
    SS p F L (execWhile (cx0 p o) (n + 1) c invs body) (execWhile (cx1 p o) (m + 1) c invs (rwB (keepNames p) L body)) := by
  rw [execWhile, execWhile]
  refine SS.bind' (SS.forIn' fun inv _ => SS.bind' (ss_expr hc ih hm inv) fun v => ?_) fun _ => ?_
  · split
    · exact SS.pure' _
    · exact SS.bind' (SS.raise' _) fun _ => SS.pure' _
    · exact SS.bind' (SS.stuck' _) fun _ => SS.pure' _
  refine SS.bind' (ss_expr hc ih hm c) fun v => ?_
  split
  · exact SS.pure' _
  · refine Sim.attemptBind (ss_block hc ih hm hF hL hb) (fun r r' hg => .inr fun s0 s hS hr => ?_)
      (fun e he => ?_)
    · cases r with
      | ok a =>
          cases r' with
          | error _ => exact hr.elim
          | ok b => exact ih.loop F hF L hL m hm c invs body hb s0 s hS
      | error e =>
          cases r' with
          | ok _ => exact hr.elim
          | error e' =>
              have hee : ESig p F L e e' s0 s := hr
              have hcase : e' = e ∨ ∃ v x, e = .ret v ∧ e' = .ret x := by
                rcases hL with hl | hl
                · subst hl; exact .inl hee.symm
                · subst hl
                  rcases hee with ⟨h1, _⟩ | ⟨v, fins, _, h1, h2, _⟩
                  · exact .inl h1.symm
                  · exact .inr ⟨v, _, h1, h2⟩
              rcases hcase with h1 | ⟨v, x, h1, h2⟩
              · subst e'
                cases e with
                | next => exact ih.loop F hF L hL m hm c invs body hb s0 s hS
                | exit => exact fun _ => ⟨rfl, hS⟩
                | _ => exact SimAt.throwRel hS hee
              · subst h1; subst h2
                exact SimAt.throwRel hS hee
    · cases e <;> first | exact absurd trivial he | exact Bad.throw' he
  · exact SS.stuck' _

theorem ss_block_succ {F : Fn} (hF : F ∈ p.fns) {L : Option (List Param)} (hL : L = none ∨ L = some (muts F))
    (b : List Stmt) (hb : BOk p F b) :
    SS p F L (execBlock (cx0 p o) (n + 1) b) (execBlock (cx1 p o) (m + 1) (rwB (keepNames p) L b)) := by
  cases b with
  | nil => rw [rwB, execBlock, execBlock] <;> first | exact SS.pure' _ | exact Nat.succ_ne_zero _
  | cons st ss =>
      obtain ⟨h1, h2⟩ := hb.cons
      rw [rwB, execBlock, execBlock]
      exact SS.bind' (ih.stmt F hF L hL m hm st h1) fun _ => ih.block F hF L hL m hm ss h2

end succ

theorem n5_succ {p : Program} (hc : Clean p) {o : Oracle} {n : Nat} (ih : N5 p o n) : N5 p o (n + 1) := by
  have hC := fuelC_pos p
  constructor
  · intro w m' hm' e
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact sx_expr_succ hc ih (by rw [φ_succ] at hm'; omega) w e
  · intro w m' hm' es
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact sx_args_succ hc ih (by rw [φ_succ] at hm'; omega) w es
  · intro w m' hm' fs
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact sx_fields_succ hc ih (by rw [φ_succ] at hm'; omega) w fs
  · intro w m' hm' fn hfn vs
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    cases hk : keeps fn
    · exact call_succ hc ih (by rw [φ_succ] at hm'; omega) w fn hfn hk vs
    · exact Sim.mono (call_succK hc ih (by rw [φ_succ] at hm'; omega) w fn hfn hk vs) fun a b h => by
        show b.1 = a.1; rw [h]
  · intro w m' hm' fn hfn hk vs
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact call_succK hc ih (by rw [φ_succ] at hm'; omega) w fn hfn hk vs
  · intro m' hm' args
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact cargsK_succ hc ih (by rw [φ_succ] at hm'; omega) args
  · intro m' hm' fn hfn hk vs s0 s hs
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact callL_succ hc ih (by rw [φ_succ] at hm'; omega) fn hfn hk vs s0 s hs
  · intro m' hm' args
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact cargs_succ hc ih (by rw [φ_succ] at hm'; omega) (by rw [φ_succ] at hm'; omega) args
  · intro F hF L hL m' hm' b hb
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact ss_block_succ hc ih (by rw [φ_succ] at hm'; omega) hF hL b hb
  · intro F hF L hL m' hm' c invs body hb
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact ss_loop_succ hc ih (by rw [φ_succ] at hm'; omega) hF hL c invs body hb
  · intro F hF L hL m' hm' st hb
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    have hm : φ p n ≤ m := by rw [φ_succ] at hm'; omega
    have hmC : φ p n + fuelC p ≤ m + 1 := by rw [φ_succ] at hm'; exact hm'
    exact ss_stmt_succ hc ih hm hF hL hmC st hb fun f args h => by
      subst h
      by_cases hkf : f ∈ keepNames p
      · exact ss_loanCallK hc ih hm hL f args hkf hb
      · exact ss_loanCallN hc ih hm hF hL hmC f args hkf hb
  · intro w m' hm' fn hfn hr vs
    obtain ⟨m, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by rw [φ_succ] at hm'; omega⟩
    exact rel_succ hc ih (by rw [φ_succ] at hm'; omega) w fn hfn hr vs

theorem n5 {p : Program} (hc : Clean p) (o : Oracle) : ∀ n, N5 p o n
  | 0 => n5_zero p o
  | n + 1 => n5_succ hc (n5 hc o n)

/-! ## The rewritten program keeps only the loans of handle carriers -/

/-- A statement of the rewritten program: a loan only of a function named in `K`, one whose
`mutable` parameters carry handles (`keepNames`). -/
def NoLoan (K : List String) (s : Stmt) : Prop := ∀ f args, s = .loanCall f args → f ∈ K

theorem flattenBlock_append : ∀ (a b : List Stmt), flattenBlock (a ++ b) = flattenBlock a ++ flattenBlock b
  | [], b => rfl
  | s :: a, b => by simp [flattenBlock, flattenBlock_append a b]

theorem rebinds_noLoan {K : List String} : ∀ (j : Nat) (xs : List String), ∀ s ∈ flattenBlock (rebinds j xs), NoLoan K s
  | _, [], s, h => by cases h
  | j, x :: xs, s, h => by
      simp only [rebinds, flattenBlock, Stmt.flatten, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl | h
      · intro f args h; cases h
      · exact rebinds_noLoan (j + 1) xs s h

mutual
theorem rwS_noLoan {K : List String} (L : Option (List Param)) : ∀ st : Stmt, ∀ s ∈ (rwS K L st).flatten, NoLoan K s
  | .loanCall f args, s, h => by
      by_cases hk : f ∈ K
      · simp only [rwS, hk, ↓reduceIte, Stmt.flatten, List.mem_singleton] at h
        subst h; intro _ _ h; cases h; exact hk
      simp only [rwS, hk, ↓reduceIte, loanStmt, Stmt.flatten, flattenArms, flattenBlock, List.mem_cons, List.append_nil,
        List.mem_append] at h
      rcases h with rfl | rfl | h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · first | exact rebinds_noLoan 0 _ s h | simp at h | exact rebinds_noLoan 0 _ s (by simpa using h)
  | .cond c t e, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L t s h
      · exact rwB_noLoan L e s h
  | .case scr arms, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons] at h
      rcases h with rfl | h
      · intro _ _ h; cases h
      · exact rwArms_noLoan L arms s h
  | .while c invs b, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons] at h
      rcases h with rfl | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L b s h
  | .try b hs, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L b s h
      · exact rwHs_noLoan L hs s h
  | .with x t e b, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons] at h
      rcases h with rfl | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L b s h
  | .withMatch src x t error f, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L t s h
      · exact rwB_noLoan L f s h
  | .mapTake x m k b, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons] at h
      rcases h with rfl | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L b s h
  | .opaqueBlock b, s, h => by
      simp only [rwS, Stmt.flatten, List.mem_cons] at h
      rcases h with rfl | h
      · intro _ _ h; cases h
      · exact rwB_noLoan L b s h
  | .ret e, s, h => by
      cases L <;> simp only [rwS, Stmt.flatten, List.mem_singleton] at h <;> subst h <;> intro _ _ h <;> cases h
  | .decl .., s, h | .assign .., s, h | .exit, s, h | .next, s, h | .panic .., s, h | .raise _, s, h | .move .., s, h
  | .release _, s, h | .mapRelease .., s, h | .mapPut .., s, h | .mapMerge .., s, h | .mapClear .., s, h
  | .opaque .., s, h => by
      simp only [rwS, Stmt.flatten, List.mem_singleton] at h; subst h; intro _ _ h; cases h

theorem rwB_noLoan {K : List String} (L : Option (List Param)) : ∀ b : List Stmt, ∀ s ∈ flattenBlock (rwB K L b), NoLoan K s
  | [], s, h => by cases h
  | st :: b, s, h => by
      simp only [rwB, flattenBlock, List.mem_append] at h
      rcases h with h | h
      · exact rwS_noLoan L st s h
      · exact rwB_noLoan L b s h

theorem rwArms_noLoan {K : List String} (L : Option (List Param)) : ∀ arms : List (Pat × List Stmt),
    ∀ s ∈ flattenArms (rwArms K L arms), NoLoan K s
  | [], s, h => by cases h
  | (q, b) :: arms, s, h => by
      simp only [rwArms, flattenArms, List.mem_append] at h
      rcases h with h | h
      · exact rwB_noLoan L b s h
      · exact rwArms_noLoan L arms s h

theorem rwHs_noLoan {K : List String} (L : Option (List Param)) : ∀ hs : List (Catch × String × List Stmt),
    ∀ s ∈ flattenHandlers (rwHs K L hs), NoLoan K s
  | [], s, h => by cases h
  | (c, x, b) :: hs, s, h => by
      simp only [rwHs, flattenHandlers, List.mem_append] at h
      rcases h with h | h
      · exact rwB_noLoan L b s h
      · exact rwHs_noLoan L hs s h
end

/-- **The rewrite removes every loan of a handle-free value and every other `mutable`:** a loan
and a `mutable` parameter remain only for the functions whose `mutable` parameters carry handles
(`keeps`, #811). -/
theorem deloan_clean (p : Program) : ∀ fn ∈ (deloan p).fns,
    (∀ q ∈ fn.params, q.isMutable = true → keeps fn = true) ∧ ∀ s ∈ flattenBlock fn.body, NoLoan (keepNames p) s := by
  intro fn hfn
  simp only [deloan, List.mem_append, List.mem_map] at hfn
  rcases hfn with ⟨g, _, rfl⟩ | ⟨g, _, rfl⟩
  · refine ⟨fun q hq hqm => ?_, fun s hs => rwB_noLoan none g.body s hs⟩
    cases hk : keeps g
    · simp only [plainFn, hk, Bool.false_eq_true, ↓reduceIte, plainParams, List.mem_map] at hq
      obtain ⟨q', _, rfl⟩ := hq; cases hqm
    · show (plainFn (keepNames p) g).params.any _ = true
      rw [show (plainFn (keepNames p) g).params = g.params by simp [plainFn, hk]]; exact hk
  · refine ⟨fun q hq hqm => ?_, fun s hs => ?_⟩
    · simp only [loanFn, plainParams, List.mem_map] at hq
      obtain ⟨q', _, rfl⟩ := hq; cases hqm
    · simp only [loanFn, flattenBlock_append, List.mem_append] at hs
      rcases hs with hs | hs
      · exact rwB_noLoan _ g.body s hs
      · simp only [flattenBlock, Stmt.flatten, List.append_nil, List.mem_singleton] at hs
        subst hs; intro _ _ h; cases h

/-! ## Theorem T5 -/

/-- An outcome T5 speaks about: anything but a stuck state or fuel exhaustion. -/
def _root_.Core.Outcome.good : Outcome → Prop
  | .stuck _ | .outOfFuel => False
  | _ => True

/-- **T5 (`mutable` changes only speed, R-00-MUTABLE-17).** Rewrite every loan of a
handle-free value as an ordinary parameter returned and rebound, keep every loan of a
handle carrier (#811), and delete every other `mutable` (`deloan`): a run of the original that ends normally, by a panic or by a foreign
fault ends the same way in the rewritten program, with enough fuel, and leaves the
same owner table and gateway log. Both runs have the same stack headroom: the rewrite
turns each call into one call (a loan call into a call of the loan copy), so the two runs
are at the same call depth at every call and raise `StackExhausted` at the same call; `φ`
scales only the fuel. The premises (`Clean`) are syntactic and hold of
every translated Brava program. -/
theorem t5 (p : Program) (hc : Clean p) (args : List Val) (o : Oracle) (fuel stack : Nat)
    (hgood : (run p args o fuel stack).outcome.good) (fuel' : Nat) (hf : φ p fuel ≤ fuel') :
    (run (deloan p) args o fuel' stack).outcome = (run p args o fuel stack).outcome ∧
      (run (deloan p) args o fuel' stack).final.live = (run p args o fuel stack).final.live ∧
      (run (deloan p) args o fuel' stack).final.released = (run p args o fuel stack).final.released ∧
      (run (deloan p) args o fuel' stack).final.gwLog = (run p args o fuel stack).final.gwLog := by
  have hmain : (deloan p).main = p.main := rfl
  have hsim : Sim (KX (loanedNames p) false) Rc
      (do callFn (cx0 p o) fuel (← findFn (cx0 p o) p.main) args)
      (do callFn (cx1 p o) fuel' (← findFn (cx1 p o) p.main) args) :=
    Sim.bind' (findFn_rel hc p.main gstuck) fun fn fn' ⟨hfn, he⟩ => by
      subst he; exact (n5 hc o fuel).call false fuel' hf fn hfn args
  have key := hsim { stack := stack } { stack := stack } ⟨rfl, .nil⟩
  unfold SimAt at key
  unfold run at hgood ⊢
  rw [hmain]
  simp only at hgood ⊢
  revert hgood key
  generalize (ExceptT.run (do callFn (cx0 p o) fuel (← findFn (cx0 p o) p.main) args)).run { stack := stack } = c0
  generalize (ExceptT.run (do callFn (cx1 p o) fuel' (← findFn (cx1 p o) p.main) args)).run { stack := stack } = c1
  obtain ⟨r0, t0⟩ := c0
  obtain ⟨r1, t1⟩ := c1
  intro hgood key
  have hg : GoodR Good5 r0 := by
    cases r0 with
    | ok _ => trivial
    | error e => cases e <;> first | trivial | exact hgood
  obtain ⟨hres, hsame, _⟩ := key hg
  simp only at hres hsame
  have hl : t1.live = t0.live := by rw [hsame]
  have hr : t1.released = t0.released := by rw [hsame]
  have hlog : t1.gwLog = t0.gwLog := by rw [hsame]
  refine ⟨?_, hl, hr, hlog⟩
  cases r0 with
  | ok a =>
      cases r1 with
      | error _ => exact hres.elim
      | ok b =>
          obtain ⟨a1, a2⟩ := a
          obtain ⟨b1, b2⟩ := b
          have : b1 = a1 := hres
          subst this
          rfl
  | error e =>
      cases r1 with
      | ok _ => exact hres.elim
      | error e' =>
          have : e = e' := hres
          subst this
          rfl

end Deloan
end Core
