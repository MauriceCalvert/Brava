/-
Featherweight Brava — T5: the fuel induction, and its expression cases.

`N5 p o n`: every computation of the original at fuel `n` is related to the same
computation of the rewritten program at any fuel `m ≥ φ n`, where `φ n = C·(n+1)`
and `C` covers the rewrite's longer argument chains.
-/
import Featherweight.T5Stmt0

namespace Core
namespace Deloan

open Core.Proof


/-- A block of `F`, with the premises for every statement in it. -/
def BOk (p : Program) (F : Fn) (b : List Stmt) : Prop :=
  (∀ s ∈ flattenBlock b, OkS p F s ∧ s ∈ flattenBlock F.body) ∧ blockWidth b ≤ width p

/-- A plain call: the same result. -/
def Rc : Option Val × List Val → Option Val × List Val → Prop := fun a b => b.1 = a.1

/-- A loan copy's call: the record of the original's result and finals. -/
def RL : Option Val × List Val → Option Val × List Val → Prop :=
  fun a b => b.1 = some (recV (a.1.getD (.bool true)) a.2)

/-- A call seen from a caller whose frames need not be related: only the rest of
the state, and the frames are restored. -/
def KCall (e0 e : List (String × Binding)) : RelK :=
  ⟨Good5, fun t0 t => t = { t0 with env := t.env } ∧ t0.env = e0 ∧ t.env = e, fun x x' _ _ => x = x'⟩

/-- The value arguments of a call, in order. -/
def pickVals : List Arg → List Val → List Val
  | .value _ :: as, v :: vs => v :: pickVals as vs
  | .loan _ :: as, _ :: vs => pickVals as vs
  | _, _ => []

structure N5 (p : Program) (o : Oracle) (n : Nat) : Prop where
  expr : ∀ w m, φ p n ≤ m → ∀ e,
    SX (loanedNames p) w (evalExpr (cx0 p o) n e) (evalExpr (cx1 p o) m (sub w e))
  args : ∀ w m, φ p n ≤ m → ∀ es,
    SX (loanedNames p) w (evalArgs (cx0 p o) n es) (evalArgs (cx1 p o) m (subs w es))
  fields : ∀ w m, φ p n ≤ m → ∀ fs,
    SX (loanedNames p) w (evalFields (cx0 p o) n fs) (evalFields (cx1 p o) m (subf w fs))
  call : ∀ w m, φ p n ≤ m → ∀ fn ∈ p.fns, ∀ vs,
    Sim (KX (loanedNames p) w) Rc (callFn (cx0 p o) n fn vs) (callFn (cx1 p o) m (plainFn (keepNames p) fn) vs)
  /-- A function whose loans are kept (#811) runs its plain copy with the same result and finals. -/
  callK : ∀ w m, φ p n ≤ m → ∀ fn ∈ p.fns, keeps fn = true → ∀ vs,
    SX (loanedNames p) w (callFn (cx0 p o) n fn vs) (callFn (cx1 p o) m (plainFn (keepNames p) fn) vs)
  /-- A kept loan evaluates its arguments alike in both runs. -/
  cargsK : ∀ m, φ p n ≤ m → ∀ args,
    SX (loanedNames p) false (evalCallArgs (cx0 p o) n args) (evalCallArgs (cx1 p o) m args)
  callL : ∀ m, φ p n ≤ m → ∀ fn ∈ p.fns, keeps fn = false → ∀ vs, ∀ s0 s : St, s = { s0 with env := s.env } →
    SimAt (KCall s0.env s.env) RL s0 s (callFn (cx0 p o) n fn vs) (callFn (cx1 p o) m (loanFn (keepNames p) fn) vs)
  cargs : ∀ m, φ p n ≤ m → ∀ args,
    Sim (KX (loanedNames p) false) (fun vs c => c = chainV (pickVals args vs))
      (evalCallArgs (cx0 p o) n args) (evalExpr (cx1 p o) m (chainE (valueArgs args)))
  block : ∀ F ∈ p.fns, ∀ L, (L = none ∨ L = some (muts F)) → ∀ m, φ p n ≤ m → ∀ b, BOk p F b →
    SS p F L (execBlock (cx0 p o) n b) (execBlock (cx1 p o) m (rwB (keepNames p) L b))
  loop : ∀ F ∈ p.fns, ∀ L, (L = none ∨ L = some (muts F)) → ∀ m, φ p n ≤ m → ∀ c invs body, BOk p F body →
    SS p F L (execWhile (cx0 p o) n c invs body) (execWhile (cx1 p o) m c invs (rwB (keepNames p) L body))
  stmt : ∀ F ∈ p.fns, ∀ L, (L = none ∨ L = some (muts F)) → ∀ m, φ p n ≤ m → ∀ st, BOk p F [st] →
    SS p F L (execStmt (cx0 p o) n st) (execStmt (cx1 p o) m (rwS (keepNames p) L st))
  /-- A release call (`callRelease`) runs the plain copy of the release function. -/
  rel : ∀ w m, φ p n ≤ m → ∀ fn ∈ p.fns, fn.releases.isSome → ∀ vs,
    SX (loanedNames p) w (callRelease (cx0 p o) n fn vs) (callRelease (cx1 p o) m (plainFn (keepNames p) fn) vs)

theorem bad_fuel {x : M α} (h : x = throw .fuel) : Bad Good5 x := fun _ hg => by rw [h] at hg; exact hg

theorem n5_zero (p : Program) (o : Oracle) : N5 p o 0 where
  expr _ _ _ _ := Sim.ofBad (bad_fuel (by unfold evalExpr; rfl))
  args _ _ _ _ := Sim.ofBad (bad_fuel (by unfold evalArgs; rfl))
  fields _ _ _ _ := Sim.ofBad (bad_fuel (by unfold evalFields; rfl))
  call _ _ _ _ _ _ := Sim.ofBad (bad_fuel (by unfold callFn; rfl))
  callK _ _ _ _ _ _ _ := Sim.ofBad (bad_fuel (by unfold callFn; rfl))
  cargsK _ _ _ := Sim.ofBad (bad_fuel (by unfold evalCallArgs; rfl))
  callL _ _ _ _ _ _ s0 _ _ hg := (bad_fuel (by unfold callFn; rfl) s0 hg).elim
  cargs _ _ _ := Sim.ofBad (bad_fuel (by unfold evalCallArgs; rfl))
  block _ _ _ _ _ _ _ _ := Sim.ofBad (bad_fuel (by unfold execBlock; rfl))
  loop _ _ _ _ _ _ _ _ _ _ := Sim.ofBad (bad_fuel (by unfold execWhile; rfl))
  stmt _ _ _ _ _ _ _ _ := Sim.ofBad (bad_fuel (by unfold execStmt; rfl))
  rel _ _ _ _ _ _ _ := Sim.ofBad (bad_fuel (by rw [callRelease]))

theorem φ_succ (p : Program) (n : Nat) : φ p (n + 1) = φ p n + fuelC p := by
  unfold φ; rw [Nat.mul_succ]

theorem fuelC_pos (p : Program) : 16 ≤ fuelC p := by unfold fuelC; omega

/-! ## The function lookups of the two programs -/

/-- A function with no `mutable` parameter keeps none in its plain copy. -/
theorem keeps_of_noMut {fn : Fn} (h : fn.params.any (·.isMutable) = false) : keeps fn = false := by
  unfold keeps
  rw [List.any_eq_false] at h ⊢
  intro q hq hq'
  simp only [Bool.and_eq_true] at hq'
  exact absurd hq'.1 (by simpa using h q hq)

theorem plain_params_of {K : List String} {fn : Fn} (h : keeps fn = false) :
    (plainFn K fn).params = plainParams fn.params := by
  simp [plainFn, h]

theorem plain_noMut {K : List String} {fn : Fn} (h : fn.params.any (·.isMutable) = false) :
    (plainFn K fn).params.any (·.isMutable) = false := by
  rw [plain_params_of (keeps_of_noMut h)]; simp [plainParams]

theorem findFn_run (cx : Ctx) (f : String) (s : St) : (ExceptT.run (findFn cx f)).run s =
    ((match cx.prog.fns.find? (·.name == f) with
      | some fn => .ok fn
      | none => .error (.stuck s!"no function {f}")), s) := by
  unfold findFn; cases cx.prog.fns.find? (·.name == f) <;> rfl

theorem findFn_rel {p : Program} (hc : Clean p) {o : Oracle} {K : RelK} (f : String)
    (hG : ∀ m, ¬ K.G (.stuck m)) :
    Sim K (fun fn fn' => fn ∈ p.fns ∧ fn' = plainFn (keepNames p) fn) (findFn (cx0 p o) f) (findFn (cx1 p o) f) := by
  intro s0 s hS hg
  rw [findFn_run] at hg ⊢
  rw [findFn_run]
  dsimp only at hg ⊢
  cases h : p.fns.find? (·.name == f) with
  | none => rw [h] at hg; exact (hG _ hg).elim
  | some fn =>
      rcases find_plain p hc f with h' | h'
      · rw [h', h]
        exact ⟨⟨List.mem_of_find?_eq_some h, rfl⟩, hS⟩
      · rw [h] at h'; cases h'

theorem findFn_relL {p : Program} (hc : Clean p) {o : Oracle} {K : RelK} (f : String)
    (hG : ∀ m, ¬ K.G (.stuck m)) :
    Sim K (fun fn fn' => fn ∈ p.fns ∧ fn' = loanFn (keepNames p) fn) (findFn (cx0 p o) f) (findFn (cx1 p o) (lname f)) := by
  intro s0 s hS hg
  rw [findFn_run] at hg ⊢
  rw [findFn_run]
  dsimp only at hg ⊢
  rw [find_loan p hc f]
  cases h : p.fns.find? (·.name == f) with
  | none => rw [h] at hg; exact (hG _ hg).elim
  | some fn => exact ⟨⟨List.mem_of_find?_eq_some h, rfl⟩, hS⟩

theorem gateway_same (p : Program) (o : Oracle) (g : String) (vs : List Val) :
    gatewayStep (cx1 p o) g vs = gatewayStep (cx0 p o) g vs := rfl

/-! ## The expression cases -/

theorem sub_val (w : Bool) (v : Val) : sub w (.val v) = .val v := by cases w <;> rfl
theorem sub_prim (w : Bool) (op : Prim) (args : List Expr) : sub w (.prim op args) = .prim op (subs w args) := by
  cases w <;> rfl
theorem sub_record (w : Bool) (n : String) (fs : List (String × Expr)) :
    sub w (.record n fs) = .record n (subf w fs) := by cases w <;> rfl
theorem sub_field (w : Bool) (e : Expr) (f : String) : sub w (.field e f) = .field (sub w e) f := by cases w <;> rfl
theorem sub_inject (w : Bool) (t : String) (e : Expr) : sub w (.inject t e) = .inject t (sub w e) := by cases w <;> rfl
theorem sub_call (w : Bool) (f : String) (args : List Expr) : sub w (.call f args) = .call f (subs w args) := by
  cases w <;> rfl
theorem sub_callValue (w : Bool) (fe : Expr) (args : List Expr) (i : Bool) (c : FnPanics) :
    sub w (.callValue fe args i c) = .callValue (sub w fe) (subs w args) i c := by cases w <;> rfl
theorem sub_gateway (w : Bool) (g : String) (args : List Expr) : sub w (.gateway g args) = .gateway g (subs w args) := by
  cases w <;> rfl
theorem sub_opaque (w : Bool) (ty : Option Ty) (args : List Expr) (w' : String) (t : Bool) (o : Option String)
    (c : Bool) (sc : Int) (i cv : Bool) :
    sub w (.opaque ty args w' t o c sc i cv) = .opaque ty (subs w args) w' t o c sc i cv := by cases w <;> rfl
theorem subs_nil (w : Bool) : subs w [] = [] := by cases w <;> rfl
theorem subs_cons (w : Bool) (e : Expr) (es : List Expr) : subs w (e :: es) = sub w e :: subs w es := by
  cases w <;> rfl
theorem subf_nil (w : Bool) : subf w [] = [] := by cases w <;> rfl
theorem subf_cons (w : Bool) (f : String) (e : Expr) (fs : List (String × Expr)) :
    subf w ((f, e) :: fs) = (f, sub w e) :: subf w fs := by cases w <;> rfl

theorem gstuck {LN : List String} {w : Bool} : ∀ m, ¬ (KX LN w).G (.stuck m) := fun _ h => h

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

theorem sx_readResult (k : Nat) :
    SX (loanedNames p) true (readVar "result") (evalExpr (cx1 p o) (k + 2) (.field (.var "result") "#v")) := by
  rw [evalExpr]
  rw [evalExpr]
  intro s0 s ⟨hsame, henv⟩ hg
  obtain ⟨b0, v, hl, hv, hr⟩ := readVar_good hg
  obtain ⟨e0', e', rv, he, hrev, hnot, hcase⟩ := henv
  rcases hcase with ⟨he0, _⟩ | ⟨v', he0, rest, hrv⟩
  · rw [he0] at hl
    have : e0'.lookup "result" = none := lookup_none_iff.mpr hnot
    rw [this] at hl; cases hl
  · rw [he0] at hl
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
    subst hl
    simp only at hv
    cases hv
    rw [hr, run_bind_eq, readVar_run, he]
    simp only [List.lookup_cons, beq_self_eq_true]
    rw [hrv]
    simp only [List.lookup_cons, beq_self_eq_true]
    exact ⟨rfl, hsame, ⟨e0', e', _, he, hrev, hnot, .inr ⟨v, he0, rest, hrv⟩⟩⟩

/-- A call's result, matched. -/
theorem sx_callResult {w : Bool} (f : String) (x x' : Option Val × List Val) (hr : Rc x x') :
    SX (loanedNames p) w
      (match x.1 with
        | some v => pure v
        | none => stuck s!"{f} returns no value")
      (match x'.1 with
        | some v => pure v
        | none => stuck s!"{f} returns no value") := by
  simp only [Rc] at hr
  rw [hr]
  split
  · exact SX.pure' _
  · exact SX.stuck' _

theorem sx_expr_succ (w : Bool) (e : Expr) :
    SX (loanedNames p) w (evalExpr (cx0 p o) (n + 1) e) (evalExpr (cx1 p o) (m + 1) (sub w e)) := by
  have hm16 : 16 ≤ m := Nat.le_trans (Nat.le_trans (fuelC_pos p) (by unfold φ; exact Nat.le_mul_of_pos_right _ (by omega))) hm
  cases e with
  | val v =>
      rw [sub_val, evalExpr, evalExpr]
      split
      · exact SX.pure' _
      · exact SX.raise' _
  | var x =>
      by_cases hx : w = true ∧ x = "result"
      · obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [evalExpr]
        exact sx_readResult hc ih hm k
      · have hs : sub w (.var x) = .var x := by
          cases w
          · rfl
          · have : x ≠ "result" := fun h => hx ⟨rfl, h⟩
            simp [sub, substR, this]
        rw [hs, evalExpr, evalExpr]
        exact SX.readVar' x fun hw hxr => hx ⟨hw, hxr⟩
  | prim op args =>
      rw [sub_prim]
      have gen : ∀ op args, SX (loanedNames p) w (do evalPrim op (← evalArgs (cx0 p o) n args))
          (do evalPrim op (← evalArgs (cx1 p o) m (subs w args))) := fun op args =>
        SX.bind' (ih.args w m hm args) fun _ => SX.envFree (envFree_evalPrim _ _)
      cases op
      case and =>
        match args with
        | [] | [_] | _ :: _ :: _ :: _ =>
            rw [evalExpr, evalExpr] <;> first | exact gen _ _ | (intro _ _ h1 h2; cases w <;> cases h2; done) | (intro _ _ h1 h2; cases h1; done)
        | [a, b] =>
            rw [subs_cons, subs_cons, subs_nil, evalExpr, evalExpr]
            try dsimp only
            refine SX.bind' (ih.expr w m hm _) fun v => ?_
            split
            · exact SX.pure' _
            · exact ih.expr w m hm _
            · exact SX.stuck' _
      case or =>
        match args with
        | [] | [_] | _ :: _ :: _ :: _ =>
            rw [evalExpr, evalExpr] <;> first | exact gen _ _ | (intro _ _ h1 h2; cases w <;> cases h2; done) | (intro _ _ h1 h2; cases h1; done)
        | [a, b] =>
            rw [subs_cons, subs_cons, subs_nil, evalExpr, evalExpr]
            try dsimp only
            refine SX.bind' (ih.expr w m hm _) fun v => ?_
            split
            · exact SX.pure' _
            · exact ih.expr w m hm _
            · exact SX.stuck' _
      all_goals (rw [evalExpr, evalExpr] <;> first | exact gen _ _ | (intro _ _ h; cases h))
  | record name fs =>
      rw [sub_record, evalExpr, evalExpr]
      exact SX.bind' (ih.fields w m hm fs) fun _ => SX.pure' _
  | field r f =>
      rw [sub_field, evalExpr, evalExpr]
      refine SX.bind' (ih.expr w m hm r) fun v => ?_
      try dsimp only
      split
      · split
        · exact SX.pure' _
        · exact SX.stuck' _
      · exact SX.stuck' _
  | inject t q =>
      rw [sub_inject, evalExpr, evalExpr]
      exact SX.bind' (ih.expr w m hm q) fun _ => SX.pure' _
  | call f args =>
      rw [sub_call, evalExpr, evalExpr]
      refine Sim.bind' (findFn_rel hc f gstuck) fun fn fn' ⟨hmem, he⟩ => ?_
      subst he
      try dsimp only
      cases hm0 : fn.params.any (·.isMutable)
      · rw [plain_noMut hm0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        try rw [pure_bind]
        refine SX.bind' (ih.args w m hm args) fun vs => ?_
        exact Sim.bind' (ih.call w m hm fn hmem vs) fun x x' hr => sx_callResult hc ih hm f x x' hr
      · simp only [↓reduceIte]
        exact Sim.ofBad (Bad.bindL (bad_stuck _))
  | callValue fe args i c =>
      rw [sub_callValue, evalExpr, evalExpr]
      refine SX.bind' (ih.expr w m hm fe) fun v => ?_
      try dsimp only
      split
      · rename_i f env
        -- the rewritten program keeps the effect table (`deloan`), so both runs check alike
        have hfx : checkFx (cx1 p o) f i c = checkFx (cx0 p o) f i c := by
          unfold checkFx; rw [deloan_fxTable]
        rw [hfx]
        refine SX.bind' ?_ fun _ => ?_
        · unfold checkFx
          split
          · exact SX.pure' _
          · exact SX.stuck' _
        refine Sim.bind' (findFn_rel hc f gstuck) fun fn fn' ⟨hmem, he⟩ => ?_
        subst he
        refine SX.bind' (ih.args w m hm args) fun vs => ?_
        exact Sim.bind' (ih.call w m hm fn hmem _) fun x x' hr => sx_callResult hc ih hm f x x' hr
      · exact SX.stuck' _
  | gateway g args =>
      rw [sub_gateway, evalExpr, evalExpr]
      simp only [gateway_same]
      exact SX.bind' (ih.args w m hm args) fun _ => SX.envFree (envFree_gateway _ _ _)
  | «opaque» ty args w' t o c sc i cv => rw [sub_opaque, evalExpr_opaque, evalExpr_opaque]; exact SX.stuck' _

theorem sx_args_succ (w : Bool) (es : List Expr) :
    SX (loanedNames p) w (evalArgs (cx0 p o) (n + 1) es) (evalArgs (cx1 p o) (m + 1) (subs w es)) := by
  cases es with
  | nil => rw [subs_nil, evalArgs, evalArgs] <;> first | exact SX.pure' _ | exact Nat.succ_ne_zero _
  | cons a as =>
      rw [subs_cons, evalArgs, evalArgs]
      exact SX.bind' (ih.expr w m hm a) fun _ => SX.bind' (ih.args w m hm as) fun _ => SX.pure' _

theorem sx_fields_succ (w : Bool) (fs : List (String × Expr)) :
    SX (loanedNames p) w (evalFields (cx0 p o) (n + 1) fs) (evalFields (cx1 p o) (m + 1) (subf w fs)) := by
  cases fs with
  | nil => rw [subf_nil, evalFields, evalFields] <;> first | exact SX.pure' _ | exact Nat.succ_ne_zero _
  | cons q fs =>
      obtain ⟨f, e⟩ := q
      rw [subf_cons, evalFields, evalFields]
      exact SX.bind' (ih.expr w m hm e) fun _ => SX.bind' (ih.fields w m hm fs) fun _ => SX.pure' _

end succ

end Deloan
end Core
