/-
Featherweight Brava — T1 for expressions: an expression `Check` types is never stuck.

`ExprOK1 cx n`: in a frame where `Check`'s live bindings hold values of their types, with valid
positions and live handles (`EInv1`), evaluating a typed expression with fuel `n` returns a
value of its static type's shape (`WT`), valid for its positions (`ValTy`), and leaves the owner
table as it was (up to order); or it panics, faults or runs out of fuel. It is never stuck and
never ends in `return`, `exit` or `next`. Calls are taken from `CallOK1` (the function-level
induction supplies it).
-/
import Featherweight.T1Prim

namespace Core

open Core.Proof

/-! ## The setting -/

/-- What an expression's evaluation may rely on. -/
structure EInv1 (p : Program) (Γ : Env) (s : St) : Prop where
  live : ∀ x vi, Γ.lookup x = some vi → vi.dead = false → ∃ b v, s.env.lookup x = some b ∧ b.val = some v
  wt : ∀ x vi b v, Γ.lookup x = some vi → vi.dead = false → s.env.lookup x = some b → b.val = some v →
    WT p vi.ty v
  valty : ∀ x vi b v, Γ.lookup x = some vi → vi.dead = false → s.env.lookup x = some b → b.val = some v →
    ValTy s.env vi.ty v
  hlive : ∀ x vi b v, Γ.lookup x = some vi → vi.dead = false → s.env.lookup x = some b →
    b.val = some v → ∀ i ∈ v.handles, i ∈ s.live
  own : OwnInv s

/-- An abrupt completion an expression may have: a panic, a foreign fault, or running out of
fuel. Never stuck, never a stray `return`, `exit` or `next`. -/
def ESig : Signal → Prop
  | .panic _ | .fatal | .fuel => True
  | _ => False

/-- The handles a value holds (none for no value). -/
def handleOf : Option Val → List HandleId
  | some v => v.handles
  | none => []

/-- After an expression: a value of the static type's shape, valid for its positions, and a live
handle if it is one; the owner table unchanged up to order. -/
def EPost1 (p : Program) (s0 : St) (T : Ty) : Except Signal Val × St → Prop
  | (.ok v, s') => WT p T v ∧ ValTy s0.env T v ∧ (∀ i ∈ v.handles, i ∈ s0.live) ∧ s'.live.Perm s0.live
  | (.error e, s') => ESig e ∧ (∀ q, e = .panic q → s'.live.Perm s0.live)

/-- What a typed argument's value satisfies, for every type `Check` gives the argument. -/
def ArgFacts (p : Program) (fc : FnCx) (Γ : Env) (s0 : St) (a : Expr) (w : Val) : Prop :=
  (∀ ap Ta, TypedAt fc Γ ap a Ta → WT p Ta w ∧ ValTy s0.env Ta w) ∧
  (∀ x, a = .var x → ∃ b, s0.env.lookup x = some b ∧ b.val = some w) ∧
  (∀ i ∈ w.handles, i ∈ s0.live)

def APost1 (p : Program) (fc : FnCx) (Γ : Env) (s0 : St) (args : List Expr) :
    Except Signal (List Val) × St → Prop
  | (.ok vs, s') => All2 (ArgFacts p fc Γ s0) args vs ∧ s'.live.Perm s0.live
  | (.error e, s') => ESig e ∧ (∀ q, e = .panic q → s'.live.Perm s0.live)

def FPost1 (p : Program) (fc : FnCx) (Γ : Env) (s0 : St) (fs : List (String × Expr)) :
    Except Signal (List (String × Val)) × St → Prop
  | (.ok fvs, s') => All2 (fun (fe : String × Expr) (fv : String × Val) => fe.1 = fv.1 ∧
      (∀ ap Ta, TypedAt fc Γ ap fe.2 Ta → WT p Ta fv.2 ∧ ValTy s0.env Ta fv.2) ∧
      ∀ i ∈ fv.2.handles, i ∈ s0.live) fs fvs ∧ s'.live.Perm s0.live
  | (.error e, s') => ESig e ∧ (∀ q, e = .panic q → s'.live.Perm s0.live)

/-- A value lies within a list, as a position type says. -/
def PosIn (t : Ty) (v : Val) (ls : List Val) : Prop :=
  match t with
  | .position _ => ∃ m, v = .int m ∧ 1 ≤ m ∧ m ≤ ls.length
  | .opt (.position _) => v = .none ∨ ∃ m, v = .some (.int m) ∧ 1 ≤ m ∧ m ≤ ls.length
  | _ => True

/-- The arguments of a call are valid for the callee's position parameters: a position of a list
parameter lies within the list passed for it (R51). -/
def PosArgs (fn : Fn) (vs : List Val) : Prop :=
  ∀ (i : Nat) (q : Param) (l : String) (v : Val), fn.params[i]? = some q → q.ty.positionList? = some l →
    vs[i]? = some v → ∃ (j : Nat) (q' : Param) (ls : List Val), fn.params[j]? = some q' ∧ q'.name = l ∧
      vs[j]? = some (Val.list ls) ∧ PosIn q.ty v ls


/-- The handles lent to the parameters. -/
def lentH : List Param → List Val → List HandleId
  | q :: qs, v :: vs => (if q.lent then v.handles else []) ++ lentH qs vs
  | _, _ => []

theorem lentH_nil_of : ∀ {ps : List Param} {vs : List Val}, (∀ q ∈ ps, q.lent = false) → lentH ps vs = []
  | [], _, _ => by simp [lentH]
  | _ :: _, [], _ => by simp [lentH]
  | q :: qs, _ :: vs, h => by
      simp only [lentH, h q (.head _), Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact lentH_nil_of fun q' hq' => h q' (.tail _ hq')

/-- After a call: a result of the declared type (none when none is declared), its positions valid
for the arguments (for a callee without `mutable` parameters), final values of the `mutable`
parameters of their types, the result already bound to its type (`callFn` conforms it), and the
owner table changed by exactly what crossed the call: the handles lent to the callee's `mutable`
parameters (`lentH`) left the caller, the returned handle and the handles of the final values came
back (`v.handles ++ live' ~ v'.handles ++ live` of `TInvN.loanBack`, finding #811). On a panic the
lent handles are released by the unwind (`releaseUnwind`, R-00-MUTABLE-20) and the rest of the
table is as before. Without a lent parameter both sets are empty (`CPost1N`, `CPost1.toN`). -/
def CPost1 (p : Program) (fn : Fn) (vs : List Val) (s0 : St) :
    Except Signal (Option Val × List Val) × St → Prop
  | (.ok (res, finals), s') =>
      (match fn.result, res with
        | some t, some v => WT p t v
        | none, none => True
        | _, _ => False) ∧
      (∀ v, res = some v → fn.params.any (·.isMutable) = false → ResPos fn vs v) ∧
      All2 (fun (q : Param) w => WT p q.ty w ∧ (q.lent = true → Conformed q.ty w)) (fn.params.filter (·.isMutable)) finals ∧
      (∀ t v, fn.result = some t → res = some v → Conformed t v) ∧
      (lentH fn.params vs ++ s'.live).Perm (handleOf res ++ finals.flatMap Val.handles ++ s0.live)
  | (.error e, s') => ESig e ∧ (∀ q, e = .panic q → (lentH fn.params vs ++ s'.live).Perm s0.live)

/-- `CPost1` of a call with no lent parameter: the owner table grown by the returned handle only. -/
def CPost1N (p : Program) (fn : Fn) (vs : List Val) (s0 : St) :
    Except Signal (Option Val × List Val) × St → Prop
  | (.ok (res, finals), s') =>
      (match fn.result, res with
        | some t, some v => WT p t v
        | none, none => True
        | _, _ => False) ∧
      (∀ v, res = some v → fn.params.any (·.isMutable) = false → ResPos fn vs v) ∧
      All2 (fun (q : Param) w => WT p q.ty w ∧ (q.lent = true → Conformed q.ty w)) (fn.params.filter (·.isMutable)) finals ∧
      (∀ t v, fn.result = some t → res = some v → Conformed t v) ∧
      s'.live.Perm (handleOf res ++ s0.live)
  | (.error e, s') => ESig e ∧ (∀ q, e = .panic q → s'.live.Perm s0.live)

theorem finals_handles_nil {p : Program} : ∀ {qs : List Param} {ws : List Val},
    All2 (fun (q : Param) w => WT p q.ty w ∧ (q.lent = true → Conformed q.ty w)) qs ws →
    (∀ q ∈ qs, q.ty.hasHandle = false) →
    ws.flatMap Val.handles = []
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hn => by
      rw [List.flatMap_cons, WT.handles_nil h.1 (hn _ (.head _)), List.nil_append]
      exact finals_handles_nil hs fun q hq => hn q (.tail _ hq)

theorem noLent_of {fn : Fn} (hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false) :
    ∀ q ∈ fn.params, q.lent = false := fun q hq => by
  unfold Param.lent; cases hm : q.isMutable
  · rfl
  · simp [hmh q hq hm]

theorem CPost1.toN {p : Program} {fn : Fn} {vs : List Val} {s0 : St} {r : Except Signal (Option Val × List Val) × St}
    (hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false) (h : CPost1 p fn vs s0 r) :
    CPost1N p fn vs s0 r := by
  have hl := lentH_nil_of (vs := vs) (noLent_of hmh)
  obtain ⟨r, s'⟩ := r
  cases r with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h1, h2, h3, h4, ?_⟩
      have hf := finals_handles_nil h3 fun q hq => hmh q (List.mem_filter.mp hq).1 (by simpa using (List.mem_filter.mp hq).2)
      rw [hl, hf] at h5; simpa using h5
  | error e => exact ⟨h.1, fun q hq => by have := h.2 q hq; rw [hl] at this; simpa using this⟩

theorem CPost1N.toL {p : Program} {fn : Fn} {vs : List Val} {s0 : St} {r : Except Signal (Option Val × List Val) × St}
    (hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false) (h : CPost1N p fn vs s0 r) :
    CPost1 p fn vs s0 r := by
  have hl := lentH_nil_of (vs := vs) (noLent_of hmh)
  obtain ⟨r, s'⟩ := r
  cases r with
  | ok rf =>
      obtain ⟨res, finals⟩ := rf
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      refine ⟨h1, h2, h3, h4, ?_⟩
      have hf := finals_handles_nil h3 fun q hq => hmh q (List.mem_filter.mp hq).1 (by simpa using (List.mem_filter.mp hq).2)
      rw [hl, hf]; simpa using h5
  | error e => exact ⟨h.1, fun q hq => by rw [hl]; simpa using h.2 q hq⟩

/-- Calls of fuel `n` are never stuck, for a function of the program and arguments of its
parameters' shapes and valid positions, the caller's live set the lent handles and `L`, the
arguments not lent holding handles of `L` and the lent ones conformed (#811). -/
def CallOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fn : Fn) (vs : List Val) (s : St) (L : List HandleId),
    cx.prog.fns.find? (·.name == fn.name) = some fn → fn.releases = none → fn.params.length = vs.length →
    All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params vs → PosArgs fn vs →
    (lentH fn.params vs ++ L).Perm s.live →
    (∀ q v, (q, v) ∈ fn.params.zip vs → q.lent = false → ∀ i ∈ v.handles, i ∈ L) →
    (∀ q v, (q, v) ∈ fn.params.zip vs → q.lent = true → Conformed q.ty v) → OwnInv s →
    CPost1 cx.prog fn vs s ((ExceptT.run (callFn cx n fn vs)).run s)

/-- A call whose `mutable` parameters carry no handle lends no handle. -/
theorem CallOK1.nH {cx : Ctx} {n : Nat} (h : CallOK1 cx n) (fn : Fn) (vs : List Val) (s : St)
    (h1 : cx.prog.fns.find? (·.name == fn.name) = some fn) (h2 : fn.releases = none)
    (h3 : fn.params.length = vs.length) (h4 : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params vs)
    (h5 : PosArgs fn vs) (h6 : ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s.live) (h7 : OwnInv s)
    (hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false) :
    CPost1N cx.prog fn vs s ((ExceptT.run (callFn cx n fn vs)).run s) :=
  (h fn vs s s.live h1 h2 h3 h4 h5 (by rw [lentH_nil_of (noLent_of hmh)]; exact .refl _)
    (fun _ v hm _ i hi => h6 v (List.of_mem_zip hm).2 i hi)
    (fun q _ hm hl => by rw [noLent_of hmh q (List.of_mem_zip hm).1] at hl; cases hl) h7).toN hmh

/-- A call of a function with no `mutable` parameter (an expression call, R-00-MUTABLE-9) lends
nothing: its owner table grows by the returned handle only. -/
theorem CallOK1.n {cx : Ctx} {n : Nat} (h : CallOK1 cx n) (fn : Fn) (vs : List Val) (s : St)
    (h1 : cx.prog.fns.find? (·.name == fn.name) = some fn) (h2 : fn.releases = none)
    (h3 : fn.params.length = vs.length) (h4 : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params vs)
    (h5 : PosArgs fn vs) (h6 : ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s.live) (h7 : OwnInv s)
    (hnm : fn.params.any (·.isMutable) = false) :
    CPost1N cx.prog fn vs s ((ExceptT.run (callFn cx n fn vs)).run s) :=
  h.nH fn vs s h1 h2 h3 h4 h5 h6 h7 fun q hq hm => by
    have := List.any_eq_true.mpr ⟨q, hq, hm⟩; rw [hnm] at this; cases this

/-- Expressions of fuel `n` are never stuck (T1 for expressions). -/
def ExprOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (e : Expr) (T : Ty) (ap : Bool),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → TypedAt fc Γ ap e T →
    EPost1 cx.prog s T ((ExceptT.run (evalExpr cx n e)).run s)

def ArgsOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (args : List Expr),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → (∀ a ∈ args, ∃ ap Ta, TypedAt fc Γ ap a Ta) →
    APost1 cx.prog fc Γ s args ((ExceptT.run (evalArgs cx n args)).run s)

def FieldsOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (fs : List (String × Expr)),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → (∀ p ∈ fs, ∃ ap Ta, TypedAt fc Γ ap p.2 Ta) →
    FPost1 cx.prog fc Γ s fs ((ExceptT.run (evalFields cx n fs)).run s)

/-! ## The invariant moves along a run that keeps the frame -/

theorem EInv1.step {p : Program} {Γ : Env} {s s' : St} (h : EInv1 p Γ s) (he : s'.env = s.env)
    (hl : s'.live.Perm s.live) (ho : OwnInv s') : EInv1 p Γ s' where
  live x vi hx hd := he ▸ h.live x vi hx hd
  wt x vi b v hx hd hb hv := h.wt x vi b v hx hd (he ▸ hb) hv
  valty x vi b v hx hd hb hv := he ▸ h.valty x vi b v hx hd (he ▸ hb) hv
  hlive x vi b v hx hd hb hv i hi := hl.mem_iff.mpr (h.hlive x vi b v hx hd (he ▸ hb) hv i hi)
  own := ho

/-- The frame after any computation that keeps it, and the owner table. -/
theorem run_env_own {x : M α} (hx : EnvPres x) (ho : OwnP x) {s s' : St} {r : Except Signal α}
    (hs : OwnInv s) (h : (ExceptT.run x).run s = (r, s')) : s'.env = s.env ∧ OwnInv s' := by
  have e1 := hx s
  have e2 := ho s hs
  rw [h] at e1 e2
  refine ⟨e1, ?_⟩
  cases r <;> exact e2

/-! ## No handle outside argument position -/

theorem NumKind.ty_noHandle (k : NumKind) : k.ty.hasHandle = false := by cases k <;> rfl

theorem instTy_noHandle {sub : List (String × String)} : ∀ {t t' : Ty}, t.hasHandle = false →
    instTy sub t = some t' → t'.hasHandle = false
  | .position q, t', _, h => by
      simp only [instTy, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
  | .opt t, t', ht, h => by
      simp only [instTy] at h
      cases h1 : instTy sub t with
      | none => rw [h1] at h; cases h
      | some u =>
          rw [h1] at h; cases h
          simpa [Ty.hasHandle] using instTy_noHandle (t := t) (by simpa [Ty.hasHandle] using ht) h1
  | .range .., t', ht, h | .integral, t', ht, h | .decimal .., t', ht, h | .float .., t', ht, h
  | .boolean, t', ht, h | .enum .., t', ht, h | .record .., t', ht, h
  | .union .., t', ht, h | .list _, t', ht, h | .set _, t', ht, h | .map .., t', ht, h
  | .fn .., t', ht, h | .iter _, t', ht, h | .handle _, t', ht, h | .opaque .., t', ht, h | .enumSub .., t', ht, h | .named .., t', ht, h => by
      simp only [instTy, Option.some.injEq] at h; subst h; exact ht

theorem resultTy_noHandle {sub : List (String × String)} {t : Ty} (ht : t.hasHandle = false) :
    (resultTy sub t).hasHandle = false := by
  unfold resultTy
  split
  · exact instTy_noHandle ht ‹_›
  · split <;> rfl

theorem noHandle_ok {t : Ty} {what : String} {u : Unit} (h : noHandle t what = .ok u) : t.hasHandle = false := by
  unfold noHandle at h
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  · exact Bool.eq_false_iff.mpr ‹_›

set_option hygiene false in
macro "nhclose" : tactic => `(tactic| first
  | rfl
  | exact NumKind.ty_noHandle _
  | (have := infer_noHandle fc Γ _ _ ‹infer fc Γ false _ = .ok _›; simp_all [Ty.hasHandle])
  | (simp_all [Ty.hasHandle]; done))

set_option maxHeartbeats 4000000 in
mutual
/-- **No handle outside argument position**: an expression `Check` infers outside an argument
has a type that carries no handle. -/
theorem infer_noHandle (fc : FnCx) (Γ : Env) :
    ∀ (e : Expr) (T : Ty), infer fc Γ false e = .ok T → T.hasHandle = false
  | e, T, hinf => by
    cases e with
    | val v =>
        cases v <;> simp only [infer, fail_eq_ok, except_pure_eq_ok] at hinf <;>
          (try split at hinf) <;> (try simp only [fail_eq_ok, except_pure_eq_ok] at hinf) <;> subst hinf <;> rfl
    | var x =>
        simp only [infer, except_bind_eq_ok] at hinf
        obtain ⟨vi, _, hinf⟩ := hinf
        split at hinf
        · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hinf
        · rename_i hh
          simp only [except_pure_eq_ok] at hinf
          subst hinf
          simpa using hh
    | prim op args =>
        unfold infer at hinf
        split at hinf
        all_goals (try dsimp only at hinf)
        all_goals (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false,
          exists_false] at hinf)
        all_goals decomp
        all_goals (try subst hinf)
        all_goals nhclose
    | record name fs =>
        simp only [infer, except_bind_eq_ok, except_pure_eq_ok] at hinf
        obtain ⟨fts, hfs, rfl⟩ := hinf
        exact inferFields_noHandle fc Γ fs fts hfs
    | field r f =>
        simp only [infer, except_bind_eq_ok] at hinf
        obtain ⟨tr, hr, hinf⟩ := hinf
        split at hinf
        · rename_i nm fts
          split at hinf
          · rename_i t ht
            split at hinf
            · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] at hinf
            · rename_i hh
              simp only [except_pure_eq_ok] at hinf; subst hinf
              simpa using hh
          · simp at hinf
        · -- a field of a recursive group's member (#897)
          split at hinf
          · split at hinf
            · split at hinf
              · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] at hinf
              · rename_i hh
                simp only [except_pure_eq_ok] at hinf; subst hinf
                simpa using hh
            · simp at hinf
          · simp at hinf
        · simp at hinf
    | inject tag p => simp [infer] at hinf
    | call f args =>
        simp only [infer, except_bind_eq_ok] at hinf
        obtain ⟨fn, _, hinf⟩ := hinf
        split at hinf
        · simp at hinf
        · simp only [except_bind_eq_ok] at hinf
          obtain ⟨_, _, _, _, hinf⟩ := hinf
          split at hinf
          · rename_i t _
            simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
            obtain ⟨u, hnh, rfl⟩ := hinf
            exact resultTy_noHandle (noHandle_ok hnh)
          · simp at hinf
    | callValue fe args i c =>
        simp only [infer, except_bind_eq_ok] at hinf
        obtain ⟨tf, _, hinf⟩ := hinf
        split at hinf
        · split at hinf
          · simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
            obtain ⟨_, _, u, hnh, rfl⟩ := hinf
            exact noHandle_ok hnh
          · simp at hinf
        · simp at hinf
    | gateway g args =>
        simp only [infer, except_bind_eq_ok, except_pure_eq_ok] at hinf
        obtain ⟨gw, _, _, _, u, hnh, rfl⟩ := hinf
        exact noHandle_ok hnh
    | «opaque» ty args w t o c sc i cv => simp [infer, fail, throw, throwThe, MonadExceptOf.throw] at hinf

theorem inferFields_noHandle (fc : FnCx) (Γ : Env) :
    ∀ (fs : List (String × Expr)) (fts : List (String × Ty)), inferFields fc Γ fs = .ok fts →
      fieldsHaveHandle fts = false
  | [], fts, h => by simp only [inferFields, except_pure_eq_ok] at h; subst h; rfl
  | (f, e) :: fs, fts, h => by
      simp only [inferFields, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨t, ht, rest, hr, rfl⟩ := h
      simp only [fieldsHaveHandle, Bool.or_eq_false_iff]
      exact ⟨infer_noHandle fc Γ e t ht, inferFields_noHandle fc Γ fs rest hr⟩
end

/-! ## Calls: from the caller's view of the parameters to the callee's -/

/-- What the whole program gives every expression (T1): the trust premise, and facts `Check`
established once. -/
structure GlobalOK1 (cx : Ctx) : Prop where
  oracle : OracleTyped cx
  gwFree : ∀ g gw, cx.prog.gateways.find? (·.name == g) = some gw → gw.result.hasPosition = false
  fnNodup : ∀ f fn, cx.prog.fns.find? (·.name == f) = some fn → (fn.params.map (·.name)).Nodup
  fnResult : ∀ f fn t, cx.prog.fns.find? (·.name == f) = some fn → fn.result = some t → t.positionOk = true
  fnChecked : ∀ fn ∈ cx.prog.fns, fn.releases = none → checkFn cx.prog fn = .ok ()
  /-- Every declared `release` function passed `checkReleaseFn` (`RelChecked`). -/
  relChecked : ∀ fn ∈ cx.prog.fns, fn.releases.isSome → checkReleaseFn cx.prog fn = .ok ()
  /-- Every function's result type has its records released by their own `release`. -/
  relRes : ∀ fn ∈ cx.prog.fns, ∀ t, fn.result = some t → relTyOk cx.prog t = true
  /-- A `release` function has no result. -/
  relNoRes : ∀ fn ∈ cx.prog.fns, fn.releases.isSome → fn.result = none
  /-- A lent parameter's records release themselves (`checkFnAny`, #811). -/
  relLent : ∀ fn ∈ cx.prog.fns, ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = true →
    relTyOk cx.prog q.ty = true

/-- A function with a result is not a `release` function: only a release invokes one. -/
theorem GlobalOK1.noRel_of {cx : Ctx} (G : GlobalOK1 cx) {fn : Fn} (hm : fn ∈ cx.prog.fns) {t : Ty}
    (ht : fn.result = some t) : fn.releases = none := by
  cases hr : fn.releases with
  | none => rfl
  | some r => have := G.relNoRes fn hm (by simp [hr]); rw [this] at ht; cases ht

theorem wt_of_instTy {p : Program} {sub : List (String × String)} :
    ∀ {t t' : Ty} {v : Val}, instTy sub t = some t' → WT p t' v → WT p t v
  | .position q, t', v, h, hw => by
      simp only [instTy, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      cases hw; exact .position
  | .opt t, t', v, h, hw => by
      simp only [instTy] at h
      cases h1 : instTy sub t with
      | none => rw [h1] at h; cases h
      | some u =>
          rw [h1] at h; cases h
          cases hw with
          | none => exact .none _
          | some hw => exact .some (wt_of_instTy h1 hw)
  | .range .., t', v, h, hw | .integral, t', v, h, hw | .decimal .., t', v, h, hw | .float .., t', v, h, hw
  | .boolean, t', v, h, hw | .enum .., t', v, h, hw | .record .., t', v, h, hw
  | .union .., t', v, h, hw | .list _, t', v, h, hw | .set _, t', v, h, hw | .map .., t', v, h, hw
  | .fn .., t', v, h, hw | .iter _, t', v, h, hw | .handle _, t', v, h, hw | .opaque .., t', v, h, hw | .enumSub .., t', v, h, hw | .named .., t', v, h, hw => by
      simp only [instTy, Option.some.injEq] at h; subst h; exact hw

theorem wt_to_instTy {p : Program} {sub : List (String × String)} :
    ∀ {t t' : Ty} {v : Val}, instTy sub t = some t' → WT p t v → WT p t' v
  | .position q, t', v, h, hw => by
      simp only [instTy, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      cases hw; exact .position
  | .opt t, t', v, h, hw => by
      simp only [instTy] at h
      cases h1 : instTy sub t with
      | none => rw [h1] at h; cases h
      | some u =>
          rw [h1] at h; cases h
          cases hw with
          | none => exact .none _
          | some hw => exact .some (wt_to_instTy h1 hw)
  | .range .., t', v, h, hw | .integral, t', v, h, hw | .decimal .., t', v, h, hw | .float .., t', v, h, hw
  | .boolean, t', v, h, hw | .enum .., t', v, h, hw | .record .., t', v, h, hw
  | .union .., t', v, h, hw | .list _, t', v, h, hw | .set _, t', v, h, hw | .map .., t', v, h, hw
  | .fn .., t', v, h, hw | .iter _, t', v, h, hw | .handle _, t', v, h, hw | .opaque .., t', v, h, hw | .enumSub .., t', v, h, hw | .named .., t', v, h, hw => by
      simp only [instTy, Option.some.injEq] at h; subst h; exact hw

/-- A position result of a list not passed as a variable widens to an integer. -/
theorem wt_resultTy {p : Program} {sub : List (String × String)} {t : Ty} {v : Val} (hok : t.positionOk = true)
    (hw : WT p t v) : WT p (resultTy sub t) v := by
  unfold resultTy
  split
  · exact wt_to_instTy ‹_› hw
  · rename_i hnone
    by_cases hp : ∃ xs, t = .position xs ∨ t = .opt (.position xs)
    · obtain ⟨xs, rfl | rfl⟩ := hp
      · cases hw; exact .integral _
      · cases hw with
        | none => exact .none _
        | some hw => cases hw; exact .some (.integral _)
    · have hf : t.hasPosition = false := by
        unfold Ty.positionOk at hok
        split at hok
        · exact absurd ⟨_, .inl rfl⟩ hp
        · exact absurd ⟨_, .inr rfl⟩ hp
        · simpa using hok
      rw [instTy_free sub t hf] at hnone; cases hnone

/-- A call's result is valid for the caller's view of its type (`call_valTy` with shapes). -/
theorem call_valTy1 {p : Program} {fn : Fn} {args : List Expr} {vs : List Val} {env : List (String × Binding)}
    {t : Ty} {v : Val} (hnd : (fn.params.map (·.name)).Nodup) (hres : fn.result = some t)
    (hok : t.positionOk = true)
    (hvar : All2 (fun a w => ∀ x, a = .var x → ∃ b, env.lookup x = some b ∧ b.val = some w) args vs)
    (hrp : ResPos fn vs v) (hw : WT p t v) : ValTy env (resultTy (argSubst fn args) t) v := by
  have key : ∀ q y, (argSubst fn args).lookup q = some y → ∀ m,
      (fn.result = some (.position q) ∨ fn.result = some (.opt (.position q))) →
      (v = .int m ∨ v = .some (.int m)) → ValTy env (.position y) (.int m) := by
    intro q y hl m hr hvm
    obtain ⟨j, p', hpj, hpn', haj⟩ := argSubst_lookup hl
    rcases hrp q hr ⟨p', List.mem_of_getElem? hpj, hpn'⟩ with ⟨rfl, _⟩ | ⟨i, p, ls, m', hpi, hpn, hvi, hv, h1, h2⟩
    · simp at hvm
    · have hm : m' = m := by rcases hv with rfl | rfl <;> rcases hvm with h | h <;> simp_all
      subst hm
      have := nodup_index hnd hpi hpj (hpn.trans hpn'.symm)
      subst this
      obtain ⟨b, hb, hbv⟩ := (All2.getElem? hvar haj hvi) y rfl
      exact .pos hb hbv h1 h2
  unfold resultTy
  by_cases hp : ∃ q, t = .position q ∨ t = .opt (.position q)
  · obtain ⟨q, rfl | rfl⟩ := hp
    · simp only [instTy]
      cases hl : (argSubst fn args).lookup q with
      | none => exact .free rfl
      | some y =>
          cases hw with
          | position => exact key q y hl _ (.inl hres) (.inl rfl)
    · simp only [instTy]
      cases hl : (argSubst fn args).lookup q with
      | none => exact .free rfl
      | some y =>
          cases hw with
          | none => exact .none _
          | some hw =>
              cases hw with
              | position => exact .some (key q y hl _ (.inr hres) (.inr rfl))
  · have hf : t.hasPosition = false := by
      unfold Ty.positionOk at hok
      split at hok
      · exact absurd ⟨_, .inl rfl⟩ hp
      · exact absurd ⟨_, .inr rfl⟩ hp
      · simpa using hok
    rw [instTy_free _ t hf]
    exact .free hf

theorem checkArgs_all2 {fc : FnCx} {Γ : Env} : ∀ {args : List Expr} {ts : List Ty},
    checkArgs fc Γ args ts = .ok () → All2 (fun a t => check fc Γ true a t = .ok ()) args ts
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [checkArgs] at h
  | _ :: _, [], h => by simp [checkArgs] at h
  | a :: as, t :: ts, h => by
      simp only [checkArgs, except_bind_eq_ok] at h
      obtain ⟨_, hc, hr⟩ := h
      exact .cons hc (checkArgs_all2 hr)

theorem mapM_except_getElem? {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β} {i : Nat} {a : α}, l.mapM f = .ok r → l[i]? = some a →
      ∃ b, f a = .ok b ∧ r[i]? = some b
  | [], _, _, _, _, h => by simp at h
  | x :: l, r, i, a, h, hi => by
      simp only [List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨b, hb, bs, hbs, rfl⟩ := h
      cases i with
      | zero => simp at hi; subst hi; exact ⟨b, hb, rfl⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact mapM_except_getElem? hbs hi

theorem paramTys_getElem? {fn : Fn} {sub : List (String × String)} {pts : List Ty} {i : Nat} {q : Param}
    (h : paramTys fn sub = .ok pts) (hq : fn.params[i]? = some q) :
    ∃ t, instTy sub q.ty = some t ∧ pts[i]? = some t := by
  unfold paramTys at h
  obtain ⟨b, hb, hr⟩ := mapM_except_getElem? h hq
  split at hb
  · rename_i t ht; simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb; exact ⟨_, ht, hr⟩
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at hb

theorem paramTys_length' {fn : Fn} {sub : List (String × String)} {pts : List Ty}
    (h : paramTys fn sub = .ok pts) : pts.length = fn.params.length := by
  unfold paramTys at h
  exact mapM_ok_length h

theorem positionList_cases {t : Ty} {l : String} (h : t.positionList? = some l) :
    t = .position l ∨ t = .opt (.position l) := by
  unfold Ty.positionList? at h
  split at h <;> simp_all

theorem argSubst_lookup_aux' {q y : String} : ∀ (ps : List Param) (args : List Expr),
    ((ps.zip args).filterMap fun (p, a) => match p.ty, a with
      | .list _, .var y => some (p.name, y)
      | _, _ => none).lookup q = some y →
    ∃ (j : Nat) (p : Param) (e : Ty), ps[j]? = some p ∧ p.name = q ∧ p.ty = .list e ∧
      args[j]? = some (Expr.var y)
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, a :: as, h => by
      simp only [List.zip_cons_cons, List.filterMap_cons] at h
      split at h
      · obtain ⟨j, p', e, h1, h2, h3, h4⟩ := argSubst_lookup_aux' ps as h
        exact ⟨j + 1, p', e, by simpa using h1, h2, h3, by simpa using h4⟩
      · rename_i b hb
        obtain ⟨k, w⟩ := b
        simp only [List.lookup_cons] at h
        split at h
        · rename_i heq
          cases h
          split at hb
          · rename_i e _ hpt
            simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact ⟨0, p, e, rfl, (beq_iff_eq.mp heq).symm, hpt, by simp_all⟩
          · cases hb
        · obtain ⟨j, p', e, h1, h2, h3, h4⟩ := argSubst_lookup_aux' ps as h
          exact ⟨j + 1, p', e, by simpa using h1, h2, h3, by simpa using h4⟩

/-- **The arguments of a typed call are valid for the callee's position parameters.** -/
theorem posArgs_of {p : Program} {fc : FnCx} {Γ : Env} {s0 : St} {fn : Fn} {args : List Expr}
    {vs : List Val} {pts : List Ty} (hpt : paramTys fn (argSubst fn args) = .ok pts)
    (hca : checkArgs fc Γ args pts = .ok ()) (hA : All2 (ArgFacts p fc Γ s0) args vs) : PosArgs fn vs := by
  intro i q l v hq hl hv
  obtain ⟨ti, hti, hpi⟩ := paramTys_getElem? hpt hq
  have hall := checkArgs_all2 hca
  have hlen1 : args.length = pts.length := hall.length'
  have hlen2 : args.length = vs.length := hA.length'
  have hi : i < args.length := by
    have := (List.getElem?_eq_some_iff.mp hv).1; omega
  obtain ⟨ai, hai⟩ : ∃ ai, args[i]? = some ai := ⟨_, List.getElem?_eq_getElem hi⟩
  have hck : check fc Γ true ai ti = .ok () :=
    All2.getElem? (R := fun a t => check fc Γ true a t = .ok ()) hall hai hpi
  have hvt : ValTy s0.env ti v := ((All2.getElem? hA hai hv).1 true ti (.inr hck)).2
  -- the list parameter and the variable passed for it
  have key : ∀ y, (argSubst fn args).lookup l = some y →
      ∃ (j : Nat) (q' : Param) (vj : Val) (b : Binding), fn.params[j]? = some q' ∧ q'.name = l ∧ vs[j]? = some vj ∧
        s0.env.lookup y = some b ∧ b.val = some vj ∧ ∃ ls, vj = .list ls := by
    intro y hly
    obtain ⟨j, q', e, hqj, hqn, hqt, haj⟩ := argSubst_lookup_aux' fn.params args hly
    have hj : j < vs.length := by have := (List.getElem?_eq_some_iff.mp haj).1; omega
    obtain ⟨vj, hvj⟩ : ∃ vj, vs[j]? = some vj := ⟨_, List.getElem?_eq_getElem hj⟩
    have hfa := All2.getElem? hA haj hvj
    obtain ⟨b, hb, hbv⟩ := hfa.2.1 y rfl
    obtain ⟨tj, htj, hpj⟩ := paramTys_getElem? hpt hqj
    rw [hqt] at htj
    simp only [instTy, Option.some.injEq] at htj
    subst htj
    have hck' : check fc Γ true (.var y) (.list e) = .ok () :=
      All2.getElem? (R := fun a t => check fc Γ true a t = .ok ()) hall haj hpj
    obtain ⟨ls, hls, _⟩ := (hfa.1 true _ (.inr hck')).1.list_inv
    exact ⟨j, q', vj, b, hqj, hqn, hvj, hb, hbv, ls, hls⟩
  rcases positionList_cases hl with hqt | hqt
  · rw [hqt] at hti
    simp only [instTy, Option.map_eq_some_iff] at hti
    obtain ⟨y, hly, rfl⟩ := hti
    obtain ⟨m, rfl, b', ys, hb', hv', h1, h2⟩ := hvt.position_inv
    obtain ⟨j, q', vj, b, hqj, hqn, hvj, hb, hbv, ls, rfl⟩ := key y hly
    rw [hb] at hb'; cases hb'; rw [hbv] at hv'; cases hv'
    refine ⟨j, q', ys, hqj, hqn, hvj, ?_⟩
    rw [hqt]; exact ⟨m, rfl, h1, h2⟩
  · rw [hqt] at hti
    simp only [instTy] at hti
    cases hl' : (argSubst fn args).lookup l with
    | none => simp [hl'] at hti
    | some y =>
        simp only [hl', Option.map_some, Option.some.injEq] at hti
        have hti' : ti = .opt (.position y) := by
          simp [Functor.map, Option.map] at hti; exact hti.symm
        subst hti'
        obtain ⟨j, q', vj, b, hqj, hqn, hvj, hb, hbv, ls, rfl⟩ := key y hl'
        refine ⟨j, q', ls, hqj, hqn, hvj, ?_⟩
        rw [hqt]
        cases v with
        | none => exact .inl rfl
        | some w =>
            obtain ⟨m, rfl, b', ys, hb', hv', h1, h2⟩ := hvt.opt_inv.position_inv
            rw [hb] at hb'; cases hb'; rw [hbv] at hv'; cases hv'
            exact .inr ⟨m, rfl, h1, h2⟩
        | _ => cases hvt with | free h => simp [Ty.hasPosition] at h

end Core
