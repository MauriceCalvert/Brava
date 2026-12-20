
/-
Featherweight Brava — calls of a proven program raise no logic panic
(towards T7): `CallOK cx (n+1)` from the statement layer at fuel `n`.
-/
import Featherweight.StmtBlock
import Featherweight.CallDefs
import Featherweight.EntryAlts

namespace Core

open Core.Proof

section checks
variable {cx : Ctx} {m : Nat}

/-- The loop that checks `require`, as `invs_ok`, for any message. -/
theorem checks_okS (msg : String) (ho : OracleFits cx) (ihE : ExprOK cx m) {fcP : PCx} {fcC : FnCx}
    {Γd : Env} (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) :
    ∀ (invs : List Expr) (sti : AState) (s : St) (o : Option AState), SInv cx.prog sti Γd s.env →
      (∀ inv ∈ invs, ¬ Evals cx s.env inv (.bool false)) →
      (∀ inv ∈ invs, check fcC Γd false inv .boolean = .ok ()) → acheckAll fcP sti invs = .ok o →
      Post (fun _ s' => s'.env = s.env ∧ (∀ inv ∈ invs, Evals cx s.env inv (.bool true)) ∧
          ∃ head, o = some head ∧ SInv cx.prog head Γd s.env)
        (fun e s' => s'.env = s.env ∧ NoLogic e)
        ((ExceptT.run (forIn invs PUnit.unit fun inv _ => do
            match ← evalExpr cx m inv with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck msg; pure (ForInStep.yield PUnit.unit))).run s)
  | [], sti, s, o, hs, _, _, ha => by
      simp only [acheckAll, except_pure_eq_ok] at ha; subst ha
      exact ⟨rfl, ⟨(fun _ h => nomatch h), sti, rfl, hs⟩⟩
  | inv :: rest, sti, s, o, hs, hpr, hck, ha => by
      simp only [acheckAll, except_bind_eq_ok] at ha
      obtain ⟨a, hae, ha⟩ := ha
      rw [List.forIn_cons, bind_assoc]
      have hE := ihE (fcP.withF []) fcC sti Γd s inv a .boolean false hP hC hs.einv RelDom.fholds_nil hae (.inr (hck inv (.head _)))
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
      rotate_left
      · rw [h1] at hE; exact ⟨hE.1, hE.2⟩
      have hrun := h1
      rw [h1] at hE
      obtain ⟨e1, _, _, _⟩ := hE
      split
      · rw [pure_bind]
        have hev : Evals cx s.env inv (.bool true) := ⟨m, s, s1, rfl, hrun⟩
        obtain ⟨st', hrf, hcov⟩ := refineX_sound ho hP _ inv true sti s.env (Nat.lt_succ_self _) hs.covers
          hs.r.fits hev
        rw [hrf] at ha
        have hsh := refine_shape _ _ true sti st' (Nat.lt_succ_self _) hrf
        have hs' : SInv cx.prog st' Γd s1.env := e1 ▸ hs.reshape' hsh hcov
        have := checks_okS msg ho ihE hP hC rest st' s1 o hs' (fun i hi => e1 ▸ hpr i (.tail _ hi))
          (fun i hi => hck i (.tail _ hi)) ha
        exact post_mono (fun _ _ ⟨he, hall, head, hh, hsh'⟩ => ⟨he.trans e1, ⟨fun i hi => by
            rcases List.mem_cons.mp hi with rfl | hi
            · exact hev
            · exact e1 ▸ hall i hi, head, hh, e1 ▸ hsh'⟩⟩)
          (fun _ _ ⟨he, hn⟩ => ⟨he.trans e1, hn⟩) this
      · exfalso
        exact hpr inv (.head _) ⟨m, s, s1, rfl, hrun⟩
      · exact ⟨e1, trivial⟩

/-- The loop that checks `ensure`: only the expression invariant is needed,
and on success every condition evaluated to `true`. -/
theorem checks_okE (msg : String) (ho : OracleFits cx) (ihE : ExprOK cx m) {fcP : PCx} {fcC : FnCx}
    {Γd : Env} (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) :
    ∀ (invs : List Expr) (sti : AState) (s : St) (o : Option AState), EInv cx.prog sti Γd s.env →
      (∀ inv ∈ invs, ¬ Evals cx s.env inv (.bool false)) →
      (∀ inv ∈ invs, check fcC Γd false inv .boolean = .ok ()) → acheckAll fcP sti invs = .ok o →
      Post (fun _ s' => s'.env = s.env ∧ ∀ inv ∈ invs, Evals cx s.env inv (.bool true))
        (fun e s' => s'.env = s.env ∧ NoLogic e)
        ((ExceptT.run (forIn invs PUnit.unit fun inv _ => do
            match ← evalExpr cx m inv with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck msg; pure (ForInStep.yield PUnit.unit))).run s)
  | [], sti, s, o, hs, _, _, ha => by
      exact ⟨rfl, fun _ h => by cases h⟩
  | inv :: rest, sti, s, o, hs, hpr, hck, ha => by
      simp only [acheckAll, except_bind_eq_ok] at ha
      obtain ⟨a, hae, ha⟩ := ha
      rw [List.forIn_cons, bind_assoc]
      have hE := ihE (fcP.withF []) fcC sti Γd s inv a .boolean false hP hC hs RelDom.fholds_nil hae (.inr (hck inv (.head _)))
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
      rotate_left
      · rw [h1] at hE; exact ⟨hE.1, hE.2⟩
      have hrun := h1
      rw [h1] at hE
      obtain ⟨e1, _, _, _⟩ := hE
      split
      · rw [pure_bind]
        have hev : Evals cx s.env inv (.bool true) := ⟨m, s, s1, rfl, hrun⟩
        obtain ⟨st', hrf, hcov⟩ := refineX_sound ho hP _ inv true sti s.env (Nat.lt_succ_self _) hs.covers
          hs.fits hev
        rw [hrf] at ha
        have hsh := refine_shape _ _ true sti st' (Nat.lt_succ_self _) hrf
        have hs' : EInv cx.prog st' Γd s1.env := e1 ▸ hs.reshape hsh hcov
        have := checks_okE msg ho ihE hP hC rest st' s1 o hs' (fun i hi => by
            rw [e1]; exact hpr i (.tail _ hi))
          (fun i hi => hck i (.tail _ hi)) ha
        exact post_mono (fun _ _ ⟨he, hall⟩ => ⟨he.trans e1, fun i hi => by
            rcases List.mem_cons.mp hi with rfl | hi
            · exact hev
            · exact e1 ▸ hall i hi⟩)
          (fun _ _ ⟨he, hn⟩ => ⟨he.trans e1, hn⟩) this
      · exfalso
        exact hpr inv (.head _) ⟨m, s, s1, rfl, hrun⟩
      · exact ⟨e1, trivial⟩

end checks


/-! ## Binding the parameters -/

/-- The role `checkFn` gives a parameter. -/
def roleOf (q : Param) : Role :=
  if q.ty.hasHandle then .borrowed else if q.isMutable then .plain else .readOnly

/-- `Check`'s view of a parameter and its entry value. -/
def pushQ (Γ : Env) (q : Param) : Env :=
  (q.name ++ "'old", ⟨q.ty, .readOnly, false⟩) :: (q.name, ⟨q.ty, roleOf q, false⟩) :: Γ

theorem roleOf_ne_owner (q : Param) : roleOf q ≠ .withOwner := by
  unfold roleOf; split
  · decide
  · split <;> decide

/-- A parameter's view: no binding is an owner. -/
theorem pushQ_noOwner {Γ : Env} {q : Param} (h : ∀ y vl, Γ.lookup y = some vl → vl.role ≠ .withOwner) :
    ∀ y vl, (pushQ Γ q).lookup y = some vl → vl.role ≠ .withOwner := by
  intro y vl hl
  unfold pushQ at hl
  simp only [List.lookup_cons] at hl
  split at hl
  · cases hl; simp
  · split at hl
    · cases hl; exact roleOf_ne_owner q
    · exact h y vl hl


/-! ### Lent handle-carrying parameters (#811)

A `mutable` parameter whose type carries a handle is *lent* (R-00-MUTABLE-9, R-15-WITH-16): for the
call it is the owner (`withOwner`) of the handles of the lender's value, and its entry copy `p'old`
is dead (the callee may release lent entries, so `p'old` is no holder of them; `TInvB.pushLent`).
`roleOfL`, `pushQL` and `ParamsΓL` state the parameter view with such parameters; without one they
are `roleOf`, `pushQ` and `ParamsΓ` (`ParamsΓ.toL`). -/

/-- The role of a parameter, a lent one an owner. -/
def roleOfL (q : Param) : Role := if q.lent then .withOwner else roleOf q

/-- `paramRole`'s role is `roleOfL` whatever `lendHandles` says: with the flag off a lent parameter
is rejected, with it on it is the owner `withOwner` (step 1 of #811's `Check` side). -/
theorem paramRole_okL {q : Param} {r : Role} (h : paramRole q = .ok r) : r = roleOfL q := by
  unfold paramRole at h
  unfold roleOfL Param.lent roleOf
  cases hh : q.ty.hasHandle <;> cases hm : q.isMutable <;>
    simp only [hh, hm, Bool.false_eq_true, Bool.and_true, Bool.and_false, ↓reduceIte, pure,
      Except.pure, Except.ok.injEq] at h ⊢ <;> try exact h.symm
  cases hL : lendHandles <;> simp only [hL, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq, fail, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h
  exact h.symm

/-- A parameter's view and its entry value, a lent parameter's entry value dead. -/
def pushQL (Γ : Env) (q : Param) : Env :=
  (q.name ++ "'old", ⟨q.ty, .readOnly, q.lent⟩) :: (q.name, ⟨q.ty, roleOfL q, false⟩) :: Γ

/-- The parameter loop's view, lent parameters admitted: a position's list is no owner
(`checkPositionTy`) and a `mutable` parameter has no position (`checkFn`). -/
def ParamsΓL : List Param → Env → Env → Prop
  | [], Γ0, Γ => Γ = Γ0
  | q :: qs, Γ0, Γ => (q.ty.positionOk = true ∧
      ∀ xs, q.ty.positionList? = some xs → ∃ vl el, Γ0.lookup xs = some vl ∧ vl.ty = .list el ∧
        vl.role ≠ .withOwner) ∧
      (q.isMutable = true → q.ty.hasPosition = false) ∧ ParamsΓL qs (pushQL Γ0 q) Γ

theorem roleOf_lent_false {q : Param} (h : q.isMutable = true → roleOf q = .plain) : q.lent = false := by
  unfold Param.lent
  cases hm : q.isMutable
  · rfl
  · have := h hm; unfold roleOf at this
    cases hh : q.ty.hasHandle
    · rfl
    · simp [hh] at this

theorem pushQL_eq {Γ : Env} {q : Param} (h : q.lent = false) : pushQL Γ q = pushQ Γ q := by
  simp [pushQL, pushQ, roleOfL, h]


/-- One parameter, as `bindParams` binds it. -/
def bpBody (x : Param × Val) (_ : PUnit) : M (ForInStep PUnit) :=
  match x with
  | (p, v) => do
    let v ← conform p.ty v
    checkPos p.ty v
    declare p.name (some p.ty) v
    declare (p.name ++ "'old") none v
    pure (ForInStep.yield PUnit.unit)

theorem bp_step {q : Param} {v : Val} {a v' : AVal} {what : String} {stA frA : AState} {ΓA : Env} (s0 : St)
    (hs : SInv pg stA ΓA s0.env) (hcov : Covers frA s0.env)
    (hq : ΓA.lookup q.name = none) (hqo : ΓA.lookup (q.name ++ "'old") = none) (hne : q.name ++ "'old" ≠ q.name)
    (hok : q.ty.positionOk = true)
    (hpl : ∀ xs, q.ty.positionList? = some xs → ∃ vl el, ΓA.lookup xs = some vl ∧ vl.ty = .list el ∧
      vl.role ≠ .withOwner)
    (hc : Conc a v) (hf : Fits v) (hb : bindTo what q.ty a = .ok v') (hcl : CloTy pg q.ty v) :
    Hoare (· = s0) (bpBody (q, v) PUnit.unit)
      (fun r s => r = .yield PUnit.unit ∧ ∃ w, ConfOK q.ty v w ∧
        SInv pg ((q.name ++ "'old", q.ty, topOf q.ty) :: (q.name, q.ty, topOf q.ty) :: stA) (pushQL ΓA q) s.env ∧
        Covers ((q.name ++ "'old", q.ty, v') :: (q.name, q.ty, v') :: frA) s.env ∧
        s.env = (q.name ++ "'old", ⟨none, some w⟩) :: (q.name, ⟨some q.ty, some w⟩) :: s0.env)
      (fun e _ => NoLogic e) := by
  unfold bpBody
  refine Hoare.bind' (R := fun w s => s = s0 ∧ BindPost q.ty v' w ∧ Fits w ∧ PosShape q.ty w ∧ ConfOK q.ty v w)
    (fun s hs0 => ?_) fun w s1 h1 => ?_
  · subst hs0
    have h1 := Hoare.and (conform_t7 (what := what) s hok hc hf hb) (conform_shape s hok) s rfl
    revert h1
    generalize hr : (ExceptT.run (conform q.ty v)).run s = p
    obtain ⟨r, s'⟩ := p
    cases r with
    | ok w => rintro ⟨⟨rfl, hbp, hfw⟩, hsh⟩; exact ⟨rfl, hbp, hfw, hsh, _, _, hr⟩
    | error e => rintro ⟨⟨rfl, hn⟩, _⟩; exact hn
  obtain ⟨rfl, hbp, hfw, hsh, hconf⟩ := h1
  refine Hoare.bind' (Hoare.conseq (checkPos_t7 q.ty w s1 hok hsh hs.r.fits) (fun _ h => h) (fun _ _ h => h)
    (fun _ _ h => h.2)) (fun u s2 h2 => ?_) s1 rfl
  obtain ⟨rfl, hpb, hvt⟩ := h2
  obtain ⟨hca, hht⟩ := hbp hpb
  refine Hoare.bind' (Hoare.conseq (declare_post (x := q.name) (ty := some q.ty) (v := w) s2) (fun _ h => h)
    (fun _ _ h => h) (fun _ _ h => by obtain ⟨_, m, rfl⟩ := h; trivial)) (fun u s3 h3 => ?_) s2 rfl
  obtain ⟨hl3, he3⟩ := h3
  refine Hoare.bind' (Hoare.conseq (declare_post (x := q.name ++ "'old") (ty := none) (v := w) s3) (fun _ h => h)
    (fun _ _ h => h) (fun _ _ h => by obtain ⟨_, m, rfl⟩ := h; trivial)) (fun u s4 h4 => ?_) s3 rfl
  obtain ⟨hl4, he4⟩ := h4
  refine Hoare.pure' (fun s5 h5 => ?_) s4 rfl
  subst h5
  have hcw : Conc (topOf q.ty) w := topOf_conc' hok hht hfw
  have hclw : CloTy pg q.ty w := by
    obtain ⟨_, _, hr⟩ := hconf; exact conform_cloTy hcl hr
  have hS1 : SInv pg ((q.name, q.ty, topOf q.ty) :: stA) ((q.name, ⟨q.ty, roleOfL q, false⟩) :: ΓA) s3.env := by
    rw [he3]
    exact hs.push hq hl3 hok hcw hfw hvt (fun xs hxs => by
        obtain ⟨vl, el, h1, h2, _⟩ := hpl xs hxs; exact ⟨vl, el, h1, h2⟩)
      (fun xs vl hxs hl => by obtain ⟨vl', el, h1, _, h3⟩ := hpl xs hxs; rw [hl] at h1; cases h1; exact h3)
      (fun _ h => by cases h; rfl) (fun _ => hht) (fun _ => rfl) hclw
  have hvt' : ValTy s3.env q.ty w := by
    rw [he3]
    refine ValTy.move hok (fun xs hxs b hb' => ?_) hvt
    have : xs ≠ q.name := by
      rintro rfl
      obtain ⟨vl, el, hvl, _, _⟩ := hpl _ hxs
      rw [hq] at hvl; cases hvl
    rw [lookup_cons_ne this]; exact hb'
  refine ⟨rfl, w, hconf, ?_, ?_, by rw [he4, he3]⟩
  · rw [he4]
    refine hS1.push (by rw [lookup_cons_ne hne]; exact hqo) hl4 hok hcw hfw hvt' (fun xs hxs => ?_)
      (fun xs vl hxs hl => ?_) (fun _ h => by cases h) (fun h => by cases h) (fun h => by simp [VarInfo.typedB, Role.typedRole] at h) hclw
    rotate_left
    · obtain ⟨vl', el, h1, _, h3⟩ := hpl xs hxs
      have : xs ≠ q.name := by rintro rfl; rw [hq] at h1; cases h1
      rw [lookup_cons_ne this, h1] at hl; cases hl; exact h3
    obtain ⟨vl, el, hvl, hvt, _⟩ := hpl xs hxs
    have : xs ≠ q.name := by rintro rfl; rw [hq] at hvl; cases hvl
    exact ⟨vl, el, by rw [lookup_cons_ne this]; exact hvl, hvt⟩
  · intro x b u hb' hu
    rw [he4, he3] at hb'
    by_cases h1 : x = q.name ++ "'old"
    · subst h1
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hb'
      subst hb'; cases hu
      simp only [AState.get, List.lookup_cons, beq_self_eq_true]
      exact hca
    · rw [lookup_cons_ne h1] at hb'
      by_cases h2 : x = q.name
      · subst h2
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hb'
        subst hb'; cases hu
        have : (q.name == q.name ++ "'old") = false := by simpa using hne.symm
        simp only [AState.get, List.lookup_cons, this, beq_self_eq_true]
        exact hca
      · rw [lookup_cons_ne h2] at hb'
        have e1 : (x == q.name ++ "'old") = false := by simpa using h1
        have e2 : (x == q.name) = false := by simpa using h2
        have := hcov x b u hb' hu
        simpa only [AState.get, List.lookup_cons, e1, e2] using this


/-! ## What `checkFn` and `proveFn` give -/

/-- `checkFn`'s parameter loop, from `Γ0` to `Γ`. -/
def ParamsΓ : List Param → Env → Env → Prop
  | [], Γ0, Γ => Γ = Γ0
  | q :: qs, Γ0, Γ => (q.ty.positionOk = true ∧
      ∀ xs, q.ty.positionList? = some xs → ∃ vl el, Γ0.lookup xs = some vl ∧ vl.ty = .list el) ∧
      (q.isMutable = true → q.ty.hasPosition = false ∧ roleOf q = .plain) ∧ ParamsΓ qs (pushQ Γ0 q) Γ

theorem paramRole_ok {q : Param} {r : Role} (hl : q.lent = false) (h : paramRole q = .ok r) :
    r = roleOf q := by
  unfold paramRole at h
  unfold roleOf
  split
  · rename_i hh
    simp only [hh, ↓reduceIte] at h
    split at h
    · rename_i hm; simp [Param.lent, hh, hm] at hl
    · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  · rename_i hh
    simp only [hh, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; exact h.symm

theorem ParamsΓ.toL : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ →
    (∀ y vl, Γ0.lookup y = some vl → vl.role ≠ .withOwner) → ParamsΓL ps Γ0 Γ
  | [], _, _, h, _ => h
  | q :: qs, Γ0, Γ, ⟨⟨hok, hpl⟩, hm, h⟩, hno => by
      have hl := roleOf_lent_false fun hmu => (hm hmu).2
      refine ⟨⟨hok, fun xs hxs => ?_⟩, fun hmu => (hm hmu).1, ?_⟩
      · obtain ⟨vl, el, h1, h2⟩ := hpl xs hxs
        exact ⟨vl, el, h1, h2, hno xs vl h1⟩
      · rw [pushQL_eq hl]; exact ParamsΓ.toL h (pushQ_noOwner hno)

/-- `Check`'s parameter view lends no handle: its `mutable` parameters are `plain` (`paramRole`
rejects a `mutable` parameter carrying a handle), so none is lent. -/
theorem ParamsΓ.lent_false : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ → ∀ q ∈ ps, q.lent = false
  | [], _, _, _, _, h => by cases h
  | q :: qs, Γ0, Γ, ⟨_, hm, h⟩, r, hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact roleOf_lent_false fun hmu => (hm hmu).2
      · exact ParamsΓ.lent_false h r hr


theorem paramsΓ_of_forIn {F : Param → Env → C (ForInStep Env)}
    (hF : ∀ q Γ0 r, q.lent = false → F q Γ0 = .ok r → (∃ msg u, checkPositionTy Γ0 msg q.ty = .ok u) ∧
      (q.isMutable = true → q.ty.hasPosition = false ∧ roleOf q = .plain) ∧ r = .yield (pushQ Γ0 q)) :
    ∀ (ps : List Param), (∀ q ∈ ps, q.lent = false) → ∀ (Γ0 Γ : Env), forIn ps Γ0 F = .ok Γ → ParamsΓ ps Γ0 Γ
  | [], _, Γ0, Γ, h => by simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  | q :: qs, hnl, Γ0, Γ, h => by
      rw [List.forIn_cons] at h
      cases hr : F q Γ0 with
      | error e => rw [hr] at h; cases h
      | ok r =>
          rw [hr] at h
          obtain ⟨⟨_, u, hcp⟩, hmut, rfl⟩ := hF q Γ0 r (hnl q (List.mem_cons_self ..)) hr
          simp only [bind, Except.bind] at h
          exact ⟨checkPositionTy_ok hcp, hmut,
            paramsΓ_of_forIn hF qs (fun q' h' => hnl q' (List.mem_cons_of_mem _ h')) _ Γ h⟩

/-- The environment `ensure` is checked in. -/
def ensureEnv (fn : Fn) (Γ : Env) : Env :=
  match fn.result with
  | some t => ("result", ⟨t, .readOnly, false⟩) :: killPositions Γ (lengthChangedIn fn.body)
  | none => killPositions Γ (lengthChangedIn fn.body)

/-- What `checkFn` establishes. -/
structure FnChecked (p : Program) (fn : Fn) (Γ : Env) : Prop where
  names : (fn.params.flatMap fun q => [q.name, q.name ++ "'old"]).Nodup
  params : ParamsΓ fn.params [] Γ
  result : ∀ t, fn.result = some t → (t.positionOk = true ∧
    ∀ xs, t.positionList? = some xs → ∃ vl el, Γ.lookup xs = some vl ∧ vl.ty = .list el)
  require : ∀ c ∈ fn.require, check { prog := p, fn := fn } Γ false c .boolean = .ok ()
  ensure : ∀ c ∈ fn.ensure, check { prog := p, fn := fn } (ensureEnv fn Γ) false c .boolean = .ok ()
  body : ∃ rb, checkBlock { prog := p, fn := fn } Γ fn.body = .ok rb ∧ (rb.isSome → fn.result = none)
  /-- A body that falls through leaves every `mutable` parameter live (finding #412). -/
  fall : ∀ Γ', checkBlock { prog := p, fn := fn } Γ fn.body = .ok (some Γ') → mutablesLive fn Γ' = .ok ()

/-- What `checkFn` establishes, lent parameters admitted (#811): `FnChecked` with the parameter view
`ParamsΓL`, whatever `lendHandles` says. -/
structure FnCheckedL (p : Program) (fn : Fn) (Γ : Env) : Prop where
  names : (fn.params.flatMap fun q => [q.name, q.name ++ "'old"]).Nodup
  params : ParamsΓL fn.params [] Γ
  result : ∀ t, fn.result = some t → (t.positionOk = true ∧
    ∀ xs, t.positionList? = some xs → ∃ vl el, Γ.lookup xs = some vl ∧ vl.ty = .list el)
  require : ∀ c ∈ fn.require, check { prog := p, fn := fn } Γ false c .boolean = .ok ()
  ensure : ∀ c ∈ fn.ensure, check { prog := p, fn := fn } (ensureEnv fn Γ) false c .boolean = .ok ()
  body : ∃ rb, checkBlock { prog := p, fn := fn } Γ fn.body = .ok rb ∧ (rb.isSome → fn.result = none)
  fall : ∀ Γ', checkBlock { prog := p, fn := fn } Γ fn.body = .ok (some Γ') → mutablesLive fn Γ' = .ok ()

theorem paramsΓ_noMutHandle : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ →
    ps.any (fun q => q.isMutable && q.ty.hasHandle) = false
  | [], _, _, _ => rfl
  | q :: qs, _, _, h => by
      simp only [ParamsΓ] at h
      have ih := paramsΓ_noMutHandle h.2.2
      have hq : (q.isMutable && q.ty.hasHandle) = false := by
        cases hm : q.isMutable
        · rfl
        · have hr := (h.2.1 hm).2
          unfold roleOf at hr
          cases hh : q.ty.hasHandle
          · rfl
          · simp [hh] at hr
      simp [List.any_cons, hq, ih]

/-- A checked function lends nothing that carries a handle (`paramRole`, R-15-WITH-17), so a
panic of its body releases nothing in `unwindMut`. -/
theorem FnChecked.noMutHandle {p : Program} {fn : Fn} {Γ : Env} (h : FnChecked p fn Γ) :
    fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false :=
  paramsΓ_noMutHandle h.params

theorem forIn_checks {f : Expr → C Unit} : ∀ {l : List Expr} {u : PUnit},
    forIn l PUnit.unit (fun c (_ : PUnit) => do f c; pure (ForInStep.yield PUnit.unit)) = .ok u →
      ∀ c ∈ l, f c = .ok ()
  | [], _, _, c, hc => by cases hc
  | c :: l, u, h, d, hd => by
      rw [List.forIn_cons] at h
      cases hfc : f c with
      | error m => rw [hfc] at h; simp [bind, Except.bind] at h
      | ok v =>
          rw [hfc] at h
          simp only [bind, Except.bind, pure, Except.pure] at h
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hfc
          · exact forIn_checks h d hd

/-- What `checkFnHead` establishes: distinct parameter and entry names, no parameter named
`result`, and no `ensure` on a function returning a handle. -/
theorem checkFnHead_ok {fn : Fn} {u : Unit} (h : checkFnHead fn = .ok u) :
    (fn.params.flatMap fun q => [q.name, q.name ++ "'old"]).Nodup ∧
      (fn.params.any (·.name == "result")) = false ∧
      (fn.result.any (·.hasHandle) && !fn.ensure.isEmpty) = false ∧ fn.releases = none := by
  unfold checkFnHead at h
  dsimp only at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  · exact (F _ _ _ h).elim
  rename_i hdup
  have hnodup := nodup_of_eraseDups_length _ (fn.params.flatMap fun q => [q.name, q.name ++ "'old"])
    (Nat.le_refl _) (by
      revert hdup
      generalize (fn.params.flatMap fun q => [q.name, q.name ++ "'old"]).eraseDups.length = a
      generalize (fn.params.flatMap fun q => [q.name, q.name ++ "'old"]).length = b
      intro h; simpa using h)
  split at h
  · exact (F _ _ _ h).elim
  rename_i hres
  split at h
  · exact (F _ _ _ h).elim
  rename_i htr
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  rename_i hrel
  exact ⟨hnodup, by simpa using hres, by simpa using htr, by simpa using hrel⟩

/-- A checked function is no declared `release` (the gate of LEAN-RELEASE-BODY stage 2: `Eval`
runs a release function's body only once `Check` accepts one, README, "Release functions"). -/
theorem checkFn_releases {p : Program} {fn : Fn} (h : checkFn p fn = .ok ()) : fn.releases = none := by
  unfold checkFn at h
  dsimp only at h
  rw [except_bind_eq_ok] at h
  obtain ⟨u0, hhead, _⟩ := h
  exact (checkFnHead_ok hhead).2.2.2

/-- What `checkFn` establishes of a function without a lent parameter (`checkFn_specL` states it
with lent parameters, #811). -/
theorem checkFn_spec {p : Program} {fn : Fn} (h : checkFn p fn = .ok ())
    (hnl : ∀ q ∈ fn.params, q.lent = false) : ∃ Γ, FnChecked p fn Γ := by
  unfold checkFn at h
  dsimp only at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rw [except_bind_eq_ok] at h
  obtain ⟨u0, hhead, h⟩ := h
  have hnodup := (checkFnHead_ok hhead).1
  have hF : ∀ q Γ0 r, q.lent = false → (do
        checkPositionTy Γ0 (toString "parameter " ++ toString q.name) q.ty
        if (q.isMutable && q.ty.hasPosition) = true then do
            fail (toString q.name ++ toString ": a position is never lent")
            let __do_lift ← paramRole q
            pure (ForInStep.yield ((q.name ++ "'old", { ty := q.ty, role := Role.readOnly, dead := lendHandles && q.isMutable && q.ty.hasHandle }) ::
                (q.name, { ty := q.ty, role := __do_lift }) :: Γ0))
          else do
            let __do_lift ← paramRole q
            pure (ForInStep.yield ((q.name ++ "'old", { ty := q.ty, role := Role.readOnly, dead := lendHandles && q.isMutable && q.ty.hasHandle }) ::
                (q.name, { ty := q.ty, role := __do_lift }) :: Γ0)) : C (ForInStep Env)) = .ok r →
      (∃ msg u, checkPositionTy Γ0 msg q.ty = .ok u) ∧
        (q.isMutable = true → q.ty.hasPosition = false ∧ roleOf q = .plain) ∧ r = .yield (pushQ Γ0 q) := by
    intro q Γ0 r hlq h
    simp only [except_bind_eq_ok] at h
    obtain ⟨u, hcp, h⟩ := h
    split at h
    · exact (F _ _ _ h).elim
    rename_i hm
    simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨role, hrole, rfl⟩ := h
    have hpl : q.isMutable = true → roleOf q = .plain := by
      intro hmu
      have hh : q.ty.hasHandle = false := by simpa [Param.lent, hmu] using hlq
      unfold roleOf
      simp [hh, hmu]
    rw [paramRole_ok hlq hrole]
    have hd : (lendHandles && q.isMutable && q.ty.hasHandle) = false := by
      simp only [Param.lent] at hlq; simp [Bool.and_assoc, hlq]
    refine ⟨⟨_, u, hcp⟩, fun hmu => ⟨by simpa [hmu] using hm, hpl hmu⟩, by simp only [hd]; rfl⟩
  cases hres : fn.result with
  | none =>
      simp only [hres] at h
      simp only [except_bind_eq_ok] at h
      obtain ⟨Γ, hloop, u1, hreq, u2, hens, rb, hcb, hlast⟩ := h
      refine ⟨Γ, hnodup, paramsΓ_of_forIn hF _ hnl _ _ hloop, (fun t ht => by rw [hres] at ht; cases ht),
        forIn_checks hreq, fun c hc => ?_, ⟨rb, hcb, fun _ => hres⟩, fun Γ' h' => ?_⟩
      · have := forIn_checks hens c hc
        simpa [ensureEnv, hres] using this
      · rw [hcb] at h'; cases h'
        simpa using hlast
  | some t =>
      simp only [hres] at h
      have tail : ∀ (h : (do
          let __s ← forIn fn.params [] fun q __s => do
              checkPositionTy __s (toString "parameter " ++ toString q.name) q.ty
              if (q.isMutable && q.ty.hasPosition) = true then do
                  fail (toString q.name ++ toString ": a position is never lent")
                  let __do_lift ← paramRole q
                  pure (ForInStep.yield ((q.name ++ "'old", { ty := q.ty, role := Role.readOnly, dead := lendHandles && q.isMutable && q.ty.hasHandle }) ::
                      (q.name, { ty := q.ty, role := __do_lift }) :: __s))
                else do
                  let __do_lift ← paramRole q
                  pure (ForInStep.yield ((q.name ++ "'old", { ty := q.ty, role := Role.readOnly, dead := lendHandles && q.isMutable && q.ty.hasHandle }) ::
                      (q.name, { ty := q.ty, role := __do_lift }) :: __s))
          checkPositionTy __s (toString "result of " ++ toString fn.name) t
          forIn fn.require PUnit.unit fun c __s_1 => do
              check { prog := p, fn := fn } __s false c Ty.boolean
              pure (ForInStep.yield PUnit.unit)
          forIn fn.ensure PUnit.unit fun c __s_2 => do
              check { prog := p, fn := fn }
                (("result", { ty := t, role := Role.readOnly }) :: killPositions __s (lengthChangedIn fn.body))
                false c Ty.boolean
              pure (ForInStep.yield PUnit.unit)
          let __do_lift ← checkBlock { prog := p, fn := fn } __s fn.body
          match __do_lift with
            | some Γ' =>
              if (some t).isSome = true then fail (toString fn.name ++ toString " may end without return")
              else mutablesLive fn Γ'
            | none => pure () : C Unit) = .ok ()), ∃ Γ, FnChecked p fn Γ := by
        intro h
        simp only [except_bind_eq_ok] at h
        obtain ⟨Γ, hloop, u0, hcpr, u1, hreq, u2, hens, rb, hcb, hlast⟩ := h
        refine ⟨Γ, hnodup, paramsΓ_of_forIn hF _ hnl _ _ hloop, (fun t' ht' => ?_), forIn_checks hreq,
          fun c hc => ?_, ⟨rb, hcb, fun hsm => ?_⟩, fun Γ' h' => ?_⟩
        · rw [hres] at ht'; cases ht'; exact checkPositionTy_ok hcpr
        · have := forIn_checks hens c hc; simpa [ensureEnv, hres] using this
        · cases rb with
          | none => simp at hsm
          | some val => simp at hlast
        · rw [hcb] at h'; cases h'
          simp [fail, throw, throwThe, MonadExceptOf.throw] at hlast
      exact tail h

/-- `paramRole` admits a lent parameter only with `lendHandles` on. -/
theorem paramRole_lent {q : Param} {r : Role} (h : paramRole q = .ok r) :
    (lendHandles && q.isMutable && q.ty.hasHandle) = q.lent := by
  unfold paramRole at h
  unfold Param.lent
  cases hh : q.ty.hasHandle <;> cases hm : q.isMutable <;> simp only [Bool.and_false, Bool.and_true, Bool.and_self]
  cases hL : lendHandles
  · simp [hh, hm, hL, fail, throw, throwThe, MonadExceptOf.throw] at h
  · rfl

theorem paramsΓL_of_forIn {F : Param → Env → C (ForInStep Env)}
    (hF : ∀ q Γ0 r, F q Γ0 = .ok r → (∃ msg u, checkPositionTy Γ0 msg q.ty = .ok u) ∧
      (q.isMutable = true → q.ty.hasPosition = false) ∧ r = .yield (pushQL Γ0 q)) :
    ∀ (ps : List Param) (Γ0 Γ : Env), forIn ps Γ0 F = .ok Γ → ParamsΓL ps Γ0 Γ
  | [], Γ0, Γ, h => by simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  | q :: qs, Γ0, Γ, h => by
      rw [List.forIn_cons] at h
      cases hr : F q Γ0 with
      | error e => rw [hr] at h; cases h
      | ok r =>
          rw [hr] at h
          obtain ⟨⟨_, u, hcp⟩, hmut, rfl⟩ := hF q Γ0 r hr
          simp only [bind, Except.bind] at h
          obtain ⟨hok, hpl⟩ := checkPositionTy_ok hcp
          refine ⟨⟨hok, fun xs hxs => ?_⟩, hmut, paramsΓL_of_forIn hF qs _ Γ h⟩
          obtain ⟨vl, el, h1, h2⟩ := hpl xs hxs
          exact ⟨vl, el, h1, h2, checkPositionTy_own hcp xs vl hxs h1⟩

theorem checkFn_specL {p : Program} {fn : Fn} (h : checkFn p fn = .ok ()) : ∃ Γ, FnCheckedL p fn Γ := by
  unfold checkFn at h
  dsimp only at h
  rw [except_bind_eq_ok] at h
  obtain ⟨u0, hhead, h⟩ := h
  have hnodup := (checkFnHead_ok hhead).1
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  cases hres : fn.result with
  | none =>
      simp only [hres, except_bind_eq_ok] at h
      obtain ⟨Γ, hloop, u1, hreq, u2, hens, rb, hcb, hlast⟩ := h
      refine ⟨Γ, hnodup, paramsΓL_of_forIn ?_ _ _ _ hloop, (fun t ht => by rw [hres] at ht; cases ht),
        forIn_checks hreq, fun c hc => ?_, ⟨rb, hcb, fun _ => hres⟩, fun Γ' h' => ?_⟩
      · intro q Γ0 r h
        simp only [except_bind_eq_ok] at h
        obtain ⟨u, hcp, h⟩ := h
        split at h
        · exact (F _ _ _ h).elim
        rename_i hm
        simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨role, hrole, rfl⟩ := h
        rw [paramRole_lent hrole, paramRole_okL hrole]
        exact ⟨⟨_, u, hcp⟩, fun hmu => by simpa [hmu] using hm, rfl⟩
      · have := forIn_checks hens c hc
        simpa [ensureEnv, hres] using this
      · rw [hcb] at h'; cases h'
        simpa using hlast
  | some t =>
      simp only [hres, except_bind_eq_ok] at h
      obtain ⟨Γ, hloop, u0, hcpr, u1, hreq, u2, hens, rb, hcb, hlast⟩ := h
      refine ⟨Γ, hnodup, paramsΓL_of_forIn ?_ _ _ _ hloop, (fun t' ht' => ?_), forIn_checks hreq,
        fun c hc => ?_, ⟨rb, hcb, fun hsm => ?_⟩, fun Γ' h' => ?_⟩
      · intro q Γ0 r h
        simp only [except_bind_eq_ok] at h
        obtain ⟨u, hcp, h⟩ := h
        split at h
        · exact (F _ _ _ h).elim
        rename_i hm
        simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨role, hrole, rfl⟩ := h
        rw [paramRole_lent hrole, paramRole_okL hrole]
        exact ⟨⟨_, u, hcp⟩, fun hmu => by simpa [hmu] using hm, rfl⟩
      · rw [hres] at ht'; cases ht'; exact checkPositionTy_ok hcpr
      · have := forIn_checks hens c hc; simpa [ensureEnv, hres] using this
      · cases rb with
        | none => simp at hsm
        | some val => simp at hlast
      · rw [hcb] at h'; cases h'
        simp [fail, throw, throwThe, MonadExceptOf.throw] at hlast


theorem forIn_pure_foldl {α β ε : Type} (g : α → β → β) :
    ∀ (l : List α) (acc : β), (forIn l acc (fun a b => pure (ForInStep.yield (g a b))) : Except ε β) =
      pure (l.foldl (fun b a => g a b) acc)
  | [], acc => rfl
  | a :: l, acc => by
      rw [List.forIn_cons]
      simp only [pure, Except.pure, bind, Except.bind, List.foldl_cons]
      exact forIn_pure_foldl g l (g a acc)

/-- After `require`: the entry values are the parameters'. -/
def stOld (fn : Fn) (st0 : AState) : AState :=
  fn.params.foldl (fun s q => s.set (q.name ++ "'old") (st0.get q.name)) st0

/-- What `proveFn` establishes. -/
def FnProven (p : Program) (fn : Fn) : Prop :=
  ∃ o, acheckAll { prog := p, fn := fn } (stInit fn) fn.require = .ok o ∧ ∀ st0, o = some st0 →
    ∃ l : List AFState,
      (l = [{ b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn }] ∨
       ∃ cap, l = entryAlts { prog := p, fn := fn } cap
        { b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn } fn.require) ∧
    ∀ a ∈ l,
    ∃ f, ablock { prog := p, fn := fn } { b := stOld fn a.b, f := a.f } fn.body = .ok f ∧
      ∀ s, f.fall = some s → fn.result = none → proveEnsures { prog := p, fn := fn } s.f none s.b none = .ok ()

/-- What `proveFn` establishes of a `release` function: its body is analysed from `stRel`. -/
def RelProven (p : Program) (fn : Fn) : Prop :=
  ∃ f, ablock { prog := p, fn := fn } (.ofB (stRel fn)) fn.body = .ok f

theorem proveFn_rel {p : Program} {fn : Fn} (h : proveFn p fn = .ok ()) (hr : fn.releases.isSome = true) :
    RelProven p fn := by
  unfold proveFn at h
  rw [if_pos hr] at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨f, hf, _⟩ := h
  exact ⟨f, hf⟩

theorem proveFn_spec {p : Program} {fn : Fn} (h : proveFn p fn = .ok ()) (hr : fn.releases = none) :
    FnProven p fn := by
  unfold proveFn at h
  rw [if_neg (by simp [hr])] at h
  unfold proveFnPlain at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨a, ha, o, ho, h⟩ := h
  have e := forIn_pure_foldl (ε := String)
    (fun (q : Param) (st : AState) => (q.name ++ "'old", q.ty, topOf q.ty) :: (q.name, q.ty, topOf q.ty) :: st)
    fn.params []
  erw [e] at ha
  simp only [pure, Except.pure, Except.ok.injEq] at ha
  subst ha
  refine ⟨o, ho, fun st0 hst0 => ?_⟩
  subst hst0
  cases hj : proveAlts { prog := p, fn := fn } fn
      [{ b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn }] with
  | ok u =>
      exact ⟨_, Or.inl rfl, proveAlts_spec _ hj⟩
  | error m =>
      have h2 : (match proveAlts { prog := p, fn := fn } fn
          [{ b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn }] with
        | .ok () => (pure () : P Unit)
        | .error _ =>
          match proveAlts { prog := p, fn := fn } fn (entryAlts { prog := p, fn := fn } maxEntryAlts
            { b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn } fn.require) with
          | .ok () => pure ()
          | .error _ => proveAlts { prog := p, fn := fn } fn (entryAlts { prog := p, fn := fn } maxEntryAltsHigh
            { b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn } fn.require))
          = .ok () := h
      rw [hj] at h2
      cases hj2 : proveAlts { prog := p, fn := fn } fn (entryAlts { prog := p, fn := fn } maxEntryAlts
          { b := st0, f := reqFacts { prog := p, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn } fn.require) with
      | ok u2 => exact ⟨_, Or.inr ⟨maxEntryAlts, rfl⟩, proveAlts_spec _ hj2⟩
      | error m2 =>
          rw [hj2] at h2
          exact ⟨_, Or.inr ⟨maxEntryAltsHigh, rfl⟩, proveAlts_spec _ h2⟩


/-! ## All the parameters -/

/-- The analysis's entry state, one parameter on. -/
def stepSt (st : AState) (q : Param) : AState :=
  (q.name ++ "'old", q.ty, topOf q.ty) :: (q.name, q.ty, topOf q.ty) :: st

def pnames (ps : List Param) : List String := ps.flatMap fun q => [q.name, q.name ++ "'old"]

theorem paramsΓL_keep : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓL ps Γ0 Γ → ∀ {x : String}, x ∉ pnames ps →
    Γ.lookup x = Γ0.lookup x
  | [], Γ0, Γ, h, x, _ => by simp only [ParamsΓL] at h; subst h; rfl
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, x, hx => by
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append, not_or] at hx
      obtain ⟨h1, h2, h3⟩ := hx
      rw [paramsΓL_keep h (by simpa [pnames] using h3)]
      simp only [pushQL]
      rw [lookup_cons_ne h2, lookup_cons_ne h1]

theorem paramsΓL_lookup : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓL ps Γ0 Γ → ∀ {x : String} {vi : VarInfo},
    Γ.lookup x = some vi → Γ0.lookup x = some vi ∨ ∃ q ∈ ps,
      (x = q.name ∧ vi = ⟨q.ty, roleOfL q, false⟩) ∨ (x = q.name ++ "'old" ∧ vi = ⟨q.ty, .readOnly, q.lent⟩)
  | [], Γ0, Γ, h, x, vi, hl => by simp only [ParamsΓL] at h; subst h; exact .inl hl
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, x, vi, hl => by
      rcases paramsΓL_lookup h hl with h0 | ⟨q', hq', hc⟩
      · simp only [pushQL, List.lookup_cons] at h0
        split at h0
        · rename_i hx; simp at hx h0; subst hx; subst h0
          exact .inr ⟨q, List.mem_cons_self .., .inr ⟨rfl, rfl⟩⟩
        · split at h0
          · rename_i hx; simp at hx h0; subst hx; subst h0
            exact .inr ⟨q, List.mem_cons_self .., .inl ⟨rfl, rfl⟩⟩
          · exact .inl h0
      · exact .inr ⟨q', List.mem_cons_of_mem _ hq', hc⟩

theorem paramsΓL_lookup' : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓL ps Γ0 Γ → (pnames ps).Nodup → ∀ q ∈ ps,
    Γ.lookup q.name = some ⟨q.ty, roleOfL q, false⟩ ∧ Γ.lookup (q.name ++ "'old") = some ⟨q.ty, .readOnly, q.lent⟩
  | [], _, _, _, _, q, hq => by cases hq
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, hnd, q', hq' => by
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.mem_append, not_or] at hnd
      obtain ⟨⟨hne, h1⟩, h2, hnd'⟩ := hnd
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [paramsΓL_keep h (by simpa [pnames] using h1), paramsΓL_keep h (by simpa [pnames] using h2)]
        simp only [pushQL]
        rw [lookup_cons_ne hne]
        simp
      · exact paramsΓL_lookup' h hnd' q' hq'

theorem paramsΓL_nde : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓL ps Γ0 Γ → (pnames ps ++ Γ0.map Prod.fst).Nodup →
    NDE Γ
  | [], Γ0, Γ, h, hnd => by
      simp only [ParamsΓL] at h; subst h
      simpa [pnames, NDE] using hnd
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, hnd => by
      refine paramsΓL_nde h ?_
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
      obtain ⟨⟨hne, hq1, hqΓ⟩, ⟨hqo1, hqoΓ⟩, hnd'⟩ := hnd
      simp only [pnames, pushQL, List.map_cons]
      rw [List.perm_middle.nodup_iff, List.nodup_cons, List.perm_middle.nodup_iff, List.nodup_cons]
      refine ⟨?_, ?_, hnd'⟩
      · simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨hqo1, fun h => hne h.symm, hqoΓ⟩
      · simp only [List.mem_append, not_or]; exact ⟨hq1, hqΓ⟩


theorem lookup_none_of_nodup {β : Type} {l : List (String × β)} {x : String} (h : x ∉ l.map Prod.fst) :
    l.lookup x = none := by
  cases hl : l.lookup x with
  | none => rfl
  | some b => exact absurd (List.mem_map.mpr ⟨(x, b), List.lookup_mem' hl, rfl⟩) h

/-- What binding the parameters leaves for each one. -/
def PFacts (ps : List Param) (vs : List Val) (env : List (String × Binding)) : Prop :=
  ∀ (i : Nat) q v, ps[i]? = some q → vs[i]? = some v → ∃ w, ConfOK q.ty v w ∧
    env.lookup q.name = some ⟨some q.ty, some w⟩ ∧ env.lookup (q.name ++ "'old") = some ⟨none, some w⟩

/-- `conform` of a list type gives a list. -/
theorem conform_list_shape {el : Ty} {v w : Val} {s s' : St}
    (h : (ExceptT.run (conform (.list el) v)).run s = (.ok w, s')) : ∃ ws, w = .list ws := by
  cases v with
  | list ws => obtain ⟨ws', rfl, _⟩ := conform_list_len h; exact ⟨ws', rfl⟩
  | _ => exfalso; unfold conform at h; exact conf_stuck_ne h

/-- The entry facts of `nonnegCounts` hold in a frame that binds the parameters (finding #1332,
stage D): each list or string parameter holds a list or a string, whose length the atom
`count(q)` reads. -/
theorem fholds_nonnegCounts {pg : Program} {fn : Fn} {vs : List Val} {env : List (String × Binding)}
    (hlen : fn.params.length = vs.length) (h : PFacts fn.params vs env) :
    RelDom.FHolds pg (nonnegCounts fn) env := by
  intro ρ hρ g hg
  unfold nonnegCounts at hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hmem, hlr⟩ := List.mem_filter.mp hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have hlt : i < vs.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1; omega
  obtain ⟨w, ⟨s1, s2, hconf⟩, hlk, _⟩ := h i q _ hi (List.getElem?_eq_getElem hlt)
  have hv : (env.lookup q.name).bind (·.val) = some w := by rw [hlk]; rfl
  have hshape : ∃ n : Nat, RelDom.pathVal env (.prim .count [.var q.name]) = some (.int n) := by
    revert hlr
    cases hty : q.ty with
    | list el =>
        intro _
        rw [hty] at hconf
        obtain ⟨ws, rfl⟩ := conform_list_shape hconf
        exact ⟨ws.length, by simp only [RelDom.pathVal]; rw [hv]; simp [RelDom.stepV]⟩
    | _ => intro hh; simp [Ty.lenRen] at hh
  obtain ⟨n, hn⟩ := hshape
  have hρc : ρ (q.name, [RelDom.countF]) = n :=
    hρ.1 (.prim .count [.var q.name]) (q.name, [RelDom.countF]) (.int n) _ rfl hn rfl
  rw [RelDom.Lin.eval_scale, RelDom.Lin.eval_atom, hρc]
  omega

theorem bp_all {F : Param × AVal → AState → Except String (ForInStep AState)}
    (hF : ∀ pa fr r, F pa fr = .ok r → ∃ what v', bindTo what pa.1.ty pa.2 = .ok v' ∧
      r = .yield ((pa.1.name ++ "'old", pa.1.ty, v') :: (pa.1.name, pa.1.ty, v') :: fr)) :
    ∀ (ps : List Param) (vs : List Val) (avs : List AVal) (stA frA frF : AState) (ΓA ΓF : Env) (s0 : St),
    ps.length = vs.length → All2 (fun a w => Conc a w ∧ Fits w) avs vs →
    All2 (fun (q : Param) w => CloTy pg q.ty w) ps vs →
    SInv pg stA ΓA s0.env → Covers frA s0.env → (pnames ps ++ ΓA.map Prod.fst).Nodup →
    ParamsΓL ps ΓA ΓF → forIn (ps.zip avs) frA F = .ok frF →
    Hoare (· = s0) (forIn (ps.zip vs) PUnit.unit bpBody)
      (fun _ s => SInv pg (ps.foldl stepSt stA) ΓF s.env ∧ Covers frF s.env ∧
        (∀ x b, s0.env.lookup x = some b → s.env.lookup x = some b) ∧ PFacts ps vs s.env)
      (fun e _ => NoLogic e)
  | [], vs, avs, stA, frA, frF, ΓA, ΓF, s0, hl, hav, _, hs, hcov, _, hP, hfor => by
      cases vs with
      | cons _ _ => simp at hl
      | nil =>
        cases hav
        simp only [List.zip_nil_left, List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hfor
        subst hfor
        simp only [ParamsΓL] at hP
        subst hP
        simp only [List.zip_nil_left, List.forIn_nil, List.foldl_nil]
        exact Hoare.pure' fun s h => by
          subst h; exact ⟨hs, hcov, fun _ _ h => h, fun i q v hq _ => by simp at hq⟩
  | q :: qs, vs, avs, stA, frA, frF, ΓA, ΓF, s0, hl, hav, hcl, hs, hcov, hnd, hP, hfor => by
      cases vs with
      | nil => simp at hl
      | cons v vs =>
      obtain _ | ⟨⟨hc, hf⟩, hav'⟩ := hav
      rename_i a avs'
      obtain _ | ⟨hclq, hcl'⟩ := hcl
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      obtain ⟨⟨hok, hpl⟩, hmut, hP'⟩ := hP
      rw [List.zip_cons_cons, List.forIn_cons] at hfor
      cases hr : F (q, a) frA with
      | error e => rw [hr] at hfor; cases hfor
      | ok r =>
      rw [hr] at hfor
      obtain ⟨what, v', hb, rfl⟩ := hF _ _ _ hr
      simp only [bind, Except.bind] at hfor
      -- freshness
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
      obtain ⟨⟨hne, hq1, hqΓ⟩, ⟨hqo1, hqoΓ⟩, hnd'⟩ := hnd
      have hq : ΓA.lookup q.name = none := lookup_none_of_nodup hqΓ
      have hqo : ΓA.lookup (q.name ++ "'old") = none := lookup_none_of_nodup hqoΓ
      have hnd2 : (pnames qs ++ (pushQL ΓA q).map Prod.fst).Nodup := by
        simp only [pnames, pushQL, List.map_cons]
        rw [List.perm_middle.nodup_iff, List.nodup_cons, List.perm_middle.nodup_iff, List.nodup_cons]
        refine ⟨?_, ?_, hnd'⟩
        · simp only [List.mem_cons, List.mem_append, not_or]
          exact ⟨hqo1, fun h => hne h.symm, hqoΓ⟩
        · simp only [List.mem_append, not_or]; exact ⟨hq1, hqΓ⟩
      rw [List.zip_cons_cons, List.forIn_cons]
      refine Hoare.bind' (bp_step (what := what) s0 hs hcov hq hqo (fun h => hne h.symm) hok hpl hc hf hb hclq)
        fun r s1 h1 => ?_
      obtain ⟨rfl, w, hconf, hs1, hcov1, he1⟩ := h1
      have ih := bp_all hF qs vs avs' (stepSt stA q) _ frF (pushQL ΓA q) ΓF s1 hl hav' hcl' hs1 hcov1 hnd2
        hP' hfor
      refine Hoare.conseq ih (fun _ h => h) (fun _ s ⟨hS, hC, hlk, hpf⟩ => ⟨hS, hC, ?_, ?_⟩) (fun _ _ h => h) s1 rfl
      · intro x b hx
        have hnd1 := hs1.r.nd
        rw [he1] at hnd1
        simp only [ND, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd1
        apply hlk
        rw [he1]
        have h1 : x ≠ q.name ++ "'old" := by
          rintro rfl; exact hnd1.1.2 (List.mem_map.mpr ⟨_, List.lookup_mem' hx, rfl⟩)
        have h2 : x ≠ q.name := by
          rintro rfl; exact hnd1.2.1 (List.mem_map.mpr ⟨_, List.lookup_mem' hx, rfl⟩)
        rw [lookup_cons_ne h1, lookup_cons_ne h2]; exact hx
      · intro i q' v0 hqi hvi
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hqi hvi
            subst hqi; subst hvi
            refine ⟨w, hconf, hlk _ _ ?_, hlk _ _ ?_⟩
            · rw [he1, lookup_cons_ne hne]; simp
            · rw [he1]; simp
        | succ i =>
            simp only [List.getElem?_cons_succ] at hqi hvi
            exact hpf i q' v0 hqi hvi


/-! ## Names of the entry frame, later -/

theorem not_pushed_of_kept {st st' : AState} {env env' : List (String × Binding)} (hal : Aligned st env st' env')
    (hnd : ND env') {x : String} (hx : x ∈ env.map Prod.fst) : x ∉ (pushed st st').map Prod.fst := by
  intro hp
  have hpe := hal.2.2.1 x hp
  have hk : x ∈ (kept env env').map Prod.fst := by rw [hal.2.2.2.2]; exact hx
  have hnd' := hnd
  unfold ND at hnd'
  rw [← pushed_kept env env', List.map_append] at hnd'
  exact (List.nodup_append.mp hnd').2.2 x hpe x hk rfl

/-- A name of the entry frame has, later, the type it had at entry. -/
theorem aligned_lookup {st st' : AState} {env env' : List (String × Binding)} (hal : Aligned st env st' env')
    (hnd : ND env') {x : String} (hx : x ∈ env.map Prod.fst) {t : Ty} {a : AVal}
    (h : st.lookup x = some (t, a)) : ∃ a', st'.lookup x = some (t, a') := by
  have hnp := not_pushed_of_kept hal hnd hx
  rw [← pushed_kept st st', lookup_append_of_not_mem hnp]
  exact AState.lookup_shape hal.2.1.symm h

theorem aligned_lookup' {st st' : AState} {env env' : List (String × Binding)} (hal : Aligned st env st' env')
    (hnd : ND env') {x : String} (hx : x ∈ env.map Prod.fst) {t : Ty} {a : AVal}
    (h : st'.lookup x = some (t, a)) : ∃ a', st.lookup x = some (t, a') := by
  have hnp := not_pushed_of_kept hal hnd hx
  rw [← pushed_kept st st', lookup_append_of_not_mem hnp] at h
  exact AState.lookup_shape hal.2.1 h


/-! ## The call, from outside -/

/-- The result part of `CPost`. -/
def CRes (pg : Program) (fn : Fn) (frame : AState) (vs : List Val) : Option Val × List Val → Prop
  | (res, finals) =>
      (∀ v, res = some v → (fn.params.any (·.isMutable) = false → Conc (callResult pg fn frame) v ∧
        ResPos fn vs v) ∧ Fits v ∧ ∀ t, fn.result = some t → HasTy t v ∧ CloTy pg t v) ∧
      All2 (fun (p : Param) w => Conc ((loanAfter fn frame).get p.name) w ∧ HasTy p.ty w ∧ Fits w ∧
        CloTy pg p.ty w)
        (fn.params.filter (·.isMutable)) finals

/-- **The caller's frame is restored.** A run of `callInner` from the empty
frame that raises no logic panic and returns what `CRes` asks gives `CPost`. -/
theorem callFn_wrap {cx : Ctx} {n : Nat} {fn : Fn} {vs : List Val} {frame : AState} (s : St)
    (hin : fn.params.length = vs.length → Hoare (fun s1 => s1.env = []) (callInner cx n fn vs)
      (fun rf _ => CRes cx.prog fn frame vs rf) (fun e _ => NoLogic e)) :
    CPost cx.prog fn frame vs s.env ((ExceptT.run (callFn cx (n + 1) fn vs)).run s) := by
  have H : Hoare (· = s) (callFn cx (n + 1) fn vs) (fun rf s' => s'.env = s.env ∧ CRes cx.prog fn frame vs rf)
      (fun e s' => s'.env = s.env ∧ NoLogic e) := by
    rw [callFn_eq]
    dsimp only
    split
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨by rw [h], trivial⟩)
        fun _ _ h => h.elim
    rename_i hl
    have hin := hin (by simpa using hl)
    have hQ := relStep_quiet cx n
    have hRQ : ∀ e, RelQuiet e → NoLogic e := by
      intro e he; rcases he with rfl | ⟨m, rfl⟩ | rfl <;> trivial
    -- the lent units released before the frame: `StackExhausted` stays the panic (R-15-CAT-8)
    refine Hoare.bind' (Hoare.stackMut' (P := (· = s)) fun _ => ?_) fun _ => ?_
    · refine Hoare.bind' (Hoare.conseq (releaseUnwind_postG hQ s.env _ _) (fun _ h => by rw [h.1])
        (fun _ _ h => h) (fun _ _ h => ⟨h.1, hRQ _ h.2⟩)) fun p => Hoare.throw' fun _ h => ⟨h.1, ?_⟩
      show p.cls ≠ .logic
      rw [h.2]; simp [Panic.cls, Catalogue.cls]
    -- `StackExhausted` is a resource panic (R-15-CAT-8)
    refine Hoare.frameCall' (fun s0 h0 _ => ?_)
      (fun _ h _ => ⟨by rw [h], by simp [NoLogic, Panic.cls, Catalogue.cls]⟩)
    subst h0
    refine Hoare.unwindMut' (Hoare.conseq hin (fun _ h => by rw [h]) (fun _ _ h => ⟨rfl, h⟩) (fun _ _ h => ⟨rfl, h⟩))
      fun p => ?_
    -- the panic's lent units are released during the unwind; the panic keeps its class
    refine Hoare.bind' (R := fun _ t => NoLogic (.panic p)) (Hoare.bind' Hoare.get'
      fun _ => Hoare.pure' fun _ h => h.1.2) fun us => Hoare.intro fun t0 ht0 => ?_
    refine Hoare.bind' (Hoare.conseq (releaseUnwind_postG hQ t0.env p us) (fun _ h => by rw [h])
      (fun _ _ h => h) (fun _ _ h => ⟨rfl, hRQ _ h.2⟩)) fun p' => Hoare.throw' fun _ h => ⟨rfl, ?_⟩
    show p'.cls ≠ .logic
    rw [h.2]; exact ht0
  have := H s rfl
  revert this
  generalize (ExceptT.run (callFn cx (n + 1) fn vs)).run s = p
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok rf => obtain ⟨res, finals⟩ := rf; exact fun h => ⟨h.1, h.2.1, h.2.2⟩
  | error e => exact fun h => h


/-! ## The frame `ensure` sees -/

theorem lookup_kill {Γ : Env} {xs : List String} {x : String} {vi : VarInfo}
    (h : (killPositions Γ xs).lookup x = some vi) :
    ∃ vi0, Γ.lookup x = some vi0 ∧ vi.ty = vi0.ty ∧ vi.role = vi0.role ∧ (vi.dead = false → vi = vi0) := by
  unfold killPositions at h
  rw [lookup_markDead] at h
  cases hl : Γ.lookup x with
  | none => rw [hl] at h; cases h
  | some vi0 =>
      rw [hl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨vi0, rfl, ?_, ?_, ?_⟩ <;> (split at h <;> subst h <;> simp)

/-- At the end of the body, the frame `ensure` sees satisfies the
expression invariant, for the checker's `ensure` environment. -/
theorem einv_end {p : Program} {fn : Fn} {Γ Γ' : Env} {stE st' : AState}
    {env1 envr envs pre : List (String × Binding)} {rb : Option Env}
    (hcb : checkBlock { prog := p, fn := fn } Γ fn.body = .ok rb) (hndΓ : NDE Γ)
    (hroles : ∀ x vi, Γ.lookup x = some vi → vi.ty.hasPosition = true → vi.role ≠ .withOwner)
    (hsE : SInv pg stE Γ env1) (hat : AtPoint pg stE Γ env1 fn.body st' Γ' envr) (henvr : envr = pre ++ envs)
    (hsub : ∀ x ∈ env1.map Prod.fst, x ∈ envs.map Prod.fst) :
    EInv pg st' (killPositions Γ (lengthChangedIn fn.body)) envs := by
  obtain ⟨hS, hnd', hext, hal⟩ := hat
  have hnde : ND envr := hS.r.nd
  have hnde' : ((pre ++ envs).map Prod.fst).Nodup := by rw [← henvr]; exact hnde
  have suf : ∀ {x b}, envs.lookup x = some b → envr.lookup x = some b := fun h => by
    rw [henvr]; exact lookup_of_suffix hnde' h
  have inE : ∀ {x vi}, Γ.lookup x = some vi → x ∈ env1.map Prod.fst := fun {x vi} h => by
    have := hsE.r.inEnv x (by rw [h]; rfl)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
    exact mem_names_of_lookup hb
  refine ⟨fun x b w hb hw => hS.covers x b w (suf hb) hw,
    fun q hq w hw => hS.r.fits q (henvr ▸ List.mem_append_right pre hq) w hw, ?_, ?_, ?_, ?_⟩
  · intro x vi t a hl hd hst
    obtain ⟨vi0, hl0, -, -, hdd⟩ := lookup_kill hl
    have hvi := hdd hd
    subst hvi
    obtain ⟨a', hst'⟩ := aligned_lookup' hal hnde (inE hl0) hst
    exact hsE.agree x vi t a' hl0 hd hst'
  · intro x vi b w hl hd hb hw
    obtain ⟨vi0, hl0, hty, _, hdd⟩ := lookup_kill hl
    have hvi := hdd hd
    subst hvi
    have hok := hsE.r.posok x vi hl0
    by_cases hp : vi.ty.hasPosition = false
    · exact .free hp
    have hpl : vi.ty.positionList?.isSome := by
      by_cases h1 : ∃ xs, vi.ty = .position xs
      · obtain ⟨xs, h1⟩ := h1; rw [h1]; rfl
      by_cases h2 : ∃ xs, vi.ty = .opt (.position xs)
      · obtain ⟨xs, h2⟩ := h2; rw [h2]; rfl
      exact absurd (positionOk_free hok h1 h2) hp
    have hlc : ∀ xs, vi.ty.positionList? = some xs → xs ∉ lengthChangedIn fn.body := by
      intro xs hxs hm
      obtain ⟨vi', hk, hdk⟩ := killPositions_dead hl0 hxs hm
      rw [hl] at hk; cases hk; rw [hd] at hdk; cases hdk
    have hln : x ∉ loanedIn fn.body := fun hm => hp (checkBlock_lent_nopos hcb hndΓ hm hl0)
    obtain ⟨vi', hl', hd', hty'⟩ := live_keep hext hnd' hl0 hd hpl hlc (fun h => hln (tryLoaned_loaned h))
      (fun h => hroles x vi hl0 (by simpa using hp) h.2)
    have hvr := hS.r.valty x vi' b w hl' hd' (suf hb) hw
    rw [hty'] at hvr
    refine ValTy.move hok (fun xs hxs b' hb' => ?_) hvr
    obtain ⟨vl, el, hvl, _⟩ := hsE.r.posList x vi xs hl0 hxs
    have hm := hsub xs (inE hvl)
    obtain ⟨⟨y, b''⟩, hmem, rfl⟩ := List.mem_map.mp hm
    have hl'' : envs.lookup y = some b'' := by
      have hnds : (envs.map Prod.fst).Nodup := by
        rw [List.map_append] at hnde'; exact (List.nodup_append.mp hnde').2.1
      exact lookup_of_mem_nd hnds hmem
    rw [suf hl''] at hb'; cases hb'; exact hl''
  · intro x vi hl
    obtain ⟨vi0, hl0, hty, _, _⟩ := lookup_kill hl
    rw [hty]; exact hsE.r.posok x vi0 hl0
  · intro x vi b w hl hb hw
    obtain ⟨vi0, hl0, hty, _, _⟩ := lookup_kill hl
    obtain ⟨vi', hl', _, hty', _⟩ := hext.lookup hnd' hl0
    have := hS.r.clo x vi' b w hl' (suf hb) hw
    rw [hty'] at this; rw [hty]; exact this

/-- `ensure` also sees `result`. -/
theorem einv_push_result {st : AState} {Γk : Env} {envs : List (String × Binding)} {t : Ty} {a' : AVal} {v' : Val}
    (h : EInv pg st Γk envs) (hrn : envs.lookup "result" = none) (hc : Conc a' v') (hf : Fits v')
    (hv : ValTy envs t v') (hok : t.positionOk = true) (hcl : CloTy pg t v') :
    EInv pg (("result", t, a') :: st) (("result", ⟨t, .readOnly, false⟩) :: Γk) (("result", ⟨none, some v'⟩) :: envs) := by
  have mv : ∀ {T w}, T.positionOk = true → ValTy envs T w →
      ValTy (("result", (⟨none, some v'⟩ : Binding)) :: envs) T w := fun hok' hw =>
    ValTy.move hok' (fun xs _ b hb => by
      have : xs ≠ "result" := by rintro rfl; rw [hrn] at hb; cases hb
      rw [lookup_cons_ne this]; exact hb) hw
  refine ⟨fun x b w hb hw => ?_, fun q hq w hw => ?_, fun x vi t' a hl hd hst => ?_,
    fun x vi b w hl hd hb hw => ?_, fun x vi hl => ?_, fun x vi b w hl hb hw => ?_⟩
  · by_cases hx : x = "result"
    · subst hx; simp at hb; subst hb; cases hw
      simp only [AState.get, List.lookup_cons, beq_self_eq_true]; exact hc
    · rw [lookup_cons_ne hx] at hb
      have e : (x == "result") = false := by simpa using hx
      simpa only [AState.get, List.lookup_cons, e] using h.covers x b w hb hw
  · rcases List.mem_cons.mp hq with rfl | hq
    · cases hw; exact hf
    · exact h.fits q hq w hw
  · by_cases hx : x = "result"
    · subst hx; simp at hl hst; rw [← hl, ← hst.1]
    · rw [lookup_cons_ne hx] at hl hst; exact h.agree x vi t' a hl hd hst
  · by_cases hx : x = "result"
    · subst hx; simp at hl hb; subst hl; subst hb; cases hw; exact mv hok hv
    · rw [lookup_cons_ne hx] at hl hb; exact mv (h.posok x vi hl) (h.valty x vi b w hl hd hb hw)
  · by_cases hx : x = "result"
    · subst hx; simp at hl; rw [← hl]; exact hok
    · rw [lookup_cons_ne hx] at hl; exact h.posok x vi hl
  · by_cases hx : x = "result"
    · subst hx; simp at hl hb; subst hl; subst hb; cases hw; exact hcl
    · rw [lookup_cons_ne hx] at hl hb; exact h.clo x vi b w hl hb hw


/-! ## The callee's view after the call -/

theorem frame_shape {F : Param × AVal → AState → Except String (ForInStep AState)}
    (hF : ∀ pa fr r, F pa fr = .ok r → ∃ what v', bindTo what pa.1.ty pa.2 = .ok v' ∧
      r = .yield ((pa.1.name ++ "'old", pa.1.ty, v') :: (pa.1.name, pa.1.ty, v') :: fr)) :
    ∀ (ps : List Param) (avs : List AVal) (fr0 fr st0 : AState), ps.length = avs.length →
      AState.shape fr0 = AState.shape st0 → forIn (ps.zip avs) fr0 F = .ok fr →
      AState.shape fr = AState.shape (ps.foldl stepSt st0)
  | [], avs, fr0, fr, st0, _, hs, h => by
      simp only [List.zip_nil_left, List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact hs
  | q :: qs, [], _, _, _, hl, _, _ => by simp at hl
  | q :: qs, a :: avs, fr0, fr, st0, hl, hs, h => by
      rw [List.zip_cons_cons, List.forIn_cons] at h
      cases hr : F (q, a) fr0 with
      | error e => rw [hr] at h; cases h
      | ok r =>
          rw [hr] at h
          obtain ⟨_, v', _, rfl⟩ := hF _ _ _ hr
          simp only [bind, Except.bind] at h
          refine frame_shape hF qs avs _ fr (stepSt st0 q) (by simpa using hl) ?_ h
          simp [AState.shape, stepSt] at hs ⊢
          exact hs

theorem covers_extend {st : AState} {pre rest : List (String × Binding)} (h : Covers st rest)
    (hn : ∀ x, (st.lookup x).isSome → x ∈ rest.map Prod.fst) (hnd : ((pre ++ rest).map Prod.fst).Nodup) :
    Covers st (pre ++ rest) := by
  intro x b w hb hw
  by_cases hx : x ∈ pre.map Prod.fst
  · have hsx : st.lookup x = none := by
      cases hl : st.lookup x with
      | none => rfl
      | some p =>
          have := hn x (by rw [hl]; rfl)
          rw [List.map_append] at hnd
          exact absurd rfl ((List.nodup_append.mp hnd).2.2 x hx x this)
    have : st.get x = .top := by unfold AState.get; rw [hsx]
    rw [this]; exact .top w
  · rw [lookup_append_of_not_mem hx] at hb
    exact h x b w hb hw

theorem havoc_nil (st : AState) : st.havoc [] = st := by
  unfold AState.havoc
  conv => rhs; rw [← List.map_id st]
  exact List.map_congr_left fun p _ => by obtain ⟨y, t, v⟩ := p; simp

/-- The names of the `mutable` parameters. -/
def mutNames (fn : Fn) : List String := (fn.params.filter (·.isMutable)).map (·.name)

theorem loanAfter_eq (fn : Fn) (frame : AState) :
    loanAfter fn frame = (assumeAll (frame.havoc (mutNames fn)) fn.ensure).getD (frame.havoc (mutNames fn)) := by
  have : (frame.map fun (y, t, v) =>
      if fn.params.any (fun p => p.isMutable && p.name == y) then (y, t, topOf t) else (y, t, v)) =
      frame.havoc (mutNames fn) := by
    unfold AState.havoc
    refine List.map_congr_left fun p _ => ?_
    obtain ⟨y, t, v⟩ := p
    have e : fn.params.any (fun p => p.isMutable && p.name == y) = (mutNames fn).contains y := by
      rw [Bool.eq_iff_iff]
      simp [mutNames, List.any_eq_true, List.mem_filter, List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨q, hq, hm, rfl⟩; exact ⟨q, ⟨hq, hm⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hm⟩, rfl⟩; exact ⟨q, hq, hm, rfl⟩
    simp only [e]
  unfold loanAfter
  simp only [this]


theorem finals_ok (s0 : St) : ∀ (L : List Param),
    Hoare (· = s0) (L.mapM (fun x => readVar x.name))
      (fun ws s => s = s0 ∧ All2 (fun (p : Param) w => ∃ b, s0.env.lookup p.name = some b ∧ b.val = some w) L ws)
      (fun e s => s = s0 ∧ NoLogic e)
  | [] => by simp only [List.mapM_nil]; exact Hoare.pure' fun s h => ⟨h, .nil⟩
  | q :: L => by
      simp only [List.mapM_cons]
      refine Hoare.bind' (readVar_post q.name s0) fun w s1 h1 => ?_
      obtain ⟨rfl, b, hb, hv⟩ := h1
      refine Hoare.bind' (finals_ok s1 L) (fun ws s2 h2 => ?_) s1 rfl
      obtain ⟨rfl, hall⟩ := h2
      exact Hoare.pure' (fun s3 h3 => ⟨h3.symm, .cons ⟨b, hb, hv⟩ hall⟩) s2 rfl


/-! ## The phases of a call -/

/-! ## The checker's parameter environment -/

theorem paramsΓ_keep : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ → ∀ {x : String}, x ∉ pnames ps →
    Γ.lookup x = Γ0.lookup x
  | [], Γ0, Γ, h, x, _ => by simp only [ParamsΓ] at h; subst h; rfl
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, x, hx => by
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_append, not_or] at hx
      obtain ⟨h1, h2, h3⟩ := hx
      rw [paramsΓ_keep h (by simpa [pnames] using h3)]
      simp only [pushQ]
      rw [lookup_cons_ne h2, lookup_cons_ne h1]

theorem paramsΓ_lookup : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ → ∀ {x : String} {vi : VarInfo},
    Γ.lookup x = some vi → Γ0.lookup x = some vi ∨ ∃ q ∈ ps,
      (x = q.name ∧ vi = ⟨q.ty, roleOf q, false⟩) ∨ (x = q.name ++ "'old" ∧ vi = ⟨q.ty, .readOnly, false⟩)
  | [], Γ0, Γ, h, x, vi, hl => by simp only [ParamsΓ] at h; subst h; exact .inl hl
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, x, vi, hl => by
      rcases paramsΓ_lookup h hl with h0 | ⟨q', hq', hc⟩
      · simp only [pushQ, List.lookup_cons] at h0
        split at h0
        · rename_i hx; simp at hx h0; subst hx; subst h0
          exact .inr ⟨q, List.mem_cons_self .., .inr ⟨rfl, rfl⟩⟩
        · split at h0
          · rename_i hx; simp at hx h0; subst hx; subst h0
            exact .inr ⟨q, List.mem_cons_self .., .inl ⟨rfl, rfl⟩⟩
          · exact .inl h0
      · exact .inr ⟨q', List.mem_cons_of_mem _ hq', hc⟩

theorem paramsΓ_lookup' : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ → (pnames ps).Nodup → ∀ q ∈ ps,
    Γ.lookup q.name = some ⟨q.ty, roleOf q, false⟩ ∧ Γ.lookup (q.name ++ "'old") = some ⟨q.ty, .readOnly, false⟩
  | [], _, _, _, _, q, hq => by cases hq
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, hnd, q', hq' => by
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.mem_append, not_or] at hnd
      obtain ⟨⟨hne, h1⟩, h2, hnd'⟩ := hnd
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [paramsΓ_keep h (by simpa [pnames] using h1), paramsΓ_keep h (by simpa [pnames] using h2)]
        simp only [pushQ]
        rw [lookup_cons_ne hne]
        simp
      · exact paramsΓ_lookup' h hnd' q' hq'


theorem roleOf_ne_borrower (q : Param) : ∀ src, roleOf q ≠ .borrower src := by
  intro src h
  unfold roleOf at h
  split at h
  · cases h
  · split at h <;> cases h

theorem roleOf_ne_withOwner (q : Param) : roleOf q ≠ .withOwner := by
  intro h
  unfold roleOf at h
  split at h
  · cases h
  · split at h <;> cases h

theorem roleOf_plain {q : Param} (h : roleOf q = .plain) : q.isMutable = true := by
  unfold roleOf at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem mem_mutNames {fn : Fn} {q : Param} (hq : q ∈ fn.params) (hm : q.isMutable = true) :
    q.name ∈ mutNames fn :=
  List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hm⟩, rfl⟩

theorem roleOfL_owner {q : Param} (h : roleOfL q = .withOwner) : q.lent = true := by
  unfold roleOfL at h; split at h
  · assumption
  · exact absurd h (roleOf_ne_withOwner q)

/-- A `mutable` parameter of the lent view is `plain` or lent, and has no position. -/
theorem paramsΓL_mut : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓL ps Γ0 Γ → ∀ q ∈ ps, q.isMutable = true →
    (roleOfL q = .plain ∨ roleOfL q = .withOwner) ∧ q.ty.hasPosition = false
  | [], _, _, _, q, hq, _ => by cases hq
  | a :: ps, Γ0, Γ, ⟨_, hm, h⟩, q, hq, hmu => by
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨?_, hm hmu⟩
        unfold roleOfL roleOf Param.lent
        cases hh : q.ty.hasHandle <;> simp [hh, hmu]
      · exact paramsΓL_mut h q hq hmu

/-- A binding of the lent parameter frame is a parameter or its entry value. -/
theorem paramsΓL_cls {ps : List Param} {Γ : Env} (h : ParamsΓL ps [] Γ) {y : String} {vi : VarInfo}
    (hy : Γ.lookup y = some vi) : ∃ q ∈ ps,
      (y = q.name ∧ vi = ⟨q.ty, roleOfL q, false⟩) ∨ (y = q.name ++ "'old" ∧ vi = ⟨q.ty, .readOnly, q.lent⟩) := by
  rcases paramsΓL_lookup h hy with h0 | h1
  · simp at h0
  · exact h1

/-- The owners of the lent parameter frame are its lent parameters. -/
theorem paramsΓL_owner {ps : List Param} {Γ : Env} (h : ParamsΓL ps [] Γ) {y : String} {vi : VarInfo}
    (hy : Γ.lookup y = some vi) (ho : vi.role = .withOwner) : ∃ q ∈ ps, y = q.name ∧ q.lent = true ∧
      vi = ⟨q.ty, .withOwner, false⟩ := by
  obtain ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := paramsΓL_cls h hy
  · exact ⟨q, hq, rfl, roleOfL_owner ho, by simp only at ho; rw [ho]⟩
  · cases ho

/-- Without lent parameters the frame has no owner. -/
theorem paramsΓL_noOwner {ps : List Param} {Γ : Env} (h : ParamsΓL ps [] Γ) (hnl : ∀ q ∈ ps, q.lent = false) :
    ∀ y vi, Γ.lookup y = some vi → vi.role ≠ .withOwner := fun y vi hy ho => by
  obtain ⟨q, hq, -, hl, -⟩ := paramsΓL_owner h hy ho
  rw [hnl q hq] at hl; cases hl

/-- A live binding of the lent parameter frame is a parameter, or a parameter's entry value that is
not lent. -/
theorem paramsΓL_live {ps : List Param} {Γ : Env} (hP : ParamsΓL ps [] Γ) :
    ∀ x vi, Γ.lookup x = some vi → vi.dead = false → (vi.role = .withOwner → ∃ q ∈ ps, x = q.name ∧ q.lent = true) := by
  intro x vi hl _ ho
  obtain ⟨q, hq, h1, h2, -⟩ := paramsΓL_owner hP hl ho
  exact ⟨q, hq, h1, h2⟩

theorem roleOfL_mut {q : Param} (h : roleOfL q = .plain ∨ roleOfL q = .withOwner) : q.isMutable = true := by
  rcases h with h | h
  · unfold roleOfL at h; split at h
    · cases h
    · exact roleOf_plain h
  · have := roleOfL_owner h; unfold Param.lent at this; simp at this; exact this.1

/-- **The callee's view at the end covers the final frame.** Names the body
assigns are `plain` parameters, so `mutable` ones, which `havoc` forgets. -/
theorem covers_end {p : Program} {fn : Fn} {Γ : Env} {frame : AState} {env1 envs : List (String × Binding)}
    {rb : Option Env} (hP : ParamsΓL fn.params [] Γ) (hcb : checkBlock { prog := p, fn := fn } Γ fn.body = .ok rb)
    (hndΓ : NDE Γ) (hsF : SInv pg frame Γ env1) (hframe : Frame (assignedIn fn.body) env1 envs)
    (hty : ∀ x b t v, envs.lookup x = some b → b.ty = some t → b.val = some v → t.positionOk = true → HasTy t v)
    (hf : EnvFits envs) (hpty : ∀ q ∈ fn.params, ∃ b, env1.lookup q.name = some b ∧ b.ty = some q.ty) :
    Covers (frame.havoc (mutNames fn)) envs := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, hnd⟩ := hframe
  have hnd' : ((pre ++ rest).map Prod.fst).Nodup := hnd
  have hrestn : ∀ x, x ∈ env1.map Prod.fst → x ∈ rest.map Prod.fst := by
    intro x hx
    obtain ⟨⟨y, b⟩, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b', hb'⟩ : ∃ b', env1.lookup y = some b' :=
      Option.isSome_iff_exists.mp (List.lookup_isSome_of_mem' hm)
    have := hall.vrel_names
    rw [this]; exact mem_names_of_lookup hb'
  have hfrn : ∀ x, ((frame.havoc (mutNames fn)).lookup x).isSome → x ∈ rest.map Prod.fst := by
    intro x hx
    rw [AState.lookup_havoc] at hx
    have hx' : (frame.lookup x).isSome := by
      cases h : frame.lookup x with
      | none => rw [h] at hx; cases hx
      | some _ => rfl
    obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hsF.stΓ x hx')
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsF.r.inEnv x (by rw [hvi]; rfl))
    exact hrestn x (mem_names_of_lookup hb)
  refine covers_extend ?_ hfrn hnd'
  intro x b w hb hw
  obtain ⟨b0, hb0, _, hbt, hbv⟩ := All2.lookup_vrel hall hb
  simp only at hbt hbv
  unfold AState.get
  rw [AState.lookup_havoc]
  cases hx : frame.lookup x with
  | none => exact .top _
  | some ta =>
      obtain ⟨t, a⟩ := ta
      simp only [Option.map_some]
      obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hsF.stΓ x (by simp [hx]))
      split
      · rename_i hM
        have hM : x ∈ mutNames fn := by simpa using hM
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hM
        obtain ⟨hqm, hqm'⟩ := List.mem_filter.mp hq
        obtain ⟨b1, hb1, hbt1⟩ := hpty q hqm
        rw [hb0] at hb1; cases hb1
        have ht := hsF.tyEq _ b0 q.ty t a hb0 hbt1 hx
        subst ht
        have hpos := hsF.stPos _ _ a hx
        have hlr : rest.lookup q.name = some b := hb
        exact topOf_conc' hpos (hty _ b _ w (lookup_of_suffix hnd' hlr) (hbt.trans hbt1) hw hpos)
          (hf.lookup (lookup_of_suffix hnd' hlr) hw)
      · rename_i hM
        have hM : x ∉ mutNames fn := by simpa using hM
        rcases hbv with hbv | hbv | hbv
        · have := hsF.covers x b0 w hb0 (hbv ▸ hw)
          unfold AState.get at this
          rw [hx] at this
          exact this
        · rw [hbv] at hw; cases hw
        · exfalso
          have hro := checkBlock_assigned_role hcb hndΓ hbv hvi
          rcases paramsΓL_lookup hP hvi with h0 | ⟨q, hq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · simp at h0
          · rcases hro with hro | ⟨_, hro⟩ | ⟨hro, _⟩
            · exact hM (mem_mutNames hq (roleOfL_mut (.inl hro)))
            · unfold roleOfL at hro
              split at hro
              · cases hro
              · exact roleOf_ne_borrower q _ hro
            · exact hM (mem_mutNames hq (roleOfL_mut (.inr hro)))
          · rcases hro with hro | ⟨_, hro⟩ | ⟨hro, _⟩ <;> cases hro


theorem unless_loop {st : AState} {msg : Expr → String} : ∀ {l : List Expr} {u : PUnit},
    (forIn l PUnit.unit (fun r (_ : PUnit) =>
        if proven st r = true then pure (ForInStep.yield PUnit.unit)
        else do
          unproven (msg r)
          pure (ForInStep.yield PUnit.unit)) : P PUnit) = .ok u →
      ∀ r ∈ l, proven st r = true
  | [], _, _, r, hr => by cases hr
  | c :: l, u, h, r, hr => by
      rw [List.forIn_cons] at h
      by_cases hc : proven st c = true
      · simp only [hc, if_true] at h
        simp only [bind, Except.bind, pure, Except.pure] at h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hc
        · exact unless_loop h r hr
      · simp [hc, unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem unless_loopX {st : AState} {p : Program} {msg : Expr → String} : ∀ {l : List Expr} {u : PUnit},
    (forIn l PUnit.unit (fun r (_ : PUnit) =>
        if proven st (expandC p r) = true then pure (ForInStep.yield PUnit.unit)
        else do
          unproven (msg r)
          pure (ForInStep.yield PUnit.unit)) : P PUnit) = .ok u →
      ∀ r ∈ l, proven st (expandC p r) = true
  | [], _, _, r, hr => by cases hr
  | c :: l, u, h, r, hr => by
      rw [List.forIn_cons] at h
      by_cases hc : proven st (expandC p c) = true
      · simp only [hc, if_true] at h
        simp only [bind, Except.bind, pure, Except.pure] at h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hc
        · exact unless_loopX h r hr
      · simp [hc, unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem unless_loopB {g : Expr → Bool} {msg : Expr → String} : ∀ {l : List Expr} {u : PUnit},
    (forIn l PUnit.unit (fun r (_ : PUnit) =>
        if g r = true then pure (ForInStep.yield PUnit.unit)
        else do
          unproven (msg r)
          pure (ForInStep.yield PUnit.unit)) : P PUnit) = .ok u →
      ∀ r ∈ l, g r = true
  | [], _, _, r, hr => by cases hr
  | c :: l, u, h, r, hr => by
      rw [List.forIn_cons] at h
      by_cases hc : g c = true
      · simp only [hc, if_true] at h
        simp only [bind, Except.bind, pure, Except.pure] at h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hc
        · exact unless_loopB h r hr
      · simp [hc, unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem proveRequires_ok {f : Fn} {st : AState} (h : proveRequires f st = .ok ()) :
    ∀ r ∈ f.require, proven st r = true := by
  unfold proveRequires at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨u, h, _⟩ := h
  exact unless_loop h

/-- The empty analysis state covers every frame (each variable is `.top`). -/
theorem covers_nil (env : List (String × Binding)) : Covers [] env := by
  intro x b v _ _
  show Conc (match ([] : AState).lookup x with | some (_, v) => v | none => .top) v
  exact .top _

/-- The facts at a return, a local eliminated (`ensProj`), hold where the `ensure` is
evaluated: the body's facts (none over `result`, which the return frame does not bind) and
those of `result = e` hold of the frame with `result` bound, so do their sums (`combos`) and
normal forms, and the ones over `names` of any frame binding those names alike. -/
theorem fholds_ensProj {pg : Program} {names : List String} {fs rf : RelDom.Facts}
    {envr env' : List (String × Binding)} {b : Binding}
    (hF : RelDom.FHolds pg fs envr) (hR : RelDom.FHolds pg rf (("result", b) :: envr))
    (hl : ∀ y ∈ names, env'.lookup y = (("result", b) :: envr).lookup y) :
    RelDom.FHolds pg (ensProj names fs rf) env' := by
  have hK : RelDom.FHolds pg (RelDom.kill "result" fs) (("result", b) :: envr) :=
    RelDom.fholds_kill (covers_nil envr) (fun y hy => lookup_cons_ne hy) hF
  have hA := RelDom.fholds_append hK hR
  have hC : RelDom.FHolds pg ((RelDom.combos (RelDom.kill "result" fs ++ rf)).map RelDom.Lin.norm ++
      RelDom.elimStep1 (RelDom.kill "result" fs ++ rf) (RelDom.kill "result" fs ++ rf))
      (("result", b) :: envr) := by
    intro ρ hρ f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      rw [RelDom.Lin.eval_norm]
      exact RelDom.combos_sound (hA ρ hρ) g hg
    · obtain ⟨d, hdm, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨g, hgm, he⟩ := List.mem_filterMap.mp hm
      exact RelDom.elimPair_sound he (hA ρ hρ d hdm) (hA ρ hρ g hgm)
  exact fun ρ hρ f hf => RelDom.fholds_keepIn hl hC ρ hρ f (List.mem_of_mem_take hf)

/-- `ensProj` at a return of a procedure: no `result`, the body's facts alone. -/
theorem fholds_ensProj0 {pg : Program} {names : List String} {fs : RelDom.Facts}
    {envr env' : List (String × Binding)}
    (hF : RelDom.FHolds pg fs envr) (hl : ∀ y ∈ names, env'.lookup y = envr.lookup y) :
    RelDom.FHolds pg (ensProj names fs []) env' := by
  have hK : RelDom.FHolds pg (RelDom.kill "result" fs) envr :=
    RelDom.fholds_kill (covers_nil envr) (fun _ _ => rfl) hF
  have hK' : RelDom.FHolds pg (RelDom.kill "result" fs ++ []) envr := by rw [List.append_nil]; exact hK
  have hC : RelDom.FHolds pg ((RelDom.combos (RelDom.kill "result" fs ++ [])).map RelDom.Lin.norm ++
      RelDom.elimStep1 (RelDom.kill "result" fs ++ []) (RelDom.kill "result" fs ++ [])) envr := by
    intro ρ hρ f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      rw [RelDom.Lin.eval_norm]
      exact RelDom.combos_sound (hK' ρ hρ) g hg
    · obtain ⟨d, hdm, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨g, hgm, he⟩ := List.mem_filterMap.mp hm
      exact RelDom.elimPair_sound he (hK' ρ hρ d hdm) (hK' ρ hρ g hgm)
  exact fun ρ hρ f hf => RelDom.fholds_keepIn hl hC ρ hρ f (List.mem_of_mem_take hf)

/-- The facts of `ensProjU` of facts that hold hold where the names are bound alike. -/
theorem fholds_ensProjU {pg : Program} {names : List String} {u : RelDom.Facts}
    {env0 env' : List (String × Binding)}
    (hU : RelDom.FHolds pg u env0) (hl : ∀ y ∈ names, env'.lookup y = env0.lookup y) :
    RelDom.FHolds pg (ensProjU names u) env' := by
  have hC : RelDom.FHolds pg ((RelDom.combos u).map RelDom.Lin.norm ++ RelDom.elimStep1 u u) env0 := by
    intro ρ hρ f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      rw [RelDom.Lin.eval_norm]
      exact RelDom.combos_sound (hU ρ hρ) g hg
    · obtain ⟨d, hdm, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨g, hgm, he⟩ := List.mem_filterMap.mp hm
      exact RelDom.elimPair_sound he (hU ρ hρ d hdm) (hU ρ hρ g hgm)
  exact fun ρ hρ f hf => RelDom.fholds_keepIn hl hC ρ hρ f (List.mem_of_mem_take hf)

/-- The cone of facts that hold: a sublist. -/
theorem fholds_coneOf {pg : Program} {goal fs : RelDom.Facts} {env : List (String × Binding)}
    (h : RelDom.FHolds pg fs env) : RelDom.FHolds pg (coneOf goal fs) env :=
  fun ρ hρ f hf => h ρ hρ f (List.mem_filter.mp hf).1

/-- The facts a return point gives with `result` bound: those of the body (none over `result`) and
those of `result = e`. -/
theorem fholds_ensU {pg : Program} {fs rf : RelDom.Facts} {envr : List (String × Binding)} {b : Binding}
    (hF : RelDom.FHolds pg fs envr) (hR : RelDom.FHolds pg rf (("result", b) :: envr)) :
    RelDom.FHolds pg (RelDom.kill "result" fs ++ rf) (("result", b) :: envr) :=
  RelDom.fholds_append (RelDom.fholds_kill (covers_nil envr) (fun y hy => lookup_cons_ne hy) hF) hR

/-- The same at a return of a procedure: the body's facts alone. -/
theorem fholds_ensU0 {pg : Program} {fs : RelDom.Facts} {envr : List (String × Binding)}
    (hF : RelDom.FHolds pg fs envr) : RelDom.FHolds pg (RelDom.kill "result" fs ++ []) envr := by
  rw [List.append_nil]
  exact RelDom.fholds_kill (covers_nil envr) (fun _ _ => rfl) hF

/-- The facts each operand of an `ensure` is tested with hold (`ensFacts`). -/
theorem fholds_ensFactsAt {pg : Program} {fc : PCx} {fs rf : RelDom.Facts} {kv : Option Val}
    {result : Option AVal} {st : AState} {e c : Expr} {env0 env' : List (String × Binding)}
    (hK : RelDom.FHolds pg (RelDom.keepIn (ensNames fc.fn) fs ++ RelDom.keepIn ("result" :: ensNames fc.fn) rf) env')
    (hU : RelDom.FHolds pg (RelDom.kill "result" fs ++ rf) env0)
    (hl : ∀ y ∈ ensProjNames fc.fn result, env'.lookup y = env0.lookup y)
    (hV : RelDom.FHolds pg (callVals fc.prog (ensSigma fc.fn kv) (RelDom.condFacts fc.prog st e false)) env') :
    RelDom.FHolds pg (ensFactsAt fc fs kv rf result st e c) env' :=
  RelDom.fholds_append (RelDom.fholds_append (fholds_coneOf hK) (fholds_ensProjU (fholds_coneOf hU) hl)) hV

/-- The original ensures were checked for expression obligations, and the
    requested clauses were proven from the return state and facts. -/
theorem proveEnsuresFor_ok {fc : PCx} {checks : List Expr} {fs : RelDom.Facts}
    {kv : Option Val} {st : AState} {res : Option AVal} {rf : RelDom.Facts}
    (h : proveEnsuresFor fc checks fs kv st res rf = .ok ()) :
    ∃ st', (∃ o, acheckAll fc st' fc.fn.ensure = .ok o) ∧ (∀ e ∈ checks, (proven st' (expandC fc.prog e) ||
      provenFPm fc (ensFactsAt fc fs kv rf res st' e) st' e) = true) ∧
      (∀ t v, fc.fn.result = some t → res = some v → st' = ("result", t, v) :: st) ∧ (res = none → st' = st) := by
  unfold proveEnsuresFor at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨o, ho, u, h, _⟩ := h
  refine ⟨_, ⟨o, ho⟩, unless_loopB h, fun t v ht hv => by rw [ht, hv], fun hv => ?_⟩
  subst hv
  split <;> simp_all

theorem proveEnsures_ok {fc : PCx} {fs : RelDom.Facts} {kv : Option Val} {st : AState} {res : Option AVal}
    {rf : RelDom.Facts} (h : proveEnsures fc fs kv st res rf = .ok ()) :
    ∃ st', (∃ o, acheckAll fc st' fc.fn.ensure = .ok o) ∧ (∀ e ∈ fc.fn.ensure, (proven st' (expandC fc.prog e) ||
      provenFPm fc (ensFactsAt fc fs kv rf res st' e) st' e) = true) ∧
      (∀ t v, fc.fn.result = some t → res = some v → st' = ("result", t, v) :: st) ∧ (res = none → st' = st) :=
  proveEnsuresFor_ok h


/-! ## Helpers for the end of a call -/

theorem All2.imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, (∀ a b, a ∈ l1 → R a b → S a b) → All2 R l1 l2 → All2 S l1 l2
  | _, _, _, .nil => .nil
  | a :: _, _, h, .cons hr rs => .cons (h a _ (List.mem_cons_self ..) hr)
      (All2.imp_mem (fun a' b' hm hr' => h a' b' (List.mem_cons_of_mem _ hm) hr') rs)

theorem covers_cons_fresh {st : AState} {envs : List (String × Binding)} {x : String} {b : Binding}
    (h : Covers st envs) (hx : st.lookup x = none) : Covers st ((x, b) :: envs) := by
  intro y b' w hb hw
  by_cases hy : y = x
  · subst hy
    have : st.get y = .top := by unfold AState.get; rw [hx]
    rw [this]; exact .top w
  · rw [lookup_cons_ne hy] at hb; exact h y b' w hb hw

theorem covers_push {st : AState} {envs : List (String × Binding)} {x : String} {t : Ty} {a : AVal} {v : Val}
    (h : Covers st envs) (hc : Conc a v) : Covers ((x, t, a) :: st) ((x, ⟨none, some v⟩) :: envs) := by
  intro y b w hb hw
  by_cases hy : y = x
  · subst hy; simp at hb; subst hb; cases hw
    simp only [AState.get, List.lookup_cons, beq_self_eq_true]; exact hc
  · rw [lookup_cons_ne hy] at hb
    have e : (y == x) = false := by simpa using hy
    simpa only [AState.get, List.lookup_cons, e] using h y b w hb hw

theorem mutNames_nil {fn : Fn} (h : fn.params.any (·.isMutable) = false) : mutNames fn = [] := by
  unfold mutNames
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro q hq hm
  have := List.any_eq_false.mp h q hq
  simp_all

theorem conf_list {el : Ty} {v w : Val} (h : ConfOK (.list el) v w) :
    ∃ ls ls', v = .list ls ∧ w = .list ls' ∧ ls'.length = ls.length := by
  obtain ⟨s1, s2, h⟩ := h
  cases v with
  | list ls =>
      obtain ⟨ls', rfl, hl⟩ := conform_list_length h
      exact ⟨ls, ls', rfl, rfl, hl⟩
  | _ =>
      simp [conform, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
        StateT.pure] at h
      exact absurd (congrArg Prod.fst h) (by simp)


/-- The tail of a call: `ensure`, then the finals. -/
theorem tail_ok {cx : Ctx} {n : Nat} (ho : OracleFits cx) (ihE : ExprOK cx n) {fcP : PCx} {fcC : FnCx}
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) {fn : Fn} {frame : AState} {vs : List Val}
    {sti : AState} {Γd : Env} {o : Option AState} (res : Option Val) (s4 : St)
    (hE : EInv cx.prog sti Γd s4.env) (hpr : ∀ e ∈ fn.ensure, ¬ Evals cx s4.env e (.bool false))
    (hck : ∀ e ∈ fn.ensure, check fcC Γd false e .boolean = .ok ()) (hac : acheckAll fcP sti fn.ensure = .ok o)
    (hres : (∀ e ∈ fn.ensure, Evals cx s4.env e (.bool true)) → ∀ v, res = some v →
      (fn.params.any (·.isMutable) = false → Conc (callResult cx.prog fn frame) v ∧ ResPos fn vs v) ∧ Fits v ∧
        ∀ t, fn.result = some t → HasTy t v ∧ CloTy cx.prog t v)
    (hfin : (∀ e ∈ fn.ensure, Evals cx s4.env e (.bool true)) → ∀ q ∈ fn.params.filter (·.isMutable),
      ∀ b w, s4.env.lookup q.name = some b → b.val = some w →
        Conc ((loanAfter fn frame).get q.name) w ∧ HasTy q.ty w ∧ Fits w ∧ CloTy cx.prog q.ty w) :
    Hoare (· = s4) (do
        forIn fn.ensure PUnit.unit fun c _ => do
          match ← evalExpr cx n c with
          | .bool true => pure (ForInStep.yield PUnit.unit)
          | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
          | _ => do stuck "ensure is not Boolean"; pure (ForInStep.yield PUnit.unit)
        let finals ← (fn.params.filter (·.isMutable)).mapM (fun x => readVar x.name)
        pure (res, finals))
      (fun rf _ => CRes cx.prog fn frame vs rf) (fun e _ => NoLogic e) := by
  refine Hoare.bind' (R := fun _ s => s.env = s4.env ∧ ∀ e ∈ fn.ensure, Evals cx s4.env e (.bool true))
    (fun s hs => ?_) fun _ s5 h5 => ?_
  · subst hs
    exact post_mono (fun _ _ h => h) (fun _ _ h => h.2)
      (checks_okE "ensure is not Boolean" ho ihE hP hC fn.ensure sti s o hE hpr hck hac)
  obtain ⟨he5, hev⟩ := h5
  refine Hoare.bind' (Hoare.conseq (finals_ok s5 _) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.2))
    (fun ws s6 h6 => ?_) s5 rfl
  obtain ⟨rfl, hall⟩ := h6
  refine Hoare.pure' (fun s7 _ => ⟨hres hev, ?_⟩) s6 rfl
  refine All2.imp_mem (fun q w hq ⟨b, hb, hw⟩ => hfin hev q hq b w (he5 ▸ hb) hw) hall


theorem end_lookup {A : List String} {env1 envs : List (String × Binding)} (hfr : Frame A env1 envs)
    {x : String} (hx : x ∈ env1.map Prod.fst) {b : Binding} (hb : envs.lookup x = some b) :
    ∃ b0, env1.lookup x = some b0 ∧ VRel A (x, b0) (x, b) := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, hnd⟩ := hfr
  have hxr : x ∈ rest.map Prod.fst := by rw [hall.vrel_names]; exact hx
  have hxp : x ∉ pre.map Prod.fst := by
    intro hp
    have hnd' : ((pre ++ rest).map Prod.fst).Nodup := hnd
    rw [List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 x hp x hxr rfl
  rw [lookup_append_of_not_mem hxp] at hb
  exact All2.lookup_vrel hall hb

theorem frame_names {A : List String} {env1 envs : List (String × Binding)} (hfr : Frame A env1 envs) :
    ∀ x ∈ env1.map Prod.fst, x ∈ envs.map Prod.fst := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, _⟩ := hfr
  intro x hx
  rw [List.map_append]
  exact List.mem_append_right _ (by rw [hall.vrel_names]; exact hx)

theorem retainedEndLookup {A : List String} {entry atReturn after : List (String × Binding)}
    {x : String} {initial : Binding}
    (frame : Frame A entry after) (suffix : after.lookup x = atReturn.lookup x)
    (start : entry.lookup x = some initial) (unchanged : x ∉ A)
    (live : ∃ w, (atReturn.lookup x).bind (·.val) = some w) :
    (atReturn.lookup x).bind (·.val) = (entry.lookup x).bind (·.val) := by
  obtain ⟨w, hlive⟩ := live
  cases hr : atReturn.lookup x with
  | none => simp [hr] at hlive
  | some b =>
      obtain ⟨before, lookup, _, _, h⟩ := end_lookup frame (mem_names_of_lookup start) (suffix.trans hr)
      rw [start] at lookup
      cases lookup
      have hw : b.val = some w := by simpa [hr] using hlive
      rcases h with same | dead | assigned
      · simpa [start] using same
      · rw [hw] at dead; cases dead
      · exact (unchanged assigned).elim

theorem paramsΓ_live {ps : List Param} {Γ : Env} (hP : ParamsΓ ps [] Γ) :
    ∀ x vi, Γ.lookup x = some vi → vi.dead = false ∧ vi.role ≠ .withOwner := by
  intro x vi hl
  rcases paramsΓ_lookup hP hl with h0 | ⟨q, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · simp at h0
  · refine ⟨rfl, ?_⟩
    unfold roleOf
    split
    · simp
    · split <;> simp
  · exact ⟨rfl, by simp⟩


/-- What the end of the body leaves, for `endPhase`. -/
def EndRes (pg : Program) (fcP : PCx) (fn : Fn) (st' : AState) (envr envs : List (String × Binding)) :
    Option Val → Prop
  | none => fn.result = none ∧ ∃ fs, RelDom.FHolds pg fs envr ∧ proveEnsures fcP fs none st' none = .ok ()
  | some v => ∃ t a', fn.result = some t ∧ Conc a' v ∧ Fits v ∧ HasTy t v ∧ ValTy envs t v ∧
      (∃ fs kv rf, RelDom.FHolds pg fs envr ∧ (∀ w, kv = some w → v = w) ∧
        RelDom.FHolds pg rf (("result", ⟨none, some v⟩) :: envr) ∧
        ReturnEnsuresEvidence fcP t v envr fs kv st' a' rf) ∧ CloTy pg t v

/-- **The end of a call.** -/
theorem endPhase_ok {cx : Ctx} {n : Nat} (ho : OracleFits cx) (ihE : ExprOK cx n) {fn : Fn} {Γ Γ' : Env}
    {frame stE st' : AState} {vs : List Val} {env1 envr pre : List (String × Binding)} {res : Option Val}
    {s3 : St} {rb : Option Env}
    (hchk : FnCheckedL cx.prog fn Γ) (hcb : checkBlock { prog := cx.prog, fn := fn } Γ fn.body = .ok rb)
    (hndΓ : NDE Γ) (hnodup : (pnames fn.params).Nodup)
    (hsE : SInv cx.prog stE Γ env1) (hsF : SInv cx.prog frame Γ env1)
    (hpf : PFacts fn.params vs env1) (hlen : fn.params.length = vs.length)
    (hframe : Frame (assignedIn fn.body) env1 s3.env)
    (hat : AtPoint cx.prog stE Γ env1 fn.body st' Γ' envr) (henvr : envr = pre ++ s3.env)
    (hreq : ∀ c ∈ fn.require, Evals cx env1 c (.bool true))
    (hres : EndRes cx.prog { prog := cx.prog, fn := fn } fn st' envr s3.env res) :
    Hoare (· = s3) (endPhase cx n fn res) (fun rf _ => CRes cx.prog fn frame vs rf) (fun e _ => NoLogic e) := by
  have hP := hchk.params
  have hsub := frame_names hframe
  have hroles : ∀ x vi, Γ.lookup x = some vi → vi.ty.hasPosition = true → vi.role ≠ .withOwner := by
    intro x vi h hpos ho
    obtain ⟨q, hq, rfl, hl, rfl⟩ := paramsΓL_owner hP h ho
    have hm : q.isMutable = true := by simp [Param.lent] at hl; exact hl.1
    rw [(paramsΓL_mut hP q hq hm).2] at hpos; cases hpos
  have hE0 := einv_end hcb hndΓ hroles hsE hat henvr hsub
  have hndr : ((pre ++ s3.env).map Prod.fst).Nodup := by rw [← henvr]; exact hat.1.r.nd
  have suf : ∀ {x b}, s3.env.lookup x = some b → envr.lookup x = some b := fun h => by
    rw [henvr]; exact lookup_of_suffix hndr h
  have hfE : EnvFits s3.env := fun q hq w hw => hat.1.r.fits q (henvr ▸ List.mem_append_right pre hq) w hw
  have hty : ∀ x b t v, s3.env.lookup x = some b → b.ty = some t → b.val = some v → t.positionOk = true →
      HasTy t v := fun x b t v hb ht hv hok => hat.1.r.hasTy x b t v (suf hb) ht hv hok
  -- each parameter's entry binding
  have hent : ∀ q ∈ fn.params, ∃ (i : Nat) (v w : Val), fn.params[i]? = some q ∧ vs[i]? = some v ∧ ConfOK q.ty v w ∧
      env1.lookup q.name = some ⟨some q.ty, some w⟩ ∧ env1.lookup (q.name ++ "'old") = some ⟨none, some w⟩ := by
    intro q hq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    have hlt : i < vs.length := by
      by_cases h : i < fn.params.length
      · omega
      · rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    obtain ⟨w, hc, h1, h2⟩ := hpf i q _ hi (List.getElem?_eq_getElem hlt)
    exact ⟨i, _, w, hi, List.getElem?_eq_getElem hlt, hc, h1, h2⟩
  have hpty : ∀ q ∈ fn.params, ∃ b, env1.lookup q.name = some b ∧ b.ty = some q.ty := by
    intro q hq
    obtain ⟨_, _, _, _, _, _, h1, _⟩ := hent q hq
    exact ⟨_, h1, rfl⟩
  have hcovE := covers_end hP hcb hndΓ hsF hframe hty hfE hpty
  -- the end binding of a parameter: its type, and a value of it
  have hfinb : ∀ q ∈ fn.params, ∀ b w, s3.env.lookup q.name = some b → b.val = some w →
      HasTy q.ty w ∧ Fits w ∧ CloTy cx.prog q.ty w := by
    intro q hq b w hb hw
    obtain ⟨_, _, _, _, _, _, h1, _⟩ := hent q hq
    obtain ⟨b0, hb0, _, hbt, _⟩ := end_lookup hframe (mem_names_of_lookup h1) hb
    rw [h1] at hb0; cases hb0
    have hΓq := (paramsΓL_lookup' hP hnodup q hq).1
    have hok := hsE.r.posok _ _ hΓq
    obtain ⟨vq, hlq, _, htq, _⟩ := hat.2.2.1.lookup hat.2.1 hΓq
    have hcq := hat.1.r.clo q.name vq b w hlq (suf hb) hw
    rw [htq] at hcq
    exact ⟨hty _ b q.ty w hb hbt hw hok, hfE.lookup hb hw, hcq⟩
  have hfin : ∀ (envE : List (String × Binding)), EnvFits envE → Covers (frame.havoc (mutNames fn)) envE →
      (∀ e ∈ fn.ensure, Evals cx envE e (.bool true)) →
      (∀ q ∈ fn.params, ∀ b, envE.lookup q.name = some b → s3.env.lookup q.name = some b) →
      ∀ q ∈ fn.params.filter (·.isMutable), ∀ b w, envE.lookup q.name = some b → b.val = some w →
        Conc ((loanAfter fn frame).get q.name) w ∧ HasTy q.ty w ∧ Fits w ∧ CloTy cx.prog q.ty w := by
    intro envE hfE' hcov hev hsame q hq b w hb hw
    have hq' := (List.mem_filter.mp hq).1
    obtain ⟨stA, has, hcovA⟩ := assumeAll_sound ho hfE' fn.ensure _ hcov hev
    rw [loanAfter_eq, has]
    exact ⟨hcovA q.name b w hb hw, hfinb q hq' b w (hsame q hq' b hb) hw⟩
  have notres : ∀ {x}, x ∈ env1.map Prod.fst → s3.env.lookup "result" = none → x ≠ "result" := by
    rintro x hx hrn rfl
    obtain ⟨⟨y, b⟩, hm, hy⟩ := List.mem_map.mp (hsub _ hx)
    simp only at hy; subst hy
    have := List.lookup_isSome_of_mem' hm
    rw [hrn] at this; cases this
  -- the parameters and their `'old` copies are bound at the return point as at the end
  have hkeep : ∀ y ∈ ensNames fn, s3.env.lookup y = envr.lookup y := by
    intro y hy
    have hy1 : y ∈ env1.map Prod.fst := by
      simp only [ensNames, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hy
      obtain ⟨q, hq, rfl | rfl⟩ := hy
      · obtain ⟨_, _, _, _, _, _, h1, _⟩ := hent q hq; exact mem_names_of_lookup h1
      · obtain ⟨_, _, _, _, _, _, _, h2⟩ := hent q hq; exact mem_names_of_lookup h2
    obtain ⟨⟨z, b⟩, hm, hz⟩ := List.mem_map.mp (hsub _ hy1)
    simp only at hz; subst hz
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (List.lookup_isSome_of_mem' hm)
    rw [hb', suf hb']
  have hy1' : ∀ y ∈ ensNames fn, y ∈ env1.map Prod.fst := by
    intro y hy
    simp only [ensNames, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hy
    obtain ⟨q, hq, rfl | rfl⟩ := hy
    · obtain ⟨_, _, _, _, _, _, h1, _⟩ := hent q hq; exact mem_names_of_lookup h1
    · obtain ⟨_, _, _, _, _, _, _, h2⟩ := hent q hq; exact mem_names_of_lookup h2
  cases res with
  | none =>
      obtain ⟨hrn0, fs, hF, hpe⟩ := hres
      obtain ⟨st'', ⟨o, hac⟩, hpr0, _, hst⟩ := proveEnsures_ok hpe
      have := hst rfl; subst this
      have hpr : ∀ e ∈ fn.ensure, ¬ Evals cx s3.env e (.bool false) := fun e he => by
        rcases Bool.or_eq_true_iff.mp (hpr0 e he) with h | h
        · exact provenX_sound ho rfl hE0.covers hE0.fits h
        · have hpn : ensProjNames fn none = ensNames fn := by
            unfold ensProjNames; cases fn.result <;> rfl
          refine provenFPm_sound ho hE0.covers hE0.fits ?_ rfl h
          intro c
          exact fholds_ensFactsAt (RelDom.fholds_append (RelDom.fholds_keepIn hkeep hF)
            (by simp only [RelDom.keepIn, List.filter_nil]; exact RelDom.fholds_nil))
            (fholds_ensU0 hF) (fun y hy => by rw [hpn] at hy; exact hkeep y hy)
            (callVals_fholds (by simp [ensSigma, hrn0]) _)
      have hck : ∀ e ∈ fn.ensure, check { prog := cx.prog, fn := fn } (killPositions Γ (lengthChangedIn fn.body))
          false e .boolean = .ok () := by
        intro e he; have := hchk.ensure e he; simpa [ensureEnv, hrn0] using this
      unfold endPhase
      dsimp only
      exact tail_ok ho ihE rfl rfl none s3 hE0 hpr hck hac (fun _ v hv => by cases hv)
        (fun hev q hq b w hb hw => hfin s3.env hfE hcovE hev (fun _ _ _ h => h) q hq b w hb hw)
  | some v =>
      obtain ⟨t, a', hrt, hca, hfv, hht, hvt, ⟨fs, kv, rf, hF, hkv, hR, hpe⟩, hclv⟩ := hres
      have checksCover : ∃ checks,
          proveEnsuresFor {prog := cx.prog, fn := fn} checks fs kv st' (some a') rf = .ok () ∧
          ((∀ e ∈ checks, ¬ Evals cx (("result", ⟨none, some v⟩) :: s3.env) e (.bool false)) →
            ∀ e ∈ fn.ensure, ¬ Evals cx (("result", ⟨none, some v⟩) :: s3.env) e (.bool false)) := by
        rcases hpe with baseline | ⟨returned, plan, shape, checked, live, copy⟩
        · exact ⟨fn.ensure, baseline, fun h => h⟩
        · refine ⟨plan.affected ++ plan.others, checked, fun guarded e member => ?_⟩
          obtain ⟨ensures, source, untouched, required, _, _, body⟩ := returnInvariantPlan_spec shape
          rw [ensures] at member
          rcases List.mem_cons.mp member with rfl | other
          · obtain ⟨good, expansion⟩ := invariantFieldBody_spec body
            have sourceName : plan.param.name ∈ ensNames fn := by
              simp only [ensNames, List.mem_flatMap]
              exact ⟨plan.param, source, by simp⟩
            obtain ⟨_, _, _, _, _, _, atEntry, _⟩ := hent plan.param source
            have same := retainedEndLookup hframe (hkeep _ sourceName) atEntry untouched live
            apply retainedWrapperNoFalse (expansion plan.param.name) (expansion "result")
              (predOkFlatten good) (hreq _ required) (preserved := plan.copied)
            · intro f hf
              change RelDom.pathValA (("result", ⟨none, some v⟩) :: s3.env) ("result", [f]) =
                RelDom.pathValA env1 (plan.param.name, [f])
              calc
                _ = RelDom.pathValA (("result", ⟨none, some v⟩) :: envr) ("result", [f]) := by
                  simp [RelDom.pathValA, List.lookup_cons]
                _ = RelDom.pathValA envr (plan.param.name, [f]) := copy f hf
                _ = _ := by simp only [RelDom.pathValA, same]
            · intro leaf hm affected
              apply guarded
              apply List.mem_append_left
              apply List.mem_map_of_mem
              apply List.mem_filter.mpr
              refine ⟨hm, ?_⟩
              simpa [List.all_eq_true, List.contains_iff_mem] using affected
          · exact guarded e (List.mem_append_right _ other)
      obtain ⟨checks, checked, complete⟩ := checksCover
      obtain ⟨st'', ⟨o, hac⟩, hpr0, hst, _⟩ := proveEnsuresFor_ok checked
      have := hst t a' hrt rfl; subst this
      have hok := (hchk.result t hrt).1
      have hck : ∀ e ∈ fn.ensure, check { prog := cx.prog, fn := fn }
          (("result", ⟨t, .readOnly, false⟩) :: killPositions Γ (lengthChangedIn fn.body)) false e .boolean = .ok () := by
        intro e he; have := hchk.ensure e he; simpa [ensureEnv, hrt] using this
      unfold endPhase
      dsimp only
      refine Hoare.bind' (Hoare.conseq (declare_post (x := "result") (ty := none) (v := v) s3) (fun _ h => h)
        (fun _ _ h => h) (fun _ _ h => by obtain ⟨_, m, rfl⟩ := h; trivial)) (fun u s4 h4 => ?_)
      obtain ⟨hrn, he4⟩ := h4
      have hE4 : EInv cx.prog (("result", t, a') :: st')
          (("result", ⟨t, .readOnly, false⟩) :: killPositions Γ (lengthChangedIn fn.body)) s4.env := by
        rw [he4]; exact einv_push_result hE0 hrn hca hfv hvt hok hclv
      have hfE4 : EnvFits s4.env := by
        rw [he4]; intro q hq w hw
        rcases List.mem_cons.mp hq with rfl | hq
        · cases hw; exact hfv
        · exact hfE q hq w hw
      have hrf : (frame.havoc (mutNames fn)).lookup "result" = none := by
        rw [AState.lookup_havoc]
        cases hfl : frame.lookup "result" with
        | none => rfl
        | some _ =>
            exfalso
            obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hsF.stΓ "result" (by rw [hfl]; rfl))
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsF.r.inEnv "result" (by rw [hvi]; rfl))
            exact notres (mem_names_of_lookup hb) hrn rfl
      have hsame : ∀ q ∈ fn.params, ∀ b, s4.env.lookup q.name = some b → s3.env.lookup q.name = some b := by
        intro q hq b hb
        obtain ⟨_, _, _, _, _, _, h1, _⟩ := hent q hq
        rw [he4, lookup_cons_ne (notres (mem_names_of_lookup h1) hrn)] at hb
        exact hb
      have hkeep4 : ∀ y ∈ ensNames fn, s4.env.lookup y = envr.lookup y := fun y hy => by
        rw [he4, lookup_cons_ne (notres (hy1' y hy) hrn)]; exact hkeep y hy
      have hchecked : ∀ e ∈ checks, ¬ Evals cx s4.env e (.bool false) := fun e he => by
        rcases Bool.or_eq_true_iff.mp (hpr0 e he) with h | h
        · exact provenX_sound ho rfl hE4.covers hfE4 h
        · have hkeepR : ∀ y ∈ "result" :: ensNames fn,
              s4.env.lookup y = (("result", (⟨none, some v⟩ : Binding)) :: envr).lookup y := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · rw [he4]; simp [List.lookup]
            · have hne := notres (hy1' y hy) hrn
              rw [he4, lookup_cons_ne hne, lookup_cons_ne hne]; exact hkeep y hy
          have hpn : ensProjNames fn (some a') = "result" :: ensNames fn := by
            unfold ensProjNames; rw [hrt]
          refine provenFPm_sound ho hE4.covers hfE4 ?_ rfl h
          intro c
          refine fholds_ensFactsAt (RelDom.fholds_append
            (RelDom.fholds_keepIn hkeep4 hF) (RelDom.fholds_keepIn hkeepR hR))
            (fholds_ensU hF hR) (fun y hy => by rw [hpn] at hy; exact hkeepR y hy)
            (callVals_fholds ?_ _)
          intro x w hx
          cases hk : kv with
          | none => simp [ensSigma, hrt, hk] at hx
          | some w0 =>
            by_cases hxr : x = "result"
            · subst hxr
              simp [ensSigma, hrt, hk] at hx
              subst hx
              rw [he4]; simp [hkv w0 hk]
            · have hb : (x == "result") = false := by simpa using hxr
              simp [ensSigma, hrt, hk, List.lookup, hb] at hx
      have hpr : ∀ e ∈ fn.ensure, ¬ Evals cx s4.env e (.bool false) := by
        rw [he4] at hchecked ⊢
        exact complete hchecked
      refine tail_ok ho ihE rfl rfl (some v) s4 hE4 hpr hck hac ?_
        (fun hev q hq b w hb hw => hfin s4.env hfE4 (by rw [he4]; exact covers_cons_fresh hcovE hrf) hev hsame
          q hq b w hb hw) s4 rfl
      intro hev v' hv'
      cases hv'
      refine ⟨fun hnm => ⟨?_, ?_⟩, hfv, fun t' ht' => by rw [hrt] at ht'; cases ht'; exact ⟨hht, hclv⟩⟩
      · have hcovF0 : Covers frame s3.env := by
          have := hcovE; rwa [mutNames_nil hnm, havoc_nil] at this
        have hcovR : Covers (("result", t, topOf t) :: frame) s4.env := by
          rw [he4]; exact covers_push hcovF0 (topOf_conc' hok hht hfv)
        obtain ⟨stR, hsR, hcR⟩ := assumeAllX_sound ho rfl hfE4 fn.ensure _ hcovR
          (fun c hc => hev c hc)
        unfold callResult
        rw [hrt]
        dsimp only
        rw [hsR]
        exact hcR "result" ⟨none, some v⟩ v (by rw [he4]; simp) rfl
      · intro q hrq ⟨p, hp, hpn⟩
        subst hpn
        obtain ⟨i, vi, w, hpi, hvi, hconf, h1, _⟩ := hent p hp
        have hpnm : p.isMutable = false := by
          have := List.any_eq_false.mp hnm p hp; simpa using this
        have hΓp := (paramsΓL_lookup' hP hnodup p hp).1
        rw [show roleOfL p = roleOf p by simp [roleOfL, Param.lent, hpnm]] at hΓp
        have hnA : p.name ∉ assignedIn fn.body := fun hA => by
          have := roleOf_plain (checkBlock_assigned_plain hcb hndΓ hA hΓp (roleOf_ne_borrower p)
            (roleOf_ne_withOwner p)); simp_all
        -- `p` is a list parameter
        have hpl : ∃ el, p.ty = .list el := by
          have hxs : t.positionList? = some p.name := by
            rcases hrq with h | h <;> rw [hrt] at h <;> cases h <;> rfl
          obtain ⟨vl, el, hvl, hvt'⟩ := (hchk.result t hrt).2 p.name hxs
          rw [hΓp] at hvl; cases hvl
          exact ⟨el, hvt'⟩
        obtain ⟨el, hel⟩ := hpl
        rw [hel] at hconf
        obtain ⟨ls0, ls', rfl, rfl, hlenl⟩ := conf_list hconf
        -- the list at the end is the one bound at entry
        have hend : ∀ (b : Binding) (ls : List Val), s3.env.lookup p.name = some b → b.val = some (.list ls) →
            ls = ls' := by
          intro b ls hb hv
          obtain ⟨b0, hb0, _, _, hval⟩ := end_lookup hframe (mem_names_of_lookup h1) hb
          rw [h1] at hb0; cases hb0
          simp only at hval
          rcases hval with hval | hval | hval
          · rw [hv] at hval; cases hval; rfl
          · rw [hv] at hval; cases hval
          · exact absurd hval hnA
        rcases hrq with hrq | hrq <;> rw [hrt] at hrq <;> cases hrq
        · obtain ⟨m, rfl, b, ls, hb, hv, hm1, hm2⟩ := hvt.position_inv
          have := hend b ls hb hv; subst this
          exact .inr ⟨i, p, ls0, m, hpi, rfl, hvi, .inl rfl, hm1, by omega⟩
        · cases v with
          | none => exact .inl ⟨rfl, hrt⟩
          | some w' =>
              obtain ⟨m, rfl, b, ls, hb, hv, hm1, hm2⟩ := hvt.opt_inv.position_inv
              have := hend b ls hb hv; subst this
              exact .inr ⟨i, p, ls0, m, hpi, rfl, hvi, .inr rfl, hm1, by omega⟩
          | _ => cases hvt with
            | free h => simp [Ty.hasPosition] at h


/-! ## Entering a call -/

theorem RInv.nil : RInv pg [] [] where
  fits := fun _ h => by cases h
  nd := List.nodup_nil
  hasTy := fun _ _ _ _ h => by simp at h
  plain := fun _ _ _ h => by simp at h
  valty := fun _ _ _ _ h => by simp at h
  posok := fun _ _ h => by simp at h
  posList := fun _ _ _ h => by simp at h
  posOwn := fun _ _ _ _ h => by simp at h
  inEnv := fun _ h => by simp at h
  clo := fun _ _ _ _ h => by simp at h

theorem SInv.nil : SInv pg [] [] [] where
  r := RInv.nil
  covers := fun _ _ _ h => by simp at h
  agree := fun _ _ _ _ h => by simp at h
  stPos := fun _ _ _ h => by simp at h
  tyEq := fun _ _ _ _ _ h => by simp at h
  stΓ := fun _ h => by simp at h

theorem paramsΓ_nde : ∀ {ps : List Param} {Γ0 Γ : Env}, ParamsΓ ps Γ0 Γ → (pnames ps ++ Γ0.map Prod.fst).Nodup →
    NDE Γ
  | [], Γ0, Γ, h, hnd => by
      simp only [ParamsΓ] at h; subst h
      simpa [pnames, NDE] using hnd
  | q :: qs, Γ0, Γ, ⟨_, _, h⟩, hnd => by
      refine paramsΓ_nde h ?_
      simp only [pnames, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
      obtain ⟨⟨hne, hq1, hqΓ⟩, ⟨hqo1, hqoΓ⟩, hnd'⟩ := hnd
      simp only [pnames, pushQ, List.map_cons]
      rw [List.perm_middle.nodup_iff, List.nodup_cons, List.perm_middle.nodup_iff, List.nodup_cons]
      refine ⟨?_, ?_, hnd'⟩
      · simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨hqo1, fun h => hne h.symm, hqoΓ⟩
      · simp only [List.mem_append, not_or]; exact ⟨hq1, hqΓ⟩

theorem shape_stOld (fn : Fn) (st0 : AState) : AState.shape (stOld fn st0) = AState.shape st0 := by
  unfold stOld
  suffices ∀ (ps : List Param) (acc : AState),
      AState.shape (ps.foldl (fun s q => s.set (q.name ++ "'old") (st0.get q.name)) acc) = AState.shape acc from
    this fn.params st0
  intro ps
  induction ps with
  | nil => intro acc; rfl
  | cons q qs ih => intro acc; simp only [List.foldl_cons]; rw [ih, AState.shape_set]

theorem covers_stOld {fn : Fn} {st0 : AState} {env : List (String × Binding)} (h : Covers st0 env)
    (hold : ∀ q ∈ fn.params, ∀ b w, env.lookup (q.name ++ "'old") = some b → b.val = some w →
      Conc (st0.get q.name) w) :
    Covers (stOld fn st0) env := by
  unfold stOld
  suffices ∀ (ps : List Param) (acc : AState), Covers acc env →
      (∀ q ∈ ps, ∀ b w, env.lookup (q.name ++ "'old") = some b → b.val = some w → Conc (st0.get q.name) w) →
      Covers (ps.foldl (fun s q => s.set (q.name ++ "'old") (st0.get q.name)) acc) env from
    this fn.params st0 h hold
  intro ps
  induction ps with
  | nil => intro acc hc _; exact hc
  | cons q qs ih =>
      intro acc hc hq
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
      intro x b w hb hw
      unfold AState.get
      rw [lookup_set]
      by_cases hx : x = q.name ++ "'old"
      · cases hl : acc.lookup x with
        | none =>
            simp only [Option.map_none]
            exact .top w
        | some p =>
            simp only [Option.map_some, hx, if_true]
            subst hx
            exact hq q (List.mem_cons_self ..) b w hb hw
      · have := hc x b w hb hw
        unfold AState.get at this
        cases hl : acc.lookup x with
        | none => simp only [Option.map_none]; exact .top w
        | some p => rw [hl] at this; simp only [Option.map_some, hx, if_false]; exact this


/-! ## A whole call -/

theorem bindParams_eq (fn : Fn) (vs : List Val) :
    bindParams fn vs = (do forIn (fn.params.zip vs) PUnit.unit bpBody; pure ()) := by
  unfold bindParams; rfl

/-- **The inside of a call is sound.** -/
theorem callInner_ok {cx : Ctx} {n : Nat} (ho : OracleFits cx) (ihE : ExprOK cx n) (ihB : BlockOK cx n)
    {fn : Fn} {vs : List Val} {avs : List AVal} {frame : AState} {Γ : Env}
    (hchk : FnCheckedL cx.prog fn Γ) (hprv : FnProven cx.prog fn) (hlen : fn.params.length = vs.length)
    (hall : All2 (fun a w => Conc a w ∧ Fits w) avs vs)
    (hcl : All2 (fun (q : Param) w => CloTy cx.prog q.ty w) fn.params vs) (hfr : FrameOf fn avs frame)
    (hreq : ReqOK cx fn frame vs) :
    Hoare (fun s1 => s1.env = []) (callInner cx n fn vs) (fun rf _ => CRes cx.prog fn frame vs rf)
      (fun e _ => NoLogic e) := by
  have hP := hchk.params
  have hnodup : (pnames fn.params).Nodup := hchk.names
  have hndΓ : NDE Γ := paramsΓL_nde hP (by simpa using hnodup)
  obtain ⟨rb, hcb, hrbs⟩ := hchk.body
  obtain ⟨F, hF, hfor⟩ := hfr
  have hshF := frame_shape hF fn.params avs [] frame [] (by rw [hlen, (All2.length_eq hall)]) rfl hfor
  intro s0 hs0
  unfold callInner
  dsimp only
  rw [bindParams_eq, bind_assoc]
  -- the parameters
  have hbp := bp_all hF fn.params vs avs [] [] frame [] Γ s0 hlen hall hcl (hs0 ▸ SInv.nil)
    (fun _ _ _ h => by rw [hs0] at h; simp at h) (by simpa using hnodup) hP hfor
  refine Hoare.bind' hbp (fun _ s1 h1 => ?_) s0 rfl
  obtain ⟨hS1, hcov1, _, hpf⟩ := h1
  rw [pure_bind]
  -- `require`
  obtain ⟨o, hac, hbody⟩ := hprv
  have hR := checks_okS "require is not Boolean" ho ihE (fcP := { prog := cx.prog, fn := fn })
    (fcC := { prog := cx.prog, fn := fn }) rfl rfl fn.require (stInit fn) s1 o hS1
    (fun r hr => by
      rcases hreq with hq | hq
      · exact proven_sound ho hS1.covers hS1.r.fits (hq r hr)
      · exact hq _ hcov1 hS1.r.fits (fun i q v hq' hv => by
          obtain ⟨w, hc, hl, _⟩ := hpf i q v hq' hv
          exact ⟨w, hc, by simp [hl]⟩) r hr) hchk.require hac
  refine run_bind_cases (fun u s2 h2 => ?_) (fun e s2 h2 => ?_)
  rotate_left
  · erw [h2] at hR; exact hR.2
  erw [h2] at hR
  obtain ⟨he2, hreqT, st0, rfl, hS0⟩ := hR
  have hpf2 : PFacts fn.params vs s2.env := he2 ▸ hpf
  have hRF0 : RelDom.FHolds cx.prog (reqFacts { prog := cx.prog, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn) s2.env :=
    RelDom.fholds_append (he2 ▸ reqFacts_sound hS1.covers rfl fn.require hreqT) (fholds_nonnegCounts hlen hpf2)
  obtain ⟨l, hl, hbody⟩ := hbody st0 rfl
  obtain ⟨al, hal, hcal, hFal, hshal⟩ : ∃ al ∈ l, Covers al.b s2.env ∧ RelDom.FHolds cx.prog al.f s2.env ∧
      AState.shape al.b = AState.shape st0 := by
    rcases hl with rfl | ⟨cap, rfl⟩
    · exact ⟨_, List.mem_singleton_self _, he2 ▸ hS0.covers, hRF0, rfl⟩
    · obtain ⟨al, hal, hc, hF⟩ := entryAlts_sound (fc := { prog := cx.prog, fn := fn }) (cap := cap) (env := s2.env) ho rfl
        (s := { b := st0, f := reqFacts { prog := cx.prog, fn := fn } (stInit fn) fn.require ++ nonnegCounts fn })
        (he2 ▸ hS0.r.fits) (he2 ▸ hS0.covers) hRF0 (he2 ▸ hreqT)
      exact ⟨al, hal, hc, hF, entryAlts_shape (fc := { prog := cx.prog, fn := fn }) (cap := cap) al hal⟩
  obtain ⟨f, hf, hfall⟩ := hbody al hal
  have hold : ∀ q ∈ fn.params, ∀ b w, s2.env.lookup (q.name ++ "'old") = some b → b.val = some w →
      Conc (al.b.get q.name) w := by
    intro q hq b w hb hw
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    have hlt : i < vs.length := by
      by_cases h : i < fn.params.length
      · omega
      · rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    obtain ⟨w', _, h1, h2⟩ := hpf2 i q _ hi (List.getElem?_eq_getElem hlt)
    rw [h2] at hb; cases hb; cases hw
    exact hcal q.name _ _ h1 rfl
  have hSE : SInv cx.prog (stOld fn al.b) Γ s2.env :=
    ((he2 ▸ hS0 : SInv cx.prog st0 Γ s2.env).reshape' hshal hcal).reshape' (shape_stOld fn al.b) (covers_stOld hcal hold)
  have hsF : SInv cx.prog frame Γ s2.env := (he2 ▸ hS1 : SInv cx.prog _ Γ s2.env).reshape' hshF (he2 ▸ hcov1)
  -- the body
  have hB := ihB { prog := cx.prog, fn := fn } { prog := cx.prog, fn := fn }
    { b := stOld fn al.b, f := al.f } Γ s2 fn.body f rb
    rfl rfl rfl hSE hFal hndΓ hf hcb
  have hFr := (frameAt cx n).block (assignedIn fn.body) fn.body (fun _ h => h) s2.env s2
    (Frame.refl _ hSE.r.nd)
  refine run_bind_cases (fun q s3 h3 => ?_) (fun e s3 h3 => ?_)
  rotate_left
  · rw [attempt_run] at h3; cases h3
  rw [attempt_run] at h3
  have h3a : Except.ok ((ExceptT.run (execBlock cx n fn.body)).run s2).1 = (Except.ok q : Except Signal _) :=
    congrArg Prod.fst h3
  have h3b : ((ExceptT.run (execBlock cx n fn.body)).run s2).2 = s3 := congrArg Prod.snd h3
  injection h3a with h3a
  have hp : (ExceptT.run (execBlock cx n fn.body)).run s2 = (q, s3) := Prod.ext h3a h3b
  rw [hp] at hB hFr
  have hFr3 : Frame (assignedIn fn.body) s2.env s3.env := by cases q <;> exact hFr
  have hfE3 : ∀ {envr pre : List (String × Binding)} {st' : AState} {Γ' : Env},
      AtPoint cx.prog (stOld fn al.b) Γ s2.env fn.body st' Γ' envr → envr = pre ++ s3.env → EnvFits s3.env :=
    fun hat henvr q hq w hw => hat.1.r.fits q (henvr ▸ List.mem_append_right _ hq) w hw
  cases q with
  | ok u =>
      obtain ⟨st', Γ', hfall', hrb, hF3, hat⟩ := hB
      have hres0 : fn.result = none := hrbs (by rw [hrb]; rfl)
      cases u
      dsimp only
      split
      · rw [pure_bind]
        exact endPhase_ok (res := none) (pre := []) ho ihE hchk hcb hndΓ hnodup hSE hsF hpf2 hlen hFr3 hat
          (by simp) (he2 ▸ hreqT) ⟨hres0, st'.f, hF3, hfall st' hfall' hres0⟩ s3 rfl
      · rename_i t' ht'; rw [hres0] at ht'; cases ht'
  | error e =>
      cases e with
      | ret v =>
          obtain ⟨st', Γ', envr, pre, a, a', t, hat, henvr, _, _, hrt, hca, hfv, hbt, hpe, hclr⟩ := hB
          have hok := (hchk.result t hrt).1
          dsimp only
          split
          · rename_i t'' ht''
            rw [hrt] at ht''; cases ht''
            have hcf := Hoare.and (conform_t7 (what := "return") s3 hok hca hfv hbt) (conform_shape s3 hok)
            refine run_bind_cases (fun v' s4 h4 => ?_) (fun e4 s4 h4 => ?_)
            · have := hcf s3 rfl
              rw [h4] at this
              obtain ⟨⟨rfl, hbp, hfv'⟩, hsh⟩ := this
              have hcp := checkPos_t7 t v' s4 hok hsh (hfE3 hat henvr) s4 rfl
              refine run_bind_cases (fun u5 s5 h5 => ?_) (fun e5 s5 h5 => ?_)
              · rw [h5] at hcp
                obtain ⟨rfl, hpb, hvt⟩ := hcp
                obtain ⟨hca', hht⟩ := hbp hpb
                rw [pure_bind]
                exact endPhase_ok (res := some v') ho ihE hchk hcb hndΓ hnodup hSE hsF hpf2 hlen hFr3 hat henvr
                  (he2 ▸ hreqT)
                  ⟨t, a', hrt, hca', hfv', hht, hvt, knownRet_end hpe h4, conform_cloTy hclr h4⟩ _ rfl
              · rw [h5] at hcp; exact hcp.2
            · have := hcf s3 rfl
              rw [h4] at this
              exact this.1.2
          · rename_i ht''; rw [hrt] at ht''; cases ht''
      | exit => exact trivial
      | next => exact trivial
      | panic p => exact hB.1
      | fatal => exact trivial
      | stuck m => exact trivial
      | fuel => exact trivial


/-- Every function of the program other than a `release` function is checked and proven (a
`release` function is invoked only by a release, `RelFnsOK`). -/
def FnsOK (cx : Ctx) : Prop :=
  ∀ fn ∈ cx.prog.fns, fn.releases = none → (∃ Γ, FnCheckedL cx.prog fn Γ) ∧ FnProven cx.prog fn

/-- **Calls are sound, one fuel step up.** -/
theorem callOK_succ {cx : Ctx} {n : Nat} (ho : OracleFits cx) (hfns : FnsOK cx) (ihE : ExprOK cx n)
    (ihB : BlockOK cx n) : CallOK cx (n + 1) := by
  intro fn vs avs frame s hfind hrel hall hcl hfr hreq
  obtain ⟨⟨Γ, hchk⟩, hprv⟩ := hfns fn (List.mem_of_find?_eq_some hfind) hrel
  exact callFn_wrap s fun hlen => callInner_ok ho ihE ihB hchk hprv hlen hall hcl hfr hreq

end Core
