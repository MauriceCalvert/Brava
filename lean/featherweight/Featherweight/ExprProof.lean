/-
Featherweight Brava — expressions of a proven program raise no logic panic
(T7 for expressions).

`expr_succ`: from soundness at fuel `n` (expressions, argument lists, field
lists, calls), expressions are sound at fuel `n + 1`. The statement-level
induction (which supplies `CallOK`) closes the loop.
-/
import Featherweight.CloCases
import Featherweight.EnsCond

namespace Core

open Core.Proof

/-- What the whole program gives every expression: the trust premise, and the
facts `Check` established once (gateway results carry no position, R51). -/
structure GlobalOK (cx : Ctx) : Prop where
  oracle : OracleTrusted cx
  gwFree : ∀ g gw, cx.prog.gateways.find? (·.name == g) = some gw → gw.result.hasPosition = false
  fnNodup : ∀ f fn, cx.prog.fns.find? (·.name == f) = some fn → (fn.params.map (·.name)).Nodup
  fnResult : ∀ f fn t, cx.prog.fns.find? (·.name == f) = some fn → fn.result = some t → t.positionOk = true
  /-- Function values do not cross a gateway (`checkGateway`, #450). -/
  gwNoFn : ∀ g gw, cx.prog.gateways.find? (·.name == g) = some gw → gw.result.hasFn = false
  /-- A `release` function has no result (`checkReleaseFn`), so a call with a result is not one. -/
  relNoRes : ∀ fn ∈ cx.prog.fns, fn.releases.isSome = true → fn.result = none

/-- A function with a result is not a `release` function. -/
theorem GlobalOK.noRel_of {cx : Ctx} (G : GlobalOK cx) {fn : Fn} (hm : fn ∈ cx.prog.fns) {t : Ty}
    (ht : fn.result = some t) : fn.releases = none := by
  cases hr : fn.releases with
  | none => rfl
  | some r => have := G.relNoRes fn hm (by simp [hr]); rw [this] at ht; cases ht

/-- After an argument list: the frame is unchanged, no logic panic; on success
each value is admitted, fits, is valid for every type `Check` gave its
argument (positions; closures of `pg`), and a variable argument is that
variable's value. -/
def APost (pg : Program) (fc : FnCx) (Γ : Env) (env : List (String × Binding)) (args : List Expr)
    (avs : List AVal) : Except Signal (List Val) × St → Prop
  | (.ok vs, s') => s'.env = env ∧ All2 (fun a w => Conc a w ∧ Fits w) avs vs ∧
      All2 (fun a w => ∀ ap Ta, TypedAt fc Γ ap a Ta → ValTy env Ta w) args vs ∧
      All2 (fun a w => ∀ x, a = .var x → ∃ b, env.lookup x = some b ∧ b.val = some w) args vs ∧
      All2 (fun a w => ∀ ap Ta, TypedAt fc Γ ap a Ta → CloTy pg Ta w) args vs
  | (.error e, s') => s'.env = env ∧ NoLogic e

def ArgsOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AState) (Γ : Env) (s : St) (args : List Expr) (avs : List AVal),
    fcP.prog = cx.prog → fcC.prog = cx.prog → EInv cx.prog st Γ s.env → RelDom.FHolds cx.prog fcP.fs s.env →
    aargs fcP st args = .ok avs → (∀ a ∈ args, ∃ ap Ta, TypedAt fcC Γ ap a Ta) →
    APost cx.prog fcC Γ s.env args avs ((ExceptT.run (evalArgs cx n args)).run s)

/-- After a field list: as for arguments, field by field. -/
def FPost (pg : Program) (fc : FnCx) (Γ : Env) (env : List (String × Binding)) (fs : List (String × Expr))
    (afs : List (String × AVal)) : Except Signal (List (String × Val)) × St → Prop
  | (.ok fvs, s') => s'.env = env ∧ ConcFields afs fvs ∧ (∀ p ∈ fvs, Fits p.2) ∧
      All2 (fun (fe : String × Expr) (fv : String × Val) => fe.1 = fv.1 ∧
        ∀ ap Ta, TypedAt fc Γ ap fe.2 Ta → ValTy env Ta fv.2) fs fvs ∧
      All2 (fun (fe : String × Expr) (fv : String × Val) => fe.1 = fv.1 ∧
        ∀ ap Ta, TypedAt fc Γ ap fe.2 Ta → CloTy pg Ta fv.2) fs fvs
  | (.error e, s') => s'.env = env ∧ NoLogic e

def FieldsOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AState) (Γ : Env) (s : St) (fs : List (String × Expr))
    (afs : List (String × AVal)),
    fcP.prog = cx.prog → fcC.prog = cx.prog → EInv cx.prog st Γ s.env → RelDom.FHolds cx.prog fcP.fs s.env →
    afields fcP st fs = .ok afs → (∀ p ∈ fs, ∃ ap Ta, TypedAt fcC Γ ap p.2 Ta) →
    FPost cx.prog fcC Γ s.env fs afs ((ExceptT.run (evalFields cx n fs)).run s)

/-! ## Fuel 0 -/

theorem exprOK_zero (cx : Ctx) : ExprOK cx 0 := by
  intro _ _ _ _ s _ _ _ _ _ _ _ _ _ _
  rw [evalExpr]; exact ⟨rfl, trivial⟩

theorem argsOK_zero (cx : Ctx) : ArgsOK cx 0 := by
  intro _ _ _ _ s _ _ _ _ _ _ _ _
  rw [evalArgs]; exact ⟨rfl, trivial⟩

theorem fieldsOK_zero (cx : Ctx) : FieldsOK cx 0 := by
  intro _ _ _ _ s _ _ _ _ _ _ _ _
  rw [evalFields]; exact ⟨rfl, trivial⟩

/-! ## Argument lists -/

theorem eval_var_lookup {cx : Ctx} {m : Nat} {x : String} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx m (.var x))).run s = (.ok v, s')) :
    ∃ b, s.env.lookup x = some b ∧ b.val = some v :=
  Evals.var ⟨m, s, s', rfl, h⟩

/-- Split the run of `x >>= f` at its first step. -/
theorem bind_run_ok {α β : Type} {x : M α} {f : α → M β} {s s1 s2 : St} {a : α} {b : β}
    (h1 : (ExceptT.run x).run s = (.ok a, s1)) (h2 : (ExceptT.run (f a)).run s1 = (.ok b, s2)) :
    (ExceptT.run (x >>= f)).run s = (.ok b, s2) := by
  rw [ExceptT.run_bind, StateT.run_bind, h1]; exact h2

theorem run_bind_cases {α β : Type} {x : M α} {f : α → M β} {s : St} {P : Except Signal β × St → Prop}
    (hok : ∀ a s1, (ExceptT.run x).run s = (.ok a, s1) → P ((ExceptT.run (f a)).run s1))
    (herr : ∀ e s1, (ExceptT.run x).run s = (.error e, s1) → P (.error e, s1)) :
    P ((ExceptT.run (x >>= f)).run s) := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  have hok' := hok; have herr' := herr
  revert hok' herr'
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  intro hok' herr'
  cases r with
  | ok a => exact hok' a s1 rfl
  | error e => exact herr' e s1 rfl

theorem argsOK_succ {cx : Ctx} {n : Nat} (ihE : ExprOK cx n) (ihA : ArgsOK cx n) : ArgsOK cx (n + 1) := by
  intro fcP fcC st Γ s args avs hP hC hinv hFs har hty
  cases args with
  | nil =>
      simp only [aargs] at har; cases har
      simp only [evalArgs]; exact ⟨rfl, .nil, .nil, .nil, .nil⟩
  | cons a as =>
      simp only [aargs, except_bind_eq_ok, except_pure_eq_ok] at har
      obtain ⟨r, hr, rs, hrs, rfl⟩ := har
      obtain ⟨ap, Ta, hta⟩ := hty a (List.mem_cons_self ..)
      rw [evalArgs]
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e s1 h1 => ?_)
      · have hE := ihE fcP fcC st Γ s a r Ta ap hP hC hinv hFs hr hta
        rw [h1] at hE
        obtain ⟨e1, hc, hf, _⟩ := hE
        refine run_bind_cases (fun vs s2 h2 => ?_) (fun e s2 h2 => ?_)
        · have hA := ihA fcP fcC st Γ s1 as rs hP hC (e1 ▸ hinv) (e1 ▸ hFs) hrs
            (fun b hb => hty b (List.mem_cons_of_mem _ hb))
          rw [h2] at hA
          obtain ⟨e2, hcs, hvt, hvar, hcl⟩ := hA
          refine ⟨e2.trans e1, .cons ⟨hc, hf⟩ hcs, .cons (fun ap' Ta' ht' => ?_) (e1 ▸ hvt),
            .cons (fun x hx => ?_) (e1 ▸ hvar), .cons (fun ap' Ta' ht' => ?_) hcl⟩
          · have := ihE fcP fcC st Γ s a r Ta' ap' hP hC hinv hFs hr ht'
            rw [h1] at this
            exact this.2.2.2.1
          · subst hx; exact eval_var_lookup h1
          · have := ihE fcP fcC st Γ s a r Ta' ap' hP hC hinv hFs hr ht'
            rw [h1] at this
            exact this.2.2.2.2
        · have hA := ihA fcP fcC st Γ s1 as rs hP hC (e1 ▸ hinv) (e1 ▸ hFs) hrs
            (fun b hb => hty b (List.mem_cons_of_mem _ hb))
          rw [h2] at hA
          exact ⟨hA.1.trans e1, hA.2⟩
      · have hE := ihE fcP fcC st Γ s a r Ta ap hP hC hinv hFs hr hta
        rw [h1] at hE
        exact hE

theorem fieldsOK_succ {cx : Ctx} {n : Nat} (ihE : ExprOK cx n) (ihF : FieldsOK cx n) : FieldsOK cx (n + 1) := by
  intro fcP fcC st Γ s fs afs hP hC hinv hFs har hty
  cases fs with
  | nil =>
      simp only [afields] at har; cases har
      simp only [evalFields]; exact ⟨rfl, .nil, (fun _ h => by cases h), .nil, .nil⟩
  | cons fe fs =>
      obtain ⟨f, e⟩ := fe
      simp only [afields, except_bind_eq_ok, except_pure_eq_ok] at har
      obtain ⟨r, hr, rs, hrs, rfl⟩ := har
      obtain ⟨ap, Ta, hta⟩ := hty (f, e) (List.mem_cons_self ..)
      rw [evalFields]
      refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
      · have hE := ihE fcP fcC st Γ s e r Ta ap hP hC hinv hFs hr hta
        rw [h1] at hE
        obtain ⟨e1, hc, hf, _⟩ := hE
        refine run_bind_cases (fun fvs s2 h2 => ?_) (fun err s2 h2 => ?_)
        · have hF := ihF fcP fcC st Γ s1 fs rs hP hC (e1 ▸ hinv) (e1 ▸ hFs) hrs
            (fun p hp => hty p (List.mem_cons_of_mem _ hp))
          rw [h2] at hF
          obtain ⟨e2, hcs, hfs, hvt, hcl⟩ := hF
          refine ⟨e2.trans e1, .cons hc hcs, fun p hp => ?_, .cons ⟨rfl, fun ap' Ta' ht' => ?_⟩ (e1 ▸ hvt),
            .cons ⟨rfl, fun ap' Ta' ht' => ?_⟩ hcl⟩
          · cases hp with
            | head => exact hf
            | tail _ hp => exact hfs p hp
          · have := ihE fcP fcC st Γ s e r Ta' ap' hP hC hinv hFs hr ht'
            rw [h1] at this
            exact this.2.2.2.1
          · have := ihE fcP fcC st Γ s e r Ta' ap' hP hC hinv hFs hr ht'
            rw [h1] at this
            exact this.2.2.2.2
        · have hF := ihF fcP fcC st Γ s1 fs rs hP hC (e1 ▸ hinv) (e1 ▸ hFs) hrs
            (fun p hp => hty p (List.mem_cons_of_mem _ hp))
          rw [h2] at hF
          exact ⟨hF.1.trans e1, hF.2⟩
      · have hE := ihE fcP fcC st Γ s e r Ta ap hP hC hinv hFs hr hta
        rw [h1] at hE
        exact hE

/-! ## The expression forms -/

/-- An expression that is not a literal, a record or an injection is typed by
inference; a checked type is one its inferred type fits. -/
theorem typed_infer {fc : FnCx} {Γ : Env} {ap : Bool} {e : Expr} {T : Ty} (h : TypedAt fc Γ ap e T)
    (hv : ∀ v, e ≠ .val v) (hr : ∀ n fs, e ≠ .record n fs) (hi : ∀ t p, e ≠ .inject t p) :
    ∃ T0, infer fc Γ ap e = .ok T0 ∧ (∀ env v, ValTy env T0 v → ValTy env T v) ∧
      ∀ (pg : Program) v, CloTy pg T0 v → CloTy pg T v := by
  rcases h with h | h
  · exact ⟨T, h, fun _ _ h => h, fun _ _ h => h⟩
  · rcases check_cases h with ⟨v, rfl, _⟩ | ⟨n, fs, _, _, rfl, _⟩ | ⟨t, p, _, _, _, rfl, _⟩ | ⟨te, hte, hf⟩
    · exact absurd rfl (hv v)
    · exact absurd rfl (hr n fs)
    · exact absurd rfl (hi t p)
    · exact ⟨te, hte, fun _ _ h => fits_valTy hf h, fun _ _ h => fits_cloTy hf h⟩

/-- Reading a variable leaves the state alone; it yields the binding's
value, or is stuck. -/
theorem readVar_post (x : String) (s0 : St) :
    Hoare (· = s0) (readVar x)
      (fun v s => s = s0 ∧ ∃ b, s0.env.lookup x = some b ∧ b.val = some v)
      (fun e s => s = s0 ∧ NoLogic e) := by
  unfold readVar lookup
  refine Hoare.bind' (R := fun b' s => s = s0 ∧ s0.env.lookup x = some b')
    (Hoare.bind' Hoare.get' fun st => ?_) fun b => ?_
  · split
    · rename_i b hb
      exact Hoare.pure' fun s ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl, hb⟩
    · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  · split
    · rename_i v hv
      exact Hoare.pure' fun s ⟨h1, h2⟩ => ⟨h1, b, h2, hv⟩
    · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩

theorem AState.lookup_shape : ∀ {a b : AState}, AState.shape a = AState.shape b → ∀ {x : String} {t : Ty}
    {v : AVal}, a.lookup x = some (t, v) → ∃ v', b.lookup x = some (t, v')
  | [], _, _, _, _, _, h => by cases h
  | (y, ty, av) :: a, [], hs, _, _, _, _ => by cases hs
  | (y, ty, av) :: a, (y', ty', av') :: b, hs, x, t, v, h => by
      simp only [AState.shape, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hs
      obtain ⟨⟨rfl, rfl⟩, hs⟩ := hs
      simp only [List.lookup_cons] at h ⊢
      split at h
      · cases h; exact ⟨av', rfl⟩
      · exact AState.lookup_shape hs h

/-- A state of the same shape that still covers the frame keeps the invariant. -/
theorem EInv.reshape {st st' : AState} {Γ : Env} {env : List (String × Binding)} (h : EInv pg st Γ env)
    (hs : AState.shape st' = AState.shape st) (hc : Covers st' env) : EInv pg st' Γ env where
  covers := hc
  fits := h.fits
  agree x vi t a hl hd hx := by
    obtain ⟨a', ha⟩ := AState.lookup_shape hs hx
    exact h.agree x vi t a' hl hd ha
  valty := h.valty
  posok := h.posok
  clo := h.clo

theorem EInv.env_eq {st : AState} {Γ : Env} {env env' : List (String × Binding)} (h : EInv pg st Γ env)
    (he : env' = env) : EInv pg st Γ env' := he ▸ h

theorem evalArgs_cons_ok' {cx : Ctx} {n : Nat} {a : Expr} {as : List Expr} {s s' : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx n (a :: as))).run s = (.ok vs, s')) :
    ∃ k, n = k + 1 ∧ ∃ va vs' s1, (ExceptT.run (evalExpr cx k a)).run s = (.ok va, s1) ∧
      (ExceptT.run (evalArgs cx k as)).run s1 = (.ok vs', s') ∧ vs = va :: vs' := by
  cases n with
  | zero => simp [evalArgs] at h; cases h
  | succ k =>
      rw [evalArgs] at h
      obtain ⟨va, s1, h1, h2⟩ := bind_ok h
      obtain ⟨vs', s2, h3, h4⟩ := bind_ok h2
      cases h4
      exact ⟨k, rfl, va, vs', s1, h1, h3, rfl⟩

/-- A string literal key operand marked as the text it is (`cpList`) evaluates to itself. -/
theorem eval_cpList_val {cx : Ctx} {m : Nat} {k vb : Val} {s s' : St}
    (h : (ExceptT.run (evalExpr cx (m + 1) (.prim .cpList [.val k]))).run s = (.ok vb, s')) : vb = k := by
  rw [evalExpr_prim (by decide) (by decide)] at h
  obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
  obtain ⟨n1, rfl, va, vs1, s1, h1, h2, rfl⟩ := evalArgs_cons_ok' hargs
  cases n1 with
  | zero => have hf := congrArg Prod.fst h1; simp [evalExpr] at hf
  | succ j =>
      obtain ⟨rfl, -, -⟩ := evalExpr_val h1
      have e : evalArgs cx (j + 1) ([] : List Expr) = (pure [] : M (List Val)) := by
        rw [evalArgs] <;> first | rfl | omega
      rw [e, run_pure] at h2
      cases h2
      exact evalPrim_cpList hp

/-- A literal key operand evaluates to itself: the second value. -/
theorem litKey_vs {cx : Ctx} {n : Nat} {args : List Expr} {vs : List Val} {s s' : St}
    (h : (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s')) :
    ∀ k, litKey args = some k → vs[1]? = some k := by
  intro k hk
  unfold litKey at hk
  split at hk
  all_goals (try cases hk)
  all_goals
    obtain ⟨n1, rfl, va, vs1, s1, h1, h2, rfl⟩ := evalArgs_cons_ok' h
    obtain ⟨n2, rfl, vb, vs2, s2, h3, h4, rfl⟩ := evalArgs_cons_ok' h2
    cases n2 with
    | zero => have hf := congrArg Prod.fst h3; simp [evalExpr] at hf
    | succ m => first | (obtain ⟨rfl, -, -⟩ := evalExpr_val h3; rfl) | (rw [eval_cpList_val h3]; rfl)

/-- A literal concat prefix evaluates to the first argument value. -/
theorem litPrefix_vs {cx : Ctx} {n : Nat} {op : Prim} {args : List Expr} {vs : List Val} {s s' : St}
    (h : (ExceptT.run (evalArgs cx n args)).run s = (.ok vs, s')) :
    ∀ k, litPrefix op args = some k → vs[0]? = some k := by
  intro k hk
  unfold litPrefix at hk
  split at hk
  · cases hk
    obtain ⟨n1, rfl, va, vs1, s1, h1, _, rfl⟩ := evalArgs_cons_ok' h
    cases n1 with
    | zero => have hf := congrArg Prod.fst h1; simp [evalExpr] at hf
    | succ m => obtain ⟨rfl, -, -⟩ := evalExpr_val h1; rfl
  · cases hk

theorem aexpr_prim_gen {fc : PCx} {st : AState} {op : Prim} {args : List Expr}
    (h : ¬((op = .and ∨ op = .or) ∧ args.length = 2)) :
    aexpr fc st (.prim op args) =
      (do
        let r ← aprimK op (← aargs fc st args) (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args)
          (litKey args) (litPrefix op args)
        fceil fc st op args r
        pure (relMeetC fc fc.fs st (.prim op args) r)) := by
  by_cases hop : op = .and ∨ op = .or
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · rcases hop with rfl | rfl <;> rfl
    · rcases hop with rfl | rfl <;> rfl
    · exact absurd ⟨hop, rfl⟩ h
    · rcases hop with rfl | rfl <;> rfl
  · exact aexpr_prim (fun e => hop (.inl e)) (fun e => hop (.inr e))

/-! ## Field lists -/

theorem inferFields_all2 {fc : FnCx} {Γ : Env} : ∀ {fs : List (String × Expr)} {fts : List (String × Ty)},
    inferFields fc Γ fs = .ok fts →
    All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ TypedAt fc Γ false fe.2 ft.2) fs fts
  | [], fts, h => by
      simp only [inferFields, except_pure_eq_ok] at h; subst h; exact .nil
  | (f, e) :: fs, fts, h => by
      simp only [inferFields, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨t, ht, ts, hts, rfl⟩ := h
      exact .cons ⟨rfl, .inl ht⟩ (inferFields_all2 hts)

theorem checkFields_all2 {fc : FnCx} {Γ : Env} {ap : Bool} : ∀ {fs : List (String × Expr)} {fts : List (String × Ty)},
    checkFields fc Γ ap fs fts = .ok () →
    All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ TypedAt fc Γ ap fe.2 ft.2) fs fts
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [checkFields] at h
  | _ :: _, [], h => by simp [checkFields] at h
  | (f, e) :: fs, (g, t) :: fts, h => by
      simp only [checkFields] at h
      split at h
      · rename_i hfg
        simp only [except_bind_eq_ok] at h
        obtain ⟨_, hc, hr⟩ := h
        exact .cons ⟨by simpa using hfg, .inr hc⟩ (checkFields_all2 hr)
      · simp at h

/-- Two field lists aligned name by name with a third: a field found in both
comes from the same expression. -/
theorem All2.lookup_both {β γ : Type} {P : Expr → β → Prop} {Q : Expr → γ → Prop} :
    ∀ {fs : List (String × Expr)} {fts : List (String × β)} {fvs : List (String × γ)},
    All2 (fun (fe : String × Expr) (ft : String × β) => fe.1 = ft.1 ∧ P fe.2 ft.2) fs fts →
    All2 (fun (fe : String × Expr) (fv : String × γ) => fe.1 = fv.1 ∧ Q fe.2 fv.2) fs fvs →
    ∀ f t w, fts.lookup f = some t → fvs.lookup f = some w → ∃ e, P e t ∧ Q e w
  | _, _, _, .nil, .nil, _, _, _, h, _ => by simp at h
  | (g, e) :: _, (g1, t1) :: _, (g2, w1) :: _, .cons ⟨h1, hp⟩ r1, .cons ⟨h2, hq⟩ r2, f, t, w, ht, hw => by
      simp only at h1 h2 hp hq
      subst h1; subst h2
      simp only [List.lookup_cons] at ht hw
      split at ht
      · split at hw
        · cases ht; cases hw; exact ⟨e, hp, hq⟩
        · exfalso; simp_all
      · split at hw
        · exfalso; simp_all
        · exact All2.lookup_both r1 r2 f t w ht hw

/-- A record expression is typed field by field, at a record type with its
name. -/
theorem record_typed {fc : FnCx} {Γ : Env} {ap : Bool} {name : String} {fs : List (String × Expr)} {T : Ty}
    (h : TypedAt fc Γ ap (.record name fs) T) :
    ∃ fts, All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2)
      fs fts ∧ (∀ env v, ValTy env (.record name fts) v → ValTy env T v) ∧
      ∀ (pg : Program) v, CloTy pg (.record name fts) v → CloTy pg T v := by
  have hinf : ∀ T0, infer fc Γ ap (.record name fs) = .ok T0 → ∃ fts, T0 = .record name fts ∧
      All2 (fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2) fs fts := by
    intro T0 h
    simp only [infer, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨fts, hf, rfl⟩ := h
    exact ⟨fts, rfl, All2.imp (fun _ _ h => ⟨h.1, false, h.2⟩) (inferFields_all2 hf)⟩
  rcases h with h | h
  · obtain ⟨fts, rfl, ha⟩ := hinf T h
    exact ⟨fts, ha, fun _ _ h => h, fun _ _ h => h⟩
  · rcases check_cases h with ⟨v, e, _⟩ | ⟨n', fs', m, fts, e, hT, hnm, hcf⟩ | ⟨_, _, _, _, _, e, _⟩ |
        ⟨te, hte, hf⟩
    · cases e
    · cases e; subst hnm
      have ha := All2.imp
        (S := fun (fe : String × Expr) (ft : String × Ty) => fe.1 = ft.1 ∧ ∃ ap', TypedAt fc Γ ap' fe.2 ft.2)
        (fun _ _ h => ⟨h.1, ap, h.2⟩) (checkFields_all2 hcf)
      rcases hT with rfl | ⟨n0, g0, rfl, hu⟩
      · exact ⟨fts, ha, fun _ _ hv => hv, fun _ _ hv => hv⟩
      · -- a recursive group's member (#897), built as its definition
        exact ⟨fts, ha, fun _ _ hv => .named hu hv, fun _ _ hv => .named hu hv⟩
    · cases e
    · obtain ⟨fts, rfl, ha⟩ := hinf te hte
      exact ⟨fts, ha, fun _ _ hv => fits_valTy hf hv, fun _ _ hv => fits_cloTy hf hv⟩

/-! ## Gateways -/

theorem checkLive_env {v : Val} {env0 : List (String × Binding)} :
    Hoare (fun s => s.env = env0) (checkLive v) (fun _ s => s.env = env0)
      (fun e s => s.env = env0 ∧ NoLogic e) := by
  unfold checkLive
  split
  · refine Hoare.bind' Hoare.get' fun st => ?_
    split
    · exact Hoare.pure' fun _ h => h.1
    · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  · exact Hoare.pure' fun _ h => h

/-- A trusted gateway leaves the frame alone, raises no logic panic, and
returns a value of its declared result type. -/
theorem gatewayStep_t7 {cx : Ctx} (G : GlobalOK cx) {g : String} {gw : Gateway} {vs : List Val}
    (hgw : cx.prog.gateways.find? (·.name == g) = some gw) (env0 : List (String × Binding)) :
    Hoare (fun s => s.env = env0) (gatewayStep cx g vs)
      (fun v s => s.env = env0 ∧ Conc (topOf gw.result) v ∧ Fits v ∧ ValTy env0 gw.result v)
      (fun e s => s.env = env0 ∧ NoLogic e) := by
  have hfree := G.gwFree g gw hgw
  unfold gatewayStep
  rw [hgw]
  dsimp only
  split
  · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
  refine Hoare.bind' (Hoare.forIn' fun v _ => Hoare.bind' checkLive_env fun _ => Hoare.pure' fun _ h => h)
    fun _ => ?_
  refine Hoare.bind' Hoare.get' fun st => ?_
  refine Hoare.bind' (R := fun _ s => s.env = env0 ∧ s.gwCalls = st.gwCalls + 1) (Hoare.intro fun s0 ⟨h0, e0⟩ =>
    Hoare.post Hoare.set' fun _ _ e => by subst e; subst e0; exact ⟨h0, rfl⟩) fun _ => ?_
  have ht := G.oracle g vs st.gwCalls
  split
  · exact Hoare.throw' fun _ h => ⟨h.1, trivial⟩
  · rename_i hk
    rw [hk] at ht
    obtain ⟨nm, hnm⟩ := ht gw hgw
    unfold newHandle
    refine Hoare.bind' Hoare.get' fun st' => ?_
    refine Hoare.bind' (R := fun _ s => s.env = env0) (Hoare.intro fun s0 ⟨h0, e0⟩ =>
      Hoare.post Hoare.set' fun _ _ e => by subst e; subst e0; exact h0.1) fun _ => ?_
    refine Hoare.pure' fun _ h => ⟨h, ?_, .handle _, .free hfree⟩
    rw [hnm]
    exact topOf_conc (by rw [← hnm]; exact hfree) .handle (.handle _)
  · rename_i v hk
    rw [hk] at ht
    obtain ⟨hf, hty⟩ := ht
    have hty := hty gw hgw
    exact Hoare.intro fun s0 h0 => Hoare.conseq (conform_of_hasTy s0 hty) (fun _ h => h)
      (fun v' s ⟨e, ev⟩ => by subst e; subst ev; exact ⟨h0.1, topOf_conc hfree hty hf, hf, .free hfree⟩)
      (fun _ _ h => h.elim)
  · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩

@[simp] theorem unproven_eq_ok {α : Type} {m : String} {b : α} : (unproven m : P α) = .ok b ↔ False := by
  simp [unproven, throw, throwThe, MonadExceptOf.throw]

/-- Checked arguments are typed. -/
theorem checkArgs_typed {fc : FnCx} {Γ : Env} : ∀ {args : List Expr} {ts : List Ty},
    checkArgs fc Γ args ts = .ok () → ∀ a ∈ args, ∃ ap Ta, TypedAt fc Γ ap a Ta
  | [], _, _, _, h => by cases h
  | _ :: _, [], h, _, _ => by simp [checkArgs] at h
  | a :: as, t :: ts, h, b, hb => by
      simp only [checkArgs, except_bind_eq_ok] at h
      obtain ⟨_, hc, hr⟩ := h
      cases hb with
      | head => exact ⟨true, t, .inr hc⟩
      | tail _ hb => exact checkArgs_typed hr b hb

/-! ## Call results (R51) -/

theorem instTy_free (sub : List (String × String)) : ∀ t : Ty, t.hasPosition = false → instTy sub t = some t
  | .position _, h => by simp [Ty.hasPosition] at h
  | .opt t, h => by
      have := instTy_free sub t (by simpa [Ty.hasPosition] using h)
      simp [instTy, this]
  | .range .., _ | .integral, _ | .decimal .., _ | .float .., _ | .boolean, _ | .enum .., _
  | .record .., _ | .union .., _ | .list _, _ | .set _, _ | .map .., _
  | .fn .., _ | .iter _, _ | .handle _, _ | .opaque .., _ | .enumSub .., _ | .named .., _ => by simp [instTy]

theorem argSubst_lookup_aux {q y : String} : ∀ (ps : List Param) (args : List Expr),
    ((ps.zip args).filterMap fun (p, a) => match p.ty, a with
      | .list _, .var y => some (p.name, y)
      | _, _ => none).lookup q = some y →
    ∃ (j : Nat) (p : Param), ps[j]? = some p ∧ p.name = q ∧ args[j]? = some (Expr.var y)
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, a :: as, h => by
      simp only [List.zip_cons_cons, List.filterMap_cons] at h
      split at h
      · obtain ⟨j, p', h1, h2, h3⟩ := argSubst_lookup_aux ps as h
        exact ⟨j + 1, p', by simpa using h1, h2, by simpa using h3⟩
      · rename_i b hb
        obtain ⟨k, w⟩ := b
        simp only [List.lookup_cons] at h
        split at h
        · rename_i heq
          cases h
          split at hb
          · simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact ⟨0, p, rfl, (beq_iff_eq.mp heq).symm, rfl⟩
          · cases hb
        · obtain ⟨j, p', h1, h2, h3⟩ := argSubst_lookup_aux ps as h
          exact ⟨j + 1, p', by simpa using h1, h2, by simpa using h3⟩

theorem argSubst_lookup {fn : Fn} {args : List Expr} {q y : String}
    (h : (argSubst fn args).lookup q = some y) :
    ∃ (j : Nat) (p : Param), fn.params[j]? = some p ∧ p.name = q ∧ args[j]? = some (Expr.var y) :=
  argSubst_lookup_aux fn.params args h

theorem nodup_index : ∀ {ps : List Param} {i j : Nat} {p p' : Param}, (ps.map (·.name)).Nodup →
    ps[i]? = some p → ps[j]? = some p' → p.name = p'.name → i = j
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | a :: ps, i, j, p, p', hnd, hi, hj, hn => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases i <;> cases j
      · rfl
      · rename_i j
        simp at hi hj; subst hi
        exact absurd (hn ▸ List.mem_map_of_mem (f := (·.name)) (List.mem_of_getElem? hj)) hnd.1
      · rename_i i
        simp at hi hj; subst hj
        exact absurd (hn.symm ▸ List.mem_map_of_mem (f := (·.name)) (List.mem_of_getElem? hi)) hnd.1
      · rename_i i j
        simp only [List.getElem?_cons_succ] at hi hj
        rw [nodup_index hnd.2 hi hj hn]

theorem All2.getElem? {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {i : Nat} {a : α} {b : β},
    All2 R as bs → as[i]? = some a → bs[i]? = some b → R a b
  | _, _, _, _, _, .nil, h, _ => by simp at h
  | _, _, 0, _, _, .cons r _, ha, hb => by simp at ha hb; subst ha; subst hb; exact r
  | _, _, i + 1, _, _, .cons _ rs, ha, hb => by
      simp only [List.getElem?_cons_succ] at ha hb; exact All2.getElem? rs ha hb

/-- A call's result is valid for the caller's view of its type: a position of
a list argument passed as a variable is a position of that variable. -/
theorem call_valTy {fn : Fn} {args : List Expr} {vs : List Val} {env : List (String × Binding)} {t : Ty}
    {v : Val} (hnd : (fn.params.map (·.name)).Nodup) (hres : fn.result = some t) (hok : t.positionOk = true)
    (hvar : All2 (fun a w => ∀ x, a = .var x → ∃ b, env.lookup x = some b ∧ b.val = some w) args vs)
    (hrp : ResPos fn vs v) (hht : HasTy t v) : ValTy env (resultTy (argSubst fn args) t) v := by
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
          cases hht with
          | position _ _ => exact key q y hl _ (.inl hres) (.inl rfl)
    · simp only [instTy]
      cases hl : (argSubst fn args).lookup q with
      | none => exact .free rfl
      | some y =>
          cases hht with
          | none => exact .none _
          | some hw =>
              cases hw with
              | position _ _ => exact .some (key q y hl _ (.inr hres) (.inr rfl))
  · have hf : t.hasPosition = false := by
      unfold Ty.positionOk at hok
      split at hok
      · exact absurd ⟨_, .inl rfl⟩ hp
      · exact absurd ⟨_, .inr rfl⟩ hp
      · simpa using hok
    rw [instTy_free _ t hf]
    exact .free hf

section cases
variable {cx : Ctx} {n : Nat}

theorem expr_val {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {v : Val} {T : Ty} {ap : Bool}
    {r : AVal} (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (har : aexpr fcP st (.val v) = .ok r)
    (hty : TypedAt fcC Γ ap (.val v) T) :
    EPost cx.prog s.env (avalOf v) T ((ExceptT.run (evalExpr cx (n + 1) (.val v))).run s) := by
  have : evalExpr cx (n + 1) (.val v) =
      (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
  rw [this]
  split
  · rename_i hb
    have hcre : ∀ f env, v = .closure f env → proveClosure cx.prog f env = .ok () := by
      intro f env hv
      subst hv
      unfold aexpr at har
      simp only [except_bind_eq_ok] at har
      obtain ⟨u, hu, _⟩ := har
      rw [hP] at hu; exact hu
    refine ⟨rfl, conc_avalOf v, fitsB_fits hb, ?_, ?_⟩
    rotate_left
    · rcases hty with h | h
      · apply CloTy.free
        cases v <;> simp [infer] at h <;> (try (rcases h with rfl; rfl)) <;> (try (subst h; rfl))
        all_goals (split at h <;> simp [fail, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h <;>
          (try (subst h; rfl)))
      · rcases check_cases h with ⟨w, e, hl⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨te, hte, hf⟩
        · cases e; rw [hC] at hl; exact literalFits_cloTy hl hcre
        · cases e
        · cases e
        · refine fits_cloTy hf (.free ?_)
          cases v <;> simp [infer] at hte <;> (try (subst hte; rfl))
          all_goals (split at hte <;> simp [fail, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hte <;>
            (try (subst hte; rfl)))
    rcases hty with h | h
    · apply ValTy.free
      cases v <;> simp [infer] at h <;> (try (rcases h with rfl; rfl)) <;> (try (subst h; rfl))
      all_goals (split at h <;> simp [fail, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h <;>
        (try (subst h; rfl)))
    · rcases check_cases h with ⟨w, e, hl⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ | ⟨te, hte, hf⟩
      · cases e; exact literalFits_valTy hl
      · cases e
      · cases e
      · refine fits_valTy hf (.free ?_)
        cases v <;> simp [infer] at hte <;> (try (subst hte; rfl))
        all_goals (split at hte <;> simp [fail, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at hte <;>
          (try (subst hte; rfl)))
  · exact ⟨rfl, by simp [NoLogic, Panic.cls, Catalogue.cls]⟩

theorem expr_var {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {x : String} {T : Ty} {ap : Bool}
    (hinv : EInv cx.prog st Γ s.env) (hty : TypedAt fcC Γ ap (.var x) T) :
    EPost cx.prog s.env (st.get x) T ((ExceptT.run (evalExpr cx (n + 1) (.var x))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  simp only [infer, except_bind_eq_ok] at hinf
  obtain ⟨vi, hvi, hrest⟩ := hinf
  have hT0 : T0 = vi.ty := by
    split at hrest
    · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hrest
    · simp [pure, Except.pure] at hrest; exact hrest.symm
  subst hT0
  obtain ⟨hl, hd⟩ := lookupVar_ok hvi
  have : evalExpr cx (n + 1) (.var x) = readVar x := by rw [evalExpr]
  rw [this]
  have hp := readVar_post x s s rfl
  revert hp
  generalize (ExceptT.run (readVar x)).run s = p
  obtain ⟨r, s'⟩ := p
  cases r with
  | ok v =>
      rintro ⟨rfl, b, hb, hbv⟩
      exact ⟨rfl, hinv.covers x b v hb hbv, hinv.fits.lookup hb hbv,
        hup _ _ (hinv.valty x vi b v hl hd hb hbv), hupc _ _ (hinv.clo x vi b v hl hb hbv)⟩
  | error e =>
      rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩

theorem expr_and {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {a b : Expr} {r : AVal}
    {T : Ty} {ap : Bool} (ho : OracleFits cx) (ihE : ExprOK cx n) (hP : fcP.prog = cx.prog)
    (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.prim .and [a, b]) = .ok r) (hty : TypedAt fcC Γ ap (.prim .and [a, b]) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.prim .and [a, b]))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  unfold infer at hinf
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
  obtain ⟨_, hca, _, hcb, rfl⟩ := hinf
  unfold aexpr at har
  simp only [except_bind_eq_ok] at har
  obtain ⟨ra, hra, hrest⟩ := har
  have hr : r = .top ∧ ∀ st', refine st a true = some st' →
      ∃ rb, aexpr (fcP.withF (fcP.fs ++ condFactsC fcP st a true)) st' b = .ok rb := by
    split at hrest
    · rename_i st' hst
      simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
      obtain ⟨rb, hrb, rfl⟩ := hrest
      exact ⟨rfl, fun st'' h => by rw [hst] at h; cases h; exact ⟨rb, hrb⟩⟩
    · rename_i hst
      simp only [except_pure_eq_ok] at hrest
      exact ⟨hrest.symm, fun st'' h => absurd h (hst st'')⟩
  obtain ⟨rfl, hb⟩ := hr
  have : evalExpr cx (n + 1) (.prim .and [a, b]) = (do
      match ← evalExpr cx n a with
      | .bool false => pure (.bool false)
      | .bool true => evalExpr cx n b
      | _ => stuck "`and` on a non-Boolean") := by rw [evalExpr]; rfl
  rw [this]
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · have hE := ihE fcP fcC st Γ s a ra .boolean false hP hC hinv hFs hra (.inr hca)
    rw [h1] at hE
    obtain ⟨e1, _, _, _⟩ := hE
    split
    · exact ⟨e1, .top _, .bool _, hup _ _ (.free rfl), hupc _ _ (.free rfl)⟩
    · have hev : Evals cx s.env a (.bool true) := ⟨n, s, s1, rfl, h1⟩
      obtain ⟨st', hrf, hcov⟩ := refine_sound ho _ a true st s.env (Nat.lt_succ_self _) hinv.covers
        hinv.fits hev
      have hsh := refine_shape _ a true st st' (Nat.lt_succ_self _) hrf
      obtain ⟨rb, hrb⟩ := hb st' hrf
      have hE2 := ihE (fcP.withF (fcP.fs ++ condFactsC fcP st a true)) fcC st' Γ s1 b rb .boolean false hP hC
        ((hinv.reshape hsh hcov).env_eq e1)
        (e1 ▸ RelDom.fholds_append hFs (RelDom.condFactsC_sound (fc := fcP) hinv.covers h1 hP)) hrb (.inr hcb)
      revert hE2
      generalize (ExceptT.run (evalExpr cx n b)).run s1 = p
      obtain ⟨q, s2⟩ := p
      cases q with
      | ok w =>
          rintro ⟨e2, _, hf, hv, -⟩
          exact ⟨e2.trans e1, .top _, hf, hup _ _ (e1 ▸ e2 ▸ hv), hupc _ _ (.free rfl)⟩
      | error e => rintro ⟨e2, hn⟩; exact ⟨e2.trans e1, hn⟩
    · exact ⟨e1, trivial⟩
  · have hE := ihE fcP fcC st Γ s a ra .boolean false hP hC hinv hFs hra (.inr hca)
    rw [h1] at hE
    exact hE

theorem expr_or {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {a b : Expr} {r : AVal}
    {T : Ty} {ap : Bool} (ho : OracleFits cx) (ihE : ExprOK cx n) (hP : fcP.prog = cx.prog)
    (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.prim .or [a, b]) = .ok r) (hty : TypedAt fcC Γ ap (.prim .or [a, b]) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.prim .or [a, b]))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  unfold infer at hinf
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
  obtain ⟨_, hca, _, hcb, rfl⟩ := hinf
  unfold aexpr at har
  simp only [except_bind_eq_ok] at har
  obtain ⟨ra, hra, hrest⟩ := har
  have hr : r = .top ∧ ∀ st', refine st a false = some st' →
      ∃ rb, aexpr (fcP.withF (fcP.fs ++ condFactsC fcP st a false)) st' b = .ok rb := by
    split at hrest
    · rename_i st' hst
      simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
      obtain ⟨rb, hrb, rfl⟩ := hrest
      exact ⟨rfl, fun st'' h => by rw [hst] at h; cases h; exact ⟨rb, hrb⟩⟩
    · rename_i hst
      simp only [except_pure_eq_ok] at hrest
      exact ⟨hrest.symm, fun st'' h => absurd h (hst st'')⟩
  obtain ⟨rfl, hb⟩ := hr
  have : evalExpr cx (n + 1) (.prim .or [a, b]) = (do
      match ← evalExpr cx n a with
      | .bool true => pure (.bool true)
      | .bool false => evalExpr cx n b
      | _ => stuck "`or` on a non-Boolean") := by rw [evalExpr]; rfl
  rw [this]
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · have hE := ihE fcP fcC st Γ s a ra .boolean false hP hC hinv hFs hra (.inr hca)
    rw [h1] at hE
    obtain ⟨e1, _, _, _⟩ := hE
    split
    · exact ⟨e1, .top _, .bool _, hup _ _ (.free rfl), hupc _ _ (.free rfl)⟩
    · have hev : Evals cx s.env a (.bool false) := ⟨n, s, s1, rfl, h1⟩
      obtain ⟨st', hrf, hcov⟩ := refine_sound ho _ a false st s.env (Nat.lt_succ_self _) hinv.covers
        hinv.fits hev
      have hsh := refine_shape _ a false st st' (Nat.lt_succ_self _) hrf
      obtain ⟨rb, hrb⟩ := hb st' hrf
      have hE2 := ihE (fcP.withF (fcP.fs ++ condFactsC fcP st a false)) fcC st' Γ s1 b rb .boolean false hP hC
        ((hinv.reshape hsh hcov).env_eq e1)
        (e1 ▸ RelDom.fholds_append hFs (RelDom.condFactsC_sound (fc := fcP) hinv.covers h1 hP)) hrb (.inr hcb)
      revert hE2
      generalize (ExceptT.run (evalExpr cx n b)).run s1 = p
      obtain ⟨q, s2⟩ := p
      cases q with
      | ok w =>
          rintro ⟨e2, _, hf, hv, -⟩
          exact ⟨e2.trans e1, .top _, hf, hup _ _ (e1 ▸ e2 ▸ hv), hupc _ _ (.free rfl)⟩
      | error e => rintro ⟨e2, hn⟩; exact ⟨e2.trans e1, hn⟩
    · exact ⟨e1, trivial⟩
  · have hE := ihE fcP fcC st Γ s a ra .boolean false hP hC hinv hFs hra (.inr hca)
    rw [h1] at hE
    exact hE

theorem expr_prim {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {op : Prim}
    {args : List Expr} {r : AVal} {T : Ty} {ap : Bool} (ihA : ArgsOK cx n) (hP : fcP.prog = cx.prog)
    (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (hab : ¬((op = .and ∨ op = .or) ∧ args.length = 2))
    (har : aexpr fcP st (.prim op args) = .ok r) (hty : TypedAt fcC Γ ap (.prim op args) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.prim op args))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  rw [aexpr_prim_gen hab] at har
  obtain ⟨avs, r0, havs, hap, rfl⟩ := aexpr_prim_ok_of har
  rw [evalExpr_prim_gen hab]
  refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
  · have hA := ihA fcP fcC st Γ s args avs hP hC hinv hFs havs (prim_args_typed hinf)
    rw [h1] at hA
    obtain ⟨e1, hcs, hvt, hvar, hcl⟩ := hA
    have hst := evalPrim_st op vs s1
    rcases hq : (ExceptT.run (evalPrim op vs)).run s1 with ⟨q, s2⟩
    rw [hq] at hst
    simp only at hst
    subst hst
    cases q with
    | ok v =>
        have hfull : (ExceptT.run (evalExpr cx (n + 1) (.prim op args))).run s = (.ok v, s2) := by
          rw [evalExpr_prim_gen hab]; exact bind_run_ok h1 hq
        refine ⟨e1, RelDom.relMeetC_conc hFs hinv.covers hfull (aprimK_ok hcs (posArg_ok hinv.fits hinf hvt) (litKey_vs h1) (litPrefix_vs h1) hap hq) hP,
          evalPrim_fits (fun w hw => ?_) hq,
          hup _ _ (prim_valTy hinf hvt hvar hq), hupc _ _ (prim_cloTy hinf hcl hq)⟩
        obtain ⟨_, _, _, hf⟩ := hcs.mem_right w hw
        exact hf
    | error e =>
        exact ⟨e1, aprimK_nologic hcs (fun hp => by
          rcases Bool.or_eq_true_iff.mp hp with hp | hp
          · rcases Bool.or_eq_true_iff.mp hp with hp | hp
            · exact .ofIndex (positionedSubscript_ne hp) (positioned_valid hinv (hC.trans hP.symm) hp hinf hvt hvar)
            · exact .ofIndex (relSubscript_ne hp) (relSubscript_valid hFs hinv.covers hP hp h1)
          · exact relSlice_valid hFs hinv.covers hP hp h1)
          (litKey_vs h1) hap hq⟩
  · have hA := ihA fcP fcC st Γ s args avs hP hC hinv hFs havs (prim_args_typed hinf)
    rw [h1] at hA
    exact hA

theorem expr_record {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {name : String}
    {fs : List (String × Expr)} {r : AVal} {T : Ty} {ap : Bool} (ihF : FieldsOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.record name fs) = .ok r) (hty : TypedAt fcC Γ ap (.record name fs) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.record name fs))).run s) := by
  obtain ⟨fts, hall, hup, hupc⟩ := record_typed hty
  unfold aexpr at har
  simp only [except_bind_eq_ok, except_pure_eq_ok] at har
  obtain ⟨afs, hafs, rfl⟩ := har
  have : evalExpr cx (n + 1) (.record name fs) = (do pure (.record name (← evalFields cx n fs))) := by
    rw [evalExpr]
  rw [this]
  have hty' : ∀ p ∈ fs, ∃ ap Ta, TypedAt fcC Γ ap p.2 Ta := fun p hp => by
    obtain ⟨ft, _, ap', ht⟩ := hall.mem_left p hp
    exact ⟨ap', ft.2, ht⟩
  refine run_bind_cases (fun fvs s1 h1 => ?_) (fun e s1 h1 => ?_)
  · have hF := ihF fcP fcC st Γ s fs afs hP hC hinv hFs hafs hty'
    rw [h1] at hF
    obtain ⟨e1, hcf, hfit, hvt, hcl⟩ := hF
    refine ⟨e1, .record name hcf, .record name fvs hfit, hup _ _ (.record fun f t w ht hw => ?_),
      hupc _ _ (.record fun f t w ht hw => ?_)⟩
    · obtain ⟨e, hp, hq⟩ := All2.lookup_both (P := fun e t => ∃ ap', TypedAt fcC Γ ap' e t)
        (Q := fun e w => ∀ ap Ta, TypedAt fcC Γ ap e Ta → ValTy s.env Ta w) hall hvt f t w ht hw
      obtain ⟨ap', hp⟩ := hp
      exact hq _ _ hp
    · obtain ⟨e, hp, hq⟩ := All2.lookup_both (P := fun e t => ∃ ap', TypedAt fcC Γ ap' e t)
        (Q := fun e w => ∀ ap Ta, TypedAt fcC Γ ap e Ta → CloTy cx.prog Ta w) hall
        hcl f t w ht hw
      obtain ⟨ap', hp⟩ := hp
      exact hq _ _ hp
  · have hF := ihF fcP fcC st Γ s fs afs hP hC hinv hFs hafs hty'
    rw [h1] at hF
    exact hF

theorem expr_inject {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {tag : String}
    {p : Expr} {r : AVal} {T : Ty} {ap : Bool} (ihE : ExprOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.inject tag p) = .ok r) (hty : TypedAt fcC Γ ap (.inject tag p) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.inject tag p))).run s) := by
  obtain ⟨nm, mems, mt, hT, hm, hcp⟩ := typed_inject hty
  unfold aexpr at har
  simp only [except_bind_eq_ok, except_pure_eq_ok] at har
  obtain ⟨ra, hra, rfl⟩ := har
  have : evalExpr cx (n + 1) (.inject tag p) = (do pure (.tagged tag (← evalExpr cx n p))) := by
    rw [evalExpr]
  rw [this]
  have hE := ihE fcP fcC st Γ s p ra mt ap hP hC hinv hFs hra (.inr hcp)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨e1, hc, hf, hv, hcl⟩ := hE
    have hvU : ValTy s.env (.union nm mems) (.tagged tag v) :=
      .union fun t ht => by rw [hm] at ht; cases ht; exact hv
    have hcU : CloTy cx.prog (.union nm mems) (.tagged tag v) :=
      .union fun t ht => by rw [hm] at ht; cases ht; exact hcl
    rcases hT with rfl | ⟨n0, g0, rfl, hu⟩
    · exact ⟨e1, .tagged tag hc, .tagged tag v hf, hvU, hcU⟩
    · -- a recursive group's union member (#897), injected as its definition
      exact ⟨e1, .tagged tag hc, .tagged tag v hf, .named hu hvU, .named hu hcU⟩
  · rw [h1] at hE
    exact hE

theorem expr_field {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {e : Expr} {f : String}
    {r : AVal} {T : Ty} {ap : Bool} (ihE : ExprOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.field e f) = .ok r) (hty : TypedAt fcC Γ ap (.field e f) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.field e f))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  unfold infer at hinf
  simp only [except_bind_eq_ok] at hinf
  obtain ⟨Tr, hTr, hrest⟩ := hinf
  obtain ⟨nm, fts, hTr', hft⟩ : ∃ nm fts,
      (Tr = .record nm fts ∨ ∃ n g, Tr = .named n g ∧ Tr.unfold = some (.record nm fts)) ∧
      fts.lookup f = some T0 := by
    split at hrest
    · rename_i nm fts
      split at hrest
      · rename_i t ht
        split at hrest
        · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hrest
        · simp only [except_pure_eq_ok] at hrest
          exact ⟨nm, fts, .inl rfl, hrest ▸ ht⟩
      · simp at hrest
    · -- a field of a recursive group's member (#897): of its definition, closed
      rename_i n g
      split at hrest
      · rename_i nm fts hu
        split at hrest
        · rename_i t ht
          split at hrest
          · simp [fail, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hrest
          · simp only [except_pure_eq_ok] at hrest
            exact ⟨nm, fts, .inr ⟨n, g, rfl, hu⟩, hrest ▸ ht⟩
        · simp at hrest
      · simp at hrest
    · simp at hrest
  unfold aexpr at har
  simp only [except_bind_eq_ok] at har
  obtain ⟨ra, hra, hrest'⟩ := har
  have hr : (∃ afs, ra = .record afs ∧ r = (afs.lookup f).getD .top) ∨ r = .top ∨
      (∃ n g nm' fts', ra = .ofTy (.named n g) ∧ (Ty.named n g).unfold = some (.record nm' fts') ∧
        r = (fts'.lookup f).elim .top topOf) := by
    split at hrest'
    · simp only [except_pure_eq_ok] at hrest'; exact .inl ⟨_, rfl, hrest'.symm⟩
    · -- a value known by its type: a member of a recursive group (#897), or nothing known
      rename_i t
      split at hrest'
      · rename_i nm' fts' hu
        simp only [except_pure_eq_ok] at hrest'
        cases t with
        | named n g => exact .inr (.inr ⟨n, g, nm', fts', rfl, hu, hrest'.symm⟩)
        | _ => simp [Ty.unfold] at hu
      · simp only [except_pure_eq_ok] at hrest'; exact .inr (.inl hrest'.symm)
    · simp only [except_pure_eq_ok] at hrest'; exact .inr (.inl hrest'.symm)
  have : evalExpr cx (n + 1) (.field e f) = (do
      match ← evalExpr cx n e with
      | .record _ fvs => match fvs.lookup f with
        | some v => pure v
        | none => stuck s!"no field {f}"
      | _ => stuck "field read of a non-record") := by rw [evalExpr]; rfl
  rw [this]
  have hE := ihE fcP fcC st Γ s e ra Tr true hP hC hinv hFs hra (.inl hTr)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun err s1 h1 => ?_)
  · rw [h1] at hE
    obtain ⟨e1, hc, hf, hv, hcl⟩ := hE
    split
    · rename_i nm' fvs
      split
      · rename_i w hw
        have hvF : ValTy s.env T0 w := by
          rcases hTr' with rfl | ⟨n0, g0, rfl, hu⟩
          · exact hv.record_inv f T0 w hft hw
          · exact (hv.named_inv hu).record_inv f T0 w hft hw
        have hcF : CloTy cx.prog T0 w := by
          rcases hTr' with rfl | ⟨n0, g0, rfl, hu⟩
          · exact hcl.record_inv f T0 w hft hw
          · exact (hcl.named_inv hu).record_inv f T0 w hft hw
        have hfw : Fits w := by
          cases hf with
          | record _ _ hp => exact hp _ (List.lookup_mem' hw)
        refine ⟨e1, ?_, hfw, hup _ _ hvF, hupc _ _ hcF⟩
        rcases hr with ⟨afs, rfl, rfl⟩ | rfl | ⟨n1, g1, nm1, fts1, rfl, hu1, rfl⟩
        · cases hc with
          | record _ hcf =>
              obtain ⟨a, ha, hca⟩ := hcf.lookup f w hw
              rw [ha]; exact hca
        · exact .top _
        · -- a value known by a recursive group's type: its field has the field's declared type
          cases hc with
          | ofTy hty =>
              cases hty with
              | namedRecord hl hfs =>
                  obtain ⟨d, hd, hdu⟩ := Ty.unfold_named hu1
                  rw [hl] at hd; cases hd
                  simp only [Ty.closeRefs, Ty.record.injEq] at hdu
                  obtain ⟨rfl, rfl⟩ := hdu
                  cases hft1 : (Ty.closeFields g1 _).lookup f with
                  | none => exact .top _
                  | some ft => exact topOf_conc_any (hfs.lookup hft1 hw) hfw
      · exact ⟨e1, trivial⟩
    · exact ⟨e1, trivial⟩
  · rw [h1] at hE
    exact hE

/-- A gateway call whose arguments `Check` checked against the gateway's
parameters. -/
theorem expr_gateway_core {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {g : String}
    {args : List Expr} {r : AVal} {gw : Gateway} (G : GlobalOK cx) (ihA : ArgsOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (hgw' : cx.prog.gateways.find? (·.name == g) = some gw) (hca : checkArgs fcC Γ args gw.params = .ok ())
    (har : aexpr fcP st (.gateway g args) = .ok r) :
    EPost cx.prog s.env r gw.result ((ExceptT.run (evalExpr cx (n + 1) (.gateway g args))).run s) := by
  unfold aexpr at har
  simp only [except_bind_eq_ok] at har
  obtain ⟨avs, havs, hrest⟩ := har
  rw [hP, hgw'] at hrest
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
  obtain ⟨_, _, rfl⟩ := hrest
  have : evalExpr cx (n + 1) (.gateway g args) = (do gatewayStep cx g (← evalArgs cx n args)) := by
    rw [evalExpr]
  rw [this]
  have hA := ihA fcP fcC st Γ s args avs hP hC hinv hFs havs (checkArgs_typed hca)
  refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hA
    have hg := gatewayStep_t7 G (vs := vs) hgw' s.env s1 hA.1
    revert hg
    generalize (ExceptT.run (gatewayStep cx g vs)).run s1 = p
    obtain ⟨q, s2⟩ := p
    cases q with
    | ok v => rintro ⟨e2, hc, hf, hv⟩; exact ⟨e2, hc, hf, hv, .free (G.gwNoFn g gw hgw')⟩
    | error e => rintro ⟨e2, hn⟩; exact ⟨e2, hn⟩
  · rw [h1] at hA
    exact hA

theorem expr_gateway {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {g : String}
    {args : List Expr} {r : AVal} {T : Ty} {ap : Bool} (G : GlobalOK cx) (ihA : ArgsOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.gateway g args) = .ok r) (hty : TypedAt fcC Γ ap (.gateway g args) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.gateway g args))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  unfold infer at hinf
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hinf
  obtain ⟨gw', hfg, _, hca, _, _, rfl⟩ := hinf
  unfold findGw at hfg
  split at hfg
  · rename_i gw'' hgw'
    simp only [except_pure_eq_ok] at hfg
    subst hfg
    rw [hC] at hgw'
    have := expr_gateway_core G ihA hP hC hinv hFs hgw' hca har
    revert this
    generalize (ExceptT.run (evalExpr cx (n + 1) (.gateway g args))).run s = p
    obtain ⟨q, s2⟩ := p
    cases q with
    | ok v => rintro ⟨e2, hc, hf, hv, hcl⟩; exact ⟨e2, hc, hf, hup _ _ hv, hupc _ _ hcl⟩
    | error e => rintro ⟨e2, hn⟩; exact ⟨e2, hn⟩
  · simp at hfg

/-- A call's value met with the facts `callFs` gives (finding #856 (iii)) keeps every
postcondition: the facts hold of the frame where the call evaluated (`callFs_holds`). -/
theorem epost_relMeet_call {fcP : PCx} {st : AState} {Γ : Env} {s : St} {f : String} {args : List Expr}
    {r0 : AVal} {T : Ty} (hP : fcP.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env)
    (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (h : EPost cx.prog s.env r0 T ((ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s)) :
    EPost cx.prog s.env (relMeetC fcP (callFs fcP.prog fcP.fs (.call f args)) st (.call f args) r0) T
      ((ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s) := by
  revert h
  generalize hp : (ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s = p
  obtain ⟨q, s2⟩ := p
  cases q with
  | ok v =>
      rintro ⟨e2, hc, hf, hv, hcl⟩
      have hCF : RelDom.FHolds cx.prog (callFs fcP.prog fcP.fs (.call f args)) s.env := by
        rw [hP]; exact callFs_holds hFs hp
      exact ⟨e2, RelDom.relMeetC_conc hCF hinv.covers hp hc hP, hf, hv, hcl⟩
  | error e => exact id

/-- A call whose arguments `Check` checked against the callee's parameters,
of a callee with no loans and a result. -/
theorem expr_call_core {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {f : String}
    {args : List Expr} {r : AVal} {fn' : Fn} {pts : List Ty} {t : Ty} (G : GlobalOK cx) (ihA : ArgsOK cx n)
    (ihC : CallOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (hfind : cx.prog.fns.find? (·.name == f) = some fn') (hmut : ¬ (fn'.params.any (·.isMutable)) = true)
    (hpt : paramTys fn' (argSubst fn' args) = .ok pts)
    (hca : checkArgs fcC Γ args pts = .ok ()) (hres : fn'.result = some t)
    (har : aexpr fcP st (.call f args) = .ok r) :
    EPost cx.prog s.env r (resultTy (argSubst fn' args) t) ((ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s) := by
  have hname : fn'.name = f := by simpa using List.find?_some hfind
  have hfind' : cx.prog.fns.find? (·.name == fn'.name) = some fn' := by rw [hname]; exact hfind
  unfold aexpr at har
  simp only [except_bind_eq_ok, except_pure_eq_ok] at har
  obtain ⟨callee, hcal, avs, havs, frame, hfr, _, hreq, rfl⟩ := har
  unfold findFnP at hcal
  rw [hP, hfind] at hcal
  simp only [except_pure_eq_ok] at hcal
  subst callee
  apply epost_relMeet_call hP hinv hFs
  have : evalExpr cx (n + 1) (.call f args) = (do
      let fn ← findFn cx f
      if fn.params.any (·.isMutable) then stuck s!"{f} takes a loan: call it as a statement"
      let (r, _) ← callFn cx n fn (← evalArgs cx n args)
      match r with
      | some v => pure v
      | none => stuck s!"{f} returns no value") := by rw [evalExpr]; rfl
  rw [this]
  have hff : findFn cx f = pure fn' := by unfold findFn; rw [hfind]
  rw [hff, pure_bind]
  simp only [hmut]
  have hA := ihA fcP fcC st Γ s args avs hP hC hinv hFs havs (checkArgs_typed hca)
  refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
  · rw [h1] at hA
    obtain ⟨e1, hcs, _, hvar, hcl⟩ := hA
    have hK := ihC fn' vs avs frame s1 hfind' (G.noRel_of (List.mem_of_find?_eq_some hfind') hres) hcs
      (params_cloTy hpt hca hcl) (frameOf_calleeFrame hfr)
      (reqOK_at G.oracle.fits hP hreq hinv.covers hFs (evalArgs_vars n args s s1 vs h1))
    refine run_bind_cases (fun p s2 h2 => ?_) (fun e s2 h2 => ?_)
    · rw [h2] at hK
      obtain ⟨res, finals⟩ := p
      obtain ⟨e2, hrs, _⟩ := hK
      dsimp only
      split
      · rename_i v
        obtain ⟨hcr, hf, hht⟩ := hrs v rfl
        obtain ⟨hc, hrp⟩ := hcr (by simpa using hmut)
        exact ⟨e2.trans e1, hP ▸ hc, hf, call_valTy (G.fnNodup f fn' hfind) hres
          (G.fnResult f fn' t hfind hres) hvar hrp (hht t hres).1, resultTy_cloTy (hht t hres).2⟩
      · exact ⟨e2.trans e1, trivial⟩
    · rw [h2] at hK
      exact ⟨hK.1.trans e1, hK.2⟩
  · rw [h1] at hA
    exact hA

theorem expr_call {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {f : String}
    {args : List Expr} {r : AVal} {T : Ty} {ap : Bool} (G : GlobalOK cx) (ihA : ArgsOK cx n)
    (ihC : CallOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.call f args) = .ok r) (hty : TypedAt fcC Γ ap (.call f args) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  unfold infer at hinf
  simp only [except_bind_eq_ok] at hinf
  obtain ⟨fn, hfn, hrest⟩ := hinf
  split at hrest
  · simp at hrest
  rename_i hmut
  simp only [except_bind_eq_ok] at hrest
  obtain ⟨pts, hpt, _, hca, hrest⟩ := hrest
  obtain ⟨t, hres, rfl⟩ : ∃ t, fn.result = some t ∧ T0 = resultTy (argSubst fn args) t := by
    split at hrest
    · rename_i t hres
      simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
      obtain ⟨_, _, rfl⟩ := hrest
      exact ⟨t, hres, rfl⟩
    · simp at hrest
  unfold findFnC at hfn
  split at hfn
  · rename_i fn' hfind
    simp only [except_pure_eq_ok] at hfn
    subst fn
    rw [hC] at hfind
    have := expr_call_core G ihA ihC hP hC hinv hFs hfind hmut hpt hca hres har
    revert this
    generalize (ExceptT.run (evalExpr cx (n + 1) (.call f args))).run s = p
    obtain ⟨q, s2⟩ := p
    cases q with
    | ok v => rintro ⟨e2, hc, hf, hv, hcl⟩; exact ⟨e2, hc, hf, hup _ _ hv, hupc _ _ hcl⟩
    | error e => rintro ⟨e2, hn⟩; exact ⟨e2, hn⟩
  · simp at hfn

theorem All2.of_map {α β γ : Type} {R : β → γ → Prop} {f : α → β} :
    ∀ {l : List α} {m : List γ}, All2 R (l.map f) m → All2 (fun a b => R (f a) b) l m
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons h (All2.of_map t)

theorem mem_zip_map {α β γ : Type} {f : α → β} :
    ∀ {l : List α} {m : List γ} {a : α} {c : γ}, (a, c) ∈ l.zip m → (f a, c) ∈ (l.map f).zip m
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: l, y :: m, a, c, h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.map_cons] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (mem_zip_map h)

/-- **A call through a function value** (finding #450). `Check` typed the callee as
`function(ps) return r0` and the arguments against `ps`; the proof layer bound each argument to
its parameter type and assumes `r0`'s declared range. The run's closure is one the program created
at that type (`CloTy`), so its function takes the captured record and then parameters of the types
`ps`, returns `r0`, and has its `require` proven for every argument of its parameter types:
`CallOK` applies. -/
theorem expr_callValue {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {fe : Expr}
    {args : List Expr} {i : Bool} {c : FnPanics} {r : AVal} {T : Ty} {ap : Bool} (G : GlobalOK cx)
    (ihE : ExprOK cx n) (ihA : ArgsOK cx n) (ihC : CallOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env) (hFs : RelDom.FHolds cx.prog fcP.fs s.env)
    (har : aexpr fcP st (.callValue fe args i c) = .ok r) (hty : TypedAt fcC Γ ap (.callValue fe args i c) T) :
    EPost cx.prog s.env r T ((ExceptT.run (evalExpr cx (n + 1) (.callValue fe args i c))).run s) := by
  obtain ⟨T0, hinf, hup, hupc⟩ := typed_infer hty (fun _ h => by cases h) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
  unfold infer at hinf
  simp only [except_bind_eq_ok] at hinf
  obtain ⟨tf, htf, hrest⟩ := hinf
  obtain ⟨ps, fi, fc0, rfl, hca⟩ : ∃ ps fi fc0, tf = .fn ps T0 fi fc0 ∧ checkArgs fcC Γ args ps = .ok () := by
    split at hrest
    · rename_i ps T0 fi fc0
      split at hrest
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest
        obtain ⟨_, hca, _, _, rfl⟩ := hrest
        exact ⟨ps, fi, fc0, rfl, hca⟩
      · simp at hrest
    · simp at hrest
  unfold aexpr at har
  simp only [except_bind_eq_ok] at har
  obtain ⟨rf, hrf, avs, havs, hrest'⟩ := har
  obtain ⟨hbind, rfl⟩ : (∀ p ∈ ps.zip avs, ∃ a', bindTo fnValueParam p.1 p.2 = .ok a') ∧ r = topOf T0 := by
    split at hrest'
    · rename_i ps' T0' _ _ hty'
      have := exprTy_agree hinv (hC.trans hP.symm) hty' htf
      cases this
      simp only [except_bind_eq_ok, except_pure_eq_ok] at hrest'
      obtain ⟨u, hfor, rfl⟩ := hrest'
      refine ⟨fun p hp => ?_, rfl⟩
      obtain ⟨_, h⟩ := forIn_ok' (fun a r h => by
          simp only [except_bind_eq_ok, except_pure_eq_ok] at h; obtain ⟨_, _, h⟩ := h; exact h.symm) hfor p hp
      simp only [except_bind_eq_ok] at h
      obtain ⟨a', ha', _⟩ := h
      exact ⟨a', ha'⟩
    · simp at hrest'
  have : evalExpr cx (n + 1) (.callValue fe args i c) = (do
      match ← evalExpr cx n fe with
      | .closure f env => do
          checkFx cx f i c
          let fn ← findFn cx f
          let (r, _) ← callFn cx n fn (env :: (← evalArgs cx n args))
          match r with
          | some v => pure v
          | none => stuck s!"{f} returns no value"
      | _ => stuck "call of a non-function") := by rw [evalExpr]; rfl
  rw [this]
  have hE := ihE fcP fcC st Γ s fe rf (.fn ps T0 fi fc0) false hP hC hinv hFs hrf (.inl htf)
  refine run_bind_cases (fun v1 s1 h1 => ?_) (fun e s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact hE
  rw [h1] at hE
  obtain ⟨e1, _, hfit, _, hcl⟩ := hE
  obtain ⟨f, env, fn, envP, rest, rfl, hcf⟩ := hcl.fn_inv
  dsimp only
  refine run_bind_cases (fun u s1' h1' => ?_) (fun e s1' h1' => ?_)
  rotate_left
  · rcases checkFx_run cx f i c s1 with ⟨_, h⟩ | ⟨m, h⟩ <;> rw [h] at h1' <;> cases h1'
    exact ⟨e1, trivial⟩
  have hs1 : s1' = s1 := by
    rcases checkFx_run cx f i c s1 with ⟨_, h⟩ | ⟨m, h⟩ <;> rw [h] at h1' <;> cases h1' <;> rfl
  subst s1'
  try dsimp only
  have hff : findFn cx f = pure fn := by unfold findFn; rw [hcf.find]
  rw [hff, pure_bind]
  have hname : fn.name = f := by simpa using List.find?_some hcf.find
  have hfind' : cx.prog.fns.find? (·.name == fn.name) = some fn := by rw [hname]; exact hcf.find
  have hfenv : Fits env := by cases hfit with | closure _ _ h => exact h
  have hA := ihA fcP fcC st Γ s1 args avs hP hC (e1 ▸ hinv) (e1 ▸ hFs) havs (checkArgs_typed hca)
  refine run_bind_cases (fun vs s2 h2 => ?_) (fun e s2 h2 => ?_)
  rotate_left
  · rw [h2] at hA; exact ⟨hA.1.trans e1, hA.2⟩
  rw [h2] at hA
  obtain ⟨e2, hcs, _, _, hcla⟩ := hA
  have hps := hcf.params
  have htys := hcf.tys
  obtain ⟨frame, hfr⟩ := fnValueStep_ok (fn.params.zip (avalOf env :: avs)) [] (by
    rw [hps]
    intro pa hpa
    simp only [List.zip_cons_cons, List.mem_cons] at hpa
    rcases hpa with rfl | hpa
    · exact hcf.envBind
    · obtain ⟨q, a⟩ := pa
      have := mem_zip_map (f := fun (q : Param) => q.ty) hpa
      rw [htys] at this
      exact hbind _ this)
  have hclp : All2 (fun (q : Param) w => CloTy cx.prog q.ty w) fn.params (env :: vs) := by
    rw [hps]
    refine .cons (valFits_cloTy hcf.envFits) (All2.of_map (f := fun (q : Param) => q.ty) ?_)
    rw [htys]; exact checkArgs_cloTy hca hcla
  have hK := ihC fn (env :: vs) (avalOf env :: avs) frame s2 hfind'
    (G.noRel_of (List.mem_of_find?_eq_some hfind') hcf.result) (.cons ⟨conc_avalOf env, hfenv⟩ hcs) hclp
    ⟨fnValueStep, fnValueStep_step, hfr⟩ (.inl hcf.req)
  refine run_bind_cases (fun p s3 h3 => ?_) (fun e s3 h3 => ?_)
  · rw [h3] at hK
    obtain ⟨res, finals⟩ := p
    obtain ⟨e3, hrs, _⟩ := hK
    dsimp only
    split
    · rename_i v
      obtain ⟨_, hfv, hht⟩ := hrs v rfl
      obtain ⟨hv, hcv⟩ := hht T0 hcf.result
      exact ⟨e3.trans (e2.trans e1), topOf_conc hcf.resPos hv hfv, hfv, hup _ _ (.free hcf.resPos), hupc _ _ hcv⟩
    · exact ⟨e3.trans (e2.trans e1), trivial⟩
  · rw [h3] at hK
    exact ⟨hK.1.trans (e2.trans e1), hK.2⟩

end cases

/-- **Expressions are sound, one fuel step up.** -/
theorem exprOK_succ {cx : Ctx} {n : Nat} (G : GlobalOK cx) (ihE : ExprOK cx n) (ihA : ArgsOK cx n)
    (ihF : FieldsOK cx n) (ihC : CallOK cx n) : ExprOK cx (n + 1) := by
  intro fcP fcC st Γ s e r T ap hP hC hinv hFs har hty
  cases e with
  | val v =>
      have har' := har
      rw [aexpr_val_ok har]; exact expr_val hP hC har' hty
  | var x =>
      simp only [aexpr, except_pure_eq_ok] at har; subst har; exact expr_var hinv hty
  | prim op args =>
      by_cases hab : (op = .and ∨ op = .or) ∧ args.length = 2
      · obtain ⟨hop, hl⟩ := hab
        match args, hl with
        | [a, b], _ =>
            rcases hop with rfl | rfl
            · exact expr_and G.oracle.fits ihE hP hC hinv hFs har hty
            · exact expr_or G.oracle.fits ihE hP hC hinv hFs har hty
      · exact expr_prim ihA hP hC hinv hFs hab har hty
  | record name fs => exact expr_record ihF hP hC hinv hFs har hty
  | field e f => exact expr_field ihE hP hC hinv hFs har hty
  | inject tag p => exact expr_inject ihE hP hC hinv hFs har hty
  | call f args => exact expr_call G ihA ihC hP hC hinv hFs har hty
  | callValue fe args i c => exact expr_callValue G ihE ihA ihC hP hC hinv hFs har hty
  | gateway g args => exact expr_gateway G ihA hP hC hinv hFs har hty
  | «opaque» ty args w t o c sc i cv => exact (typedAt_opaque hty).elim

/-- The expression bundle: expressions, argument lists and field lists. -/
def ExprsOK (cx : Ctx) (n : Nat) : Prop := ExprOK cx n ∧ ArgsOK cx n ∧ FieldsOK cx n

theorem exprsOK_zero (cx : Ctx) : ExprsOK cx 0 := ⟨exprOK_zero cx, argsOK_zero cx, fieldsOK_zero cx⟩

theorem exprsOK_succ {cx : Ctx} {n : Nat} (G : GlobalOK cx) (ih : ExprsOK cx n) (ihC : CallOK cx n) :
    ExprsOK cx (n + 1) :=
  ⟨exprOK_succ G ih.1 ih.2.1 ih.2.2 ihC, argsOK_succ ih.1 ih.2.1, fieldsOK_succ ih.1 ih.2.2⟩


/-! ## The initialiser of a `with` -/

/-- A `with` initialiser that is neither a gateway nor a call is a construction checked against
the owner's type as an argument. -/
theorem checkWithInit_check {fc : FnCx} {Γ : Env} {t : Ty} {e : Expr} (h : checkOrdinaryWithInit fc Γ t e = .ok ())
    (hg : ∀ g args, e ≠ .gateway g args) (hc : ∀ f args, e ≠ .call f args) : check fc Γ true e t = .ok () := by
  unfold checkOrdinaryWithInit at h
  split at h
  · exact absurd rfl (hg _ _)
  · exact absurd rfl (hc _ _)
  · simp only [except_bind_eq_ok] at h
    obtain ⟨u, hu, _⟩ := h
    exact hu

theorem eraseDups_length_le : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: as, h => by
      rw [List.eraseDups_cons]
      simp only [List.length_cons] at h ⊢
      have h1 := List.length_filter_le (fun b => !b == a) as
      have := eraseDups_length_le n (as.filter fun b => !b == a) (by omega)
      omega

theorem nodup_of_eraseDups_length : ∀ (n : Nat) (l : List String), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, h, he => by
      rw [List.eraseDups_cons] at he
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h he
      have h1 := List.length_filter_le (fun b => !b == a) as
      have h2 := eraseDups_length_le n (as.filter fun b => !b == a) (by omega)
      have hf : (as.filter fun b => !b == a).length = as.length := by omega
      have hall := List.length_filter_eq_length_iff.mp hf
      have heq : (as.filter fun b => !b == a) = as := List.filter_eq_self.mpr hall
      rw [heq] at he
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_of_eraseDups_length n as (by omega) he⟩
      have := hall a hm
      simp at this


/-- A variable in transit position of a construction `Check` accepts is a `with` owner or a plain
binding of a handle-free type. -/
def TransitVar (Γ : Env) (x : String) : Prop :=
  ∃ vi, Γ.lookup x = some vi ∧ (vi.role = .withOwner ∨ (vi.role = .plain ∧ vi.ty.hasHandle = false))

/-- A variable in transit position of a construction `Check` accepts is live, and an owner or a
plain binding of a handle-free type. -/
def TransitLive (Γ : Env) (x : String) : Prop :=
  ∃ vi, Γ.lookup x = some vi ∧ vi.dead = false ∧
    (vi.role = .withOwner ∨ (vi.role = .plain ∧ vi.ty.hasHandle = false)) ∧
    -- no iteration in scope borrows its elements (R-15-WITH-17)
    Env.lentFrom Γ x = false

theorem TransitLive.var {Γ : Env} {x : String} (h : TransitLive Γ x) : TransitVar Γ x := by
  obtain ⟨vi, hl, _, hr, _⟩ := h; exact ⟨vi, hl, hr⟩

theorem ownerSomeOk_spec {Γ : Env} {x : String} {t : Ty} (h : ownerSomeOk Γ x t = true) :
    Γ.lookup x = some ⟨t, .withOwner, false⟩ ∧ t.hasHandle = true ∧
      t.hasPosition = false ∧ Γ.lentFrom x = false := by
  unfold ownerSomeOk at h
  split at h
  · rename_i vi hv
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨role, dead⟩, ty⟩, handles⟩, position⟩, loans⟩ := h
    cases vi
    subst_vars
    exact ⟨hv, handles, position, loans⟩
  · cases h

theorem withSomeOwner_shape {t : Ty} {e : Expr} {x : String} {payload : Ty}
    (h : withSomeOwner t e = some (x, payload)) :
    t = .opt payload ∧ e = .prim .some [.var x] := by
  unfold withSomeOwner at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem checkWithOwnerSome_ok {fc : FnCx} {Γ : Env} {t : Ty} {e : Expr} {x : String} {payload : Ty}
    (kind : withSomeOwner t e = some (x, payload)) (checked : checkWithInit fc Γ t e = .ok ()) :
    ownerSomeOk Γ x payload = true := by
  unfold checkWithInit at checked
  rw [kind] at checked
  dsimp only at checked
  split at checked
  · assumption
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at checked

mutual
theorem transitOk_vars {fc : FnCx} {Γ : Env} :
    ∀ (e : Expr), transitOk fc Γ e = true → ∀ x ∈ e.transit, TransitLive Γ x
  | .var y, h, x, hx => by
      simp only [Expr.transit, List.mem_singleton] at hx; subst hx
      simp only [transitOk] at h
      split at h
      · rename_i vi hl
        refine ⟨vi, hl, ?_⟩
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      · cases h
  | .record _ fs, h, x, hx => by
      simp only [Expr.transit] at hx; simp only [transitOk] at h
      exact transitFields_vars fs h x hx
  | .prim op args, h, x, hx => by
      cases op
      all_goals (try (simp [Expr.transit] at hx; done))
      simp only [Expr.transit] at hx; simp only [transitOk] at h
      exact transitArgs_vars args h x hx
  | .inject _ p, h, x, hx => by
      simp only [Expr.transit] at hx; simp only [transitOk] at h
      exact transitOk_vars p h x hx
  | .val _, _, x, hx | .field .., _, x, hx | .call .., _, x, hx
  | .callValue .., _, x, hx | .gateway .., _, x, hx => by simp [Expr.transit] at hx

theorem transitArgs_vars {fc : FnCx} {Γ : Env} :
    ∀ (as : List Expr), transitArgsOk fc Γ as = true → ∀ x ∈ transitArgs as, TransitLive Γ x
  | [], _, x, hx => by simp [transitArgs] at hx
  | a :: as, h, x, hx => by
      simp only [transitArgsOk, Bool.and_eq_true] at h
      simp only [transitArgs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact transitOk_vars a h.1 x hx
      · exact transitArgs_vars as h.2 x hx

theorem transitFields_vars {fc : FnCx} {Γ : Env} :
    ∀ (fs : List (String × Expr)), transitFieldsOk fc Γ fs = true → ∀ x ∈ transitFields fs, TransitLive Γ x
  | [], _, x, hx => by simp [transitFields] at hx
  | (_, e) :: fs, h, x, hx => by
      simp only [transitFieldsOk, Bool.and_eq_true] at h
      simp only [transitFields, List.mem_append] at hx
      rcases hx with hx | hx
      · exact transitOk_vars e h.1 x hx
      · exact transitFields_vars fs h.2 x hx
end

/-- What a `with` initialiser `Check` accepts names in transit position: owners (moved, each once)
and plain handle-free bindings (copied). A gateway or call names none. -/
theorem checkWithInit_transit {fc : FnCx} {Γ : Env} {t : Ty} {e : Expr} (h : checkWithInit fc Γ t e = .ok ()) :
    (∀ x ∈ withTransit t e, TransitLive Γ x) ∧ (movedBy Γ t e).Nodup := by
  cases kind : withSomeOwner t e with
  | some pair =>
      obtain ⟨x, payload⟩ := pair
      obtain ⟨lookup, _, _, loans⟩ := ownerSomeOk_spec (checkWithOwnerSome_ok kind h)
      simp only [movedBy, withTransit, kind]
      refine ⟨fun y hy => ?_, by simp [lookup]⟩
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨_, lookup, rfl, .inl rfl, loans⟩
  | none =>
      simp only [withTransit, kind]
      replace h : checkOrdinaryWithInit fc Γ t e = .ok () := by simpa [checkWithInit, kind] using h
      unfold checkOrdinaryWithInit at h
      split at h
      · simp [Expr.transit, movedBy, withTransit, kind]
      · simp [Expr.transit, movedBy, withTransit, kind]
      · simp only [except_bind_eq_ok] at h
        obtain ⟨u, _, h⟩ := h
        split at h
        · rename_i ht
          split at h
          · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · rename_i hnd
            refine ⟨transitOk_vars _ ht, ?_⟩
            have : (movedBy Γ t e).eraseDups.length = (movedBy Γ t e).length := by simpa using hnd
            exact nodup_of_eraseDups_length _ _ (Nat.le_refl _) this
        · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- What `Check` asks of a `with`: a fresh name, a `Releasable` type with no position, an
initialiser, and the body checked with the owner in front of the environment in which the owners
the initialiser moved are dead. -/
theorem checkWith_ok {fc : FnCx} {Γ : Env} {h : String} {t : Ty} {e : Expr} {body : List Stmt}
    {r : Option Env} (hc : checkStmt fc Γ (.with h t e body) = .ok r) :
    ∃ u rb, fresh Γ h = .ok u ∧ t.hasHandle = true ∧ t.hasPosition = false ∧
      checkWithInit fc Γ t e = .ok () ∧
      checkBlock fc ((h, ⟨t, .withOwner, false⟩) :: markDead Γ (movedBy Γ t e)) body = .ok rb ∧
      r = rb.map (restrict (markDead Γ (movedBy Γ t e))) := by
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨u, hf, hc⟩ := hc
  split at hc
  rotate_left
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
  rename_i hh
  split at hc
  · simp at hc
  rename_i hp
  simp only [except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨w, hw, rb, hrb, hc⟩ := hc
  exact ⟨u, rb, hf, ((Bool.and_eq_true _ _).mp hh).1, by simpa using hp, hw, hrb, hc.symm⟩

/-- A `with` initialiser (a call or gateway producing a value of the owner's type, or a
construction) of fuel `n` is sound. -/
def WithOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AState) (Γ : Env) (s : St) (e : Expr) (r : AVal) (t : Ty),
    fcP.prog = cx.prog → fcC.prog = cx.prog → EInv cx.prog st Γ s.env → RelDom.FHolds cx.prog fcP.fs s.env →
    aexpr fcP st e = .ok r → checkWithInit fcC Γ t e = .ok () →
    ∃ T', EPost cx.prog s.env r T' ((ExceptT.run (evalExpr cx n e)).run s) ∧
      ∀ v, CloTy cx.prog T' v → CloTy cx.prog t v

theorem withOK_zero (cx : Ctx) : WithOK cx 0 := by
  intro _ _ _ _ s _ _ _ _ _ _ _ _ _
  exact ⟨_, by rw [evalExpr]; exact ⟨rfl, trivial⟩, fun _ h => h⟩

private theorem ordinaryWithOK_succ {cx : Ctx} {n : Nat} (G : GlobalOK cx) (ihA : ArgsOK cx n)
    (ihC : CallOK cx n) (ihE1 : ExprOK cx (n + 1))
    {fcP : PCx} {fcC : FnCx} {st : AState} {Γ : Env} {s : St} {e : Expr} {r : AVal} {t : Ty}
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hinv : EInv cx.prog st Γ s.env)
    (hFs : RelDom.FHolds cx.prog fcP.fs s.env) (har : aexpr fcP st e = .ok r)
    (hw : checkOrdinaryWithInit fcC Γ t e = .ok ()) :
    ∃ T', EPost cx.prog s.env r T' ((ExceptT.run (evalExpr cx (n + 1) e)).run s) ∧
      ∀ v, CloTy cx.prog T' v → CloTy cx.prog t v := by
  cases e with
  | gateway g args =>
      simp only [checkOrdinaryWithInit, except_bind_eq_ok] at hw
      obtain ⟨gw, hfg, _, hca, hu⟩ := hw
      unfold findGw at hfg
      split at hfg
      · rename_i gw' hgw
        simp only [except_pure_eq_ok] at hfg; subst hfg
        rw [hC] at hgw
        have ht : gw'.result = t := by
          split at hu
          · rename_i h; simpa using h
          · simp [fail, throw, throwThe, MonadExceptOf.throw] at hu
        exact ⟨_, expr_gateway_core G ihA hP hC hinv hFs hgw hca har, fun _ _ => .free (ht ▸ G.gwNoFn g gw' hgw)⟩
      · simp at hfg
  | call f args =>
      simp only [checkOrdinaryWithInit, except_bind_eq_ok] at hw
      obtain ⟨fn, hfn, hw⟩ := hw
      split at hw
      · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hw
      rename_i hmut
      simp only [except_bind_eq_ok] at hw
      obtain ⟨pts, hpt, _, hca, hu⟩ := hw
      have hres : fn.result = some t := by
        split at hu
        · rename_i h; simpa using h
        · simp [fail, throw, throwThe, MonadExceptOf.throw] at hu
      unfold findFnC at hfn
      split at hfn
      · rename_i fn' hfind
        simp only [except_pure_eq_ok] at hfn; subst hfn
        rw [hC] at hfind
        exact ⟨_, expr_call_core G ihA ihC hP hC hinv hFs hfind hmut hpt hca hres har, fun _ h => resultTy_cloTy_back h⟩
      · simp at hfn
  -- a construction: an expression checked against the owner's type, as an argument
  | _ =>
      exact ⟨t, ihE1 fcP fcC st Γ s _ r t true hP hC hinv hFs har
        (.inr (checkWithInit_check hw (fun _ _ h => by cases h) (fun _ _ h => by cases h))), fun _ h => h⟩

theorem evalOwnerSome_succ (cx : Ctx) (x : String) (n : Nat) :
    evalExpr cx (n + 3) (.prim .some [.var x]) = (do
      let value ← readVar x
      pure (.some value)) := by
  rw [show n + 3 = n + 2 + 1 from rfl, evalExpr_prim_gen (by simp)]
  rw [evalArgs, evalExpr, evalArgs]
  simp [evalPrim]
  all_goals omega

theorem evalOwnerSome_short (cx : Ctx) (x : String) (n : Nat) (h : n < 3) :
    evalExpr cx n (.prim .some [.var x]) = throw .fuel := by
  have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

theorem withOK_succ {cx : Ctx} {n : Nat} (G : GlobalOK cx) (ihA : ArgsOK cx n) (ihC : CallOK cx n)
    (ihE1 : ExprOK cx (n + 1)) : WithOK cx (n + 1) := by
  intro fcP fcC st Γ s e r t hP hC hinv hFs har hw
  cases kind : withSomeOwner t e with
  | none =>
      exact ordinaryWithOK_succ G ihA ihC ihE1 hP hC hinv hFs har (by simpa [checkWithInit, kind] using hw)
  | some pair =>
      obtain ⟨x, payload⟩ := pair
      obtain ⟨lookup, _, _, _⟩ := ownerSomeOk_spec (checkWithOwnerSome_ok kind hw)
      obtain ⟨rfl, rfl⟩ := withSomeOwner_shape kind
      refine ⟨.opt payload, ?_, fun _ h => h⟩
      by_cases short : n + 1 < 3
      · rw [evalOwnerSome_short _ _ _ short]; exact ⟨rfl, trivial⟩
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = k + 3 := ⟨n - 2, by omega⟩
        rw [hk, evalOwnerSome_succ]
        have read := readVar_post x s s rfl
        refine run_bind_cases (fun value st' readRun => ?_) (fun er st' readRun => ?_)
        · rw [readRun] at read
          obtain ⟨stateEq, b, binding, hv⟩ := read
          subst st'
          have result : r = relMeetC fcP fcP.fs st (.prim .some [.var x]) (.present (st.get x)) :=
            Except.ok.inj har.symm
          have full : (ExceptT.run (evalExpr cx (k + 3) (.prim .some [.var x]))).run s = (.ok (.some value), s) := by
            rw [evalOwnerSome_succ]; exact bind_run_ok readRun rfl
          exact ⟨rfl, result.symm ▸ RelDom.relMeetC_conc hFs hinv.covers full
            (Conc.present (hinv.covers x b value binding hv)) hP,
            .some _ (hinv.fits.lookup binding hv),
            .some (hinv.valty x _ b value lookup rfl binding hv),
            .some (hinv.clo x _ b value lookup binding hv)⟩
        · rw [readRun] at read
          exact ⟨congrArg St.env read.1, read.2⟩

end Core
