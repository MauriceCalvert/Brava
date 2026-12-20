
/-
Featherweight Brava — a statement-level call with loans (towards T7).

`x.f(mutable a, b)` evaluates its arguments (copy in), calls, and on a
normal return copies the final values of the `mutable` parameters back into
the loaned variables; a panic leaves the loaned variables dead.
-/
import Featherweight.StmtLoop

namespace Core

open Core.Proof

/-- `aloan`'s abstraction of one argument. -/
def ArgAbs (fc : PCx) (st : AState) (a : Arg) (av : AVal) : Prop :=
  (∀ e, a = .value e → aexpr fc st e = .ok av) ∧ (∀ x, a = .loan x → av = st.get x)

/-- What `Check` knows of a loaned variable after the call. -/
def LoanOK (Γ : Env) (x : String) : Prop :=
  ∃ vi, Γ.lookup x = some vi ∧ vi.dead = false ∧ vi.role.typedRole = true ∧ vi.ty.hasPosition = false ∧
    ∀ y vy, Γ.lookup y = some vy → vy.dead = false → vy.ty.positionList? ≠ some x

/-- One copy-back step, as `execStmt` runs it. -/
def cbBody (x : String × Val) (_ : PUnit) : M (ForInStep PUnit) := do
  let b ← lookup x.fst
  match b.ty with
  | some t => do
    let v ← conform t x.snd
    setVal x.fst (some v)
    pure (ForInStep.yield PUnit.unit)
  | _ => do
    stuck (toString x.fst ++ toString " is read-only")
    pure (ForInStep.yield PUnit.unit)

theorem tyOf_some {st : AState} {x : String} {t : Ty} (h : st.tyOf x = some t) : ∃ a, st.lookup x = some (t, a) := by
  unfold AState.tyOf at h
  cases hl : st.lookup x with
  | none => rw [hl] at h; cases h
  | some p => rw [hl] at h; cases h; exact ⟨p.2, rfl⟩

theorem cb_step {Γ : Env} {sA : AState} {x : String} {w : Val} {what : String} {t : Ty} {a v : AVal} (s0 : St)
    (hs : SInv pg sA Γ s0.env) (hx : LoanOK Γ x) (hty : sA.tyOf x = some t) (hb : bindTo what t a = .ok v)
    (hc : Conc a w) (hf : Fits w) (hcl : ∀ vi, Γ.lookup x = some vi → CloTy pg vi.ty w) :
    Hoare (· = s0) (cbBody (x, w) PUnit.unit)
      (fun r s => r = .yield PUnit.unit ∧ SInv pg (sA.set x v) Γ s.env ∧ s.env.map Prod.fst = s0.env.map Prod.fst ∧
        ∀ y, y ≠ x → s.env.lookup y = s0.env.lookup y)
      (fun e s => NoLogic e ∧ RInv pg Γ s.env ∧ s.env.map Prod.fst = s0.env.map Prod.fst) := by
  obtain ⟨vi, hl, hd, hpl, hnp, hnopos⟩ := hx
  obtain ⟨a0, hla⟩ := tyOf_some hty
  have ht : t = vi.ty := hs.agree x vi t a0 hl hd hla
  subst ht
  have hok := hs.r.posok x vi hl
  unfold cbBody
  refine Hoare.bind' (Hoare.conseq (lookup_post s0) (fun _ h => h) (fun _ _ h => h)
    (fun e s h => (by obtain ⟨rfl, m, rfl⟩ := h; exact ⟨trivial, hs.r, rfl⟩))) fun b s hs1 => ?_
  obtain ⟨rfl, hbx⟩ := hs1
  have hbt : b.ty = some vi.ty := hs.r.plain x vi b hl (VarInfo.typedB_of_role hpl) hbx
  simp only [hbt]
  refine Hoare.bind' (Hoare.conseq (Hoare.and (conform_t7 (what := what) s hok hc hf hb)
      (Hoare.pre (conform_clo (p := pg) vi.ty w) fun _ _ => trivial)) (fun _ h => h) (fun _ _ h => h)
    (fun e s1 h => (by obtain ⟨⟨rfl, hn⟩, _⟩ := h; exact ⟨hn, hs.r, rfl⟩))) (fun v' s1 hs2 => ?_) s rfl
  obtain ⟨⟨rfl, hbp, hf'⟩, hcv⟩ := hs2
  obtain ⟨hc', hht⟩ := hbp (posBound_free hnp)
  refine Hoare.bind' (Hoare.conseq (setVal_post s1) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.elim))
    (fun u s2 he => ?_) s1 rfl
  refine Hoare.pure' (fun s3 h3 => ?_) s2 rfl
  subst h3
  refine ⟨rfl, ?_, by rw [he, updateEnv_fst], fun y hy => by rw [he, lookup_updateEnv]; simp [hy]⟩
  rw [he]
  exact hs.set hl (VarInfo.typedB_of_role hpl) hbx hc' hf' hht (ValTy.free hnp) (fun y vi0 h => ⟨vi0, h, rfl⟩)
    (fun y vi' h => ⟨vi', h, rfl, rfl, fun h _ => h, fun hd' _ hp => (hnopos y vi' h hd' hp).elim⟩)
    (hcv (hcl vi hl))


/-- A loan goes to a `mutable` parameter, a value to an ordinary one. -/
def ModeOK (pa : Param × Arg) : Prop :=
  match pa.2 with
  | .loan _ => pa.1.isMutable = true
  | .value _ => pa.1.isMutable = false

def loanName : Arg → Option String := fun x =>
  match x with
  | Arg.loan x => some x
  | x => none

/-- **Copy-back keeps the invariant**: the loop over the loans, against the
analysis's loop over the parameters. -/
theorem copyback {Γ : Env} {after : AState} {F : Param × Arg → AState → Except String (ForInStep AState)}
    (hF : ∀ pa sB r, F pa sB = .ok r → match pa.2 with
      | .loan x => ∃ what t v, sB.tyOf x = some t ∧ bindTo what t (after.get pa.1.name) = .ok v ∧
          r = .yield (sB.set x v)
      | .value _ => r = .yield sB) :
    ∀ (L : List (Param × Arg)) (ws : List Val) (sA rA : AState) (s0 : St),
    (∀ pa ∈ L, ModeOK pa) →
    All2 (fun (p : Param) w => Conc (after.get p.name) w ∧ Fits w ∧ CloTy pg p.ty w)
      ((L.map Prod.fst).filter (·.isMutable)) ws →
    (∀ pa ∈ L, ∀ x, pa.2 = .loan x → LoanOK Γ x) →
    (∀ pa ∈ L, ∀ x, pa.2 = .loan x → ∀ vi, Γ.lookup x = some vi → fits pa.1.ty vi.ty = true) →
    SInv pg sA Γ s0.env → forIn L sA F = .ok rA →
    Hoare (· = s0) (forIn (((L.map Prod.snd).filterMap loanName).zip ws) PUnit.unit cbBody)
      (fun _ s => SInv pg rA Γ s.env ∧ AState.shape rA = AState.shape sA ∧ s.env.map Prod.fst = s0.env.map Prod.fst ∧
        ∀ y, y ∉ (L.map Prod.snd).filterMap loanName → s.env.lookup y = s0.env.lookup y)
      (fun e s => NoLogic e ∧ RInv pg Γ s.env ∧ s.env.map Prod.fst = s0.env.map Prod.fst)
  | [], ws, sA, rA, s0, _, _, _, _, hs, hfor => by
      simp only [List.forIn_nil] at hfor
      cases hfor
      simp only [List.map_nil, List.filterMap_nil, List.zip_nil_left, List.forIn_nil]
      refine Hoare.pure' fun s h => ?_
      subst h
      exact ⟨hs, by simp, by simp, fun _ _ => rfl⟩
  | (p, a) :: L, ws, sA, rA, s0, hm, hws, hlo, hft, hs, hfor => by
      rw [List.forIn_cons] at hfor
      cases hr : F (p, a) sA with
      | error e => rw [hr] at hfor; cases hfor
      | ok r =>
        rw [hr] at hfor
        have spec := hF _ _ _ hr
        have hm0 := hm (p, a) (List.mem_cons_self ..)
        have hmL : ∀ pa ∈ L, ModeOK pa := fun pa h => hm pa (List.mem_cons_of_mem _ h)
        have hloL : ∀ pa ∈ L, ∀ x, pa.2 = .loan x → LoanOK Γ x := fun pa h => hlo pa (List.mem_cons_of_mem _ h)
        have hftL : ∀ pa ∈ L, ∀ x, pa.2 = .loan x → ∀ vi, Γ.lookup x = some vi → fits pa.1.ty vi.ty = true :=
          fun pa h => hft pa (List.mem_cons_of_mem _ h)
        cases a with
        | value e =>
            simp only at spec
            subst spec
            simp only [bind, Except.bind] at hfor
            simp only [ModeOK] at hm0
            simp only [List.map_cons, List.filter_cons, hm0, List.filterMap_cons, loanName] at hws ⊢
            exact Hoare.conseq (copyback hF L ws sA rA s0 hmL hws hloL hftL hs hfor) (fun _ h => h)
              (fun _ _ h => h) (fun _ _ h => h)
        | loan x =>
            simp only at spec
            obtain ⟨what, t, v, hty, hb, rfl⟩ := spec
            simp only [ModeOK] at hm0
            simp only [List.map_cons, List.filter_cons, hm0, ite_true, List.filterMap_cons, loanName] at hws ⊢
            cases ws with
            | nil => cases hws
            | cons w ws =>
              obtain _ | ⟨⟨hc, hf, hcw⟩, hws⟩ := hws
              simp only [bind, Except.bind] at hfor
              simp only [List.zip_cons_cons, List.forIn_cons]
              refine Hoare.bind' (cb_step s0 hs (hlo (p, .loan x) (List.mem_cons_self ..) x rfl) hty hb hc hf
                fun vi hl => fits_cloTy (hft (p, .loan x) (List.mem_cons_self ..) x rfl vi hl) hcw)
                fun r s1 h1 => ?_
              obtain ⟨rfl, hs1, hn1, hl1⟩ := h1
              have := copyback hF L ws (sA.set x v) rA s1 hmL hws hloL hftL hs1 hfor
              refine Hoare.conseq this (fun _ h => h)
                (fun _ s h => ⟨h.1, ?_, h.2.2.1.trans hn1, fun y hy => ?_⟩)
                (fun _ s h => ⟨h.1, h.2.1, h.2.2.trans hn1⟩) s1 rfl
              · rw [h.2.1, AState.shape_set]
              · simp only [List.map_cons, List.filterMap_cons, loanName, List.mem_cons, not_or] at hy
                exact (h.2.2.2 y hy.2).trans (hl1 y hy.1)


/-- What `Check` gave an argument of a statement call says of its value's closures. -/
def ArgClo (pg : Program) (fc : FnCx) (Γ : Env) (a : Arg) (w : Val) : Prop :=
  (∀ e T, a = .value e → check fc Γ true e T = .ok () → CloTy pg T w) ∧
  (∀ x vi, a = .loan x → Γ.lookup x = some vi → CloTy pg vi.ty w)

/-- After a statement call's arguments: the frame is unchanged, no logic
panic, and each value is admitted by its abstraction and fits. -/
def CAPost (pg : Program) (fc : FnCx) (Γ : Env) (args : List Arg) (env : List (String × Binding))
    (avs : List AVal) : Except Signal (List Val) × St → Prop
  | (.ok vs, s') => s'.env = env ∧ All2 (fun a w => Conc a w ∧ Fits w) avs vs ∧ All2 (ArgClo pg fc Γ) args vs
  | (.error e, s') => s'.env = env ∧ NoLogic e

def CallArgsOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AState) (Γ : Env) (s : St) (args : List Arg) (avs : List AVal),
    fcP.prog = cx.prog → fcC.prog = cx.prog → EInv cx.prog st Γ s.env →
    RelDom.FHolds cx.prog fcP.fs s.env → All2 (ArgAbs fcP st) args avs →
    (∀ e, Arg.value e ∈ args → ∃ T, check fcC Γ true e T = .ok ()) →
    CAPost cx.prog fcC Γ args s.env avs ((ExceptT.run (evalCallArgs cx n args)).run s)

theorem callArgsOK_zero (cx : Ctx) : CallArgsOK cx 0 := by
  intro _ _ _ _ s _ _ _ _ _ _ _ _
  rw [evalCallArgs]
  exact ⟨rfl, trivial⟩

theorem callArgsOK_succ {cx : Ctx} {n : Nat} (ihE : ExprOK cx n) (ihCA : CallArgsOK cx n) :
    CallArgsOK cx (n + 1) := by
  intro fcP fcC st Γ s args avs hP hC hinv hfh hab hty
  cases args with
  | nil =>
      cases hab
      simp only [evalCallArgs]
      exact ⟨rfl, .nil, .nil⟩
  | cons a as =>
      obtain _ | ⟨⟨hv, hl⟩, hab'⟩ := hab
      rename_i av avs'
      have htyT : ∀ e, Arg.value e ∈ as → ∃ T, check fcC Γ true e T = .ok () :=
        fun e h => hty e (List.mem_cons_of_mem _ h)
      have : evalCallArgs cx (n + 1) (a :: as) = (do
          let v ← match a with
            | .value e => evalExpr cx n e
            | .loan x => readVar x
          pure (v :: (← evalCallArgs cx n as))) := by simp only [evalCallArgs]; cases a <;> rfl
      rw [this]
      have tail : ∀ (v : Val) (s1 : St), s1.env = s.env → Conc av v → Fits v → ArgClo cx.prog fcC Γ a v →
          CAPost cx.prog fcC Γ (a :: as) s.env (av :: avs')
            ((ExceptT.run (do pure (v :: (← evalCallArgs cx n as)) : M (List Val))).run s1) := by
        intro v s1 he hc hf hcl
        have hinv1 : EInv cx.prog st Γ s1.env := he ▸ hinv
        have hT := ihCA fcP fcC st Γ s1 as avs' hP hC hinv1 (he ▸ hfh) hab' htyT
        refine run_bind_cases (fun vs s2 h2 => ?_) (fun e s2 h2 => ?_)
        · rw [h2] at hT
          obtain ⟨he2, hall, hcls⟩ := hT
          exact ⟨he2.trans he, .cons ⟨hc, hf⟩ hall, .cons hcl hcls⟩
        · rw [h2] at hT
          exact ⟨hT.1.trans he, hT.2⟩
      cases a with
      | value e =>
          obtain ⟨T, hT⟩ := hty e (List.mem_cons_self ..)
          have hE := ihE fcP fcC st Γ s e av T true hP hC hinv hfh (hv e rfl) (.inr hT)
          refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
          · rw [h1] at hE
            obtain ⟨he, hc, hf, _, hclv⟩ := hE
            exact tail v s1 he hc hf ⟨fun e' T' he' hT' => by
              cases he'
              have hE' := ihE fcP fcC st Γ s e av T' true hP hC hinv hfh (hv e rfl) (.inr hT')
              rw [h1] at hE'; exact hE'.2.2.2.2, fun _ _ h => by cases h⟩
          · rw [h1] at hE
            exact hE
      | loan x =>
          have hR := readVar_post x s s rfl
          refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
          · have hR' := hR
            simp only [Post] at hR'
            rw [h1] at hR'
            obtain ⟨rfl, b, hb, hbv⟩ := hR'
            exact tail v _ rfl (by rw [hl x rfl]; exact hinv.covers x b v hb hbv) (hinv.fits.lookup hb hbv)
              ⟨fun _ _ h _ => (by cases h), fun x' vi hx hvi => by
                cases hx
                exact hinv.clo x vi b v hvi hb hbv⟩
          · have hR' := hR
            simp only [Post] at hR'
            rw [h1] at hR'
            obtain ⟨rfl, hn⟩ := hR'
            exact ⟨rfl, hn⟩


theorem checkLoanCall_spec {fc : FnCx} {Γ : Env} {f : String} {args : List Arg} {u : Unit}
    (h : checkLoanCall fc Γ f args = .ok u) :
    ∃ fn, fc.prog.fns.find? (·.name == f) = some fn ∧ fn.params.length = args.length ∧
      (∀ pa ∈ fn.params.zip args, ModeOK pa) ∧ (∀ e, Arg.value e ∈ args → ∃ T, check fc Γ true e T = .ok ()) ∧
      fn.releases = none := by
  unfold checkLoanCall at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨fn, hfn, h⟩ := h
  have hfind : fc.prog.fns.find? (·.name == f) = some fn := by
    unfold findFnC at hfn
    split at hfn
    · rename_i fn' h'; cases hfn; exact h'
    · simp [fail, throw, throwThe, MonadExceptOf.throw] at hfn
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hlen
  simp only [except_bind_eq_ok] at h
  obtain ⟨ptys, hp, _, hfor, hrest⟩ := h
  have hlen : fn.params.length = args.length := by simpa using hlen
  have hpl := paramTys_length hp
  have hrel : fn.releases = none := by
    have FF : ∀ {α : Type} (m : String) (k : Unit → C α) (r : α), (fail m >>= k : C α) ≠ .ok r := by
      intro α m k r h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    split at hrest
    · exact absurd hrest (FF _ _ _)
    cases hr : fn.releases with
    | none => rfl
    | some _ => simp [hr, fail, throw, throwThe, MonadExceptOf.throw] at hrest
  have body : ∀ (i : Nat) (p : Param) (a : Arg), fn.params[i]? = some p → args[i]? = some a → ModeOK (p, a) ∧
      ∀ e, a = .value e → ∃ T, check fc Γ true e T = .ok () := by
    intro i p a hpi hai
    have hlt : i < args.length := by
      by_cases hc : i < args.length
      · exact hc
      · rw [List.getElem?_eq_none (by omega)] at hai; cases hai
    obtain ⟨t, hti⟩ : ∃ t, ptys[i]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm := List.mem_of_getElem? (zip_getElem? (zip_getElem? hpi hti) hai)
    obtain ⟨r, hb⟩ := forIn_ok (by
        intro a r h
        obtain ⟨⟨q, ty⟩, a⟩ := a
        cases a <;> simp only [bind, Except.bind] at h <;> (repeat' split at h) <;>
          simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h <;>
          exact h.symm) hfor _ hm
    simp only at hb
    cases a with
    | value e =>
        by_cases hmut : p.isMutable = true
        · simp [hmut] at hb
        · refine ⟨by simpa [ModeOK] using hmut, fun e' he => ?_⟩
          cases he
          cases hce : check fc Γ true e t with
          | error m => simp [hmut, hce, Functor.map, Except.map] at hb
          | ok v => exact ⟨t, hce⟩
    | loan x =>
        by_cases hmut : p.isMutable = true
        · exact ⟨hmut, fun e he => by cases he⟩
        · simp [hmut] at hb
  refine ⟨fn, hfind, hlen, fun pa hpa => ?_, fun e he => ?_, hrel⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpa
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨hpi, hai⟩ := hi
    exact (body i _ _ hpi hai).1
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    have hlt : i < fn.params.length := by
      by_cases hc : i < args.length
      · omega
      · rw [List.getElem?_eq_none (by omega)] at hi; cases hi
    exact (body i _ _ (List.getElem?_eq_getElem hlt) hi).2 e rfl


theorem mapM_getElem_ok {α β ε : Type} {f : α → Except ε β} :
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
          exact mapM_getElem_ok hbs hi

theorem checkLoanCall_types {fc : FnCx} {Γ : Env} {f : String} {args : List Arg} {u : Unit} {fn : Fn}
    (h : checkLoanCall fc Γ f args = .ok u) (hfind : fc.prog.fns.find? (·.name == f) = some fn) :
    ∃ sub, ∀ (i : Nat) (p : Param) (a : Arg), fn.params[i]? = some p → args[i]? = some a →
      (∀ e, a = Arg.value e → ∃ t, instTy sub p.ty = some t ∧ check fc Γ true e t = .ok ()) ∧
      (∀ x (vi : VarInfo), a = Arg.loan x → Γ.lookup x = some vi → fits vi.ty p.ty = true ∧ fits p.ty vi.ty = true) := by
  unfold checkLoanCall at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨fn', hfn, h⟩ := h
  have : fn' = fn := by
    unfold findFnC at hfn
    rw [hfind] at hfn; simpa [pure, Except.pure] using hfn.symm
  subst this
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hlen
  simp only [except_bind_eq_ok] at h
  obtain ⟨ptys, hp, _, hfor, _⟩ := h
  refine ⟨argSubst fn' (args.map (fun x => match x with | Arg.value e => e | Arg.loan x => Expr.var x)),
    fun i p a hpi hai => ?_⟩
  obtain ⟨t, hb0, hti⟩ := mapM_getElem_ok hp hpi
  have hti' : instTy (argSubst fn' (args.map (fun x => match x with | Arg.value e => e | Arg.loan x => Expr.var x))) p.ty = some t := by
    split at hb0
    · rename_i t' ht; simp only [pure, Except.pure, Except.ok.injEq] at hb0; subst hb0; exact ht
    · simp [fail, throw, throwThe, MonadExceptOf.throw] at hb0
  have hm := List.mem_of_getElem? (zip_getElem? (zip_getElem? hpi hti) hai)
  obtain ⟨r, hb⟩ := forIn_ok (by
      intro a r h
      obtain ⟨⟨q, ty⟩, a⟩ := a
      cases a <;> simp only [bind, Except.bind] at h <;> (repeat' split at h) <;>
        simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h <;>
        exact h.symm) hfor _ hm
  simp only at hb
  refine ⟨fun e he => ?_, fun x vi he hl => ?_⟩
  · subst he
    by_cases hmut : p.isMutable = true
    · simp [hmut] at hb
    · cases hce : check fc Γ true e t with
      | error m => simp [hmut, hce, Functor.map, Except.map] at hb
      | ok v => exact ⟨t, hti', hce⟩
  · subst he
    simp only at hb
    by_cases hmut : p.isMutable = true
    · simp only [hmut, if_true, except_bind_eq_ok] at hb
      obtain ⟨vi', hlv, hb⟩ := hb
      obtain ⟨hl', _⟩ := lookupVar_ok hlv
      rw [hl] at hl'; cases hl'
      cases hf : (fits vi.ty p.ty && fits p.ty vi.ty)
      · exfalso
        by_cases h1 : (vi.role == Role.plain) = true <;> by_cases h2 : vi.ty.hasHandle = true <;>
          by_cases h3 : vi.ty.hasPosition = true <;>
          simp_all [checkLoanRole, lendHandles, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, noHandle, pure, Except.pure]
      · simpa using hf
    · simp [hmut, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
theorem All2.of_getElem {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β},
    as.length = bs.length → (∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → R a b) → All2 R as bs
  | [], [], _, _ => .nil
  | a :: as, b :: bs, hl, h => .cons (h 0 a b rfl rfl)
      (All2.of_getElem (by simpa using hl) fun i a' b' ha hb => h (i + 1) a' b' (by simpa using ha) (by simpa using hb))
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem forIn_args {fc : PCx} {st : AState} {F : Arg → List AVal → Except String (ForInStep (List AVal))}
    (hF : ∀ a acc r, F a acc = .ok r → ∃ av, ArgAbs fc st a av ∧ r = .yield (acc ++ [av])) :
    ∀ (args : List Arg) (acc out : List AVal), forIn args acc F = .ok out →
      ∃ avs, out = acc ++ avs ∧ All2 (ArgAbs fc st) args avs
  | [], acc, out, h => by
      simp only [List.forIn_nil] at h; cases h; exact ⟨[], by simp, .nil⟩
  | a :: args, acc, out, h => by
      rw [List.forIn_cons] at h
      cases hr : F a acc with
      | error e => rw [hr] at h; cases h
      | ok r =>
          rw [hr] at h
          obtain ⟨av, hab, rfl⟩ := hF a acc r hr
          simp only [bind, Except.bind] at h
          obtain ⟨avs, rfl, hall⟩ := forIn_args hF args _ out h
          exact ⟨av :: avs, by simp, .cons hab hall⟩

theorem checkModes_post {fn : Fn} {args : List Arg} (s0 : St) :
    Hoare (· = s0) (checkModes fn args) (fun _ s => s = s0) (fun e s => s = s0 ∧ NoLogic e) := by
  unfold checkModes
  dsimp only
  have stk : ∀ {β : Type} (m : String) (k : PUnit → M β) {Q : β → St → Prop},
      Hoare (· = s0) (stuck m >>= k) Q (fun e s => s = s0 ∧ NoLogic e) :=
    fun m k => Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
  split
  · exact stk _ _
  refine Hoare.bind' (R := fun _ s => s = s0) (Hoare.forIn' fun a _ => ?_) fun _ => ?_
  · obtain ⟨p, a⟩ := a
    cases a with
    | loan x =>
        simp only
        split
        · exact Hoare.pure' fun _ h => h
        · exact Hoare.bind' (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ => Hoare.pure' fun _ h => h
    | value e =>
        simp only
        split
        · exact Hoare.bind' (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ => Hoare.pure' fun _ h => h
        · exact Hoare.pure' fun _ h => h
  · split
    · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
    · exact Hoare.pure' fun _ h => h

/-- Unsetting a dead binding none of whose positions is live keeps `RInv`. -/
theorem RInv.unset {Γ : Env} {env : List (String × Binding)} {x : String} {vi : VarInfo} (h : RInv pg Γ env)
    (hl : Γ.lookup x = some vi) (hd : vi.dead = true)
    (hnp : ∀ y vy, Γ.lookup y = some vy → vy.dead = false → vy.ty.positionList? ≠ some x) :
    RInv pg Γ (updateEnv x (fun b => { b with val := none }) env) := by
  have L : ∀ y, (updateEnv x (fun b => { b with val := none }) env).lookup y =
      if y = x then (env.lookup x).map (fun b => { b with val := none }) else env.lookup y :=
    lookup_updateEnv x _ env
  refine ⟨EnvFits.update (fun w hw => by cases hw) h.fits, by unfold ND; rw [updateEnv_fst]; exact h.nd,
    ?_, ?_, ?_, h.posok, h.posList, h.posOwn, ?_, ?_⟩
  · intro y b t v hb ht hv hok
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, _, rfl⟩ := hb
      cases hv
    · exact h.hasTy y b t v hb ht hv hok
  · intro y vy b hly hr hb
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb
      rename_i hy; subst hy
      exact h.plain _ vy b0 hly hr hb0
    · exact h.plain y vy b hly hr hb
  · intro y vy b w hly hdy hb hw
    have hyx : y ≠ x := by
      rintro rfl; rw [hl] at hly; cases hly; rw [hd] at hdy; cases hdy
    rw [L, if_neg hyx] at hb
    refine ValTy.move (h.posok y vy hly) (fun xs hxs b' hb' => ?_) (h.valty y vy b w hly hdy hb hw)
    have : xs ≠ x := fun he => hnp y vy hly hdy (he ▸ hxs)
    rw [L, if_neg this]; exact hb'
  · intro y hy
    rw [L]
    split
    · rename_i hyx; subst hyx; simpa using h.inEnv _ hy
    · exact h.inEnv y hy
  · intro y vy b w hly hb hw
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, _, rfl⟩ := hb
      cases hw
    · exact h.clo y vy b w hly hb hw

/-- The loop that leaves the lent variables dead after a panicked call. -/
theorem unset_loop {Γ : Env} (L : List String) (N : List String)
    (hL : ∀ x ∈ L, ∃ vi, Γ.lookup x = some vi ∧ vi.dead = true)
    (hnp : ∀ x ∈ L, ∀ y vy, Γ.lookup y = some vy → vy.dead = false → vy.ty.positionList? ≠ some x) :
    Hoare (fun s => RInv pg Γ s.env ∧ s.env.map Prod.fst = N) (forIn L PUnit.unit fun x (_ : PUnit) => do
        setVal x none
        pure (ForInStep.yield PUnit.unit))
      (fun _ s => RInv pg Γ s.env ∧ s.env.map Prod.fst = N) (fun _ _ => False) := by
  refine Hoare.forIn' fun x hx => ?_
  refine Hoare.intro fun s0 hs0 => ?_
  refine Hoare.bind' (setVal_post s0) fun _ => Hoare.pure' fun s h => ?_
  obtain ⟨vi, hl, hd⟩ := hL x hx
  rw [h]
  exact ⟨hs0.1.unset hl hd (hnp x hx), by rw [updateEnv_fst]; exact hs0.2⟩

theorem RInv.weaken {Γ Γ' : Env} {env : List (String × Binding)} (h : RInv pg Γ env) (hw : Weaker Γ Γ') :
    RInv pg Γ' env :=
  h.transfer (fun y vi hl => by
      obtain ⟨vi0, hl0, ht, hr, hd⟩ := hw.1 y vi hl
      exact ⟨vi0, hl0, ht.symm, hr.symm, fun h _ => hd h⟩) (fun y vi0 hl => by
      obtain ⟨vi, hl', ht⟩ := hw.2 y vi0 hl
      exact ⟨vi, hl', ht⟩)

theorem names_kept {e e' : List (String × Binding)} (h : e'.map Prod.fst = e.map Prod.fst) :
    e.length ≤ e'.length ∧ (kept e e').map Prod.fst = e.map Prod.fst := by
  have hl : e'.length = e.length := by simpa using congrArg List.length h
  refine ⟨by omega, ?_⟩
  simp [kept, hl, h]

theorem lookup_of_mem_nd {β : Type} : ∀ {l : List (String × β)} {x : String} {b : β},
    (l.map Prod.fst).Nodup → (x, b) ∈ l → l.lookup x = some b
  | [], _, _, _, h => by cases h
  | (y, c) :: l, x, b, hnd, h => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with he | hm
      · cases he; simp [List.lookup_cons]
      · have hne : x ≠ y := by
          rintro rfl; exact hnd.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
        have : (x == y) = false := by simpa using hne
        simp only [List.lookup_cons, this]
        exact lookup_of_mem_nd hnd.2 hm

/-- A lent variable after `killPositions`: still live, and its positions dead. -/
theorem loanOK_kill {Γ : Env} {lent : List String} {x : String} {vi : VarInfo} (hnd : NDE Γ)
    (hl : Γ.lookup x = some vi) (hd : vi.dead = false) (hpl : vi.role.typedRole = true) (hnp : vi.ty.hasPosition = false)
    (hx : x ∈ lent) : LoanOK (killPositions Γ lent) x := by
  have hnc : (lent.flatMap (positionsOf Γ)).contains x = false := by
    rw [Bool.eq_false_iff]
    intro hc
    simp only [List.contains_iff_mem, List.mem_flatMap] at hc
    obtain ⟨z, _, hz⟩ := hc
    unfold positionsOf at hz
    simp only [List.mem_filterMap] at hz
    obtain ⟨⟨y, vy⟩, hmem, he⟩ := hz
    split at he
    · rename_i hp
      cases he
      have := lookup_of_mem_nd hnd hmem
      rw [hl] at this; cases this
      rcases positionList_some (by simpa using hp) with h | h <;> rw [h] at hnp <;> simp [Ty.hasPosition] at hnp
    · cases he
  refine ⟨vi, ?_, hd, hpl, hnp, ?_⟩
  · unfold killPositions; rw [lookup_markDead, hl, hnc]; rfl
  · intro y vy hly hdy hp
    have hly' := hly
    unfold killPositions at hly'
    rw [lookup_markDead] at hly'
    cases hl0 : Γ.lookup y with
    | none => rw [hl0] at hly'; cases hly'
    | some vy0 =>
        rw [hl0] at hly'
        simp only [Option.map_some, Option.some.injEq] at hly'
        have hty : vy.ty = vy0.ty := by rw [← hly']; split <;> rfl
        obtain ⟨vi', hk, hdk⟩ := killPositions_dead hl0 (hty ▸ hp) hx
        rw [hly] at hk; cases hk
        rw [hdy] at hdk; cases hdk


/-- Loan-call arguments that are variables (a loan, or a variable passed by value) evaluate to
the variables' values (finding #779). -/
theorem evalCallArgs_vars {cx : Ctx} : ∀ (n : Nat) (args : List Arg) (s s' : St) (vs : List Val),
    (ExceptT.run (evalCallArgs cx n args)).run s = (.ok vs, s') →
    ∀ (i : Nat) y, (args.map argVar)[i]? = some (some y) →
      ∃ v, vs[i]? = some v ∧ (s.env.lookup y).bind (·.val) = some v
  | 0, _, _, _, _, h, _, _, _ => by simp [evalCallArgs] at h; cases h
  | _ + 1, [], _, _, _, _, i, _, h => by simp at h
  | k + 1, a :: as, s, s', vs, h, i, y, hi => by
      have key : ∃ va s1, (ExceptT.run (match a with
          | .value e => evalExpr cx k e
          | .loan x => readVar x)).run s = (.ok va, s1) ∧
          ∃ vs', (ExceptT.run (evalCallArgs cx k as)).run s1 = (.ok vs', s') ∧ vs = va :: vs' := by
        unfold evalCallArgs at h
        cases a with
        | value e =>
            obtain ⟨va, s1, h1, h2⟩ := bind_ok h
            obtain ⟨vs', s3, h3, h4⟩ := bind_ok h2
            cases h4; exact ⟨va, s1, h1, vs', h3, rfl⟩
        | loan x =>
            obtain ⟨va, s1, h1, h2⟩ := bind_ok h
            obtain ⟨vs', s3, h3, h4⟩ := bind_ok h2
            cases h4; exact ⟨va, s1, h1, vs', h3, rfl⟩
      obtain ⟨va, s1, h1, vs', h3, rfl⟩ := key
      have he1 : s1.env = s.env := by
        cases a with
        | value e => have := (eval_env cx k).1 e s; rw [h1] at this; exact this
        | loan x => have := readVar_st x s; rw [h1] at this; simp only at this; rw [this]
      cases i with
      | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hi
          cases a with
          | value e =>
              cases e <;> simp [argVar, exprVar] at hi
              subst hi
              obtain ⟨b, hb, hbv⟩ := Evals.var ⟨k, s, s1, rfl, h1⟩
              exact ⟨va, rfl, by simp [hb, hbv]⟩
          | loan x =>
              simp [argVar] at hi
              subst hi
              obtain ⟨b, hb, hbv⟩ := Evals.var (cx := cx) ⟨k + 1, s, s1, rfl, by rw [evalExpr]; exact h1⟩
              exact ⟨va, rfl, by simp [hb, hbv]⟩
      | succ i =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hi
          obtain ⟨v, hv, hy⟩ := evalCallArgs_vars k as s1 s' vs' h3 i y hi
          exact ⟨v, by simpa using hv, he1 ▸ hy⟩

theorem stmt_loanCall {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {f : String} {args : List Arg} {fl : Flow} {r : Option Env}
    (ho : OracleFits cx) (ihCA : CallArgsOK cx n) (ihC : CallOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ) (ha : astmt fcP st (.loanCall f args) = .ok fl)
    (hc : checkStmt fcC Γ (.loanCall f args) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.loanCall f args] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.loanCall f args))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨u, hcl, rfl⟩ := hc
  obtain ⟨hext, hndK⟩ := check_ext (KSub.self _) hnd hc0
  obtain ⟨fn, hfindC, hlen, hmode, hval, hrelC⟩ := checkLoanCall_spec hcl
  rw [hC] at hfindC
  have hname : fn.name = f := by simpa using List.find?_some hfindC
  have hfind' : cx.prog.fns.find? (·.name == fn.name) = some fn := by rw [hname]; exact hfindC
  unfold astmt at ha
  simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨st', hal, rfl⟩ := ha
  unfold aloan at hal
  simp only [except_bind_eq_ok] at hal
  obtain ⟨callee, hcal, avs, havs, frame, hfr, u2, hreq, rA, hfor, hr⟩ := hal
  simp only [except_pure_eq_ok] at hr
  subst hr
  have : fn = callee := by
    unfold findFnP at hcal; rw [hP, hfindC] at hcal; simpa [pure, Except.pure] using hcal
  subst this
  have key := forIn_args (fc := fcP.withF st.f) (st := st.b) ?hF args [] avs havs
  case hF =>
    intro a acc r h
    cases a with
    | value e =>
        simp only [bind, Except.bind] at h
        cases he : aexpr (fcP.withF st.f) st.b e with
        | error m => rw [he] at h; cases h
        | ok av =>
            rw [he] at h
            cases h
            exact ⟨av, ⟨fun e' h' => by cases h'; exact he, fun _ h' => by cases h'⟩, rfl⟩
    | loan x =>
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        refine ⟨st.b.get x, ⟨fun _ h' => ?_, fun x' h' => ?_⟩, rfl⟩
        · cases h'
        · cases h'; rfl
  obtain ⟨avs', hav, hab⟩ := key
  simp only [List.nil_append] at hav
  subst hav
  rw [execStmt]
  simp only []
  have hff : findFn cx f = pure fn := by unfold findFn; rw [hfindC]
  rw [hff, pure_bind]
  -- what `Check` leaves: the lent lists' positions dead
  have hext' : Ext (Kof [Stmt.loanCall f args]) Γ (killPositions Γ (args.filterMap loanName)) := hext
  have hndK' : NDE (killPositions Γ (args.filterMap loanName)) := hndK
  have hw : Weaker Γ (killPositions Γ (args.filterMap loanName)) := weaker_markDead Γ _
  have hsK : SInv cx.prog st.b (killPositions Γ (args.filterMap loanName)) s.env := hs.weaken hw
  have hmemL : ∀ x ∈ args.filterMap loanName, Arg.loan x ∈ args := by
    intro x hx
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hx
    cases a with
    | loan y => simp only [loanName, Option.some.injEq] at he; subst he; exact ha
    | value _ => simp [loanName] at he
  have hlo : ∀ x ∈ args.filterMap loanName, LoanOK (killPositions Γ (args.filterMap loanName)) x := by
    intro x hx
    obtain ⟨vi, hl, hd, hpl, hnp⟩ := checkLoanCall_lent hcl (hmemL x hx)
    have hpl : vi.role.typedRole = true := by
      rcases hpl with h | ⟨h, _⟩ <;> rw [h] <;> rfl
    exact loanOK_kill hnd hl hd hpl hnp hx
  have hlentK : ∀ x ∈ args.filterMap loanName, x ∈ (Kof [Stmt.loanCall f args]).pan.lent := by
    intro x hx
    simp only [Kof, loanedIn, flattenBlock, Stmt.flatten, List.append_nil, List.flatMap_cons, List.flatMap_nil]
    exact hx
  -- checkModes
  refine run_bind_cases (fun _ s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · have hm := checkModes_post (fn := fn) (args := args) s s rfl
    rw [h1] at hm
    obtain ⟨he, hn⟩ := hm
    exact spost_quiet hn (congrArg St.env he) hs.r hnd
  have hm := checkModes_post (fn := fn) (args := args) s s rfl
  rw [h1] at hm
  have he1 : s1.env = s.env := congrArg St.env hm
  -- the arguments
  have hA := ihCA (fcP.withF st.f) fcC st.b Γ s1 args avs hP hC (he1 ▸ hs.einv) (he1 ▸ hfh) hab hval
  refine run_bind_cases (fun vs s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · rw [h2] at hA
    exact spost_quiet hA.2 (hA.1.trans he1) hs.r hnd
  rw [h2] at hA
  obtain ⟨he2, hall, hcls⟩ := hA
  -- the arguments' closures are the parameters' (#450)
  obtain ⟨sub, htys⟩ := checkLoanCall_types hcl (fn := fn) (by rw [hC]; exact hfindC)
  have hlenv : vs.length = args.length := All2.length_eq hcls
  have hclp : All2 (fun (q : Param) w => CloTy cx.prog q.ty w) fn.params vs := by
    refine All2.of_getElem (by omega) fun i q w hq hw => ?_
    have hi : i < args.length := by
      have := (List.getElem?_eq_some_iff.mp hw).1; omega
    obtain ⟨a, ha⟩ : ∃ a, args[i]? = some a := ⟨_, List.getElem?_eq_getElem hi⟩
    have hac := All2.getElem? hcls ha hw
    obtain ⟨hv, hlx⟩ := htys i q a hq ha
    cases a with
    | value e =>
        obtain ⟨t, ht, hce⟩ := hv e rfl
        exact instTy_cloTy_back ht (hac.1 e t rfl hce)
    | loan x =>
        obtain ⟨vi, hl, _⟩ := checkLoanCall_lent hcl (List.mem_of_getElem? ha)
        exact fits_cloTy (hlx x vi rfl hl).1 (hac.2 x vi rfl hl)
  -- the call
  have hK := ihC fn vs avs frame s2 hfind' hrelC hall hclp (frameOf_calleeFrame hfr)
    (reqOK_at (fc := fcP.withF st.f) ho hP hreq hs.covers hfh (fun i y hi => by
      have := evalCallArgs_vars n args s1 s2 vs h2 i y hi; rwa [he1] at this))
  refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · rw [attempt_run] at h3; cases h3
  rw [attempt_run] at h3
  have h3a : Except.ok ((ExceptT.run (callFn cx n fn vs)).run s2).1 = (Except.ok q : Except Signal _) :=
    congrArg Prod.fst h3
  have h3b : ((ExceptT.run (callFn cx n fn vs)).run s2).2 = s3 := congrArg Prod.snd h3
  injection h3a with h3a
  have hp : (ExceptT.run (callFn cx n fn vs)).run s2 = (q, s3) := Prod.ext h3a h3b
  rw [hp] at hK
  cases q with
  | ok pr =>
    obtain ⟨res, finals⟩ := pr
    obtain ⟨he3, _, hfin⟩ := hK
    have hE : s3.env = s.env := he3.trans (he2.trans he1)
    dsimp only
    have hcb := copyback (Γ := killPositions Γ (args.filterMap loanName)) (after := loanAfter fn frame) ?hF
      (fn.params.zip args) finals st.b rA s3 hmode
      (by rw [List.map_fst_zip (by omega)]; exact hfin.imp fun _ _ h => ⟨h.1, h.2.2.1, h.2.2.2⟩)
      (fun pa hpa x hx => hlo x (by
        have := List.of_mem_zip hpa
        exact List.mem_filterMap.mpr ⟨pa.2, this.2, by rw [hx]; rfl⟩))
      (fun pa hpa x hx vi hl => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpa
        rw [List.getElem?_zip_eq_some] at hi
        obtain ⟨hpi, hai⟩ := hi
        unfold killPositions at hl
        rw [lookup_markDead] at hl
        obtain ⟨vi0, hl0, rfl⟩ := Option.map_eq_some_iff.mp hl
        have := ((htys i pa.1 pa.2 hpi hai).2 x vi0 hx hl0).2
        split <;> exact this)
      (hE ▸ hsK) hfor
    case hF =>
      intro pa sB r h
      obtain ⟨p, a⟩ := pa
      cases a with
      | loan x =>
          simp only at h ⊢
          split at h
          · rename_i t ht
            simp only [except_bind_eq_ok, except_pure_eq_ok] at h
            obtain ⟨v, hb, rfl⟩ := h
            exact ⟨_, t, v, ht, hb, rfl⟩
          · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | value e =>
          simp only [pure, Except.pure, Except.ok.injEq] at h ⊢
          exact h.symm
    rw [List.map_snd_zip (by omega)] at hcb
    have hpost := hcb s3 rfl
    refine run_bind_cases (fun u4 s4 h4 => ?_) (fun e4 s4 h4 => ?_)
    · have h4' : (ExceptT.run (forIn ((args.filterMap loanName).zip finals) PUnit.unit cbBody)).run s3 =
          (.ok u4, s4) := h4
      rw [h4'] at hpost
      obtain ⟨hS, hsh, hn, hlk⟩ := hpost
      show SPost cx.prog fcP st Γ s.env [Stmt.loanCall f args] _ _ (.ok (), s4)
      have hlenA : rA.length = st.b.length := by simpa [AState.shape] using congrArg List.length hsh
      -- the facts that mention no lent variable hold of the frame the copy-back leaves
      have hfk : RelDom.FHolds cx.prog (RelDom.killAll (loanVars args) st.f) s4.env :=
        RelDom.fholds_killAll hs.covers (fun y hy => by
          rw [hlk y hy, hE]) hfh
      exact ⟨{ b := rA, f := RelDom.killAll (loanVars args) st.f }, killPositions Γ (args.filterMap loanName),
        rfl, rfl, hfk, hS, hndK', hext', aligned_same hlenA hsh (hn.trans (by rw [hE]))⟩
    · have h4' : (ExceptT.run (forIn ((args.filterMap loanName).zip finals) PUnit.unit cbBody)).run s3 =
          (.error e4, s4) := h4
      rw [h4'] at hpost
      obtain ⟨hn, hr, hnm⟩ := hpost
      have hk := names_kept (hnm.trans (by rw [hE]))
      exact spost_quiet' hn hr hndK' hext' hk.1 hk.2
  | error e =>
    have hE : s3.env = s.env := hK.1.trans (he2.trans he1)
    cases e
    case panic p =>
        dsimp only
        have hndd : NDE (markDead (killPositions Γ (args.filterMap loanName)) (args.filterMap loanName)) := by
          unfold markDead; exact hndK'.map fun _ => by dsimp only; split <;> rfl
        have hL : ∀ x ∈ args.filterMap loanName, ∃ vi,
            (markDead (killPositions Γ (args.filterMap loanName)) (args.filterMap loanName)).lookup x = some vi ∧
              vi.dead = true := by
          intro x hx
          obtain ⟨vi, hl, _⟩ := hlo x hx
          refine ⟨{ vi with dead := true }, ?_, rfl⟩
          have hc : (args.filterMap loanName).contains x = true := List.contains_iff_mem.mpr hx
          rw [lookup_markDead, hl, hc]
          rfl
        have hnpd : ∀ x ∈ args.filterMap loanName, ∀ y vy,
            (markDead (killPositions Γ (args.filterMap loanName)) (args.filterMap loanName)).lookup y = some vy →
              vy.dead = false → vy.ty.positionList? ≠ some x := by
          intro x hx y vy hly hdy
          rw [lookup_markDead] at hly
          cases hl0 : (killPositions Γ (args.filterMap loanName)).lookup y with
          | none => rw [hl0] at hly; cases hly
          | some vy0 =>
              rw [hl0] at hly
              simp only [Option.map_some, Option.some.injEq] at hly
              split at hly
              · subst hly; simp at hdy
              · subst hly
                obtain ⟨_, _, _, _, _, hp⟩ := hlo x hx
                exact hp y _ hl0 hdy
        have hU := unset_loop (args.filterMap loanName) (s.env.map Prod.fst) hL hnpd s3
          ⟨(hE ▸ hsK.r).weaken (weaker_markDead _ _), by rw [hE]⟩
        refine run_bind_cases (fun u5 s5 h5 => ?_) (fun e5 s5 h5 => ?_)
        · have h5' : (ExceptT.run (forIn (args.filterMap loanName) PUnit.unit fun x (_ : PUnit) => do
                setVal x none
                pure (ForInStep.yield PUnit.unit))).run s3 = (.ok u5, s5) := h5
          rw [h5'] at hU
          obtain ⟨hr5, hn5⟩ := hU
          show SPost cx.prog fcP st Γ s.env [Stmt.loanCall f args] _ _ (.error (.panic p), s5)
          have hk := names_kept hn5
          exact ⟨hK.2, _, hr5, hndd, ext_markDead hext'.toPan hlentK, hk.1, hk.2⟩
        · have h5' : (ExceptT.run (forIn (args.filterMap loanName) PUnit.unit fun x (_ : PUnit) => do
                setVal x none
                pure (ForInStep.yield PUnit.unit))).run s3 = (.error e5, s5) := h5
          rw [h5'] at hU
          exact hU.elim
    all_goals exact spost_quiet hK.2 hE hs.r hnd

end Core
