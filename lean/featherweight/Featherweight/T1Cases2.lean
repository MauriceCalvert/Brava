/-
Featherweight Brava — T1 and T2, statement by statement: `if`, `case`, `with`, `try`.
-/
import Featherweight.T1Unit

namespace Core

open Core.Proof

theorem post_tpost {P : Except Signal Unit × St → Prop} {q : Except Signal Unit × St} (h : P q) :
    Post (fun a s => P (.ok a, s)) (fun e s => P (.error e, s)) q := by
  obtain ⟨r, s⟩ := q; cases r <;> exact h

section compound
variable {cx : Ctx} {n : Nat}

/-- A branch run in its own scope, completed into the `Check` result of a join. -/
theorem branch_join {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {b b' : List Stmt} {rb r : Option Env}
    {q : Except Signal Unit × St} (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ) (hK : KSub b (Kof b'))
    (hext : ∀ Γj, r = some Γj → Ext (Kof b') Γ Γj)
    (hjoin : ∀ Γ', rb.map (restrict Γ) = some Γ' → ∃ Γj, r = some Γj ∧ All2 WRel Γ' Γj)
    (hB : TPost cx.prog fc Γ L b rb q) :
    TPost cx.prog fc Γ L b' r (q.1, { q.2 with env := kept s.env q.2.env }) := by
  obtain ⟨q, s1⟩ := q
  have hsc := tpost_scope hs hres (Ext.refl _ Γ) (NoOwnerPushed.refl Γ) hK hB
  cases q with
  | error e => exact tpost_err_any hsc
  | ok u =>
      obtain ⟨Γ', hrb, ha⟩ := hsc
      obtain ⟨Γj, rfl, hw⟩ := hjoin Γ' hrb
      exact ⟨Γj, rfl, atP_weaken ha hw (hext Γj rfl)⟩

theorem rv_of_block {fc : FnCx} {Γ : Env} {b : List Stmt} {K : Kills} {rb : Option Env} (hK : KSub b K)
    (hnd : NDE Γ) (h : checkBlock fc Γ b = .ok rb) : ∀ g, rb.map (restrict Γ) = some g → All2 (RV K) Γ g := by
  intro g hg
  cases rb with
  | none => cases hg
  | some Γ' =>
      simp only [Option.map_some, Option.some.injEq] at hg
      subst hg
      exact ext_restrict (checkBlock_ext hK hnd h).1

theorem stmt1_cond {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {c : Expr} {t f : List Stmt}
    {r : Option Env} (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog)
    (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ) (hc : checkStmt fc Γ (.cond c t f) = .ok r) :
    TPost cx.prog fc Γ L [.cond c t f] r ((ExceptT.run (execStmt cx (n + 1) (.cond c t f))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨u, hcc, rt, hrt, rf, hrf, hj⟩ := hc
  have hext : ∀ Γj, r = some Γj → Ext (Kof [.cond c t f]) Γ Γj := fun Γj e =>
    (check_ext (KSub.self _) hs.nd (e ▸ hc0)).1
  have hKt : KSub t (Kof [.cond c t f]) := KSub.of_flat (fun _ h => flat_cond_t h) (KSub.self _)
  have hKf : KSub f (Kof [.cond c t f]) := KSub.of_flat (fun _ h => flat_cond_f h) (KSub.self _)
  rw [execStmt]
  apply tpost_of_hoare
  refine stmt_expr_bind ihE hP hs (.inr hcc) (fun q s' hT => ⟨Γ, (AtP.refl hT).toP⟩)
    fun v s2 hw _ _ hT2 he2 _ => ?_
  obtain ⟨bv, rfl⟩ := hw.bool_inv
  intro s3 e3
  subst e3
  apply post_tpost
  cases bv
  · simp only
    rw [withScope_run]
    have hB := ihB fc Γ s3 L f rf hP hT2 hres hrf
    revert hB
    generalize (ExceptT.run (execBlock cx n f)).run s3 = q
    obtain ⟨q1, q2⟩ := q
    intro hB
    exact branch_join hT2 hres hKf hext (fun Γ' h => join_right_wrel (h ▸ hj)
      (rv_of_block hKt hs.nd hrt) (rv_of_block (K := Kof [.cond c t f]) hKf hs.nd hrf Γ' h)) hB
  · simp only
    rw [withScope_run]
    have hB := ihB fc Γ s3 L t rt hP hT2 hres hrt
    revert hB
    generalize (ExceptT.run (execBlock cx n t)).run s3 = q
    obtain ⟨q1, q2⟩ := q
    intro hB
    exact branch_join hT2 hres hKt hext (fun Γ' h => join_left_wrel (h ▸ hj)
      (rv_of_block (K := Kof [.cond c t f]) hKt hs.nd hrt Γ' h) (rv_of_block hKf hs.nd hrf)) hB

end compound

/-! ## Constructions moving owners in (R-15-WITH-3, R-15-WITH-4) -/

theorem evalPrim_append_inv {vs : List Val} {v : Val} {s s' : St}
    (h : (ExceptT.run (evalPrim .append vs)).run s = (.ok v, s')) : ∃ ws w, vs = [.list ws, w] ∧ v = .list (ws ++ [w]) := by
  unfold evalPrim at h
  split at h
  all_goals (try contradiction)
  all_goals first
    | (obtain ⟨_, rfl⟩ := fits_maxLength_of_grown h; exact ⟨_, _, rfl, rfl⟩)
    | (simp only [stuck, run_throw] at h; cases h)

/-- Is `x` an owner in `Check`'s view? -/
def isOwnerIn (Γ : Env) (x : String) : Bool := (Γ.lookup x).any (·.role == .withOwner)

/-- The handles the owners named in `xs` hold (`movedBy` lists those owners). -/
def movedHandles (Γ : Env) (env : List (String × Binding)) (xs : List String) : List HandleId :=
  xs.flatMap fun x => if isOwnerIn Γ x then handleOf ((env.lookup x).bind (·.val)) else []

theorem movedHandles_append (Γ : Env) (env : List (String × Binding)) (xs ys : List String) :
    movedHandles Γ env (xs ++ ys) = movedHandles Γ env xs ++ movedHandles Γ env ys := List.flatMap_append

/-- A construction's value holds exactly the handles of the owners it names in transit position. -/
def TransitOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (e : Expr) (v : Val) (s' : St),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → transitOk fc Γ e = true → (∃ ap T, TypedAt fc Γ ap e T) →
    (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s') → v.handles.Perm (movedHandles Γ s.env e.transit)

def TransitFieldsOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (fs : List (String × Expr)) (fvs : List (String × Val)) (s' : St),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → transitFieldsOk fc Γ fs = true →
    (∀ p ∈ fs, ∃ ap T, TypedAt fc Γ ap p.2 T) →
    (ExceptT.run (evalFields cx n fs)).run s = (.ok fvs, s') →
    (Val.handlesFields fvs).Perm (movedHandles Γ s.env (transitFields fs))

def TransitArgsOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (as : List Expr) (vs : List Val) (s' : St),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → transitArgsOk fc Γ as = true → (∀ a ∈ as, ∃ ap T, TypedAt fc Γ ap a T) →
    (ExceptT.run (evalArgs cx n as)).run s = (.ok vs, s') →
    (Val.handlesList vs).Perm (movedHandles Γ s.env (transitArgs as))

def TransitsOK1 (cx : Ctx) (n : Nat) : Prop := TransitOK1 cx n ∧ TransitFieldsOK1 cx n ∧ TransitArgsOK1 cx n

theorem transitsOK1_zero (cx : Ctx) : TransitsOK1 cx 0 := by
  refine ⟨fun _ _ s _ _ _ _ _ _ _ h => ?_, fun _ _ s _ _ _ _ _ _ _ h => ?_, fun _ _ s _ _ _ _ _ _ _ h => ?_⟩
  · rw [evalExpr] at h; cases h
  · rw [evalFields] at h; cases h
  · rw [evalArgs] at h; cases h

/-- A component typed outside an argument position carries no handle. -/
theorem free_handles {cx : Ctx} {n : Nat} (ihE : ExprOK1 cx n) {fc : FnCx} {Γ : Env} {s s' : St} {e : Expr}
    {v : Val} (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hto : (match infer fc Γ false e with | .ok _ => true | .error _ => false) = true)
    (hrun : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s')) : v.handles = [] := by
  split at hto
  · rename_i T hT
    have hE := ihE fc Γ s e T false hP hinv (.inl hT)
    rw [hrun] at hE
    exact WT.handles_nil hE.1 (infer_noHandle fc Γ e T hT)
  · cases hto

section
variable {cx : Ctx} {n : Nat}

theorem transitFieldsOK1_succ (ihE : ExprOK1 cx n) (ihT : TransitsOK1 cx n) : TransitFieldsOK1 cx (n + 1) := by
  intro fc Γ s fs fvs s' hP hinv hto hty hrun
  cases fs with
  | nil =>
      rw [evalFields] at hrun
      · cases hrun; exact List.Perm.refl _
      · exact Nat.succ_ne_zero _
  | cons fe fs =>
      obtain ⟨f, e⟩ := fe
      rw [evalFields, run_bind_eq'] at hrun
      simp only [transitFieldsOk, Bool.and_eq_true] at hto
      rcases h1 : (ExceptT.run (evalExpr cx n e)).run s with ⟨r1, s1⟩
      rw [h1] at hrun
      cases r1 with
      | error _ => cases hrun
      | ok v =>
          dsimp only at hrun
          rw [run_bind_eq'] at hrun
          rcases h2 : (ExceptT.run (evalFields cx n fs)).run s1 with ⟨r2, s2⟩
          rw [h2] at hrun
          cases r2 with
          | error _ => cases hrun
          | ok rest =>
              cases hrun
              obtain ⟨ap, Ta, hta⟩ := hty (f, e) (.head _)
              have hE := ihE fc Γ s e Ta ap hP hinv hta
              rw [h1] at hE
              have hinv1 := step_expr h1 hinv hE.2.2.2
              have he1 := env_expr h1
              have hv := ihT.1 fc Γ s e v s1 hP hinv hto.1 ⟨ap, Ta, hta⟩ h1
              have hr := ihT.2.1 fc Γ s1 fs rest _ hP hinv1 hto.2 (fun q hq => hty q (.tail _ hq)) h2
              rw [he1] at hr
              simp only [Val.handlesFields, transitFields, movedHandles_append]
              exact hv.append hr

theorem transitArgsOK1_succ (ihE : ExprOK1 cx n) (ihT : TransitsOK1 cx n) : TransitArgsOK1 cx (n + 1) := by
  intro fc Γ s as vs s' hP hinv hto hty hrun
  cases as with
  | nil =>
      rw [evalArgs] at hrun
      · cases hrun; exact List.Perm.refl _
      · exact Nat.succ_ne_zero _
  | cons a as =>
      rw [evalArgs, run_bind_eq'] at hrun
      simp only [transitArgsOk, Bool.and_eq_true] at hto
      rcases h1 : (ExceptT.run (evalExpr cx n a)).run s with ⟨r1, s1⟩
      rw [h1] at hrun
      cases r1 with
      | error _ => cases hrun
      | ok v =>
          dsimp only at hrun
          rw [run_bind_eq'] at hrun
          rcases h2 : (ExceptT.run (evalArgs cx n as)).run s1 with ⟨r2, s2⟩
          rw [h2] at hrun
          cases r2 with
          | error _ => cases hrun
          | ok rest =>
              cases hrun
              obtain ⟨ap, Ta, hta⟩ := hty a (.head _)
              have hE := ihE fc Γ s a Ta ap hP hinv hta
              rw [h1] at hE
              have hinv1 := step_expr h1 hinv hE.2.2.2
              have he1 := env_expr h1
              have hv := ihT.1 fc Γ s a v s1 hP hinv hto.1 ⟨ap, Ta, hta⟩ h1
              have hr := ihT.2.2 fc Γ s1 as rest _ hP hinv1 hto.2 (fun q hq => hty q (.tail _ hq)) h2
              rw [he1] at hr
              simp only [Val.handlesList, transitArgs, movedHandles_append]
              exact hv.append hr

theorem transitOK1_succ (ihE1 : ExprOK1 cx (n + 1)) (ihT : TransitsOK1 cx n) : TransitOK1 cx (n + 1) := by
  intro fc Γ s e v s' hP hinv hto hty hrun
  obtain ⟨ap, T, hty⟩ := hty
  cases e with
  | var x =>
      have hev : evalExpr cx (n + 1) (.var x) = readVar x := by rw [evalExpr]
      rw [hev] at hrun
      simp only [transitOk] at hto
      split at hto
      · rename_i vi hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hto
        obtain ⟨⟨hd, hr⟩, _⟩ := hto
        obtain ⟨b, w, hb, hbv⟩ := hinv.live x vi hl hd
        have := readVar_live hb hbv s rfl
        rw [hrun] at this
        obtain ⟨rfl, rfl⟩ := this
        simp only [Expr.transit, movedHandles, List.flatMap_cons, List.flatMap_nil, List.append_nil, isOwnerIn, hl,
          Option.any_some, hb, Option.bind_some, hbv, handleOf]
        rcases hr with hr | ⟨_, hnh⟩
        · simp [hr]
        · rw [WT.handles_nil (hinv.wt x vi b v hl hd hb hbv) hnh]; split <;> exact List.Perm.refl _
      · cases hto
  | record name fs =>
      have hev : evalExpr cx (n + 1) (.record name fs) = (do pure (.record name (← evalFields cx n fs))) := by
        rw [evalExpr]
      rw [hev, run_bind_eq'] at hrun
      rcases h1 : (ExceptT.run (evalFields cx n fs)).run s with ⟨r1, s1⟩
      rw [h1] at hrun
      cases r1 with
      | error _ => cases hrun
      | ok fvs =>
          cases hrun
          obtain ⟨fts, hall, _, _⟩ := record_typed1 hty
          have hty' : ∀ p ∈ fs, ∃ ap T, TypedAt fc Γ ap p.2 T := fun p hp => by
            obtain ⟨ft, _, ap', ht⟩ := hall.mem_left p hp
            exact ⟨ap', ft.2, ht⟩
          simp only [transitOk] at hto
          have := ihT.2.1 fc Γ s fs fvs _ hP hinv hto hty' h1
          simpa [Val.handles, Expr.transit] using this
  | prim op args =>
      by_cases hap : op = .append
      · subst hap
        obtain ⟨T0, hinf, _, _⟩ := typed_infer1 hty (fun _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h)
        obtain ⟨a, b, et, rfl, ha, hb, _⟩ := infer_append_inv hinf
        rw [evalExpr_prim_gen (by simp), run_bind_eq'] at hrun
        rcases h1 : (ExceptT.run (evalArgs cx n [a, b])).run s with ⟨r1, s1⟩
        rw [h1] at hrun
        cases r1 with
        | error _ => cases hrun
        | ok vs =>
            dsimp only at hrun
            obtain ⟨ws, w, rfl, rfl⟩ := evalPrim_append_inv hrun
            simp only [transitOk] at hto
            have hty' : ∀ c ∈ [a, b], ∃ ap T, TypedAt fc Γ ap c T := by
              intro c hc
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
              rcases hc with rfl | rfl
              · exact ⟨ap, _, .inl ha⟩
              · exact ⟨ap, _, .inr hb⟩
            have := ihT.2.2 fc Γ s [a, b] [.list ws, w] _ hP hinv hto hty' h1
            simpa [Val.handles, Val.handlesList, handlesList_append, Expr.transit] using this
      · have htr : (Expr.prim op args).transit = [] := by cases op <;> simp_all [Expr.transit]
        have hto' : (match infer fc Γ false (.prim op args) with | .ok _ => true | .error _ => false) = true := by
          cases op <;> (simp only [transitOk] at hto; first | exact hto | exact absurd rfl hap)
        rw [htr, free_handles ihE1 hP hinv hto' hrun]; exact List.Perm.refl _
  | val w =>
      have hev : evalExpr cx (n + 1) (.val w) =
          (if w.fitsB = true then (pure w : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [hev] at hrun
      split at hrun
      · cases hrun; rw [typedVal_handles hty]; exact List.Perm.refl _
      · cases hrun
  | field r f =>
      simp only [transitOk] at hto
      rw [show (Expr.field r f).transit = [] from rfl, free_handles ihE1 hP hinv hto hrun]; exact List.Perm.refl _
  | inject tag p =>
      obtain ⟨_, _, mt, _, _, hp⟩ := typed_inject hty
      have hev : evalExpr cx (n + 1) (.inject tag p) =
          (do pure (.tagged tag (← evalExpr cx n p))) := by rw [evalExpr]
      rw [hev, run_bind_eq'] at hrun
      rcases hr : (ExceptT.run (evalExpr cx n p)).run s with ⟨r, sp⟩
      rw [hr] at hrun
      cases r with
      | error _ => cases hrun
      | ok w =>
          cases hrun
          simpa [Val.handles, Expr.transit] using
            ihT.1 fc Γ s p w _ hP hinv (by simpa [transitOk] using hto) ⟨ap, mt, .inr hp⟩ hr
  | call f args =>
      simp only [transitOk] at hto
      rw [show (Expr.call f args).transit = [] from rfl, free_handles ihE1 hP hinv hto hrun]; exact List.Perm.refl _
  | callValue fe args i c =>
      simp only [transitOk] at hto
      rw [show (Expr.callValue fe args i c).transit = [] from rfl, free_handles ihE1 hP hinv hto hrun]; exact List.Perm.refl _
  | gateway g args =>
      simp only [transitOk] at hto
      rw [show (Expr.gateway g args).transit = [] from rfl, free_handles ihE1 hP hinv hto hrun]; exact List.Perm.refl _
  | «opaque» ty args w t o c sc i cv => exact (evalExpr_opaque_ok hrun).elim

theorem transitsOK1_succ (ihE : ExprOK1 cx n) (ihE1 : ExprOK1 cx (n + 1)) (ihT : TransitsOK1 cx n) :
    TransitsOK1 cx (n + 1) :=
  ⟨transitOK1_succ ihE1 ihT, transitFieldsOK1_succ ihE ihT, transitArgsOK1_succ ihE ihT⟩

end

/-! ## `move; return` -/

theorem check_moveRet1 {fc : FnCx} {Γ : Env} {dst src rv : String} {rest : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ (.move dst src :: .ret (.var rv) :: rest) = .ok r) :
    rest = [] ∧ rv = dst ∧ Γ.lookup dst = none ∧ dst ≠ "result" ∧ r = none ∧ MutLive fc.fn Γ ∧
      ∃ vi, Γ.lookup src = some vi ∧ vi.dead = false ∧ vi.role = .withOwner ∧ vi.ty.hasPosition = false ∧
        fc.fn.result = some vi.ty ∧ Env.lentFrom Γ src = false := by
  obtain ⟨h1, h2, h3, h4⟩ := check_moveRet h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  all_goals
    simp only [checkBlock] at h
    have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
      intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    split at h
    rotate_left
    · exact (F _ _ _ h).elim
    split at h
    rotate_left
    · exact (F _ _ _ h).elim
    simp only [except_bind_eq_ok] at h
    obtain ⟨u, hfr, vi, hlv, h⟩ := h
  · exact (fresh_ok1 hfr).2
  · split at h
    rotate_left
    · exact (F _ _ _ h).elim
    split at h
    · exact (F _ _ _ h).elim
    split at h
    rotate_left
    · exact (F _ _ _ h).elim
    simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨u2, hml, rfl⟩ := h
    exact ⟨rfl, mutablesLive_ok hml, h4⟩

/-- A moved owner is no lent parameter (#811). -/
theorem check_moveRet_lent {fc : FnCx} {Γ : Env} {dst src rv : String} {rest : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ (.move dst src :: .ret (.var rv) :: rest) = .ok r) : fc.lentParam src = false := by
  simp only [checkBlock] at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  simp only [except_bind_eq_ok] at h
  obtain ⟨u, hfr, vi, hlv, h⟩ := h
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hro
  exact (by simpa using hro : (_ ∧ _) ∧ _).2

theorem block1_moveRet {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId}
    {dst src rv : String} {rest : List Stmt} {r : Option Env} (hs : TInvN cx.prog Γ s L) (hres' : ResIn fc Γ)
    (hc : checkBlock fc Γ (.move dst src :: .ret (.var rv) :: rest) = .ok r) :
    TPost cx.prog fc Γ L (.move dst src :: .ret (.var rv) :: rest) r
      ((ExceptT.run (execBlock cx (n + 1) (.move dst src :: .ret (.var rv) :: rest))).run s) := by
  obtain ⟨rfl, rfl, hdst, hdr, rfl, hml, vi, hsrc, hd, hrole, hty, hres, hlf⟩ := check_moveRet1 hc
  have hne : rv ≠ src := by rintro rfl; rw [hdst] at hsrc; cases hsrc
  obtain ⟨b, hb0⟩ := hs.inEnv hsrc
  have hB := hs.bind src vi b hsrc hb0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hw := hB.wt (.inl hd) v hv
  have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hrole]; decide))
  rcases n with _ | n
  · rw [execBlock]; exact trivial
  have e1 : execBlock cx (n + 1 + 1) [Stmt.move rv src, Stmt.ret (Expr.var rv)] = (do
      let b ← lookup src
      (match b.val with
        | some v => do
          declare rv b.ty v
          setVal src none
        | _ => stuck (toString "move of dead binding " ++ toString src))
      execStmt cx n (Stmt.ret (Expr.var rv))
      execBlock cx n []) := by
    simp only [execBlock, execStmt, bind_assoc]
    rfl
  rw [e1]
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb0).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  rw [h1, e1, hv]
  simp only [bind_assoc]
  have hfr : s.env.lookup rv = none := hs.envNone hdst
  refine Hoare.bind' (declare_fresh hfr).anyE fun _ => Hoare.intro fun s2 h2 => ?_
  subst h2
  refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s3 h3 => ?_
  subst h3
  rcases n with _ | k
  · intro s4 e4; subst e4; rw [execStmt]; exact trivial
  have hcons : updateEnv src (fun b => { b with val := none }) ((rv, (⟨b.ty, some v⟩ : Binding)) :: s.env) =
      (rv, ⟨b.ty, some v⟩) :: updateEnv src (fun b => { b with val := none }) s.env := by
    simp [updateEnv, hne]
  rcases k with _ | j
  · refine Hoare.bind' (R := fun _ _ => False) ?_ fun _ _ h => h.elim
    rw [execStmt, evalExpr]
    exact Hoare.bind' (R := fun _ _ => False) (Hoare.throw' fun _ _ => trivial) fun _ _ h => h.elim
  have e4 : execStmt cx (j + 1 + 1) (Stmt.ret (Expr.var rv)) >>= (fun _ => execBlock cx (j + 1 + 1) []) =
      (readVar rv >>= fun v => (throw (Signal.ret v) : M Unit)) >>= (fun _ => execBlock cx (j + 1 + 1) []) := by
    simp only [execStmt, evalExpr]
  rw [e4, bind_assoc]
  refine Hoare.bind' (readVar_live (b := ⟨b.ty, some v⟩) (by simp [hcons]) rfl).anyE fun w =>
    Hoare.intro fun s5 ⟨h5, e5⟩ => ?_
  subst h5; subst w
  refine Hoare.bind' (R := fun _ _ => False) (Hoare.throw' fun s' h' => ?_) fun _ _ h => h.elim
  · subst h'
    simp only [hcons]
    have hT := TInvN.moveOut (s' := { s with env := updateEnv src (fun b => { b with val := none }) s.env })
      hs hsrc hrole hlf hb0 hv rfl rfl hs.ownInv
    refine ⟨vi.ty, _, [(rv, ⟨b.ty, some v⟩)], updateEnv src (fun b => { b with val := none }) s.env, hres,
      hw, rfl, by simp, fun y hy => ?_, ⟨by simpa [handleOf] using hT, ?_, ?_⟩, .free hty, ?_,
      .inl (hB.conf hrole v hv), ?_⟩
    · simp at hy; subst hy
      refine ⟨?_, hdr⟩
      rw [lookup_modify, if_neg hne, hdst]
    · exact ext_release (Ext.refl _ Γ) hs.nd hsrc hrole (by simp [Kof, ownersTouched, flattenBlock, Stmt.flatten])
    · refine NoOwnerPushed.of_names ?_
      exact (same_modify Γ src (f := fun vi => { vi with dead := true }) fun _ => ⟨rfl, rfl⟩).same_names
    · intro q hq hm
      obtain ⟨w, hw, hwd⟩ := hml q hq hm
      refine ⟨w, ?_, hwd⟩
      rw [lookup_modify]
      split
      · rename_i e
        rcases hres'.mutPlain q hq hm vi (e ▸ hsrc) with h | ⟨-, h⟩
        · rw [hrole] at h; cases h
        · rw [e, check_moveRet_lent hc] at h; cases h
      · exact hw
    · refine ⟨fun x vi' c u hx hr hno hd hc hu i hi => ?_, BorrowIn.kill hs.borrow hs.nd hlf⟩
      by_cases hxs : x = src
      · subst hxs
        rw [lookup_modify, if_pos rfl, hsrc] at hx
        cases hx; exact absurd hrole hr
      · rw [lookup_modify, if_neg hxs] at hx
        rw [lookup_update_ne hxs] at hc
        exact hs.outer x vi' c u hx hr hno hd hc hu i hi

/-! ## `with` -/

/-- What a `with` initialiser does: a value of the owner's type, holding the handles the
initialiser created (`H`: a gateway's fresh handle, a call's returned ones) and those of the owners
a construction names in transit position; already bound to the type unless it created none; or an
abrupt completion that keeps the table. -/
def WPost (p : Program) (Γ : Env) (t : Ty) (e : Expr) (s0 : St) : Except Signal Val × St → Prop
  | (.ok v, s') => s'.env = s0.env ∧ OwnInv s' ∧ WT p t v ∧ ∃ H, (Conformed t v ∨ H = []) ∧
      s'.live.Perm (H ++ s0.live) ∧ v.handles.Perm (H ++ movedHandles Γ s0.env (withTransit t e))
  | (.error er, s') => s'.env = s0.env ∧ OwnInv s' ∧ ESig er ∧ (∀ q, er = .panic q → s'.live.Perm s0.live)

def WithOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (e : Expr) (t : Ty),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → checkWithInit fc Γ t e = .ok () →
    WPost cx.prog Γ t e s ((ExceptT.run (evalExpr cx n e)).run s)

theorem withOK1_zero (cx : Ctx) : WithOK1 cx 0 := by
  intro _ _ s _ _ _ hinv _
  rw [evalExpr]; exact ⟨rfl, hinv.own, trivial, fun _ h => by cases h⟩

/-- A gateway step as a `with` initialiser: a fresh handle, or a handle-free value of the result
type; or a fault, or `RangeOverflow` binding the value. -/
theorem gatewayStep_with {cx : Ctx} (G : GlobalOK1 cx) {g : String} {gw : Gateway} {vs : List Val} {s0 : St}
    (hgw : cx.prog.gateways.find? (·.name == g) = some gw) (hlen : gw.params.length = vs.length)
    (hlive : ∀ v ∈ vs, ∀ i ∈ v.handles, i ∈ s0.live) :
    Hoare (· = s0) (gatewayStep cx g vs)
      (fun v s => s.env = s0.env ∧ WT cx.prog gw.result v ∧ (Conformed gw.result v ∨ v.handles = []) ∧
        s.live.Perm (v.handles ++ s0.live))
      (fun e s => s.env = s0.env ∧ s.live = s0.live ∧ ESig e) := by
  unfold gatewayStep
  rw [hgw]
  dsimp only
  split
  · rename_i hne; simp [hlen] at hne
  refine Hoare.bind' (R := fun _ s => s = s0)
    (Hoare.forIn' (I := (· = s0)) fun v hv => Hoare.bind' (Hoare.conseq
      (checkLive_live (fun i hi => hlive v hv i (by subst hi; simp [Val.handles])))
      (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.elim)) fun _ =>
      Hoare.pure' fun _ h => h) fun _ => ?_
  refine Hoare.bind' Hoare.get' fun st => ?_
  refine Hoare.bind' (R := fun _ s => s.env = s0.env ∧ s.live = s0.live ∧ s.nextHandle = s0.nextHandle)
    (Hoare.intro fun s1 ⟨h0, e0⟩ =>
    Hoare.post Hoare.set' fun _ _ e => by subst e; subst e0; subst h0; exact ⟨rfl, rfl, rfl⟩) fun _ => ?_
  have ht := G.oracle g vs st.gwCalls gw hgw
  split
  · exact Hoare.throw' fun _ h => ⟨h.1, h.2.1, trivial⟩
  · rename_i hk
    rw [hk] at ht
    obtain ⟨nm, hnm⟩ := ht
    unfold newHandle
    refine Hoare.bind' Hoare.get' fun st' => Hoare.intro fun s1 ⟨⟨h1, h2, h3⟩, e1⟩ => ?_
    subst e1
    refine Hoare.bind' Hoare.set' fun _ => Hoare.pure' fun s2 h' => ?_
    subst h'
    refine ⟨h1, by rw [hnm]; exact .handle, .inl (by rw [hnm]; intro s; rw [conform]; rfl), ?_⟩
    simp [Val.handles, h2]
  · rename_i v hk
    rw [hk] at ht
    obtain ⟨hnh, hty⟩ := ht
    exact Hoare.intro fun s1 h1 => Hoare.conseq (Hoare.and (conform_ok s1 hty) (conform_handles s1 hty))
      (fun _ h => h)
      (fun w s ⟨⟨e, hc⟩, _⟩ => by
        subst e
        have hn := WT.handles_nil hc.1 hnh
        exact ⟨h1.1, hc.1, .inr hn, by rw [hn, h1.2.1]; exact List.Perm.refl _⟩)
      (fun _ s ⟨⟨e, he⟩, _⟩ => by subst e; subst he; exact ⟨h1.1, h1.2.1, trivial⟩)
  · rename_i hk
    rw [hk] at ht
    exact ht.elim

/-- The part of `WPost` that is not about the frame or the table's consistency. -/
def WCore (p : Program) (Γ : Env) (t : Ty) (e : Expr) (s0 : St) : Except Signal Val × St → Prop
  | (.ok v, s') => WT p t v ∧ ∃ H, (Conformed t v ∨ H = []) ∧
      s'.live.Perm (H ++ s0.live) ∧ v.handles.Perm (H ++ movedHandles Γ s0.env (withTransit t e))
  | (.error er, s') => ESig er ∧ (∀ q, er = .panic q → s'.live.Perm s0.live)

theorem wpost_of_core {cx : Ctx} {n : Nat} {Γ : Env} {t : Ty} {e : Expr} {s : St} (ho : OwnInv s)
    (h : WCore cx.prog Γ t e s ((ExceptT.run (evalExpr cx n e)).run s)) :
    WPost cx.prog Γ t e s ((ExceptT.run (evalExpr cx n e)).run s) := by
  have he := (eval_env cx n).1 e s
  have hw := (ownAt cx n).expr e s ho
  revert h he hw
  generalize (ExceptT.run (evalExpr cx n e)).run s = q
  obtain ⟨r, s'⟩ := q
  cases r
  · exact fun h he hw => ⟨he, hw, h⟩
  · exact fun h he hw => ⟨he, hw, h⟩

theorem checkWithInit_transitOk {fc : FnCx} {Γ : Env} {t : Ty} {e : Expr} (h : checkOrdinaryWithInit fc Γ t e = .ok ())
    (hg : ∀ g args, e ≠ .gateway g args) (hc : ∀ f args, e ≠ .call f args) : transitOk fc Γ e = true := by
  unfold checkOrdinaryWithInit at h
  split at h
  · exact absurd rfl (hg _ _)
  · exact absurd rfl (hc _ _)
  · simp only [except_bind_eq_ok] at h
    obtain ⟨u, _, h⟩ := h
    split at h
    · assumption
    · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- A construction initialiser: a value of the owner's type holding exactly the handles of the
owners it names in transit position. -/
theorem with_construction {cx : Ctx} {n : Nat} (ihE1 : ExprOK1 cx (n + 1)) (ihT1 : TransitOK1 cx (n + 1))
    {fc : FnCx} {Γ : Env} {s : St} {e : Expr} {t : Ty} (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (hw : checkOrdinaryWithInit fc Γ t e = .ok ()) (ordinary : withSomeOwner t e = none)
    (hg : ∀ g args, e ≠ .gateway g args) (hc : ∀ f args, e ≠ .call f args) :
    WCore cx.prog Γ t e s ((ExceptT.run (evalExpr cx (n + 1) e)).run s) := by
  have hck := checkWithInit_check hw hg hc
  have hto := checkWithInit_transitOk hw hg hc
  have hE := ihE1 fc Γ s e t true hP hinv (.inr hck)
  rcases hrun : (ExceptT.run (evalExpr cx (n + 1) e)).run s with ⟨r, s1⟩
  rw [hrun] at hE
  cases r with
  | ok v =>
      obtain ⟨hw1, _, _, hl1⟩ := hE
      have hT := ihT1 fc Γ s e v s1 hP hinv hto ⟨true, t, .inr hck⟩ hrun
      exact ⟨hw1, [], .inr rfl, by simpa using hl1, by simpa [withTransit, ordinary] using hT⟩
  | error er => exact hE

private theorem ordinaryWithOK1_succ {cx : Ctx} {n : Nat} (G : GlobalOK1 cx) (ihA : ArgsOK1 cx n)
    (ihC : CallOK1 cx n) (ihE1 : ExprOK1 cx (n + 1)) (ihT1 : TransitOK1 cx (n + 1))
    {fc : FnCx} {Γ : Env} {s : St} {e : Expr} {t : Ty}
    (hP : fc.prog = cx.prog) (hinv : EInv1 cx.prog Γ s)
    (ordinary : withSomeOwner t e = none) (hw : checkOrdinaryWithInit fc Γ t e = .ok ()) :
    WPost cx.prog Γ t e s ((ExceptT.run (evalExpr cx (n + 1) e)).run s) := by
  refine wpost_of_core hinv.own ?_
  cases e with
  | gateway g args =>
      simp only [checkOrdinaryWithInit, except_bind_eq_ok] at hw
      obtain ⟨gw, hfg, u, hca, hres⟩ := hw
      have hres : gw.result = t := by
        cases h : (gw.result == t)
        · simp [h, fail, throw, throwThe, MonadExceptOf.throw] at hres
        · simpa using h
      unfold findGw at hfg
      split at hfg
      · rename_i gw' hgw
        have e : gw' = gw := by simpa using hfg
        rw [e, hP] at hgw
        have : evalExpr cx (n + 1) (.gateway g args) = (do gatewayStep cx g (← evalArgs cx n args)) := by
          rw [evalExpr]
        rw [this]
        have hA := ihA fc Γ s args hP hinv (checkArgs_typed hca)
        refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
        · rw [h1] at hA
          obtain ⟨hall, hl1⟩ := hA
          have hlen : gw.params.length = vs.length := by
            have := (checkArgs_all2 hca).length'; have := hall.length'; omega
          have hg := gatewayStep_with G hgw hlen (args_live hall hl1) s1 rfl
          revert hg
          generalize (ExceptT.run (gatewayStep cx g vs)).run s1 = q
          obtain ⟨r, s2⟩ := q
          cases r with
          | ok v =>
              rintro ⟨_, hw2, hcf, hl2⟩
              rw [hres] at hw2 hcf
              refine ⟨hw2, v.handles, ?_, hl2.trans (List.Perm.append_left _ hl1),
                by simp [withTransit, Expr.transit, movedHandles, ordinary]⟩
              rcases hcf with hcf | hcf
              · exact .inl hcf
              · exact .inr hcf
          | error e => rintro ⟨_, hl2, he⟩; exact ⟨he, fun _ _ => by rw [hl2]; exact hl1⟩
        · rw [h1] at hA
          exact hA
      · simp at hfg
  | call f args =>
      simp only [checkOrdinaryWithInit, except_bind_eq_ok] at hw
      obtain ⟨fn, hfn, hw⟩ := hw
      split at hw
      · simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hw
      rename_i hmut
      simp only [except_bind_eq_ok] at hw
      obtain ⟨pts, hpt, u, hca, hres⟩ := hw
      have hres : fn.result = some t := by
        cases h : (fn.result == some t)
        · simp [h, fail, throw, throwThe, MonadExceptOf.throw] at hres
        · simpa using h
      unfold findFnC at hfn
      split at hfn
      · rename_i fn' hfind
        simp only [except_pure_eq_ok] at hfn
        subst fn
        rw [hP] at hfind
        have hname : fn'.name = f := by simpa using List.find?_some hfind
        have hfind' : cx.prog.fns.find? (·.name == fn'.name) = some fn' := by rw [hname]; exact hfind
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
        have hA := ihA fc Γ s args hP hinv (checkArgs_typed hca)
        refine run_bind_cases (fun vs s1 h1 => ?_) (fun e s1 h1 => ?_)
        · rw [h1] at hA
          obtain ⟨hall, hl1⟩ := hA
          have hinv1 := step_args h1 hinv hl1
          have hlen : fn'.params.length = vs.length := by
            have := (checkArgs_all2 hca).length'; have := hall.length'; have := paramTys_length' hpt; omega
          have hK := CallOK1.n ihC fn' vs s1 hfind' (G.noRel_of (List.mem_of_find?_eq_some hfind') hres) hlen (args_wt hpt hca hall) (posArgs_of hpt hca hall)
            (args_live hall hl1) hinv1.own (Bool.eq_false_iff.mpr fun hm => by simp_all)
          refine run_bind_cases (fun q s2 h2 => ?_) (fun e s2 h2 => ?_)
          · rw [h2] at hK
            obtain ⟨res, finals⟩ := q
            obtain ⟨hr1, _, _, hcf, hl2⟩ := hK
            rw [hres] at hr1
            cases res with
            | none => exact hr1.elim
            | some v =>
                dsimp only
                exact ⟨hr1, v.handles, .inl (hcf t v hres rfl), hl2.trans (List.Perm.append_left _ hl1),
                  by simp [withTransit, Expr.transit, movedHandles, ordinary]⟩
          · rw [h2] at hK
            exact ⟨hK.1, fun q hq => (hK.2 q hq).trans hl1⟩
        · rw [h1] at hA
          exact hA
      · simp at hfn
  | _ => exact with_construction ihE1 ihT1 hP hinv hw ordinary (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem withOK1_succ {cx : Ctx} {n : Nat} (G : GlobalOK1 cx) (ihA : ArgsOK1 cx n) (ihC : CallOK1 cx n)
    (ihE1 : ExprOK1 cx (n + 1)) (ihT1 : TransitOK1 cx (n + 1)) : WithOK1 cx (n + 1) := by
  intro fc Γ s e t hP hinv hw
  cases kind : withSomeOwner t e with
  | none => exact ordinaryWithOK1_succ G ihA ihC ihE1 ihT1 hP hinv kind (by simpa [checkWithInit, kind] using hw)
  | some pair =>
      obtain ⟨x, payload⟩ := pair
      obtain ⟨lookup, _, _, _⟩ := ownerSomeOk_spec (checkWithOwnerSome_ok kind hw)
      obtain ⟨rfl, rfl⟩ := withSomeOwner_shape kind
      by_cases short : n + 1 < 3
      · rw [evalOwnerSome_short _ _ _ short]
        exact ⟨rfl, hinv.own, trivial, fun _ h => by cases h⟩
      · obtain ⟨k, hk⟩ : ∃ k, n + 1 = k + 3 := ⟨n - 2, by omega⟩
        obtain ⟨b, val, runtime, live⟩ := hinv.live x _ lookup rfl
        have read := readVar_of (t := s) (x := x) (v := val) (by simp [runtime, live])
        rw [hk, evalOwnerSome_succ, bind_run_ok read rfl]
        exact ⟨rfl, hinv.own, WT.some (hinv.wt x _ b val lookup rfl runtime live), [], .inr rfl,
          by simp, by simp [withTransit, kind, movedHandles, isOwnerIn, lookup, runtime, live, handleOf, Val.handles]⟩

theorem map_self_of {f : String × VarInfo → String × VarInfo} :
    ∀ {l : Env}, (∀ q ∈ l, f q = q) → l.map f = l
  | [], _ => rfl
  | q :: l, h => by
      simp only [List.map_cons, h q (List.mem_cons_self ..), map_self_of fun q hq => h q (List.mem_cons_of_mem _ hq)]

theorem restrict_modify {Γ Γ' : Env} {h : String} {f : VarInfo → VarInfo}
    (hh : h ∉ (restrict Γ Γ').map Prod.fst) : restrict Γ (Γ'.modify h f) = restrict Γ Γ' := by
  unfold restrict Env.modify
  rw [List.length_map, ← List.map_drop]
  refine map_self_of fun q hq => ?_
  obtain ⟨y, vi⟩ := q
  have : (y == h) = false := by
    have hy : y ∈ (List.drop (Γ'.length - Γ.length) Γ').map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hq
    simp only [beq_eq_false_iff_ne]
    intro e; subst e; exact hh hy
  simp [this]

theorem ext_modify_front {K : Kills} {Γ Γ' : Env} {h : String} {f : VarInfo → VarInfo} (hext : Ext K Γ Γ')
    (hh : Γ.lookup h = none) : Ext K Γ (Γ'.modify h f) := by
  obtain ⟨fr, m, rfl, a⟩ := hext
  have hmn : m.map Prod.fst = Γ.map Prod.fst := a.rv_names
  refine ⟨fr.modify h f, m, ?_, a⟩
  unfold Env.modify
  rw [List.map_append]
  congr 1
  refine map_self_of fun q hq => ?_
  obtain ⟨y, vi⟩ := q
  have : (y == h) = false := by
    simp only [beq_eq_false_iff_ne]
    intro e; subst e
    have hy : y ∈ Γ.map Prod.fst := hmn ▸ List.mem_map_of_mem (f := Prod.fst) hq
    have := isSome_iff_mem.mpr hy; rw [hh] at this; cases this
  simp [this]

/-- The live borrowers of `h` in `Γ`. -/
def borrowersOf (Γ : Env) (h : String) : List String := (Γ.filter fun q => q.2.borrows h).map Prod.fst

/-- Once its live borrowers are dead, nothing borrows from `h`. -/
theorem lentFrom_markDead_borrowers (Γ : Env) (h : String) :
    Env.lentFrom (markDead Γ (borrowersOf Γ h)) h = false := by
  unfold Env.lentFrom markDead
  rw [List.any_map]
  apply List.any_eq_false.mpr
  intro ⟨y, vi⟩ hm
  simp only [Function.comp_apply]
  by_cases hb : vi.borrows h = true
  · have hc : (borrowersOf Γ h).contains y = true := by
      unfold borrowersOf
      exact List.elem_iff.mpr (List.mem_map.mpr ⟨(y, vi), List.mem_filter.mpr ⟨hm, hb⟩, rfl⟩)
    rw [if_pos hc]; simp [VarInfo.borrows]
  · split
    · simp [VarInfo.borrows]
    · simpa using hb

/-- A borrower of `h` has the role `borrower h`. -/
theorem borrowersOf_role {Γ : Env} {h y : String} (hnd : NDE Γ) (hy : y ∈ borrowersOf Γ h) :
    ∃ vi, Γ.lookup y = some vi ∧ vi.role = .borrower h ∧ vi.dead = false := by
  unfold borrowersOf at hy
  obtain ⟨⟨y', vi⟩, hm, e⟩ := List.mem_map.mp hy
  simp only at e; subst e
  obtain ⟨hm, hb⟩ := List.mem_filter.mp hm
  simp only [VarInfo.borrows, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  exact ⟨vi, lookup_of_mem_nd hnd hm, hb.2, hb.1⟩

/-- The live borrowers of an owner that leaves with a scope are bound in that scope: a borrower's
source lies deeper (`TInvB.deep`). -/
theorem borrowersOf_restrict {p : Program} {Γ Γ' : Env} {s : St} {L : List HandleId} {h : String}
    (hT : TInvB p Γ' s L) (hrn : h ∉ (restrict Γ Γ').map Prod.fst) :
    ∀ y ∈ borrowersOf Γ' h, y ∉ (restrict Γ Γ').map Prod.fst := by
  intro y hy hyr
  obtain ⟨vi, hl, hr, hd⟩ := borrowersOf_role hT.nd hy
  have hsplit : pushed Γ Γ' ++ restrict Γ Γ' = Γ' := pushed_kept Γ Γ'
  have hdp := hT.deep y vi h hl hr hd
  obtain ⟨Γ1, Γ2, he, _, hs⟩ := Deeper.suffix (P := pushed Γ Γ') (by rw [hsplit]; exact hdp)
    (by rw [hsplit]; exact hT.nd) hyr
  exact hrn (by rw [he, List.map_append]; exact List.mem_append_right _ hs)

theorem restrict_markDead_front {Γ Γ' : Env} {D : List String}
    (hD : ∀ y ∈ D, y ∉ (restrict Γ Γ').map Prod.fst) : restrict Γ (markDead Γ' D) = restrict Γ Γ' := by
  unfold restrict markDead
  rw [List.length_map, ← List.map_drop]
  refine map_self_of fun q hq => ?_
  obtain ⟨y, vi⟩ := q
  have hy : y ∈ (List.drop (Γ'.length - Γ.length) Γ').map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hq
  have : y ∉ D := fun hm => hD y hm hy
  simp [this]

theorem ext_markDead_front {K : Kills} {Γ Γ' : Env} {D : List String} (hext : Ext K Γ Γ')
    (hD : ∀ y ∈ D, y ∉ Γ.map Prod.fst) : Ext K Γ (markDead Γ' D) := by
  obtain ⟨fr, m, rfl, a⟩ := hext
  have hmn : m.map Prod.fst = Γ.map Prod.fst := a.rv_names
  refine ⟨markDead fr D, m, ?_, a⟩
  unfold markDead
  rw [List.map_append]
  congr 1
  refine map_self_of fun q hq => ?_
  obtain ⟨y, vi⟩ := q
  have hy : y ∈ Γ.map Prod.fst := hmn ▸ List.mem_map_of_mem (f := Prod.fst) hq
  have : y ∉ D := fun hm => hD y hm hy
  simp [this]

theorem updateEnv_absent {h : String} {f : Binding → Binding} :
    ∀ {l : List (String × Binding)}, h ∉ l.map Prod.fst → updateEnv h f l = l
  | [], _ => rfl
  | (y, c) :: l, hh => by
      simp only [List.map_cons, List.mem_cons, not_or] at hh
      have : (y == h) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hh.1 e.symm
      simp only [updateEnv, this, Bool.false_eq_true, ↓reduceIte, updateEnv_absent hh.2]

theorem length_updateEnv (h : String) (f : Binding → Binding) (l : List (String × Binding)) :
    (updateEnv h f l).length = l.length := by
  have := congrArg List.length (updateEnv_fst h f l); simpa using this

theorem kept_of_split {env0 P K : List (String × Binding)} (h : P.length + K.length - env0.length = P.length) :
    kept env0 (P ++ K) = K := by
  unfold kept; rw [List.length_append, h]; exact List.drop_left

theorem kept_update_front {env0 env : List (String × Binding)} {h : String} {f : Binding → Binding}
    (hh : h ∉ (kept env0 env).map Prod.fst) : kept env0 (updateEnv h f env) = kept env0 env := by
  have hsplit := pushed_kept env0 env
  generalize hP : pushed env0 env = P at hsplit
  generalize hK : kept env0 env = K at hsplit hh ⊢
  have hPl : P.length + K.length - env0.length = P.length := by
    have e1 := congrArg List.length hsplit
    have e2 : P.length = env.length - env0.length := by rw [← hP]; unfold pushed; simp
    simp only [List.length_append] at e1; omega
  subst hsplit
  rcases updateEnv_append h f P K with e | e
  · rw [e, kept_of_split (by rw [length_updateEnv]; exact hPl)]
  · rw [e, updateEnv_absent hh, kept_of_split hPl]

/-- **Leaving a `with`**: release what the owner still holds (`rel`: `releaseAll`, or
`releaseUnwind` during a panic), then drop the scope. A release step may fault. -/
theorem with_out {p : Program} {K K' : Kills} {Γ Γ' : Env} {L0 L' : List HandleId} {s1 s3 : St}
    {h : String} {t : Ty} {pre envA : List (String × Binding)} {β α : Type} {U : α → Prop}
    {hd : α → List HandleId} {units : Val → List α} {rel : List α → M β}
    (hunits : ∀ v, (units v).flatMap hd = v.handles)
    (hU : ∀ v, WT p t v → Conformed t v → ∀ u ∈ units v, U u)
    (hrel : ∀ (us : List α) (s0 : St), (∀ u ∈ us, U u) → (us.flatMap hd).Nodup →
      (∀ i ∈ us.flatMap hd, i ∈ s0.live) → OwnInv s0 →
      Hoare (· = s0) (rel us) (fun _ s => RelPost (us.flatMap hd) s0 s) (fun e _ => e = .fatal ∨ e = .fuel))
    (h0 : TInvN p Γ s1 L0) (hfr : Γ.lookup h = none)
    (hT : TInvN p Γ' { s3 with env := envA } L') (henv : s3.env = pre ++ envA)
    (hpre : ∀ y ∈ pre.map Prod.fst, Γ'.lookup y = none)
    (hext : Ext K ((h, ⟨t, .withOwner, false⟩) :: Γ) Γ')
    (hno : NoOwnerPushed ((h, ⟨t, .withOwner, false⟩) :: Γ) Γ') (hKb : ∀ {A B : Env}, Ext K A B → Ext K' A B) :
    Hoare (· = s3) (lookup h >>= fun b => rel ((b.val.map units).getD []))
      (fun _ s4 => s4.env = s3.env ∧ AtK p K' Γ L' (restrict Γ Γ') { s4 with env := kept s1.env envA })
      (fun e _ => e = .fatal ∨ e = .fuel) := by
  have hnd := hT.nd
  have hext' : Ext K' Γ Γ' := (Ext.cons _ (Ext.refl _ Γ)).trans (hKb hext)
  obtain ⟨vh, hlh, _, hth, hroh, _⟩ := hext.lookup hnd (x := h) (vi := ⟨t, .withOwner, false⟩) (by simp)
  simp only at hth hroh
  obtain ⟨bh, hbh⟩ := hT.inEnv hlh
  have hhpre : h ∉ pre.map Prod.fst := fun hm => by have := hpre h hm; rw [hlh] at this; cases this
  have hbh3 : s3.env.lookup h = some bh := by rw [henv, lookup_append_of_not_mem hhpre]; exact hbh
  -- the names the scope keeps are the outer ones
  have hlenA : envA.length = Γ'.length := by simpa using congrArg List.length hT.names
  have hlen1 : s1.env.length = Γ.length := by simpa using congrArg List.length h0.names
  have hkn : (kept s1.env envA).map Prod.fst = Γ.map Prod.fst := by
    have := names_drop (k := Γ'.length - Γ.length) hT.names
    unfold kept; rw [hlenA, hlen1, this]; exact (ext_restrict hext').rv_names
  have hhk : h ∉ (kept s1.env envA).map Prod.fst := by
    rw [hkn]; intro hm; have := isSome_iff_mem.mpr hm; rw [hfr] at this; cases this
  -- leaving the scope once `h` holds nothing
  have pop : ∀ {Γ'' : Env} {s4 : St} {envV : List (String × Binding)},
      TInvN p Γ'' { s4 with env := envV } L' → Ext K' Γ Γ'' → restrict Γ Γ'' = restrict Γ Γ' →
      (∀ x vi, Γ''.lookup x = some vi → Γ.lookup x = none → vi.role = .withOwner → x = h) →
      (∀ c, envV.lookup h = some c → c.val = none) → kept s1.env envV = kept s1.env envA →
      AtK p K' Γ L' (restrict Γ Γ') { s4 with env := kept s1.env envA } := by
    intro Γ'' s4 envV hT'' hx'' hr'' how hnone hk''
    have hP := TInvN.pop (s' := { s4 with env := envV }) h0 hT'' hx'' fun x vi c hm hr hc => by
      obtain ⟨h1, h2⟩ := pushed_mem hx'' hT''.nd hm
      have := how x vi h1 h2 hr; subst this; exact hnone c hc
    rw [hr''] at hP
    refine ⟨by simpa [hk''] using hP, ⟨[], _, rfl, ext_restrict hext'⟩, NoOwnerPushed.of_names ?_⟩
    exact (ext_restrict hext').rv_names
  have howners : ∀ {f : VarInfo → VarInfo} x vi, (Γ'.modify h f).lookup x = some vi → Γ.lookup x = none →
      vi.role = .withOwner → x = h := by
    intro f x vi hx hΓ hr
    by_cases hxh : x = h
    · exact hxh
    · rw [lookup_modify, if_neg hxh] at hx
      exact absurd hr (hno x vi hx (by rw [lookup_cons_ne hxh]; exact hΓ))
  refine Hoare.bind' (lookup_live hbh3).anyE fun b' => Hoare.intro fun s4 ⟨h4, e4⟩ => ?_
  rw [h4, e4]
  cases hv : bh.val with
  | some w =>
    simp only [Option.map_some, Option.getD_some]
    have hid : ∀ i ∈ w.handles, i ∈ s3.live := fun i hi =>
      hT.own.mem_iff.mpr (List.mem_append_left _ (mem_ownedOf hlh hroh hbh hv hi))
    have hBh := hT.bind h vh bh hlh hbh
    have hUw : ∀ u ∈ units w, U u :=
      hU w (hth ▸ hBh.wt (.inr (by rw [hroh]; decide)) w hv) (hth ▸ hBh.conf hroh w hv)
    refine Hoare.post (hrel (units w) s3 hUw (by rw [hunits]; exact hT.owned_nodup hlh hroh hbh hv)
      (by rw [hunits]; exact hid) hT.ownInv) fun _ s5 ⟨he5, hp5, ho5⟩ => ?_
    rw [hunits] at hp5
    have hrn : h ∉ (restrict Γ Γ').map Prod.fst := by
      rw [(ext_restrict hext').rv_names]; intro hm
      have := isSome_iff_mem.mpr hm; rw [hfr] at this; cases this
    -- the live borrowers of `h` are bound in the scope (`TInvB.deep`): they die with it, first
    have hD := borrowersOf_restrict hT.toTInvB hrn
    have hDΓ : ∀ y ∈ borrowersOf Γ' h, y ∉ Γ.map Prod.fst := fun y hy =>
      (ext_restrict hext').rv_names ▸ hD y hy
    have hTm := hT.markDead (L := borrowersOf Γ' h) fun y hy vi hl => by
      obtain ⟨vi', hl', hr', _⟩ := borrowersOf_role hT.nd hy
      rw [hl] at hl'; cases hl'; rw [hr']; exact fun e => Role.noConfusion e
    have hhD : h ∉ borrowersOf Γ' h := fun hm => by
      obtain ⟨vi', hl', hr', _⟩ := borrowersOf_role hT.nd hm
      rw [hlh] at hl'; cases hl'; rw [hroh] at hr'; cases hr'
    have hlm : (markDead Γ' (borrowersOf Γ' h)).lookup h = some vh := by
      rw [lookup_markDead, hlh]; simp [hhD]
    have hTr := TInvN.release (s' := { s5 with env := updateEnv h (fun b => { b with val := none }) envA })
      hTm hlm hroh (lentFrom_markDead_borrowers Γ' h) hbh hv rfl hp5 (ho5 hT.ownInv)
    have howners' : ∀ x vi, ((markDead Γ' (borrowersOf Γ' h)).modify h fun vi => { vi with dead := true }).lookup x
        = some vi → Γ.lookup x = none → vi.role = .withOwner → x = h := by
      intro x vi hx hΓ hr
      by_cases hxh : x = h
      · exact hxh
      · rw [lookup_modify, if_neg hxh, lookup_markDead] at hx
        obtain ⟨vi0, hx0, e⟩ := Option.map_eq_some_iff.mp hx
        have hro : vi.role = vi0.role := by rw [← e]; split <;> rfl
        exact absurd (hro.symm.trans hr) (hno x vi0 hx0 (by rw [lookup_cons_ne hxh]; exact hΓ))
    have hrm : restrict Γ (markDead Γ' (borrowersOf Γ' h)) = restrict Γ Γ' := restrict_markDead_front hD
    refine ⟨he5, pop hTr (ext_modify_front (ext_markDead_front hext' hDΓ) hfr)
      (by rw [restrict_modify (by rw [hrm]; exact hrn), hrm]) howners'
      (fun c hc => by rw [lookup_update_self hbh] at hc; cases hc; rfl) (kept_update_front hhk)⟩
  | none =>
    simp only [Option.map_none, Option.getD_none]
    refine Hoare.post (hrel [] s3 (fun _ h => by simp at h) (by simp) (by simp) hT.ownInv)
      fun _ s5 ⟨he5, hp5, ho5⟩ => ?_
    simp only [List.flatMap_nil] at hp5
    have hbn : bh.val = none := hv
    have hmod : Γ'.modify h (fun vi => vi) = Γ' := by
      unfold Env.modify; exact map_self_of fun q _ => by obtain ⟨y, vi⟩ := q; dsimp only; split <;> rfl
    have hT5 : TInvN p Γ' { s5 with env := envA } L' :=
      TInvN.step (s := { s3 with env := envA }) hT rfl (by simpa using hp5.symm) (ho5 hT.ownInv)
    refine ⟨he5, pop (Γ'' := Γ') (envV := envA) hT5 hext' rfl ?_ (fun c hc => by rw [hbh] at hc; cases hc; exact hbn)
      rfl⟩
    intro x vi hx hΓ hr
    exact howners (f := fun vi => vi) x vi (by rw [hmod]; exact hx) hΓ hr

theorem with_out_k {p : Program} {K K' : Kills} {Γ Γ' : Env} {L0 L' : List HandleId} {s1 s3 : St}
    {h : String} {t : Ty} {pre envA : List (String × Binding)} {β α : Type} {U : α → Prop}
    {hd : α → List HandleId} {units : Val → List α} {rel : List α → M β}
    {k : β → M Unit} {Q : Unit → St → Prop} {E : Signal → St → Prop}
    (hunits : ∀ v, (units v).flatMap hd = v.handles)
    (hU : ∀ v, WT p t v → Conformed t v → ∀ u ∈ units v, U u)
    (hrel : ∀ (us : List α) (s0 : St), (∀ u ∈ us, U u) → (us.flatMap hd).Nodup →
      (∀ i ∈ us.flatMap hd, i ∈ s0.live) → OwnInv s0 →
      Hoare (· = s0) (rel us) (fun _ s => RelPost (us.flatMap hd) s0 s) (fun e _ => e = .fatal ∨ e = .fuel))
    (h0 : TInvN p Γ s1 L0) (hfr : Γ.lookup h = none)
    (hT : TInvN p Γ' { s3 with env := envA } L') (henv : s3.env = pre ++ envA)
    (hpre : ∀ y ∈ pre.map Prod.fst, Γ'.lookup y = none)
    (hext : Ext K ((h, ⟨t, .withOwner, false⟩) :: Γ) Γ')
    (hno : NoOwnerPushed ((h, ⟨t, .withOwner, false⟩) :: Γ) Γ') (hKb : ∀ {A B : Env}, Ext K A B → Ext K' A B)
    (hE : ∀ s, E .fatal s) (hE' : ∀ s, E .fuel s)
    (hk : ∀ (a : β) (s4 : St), s4.env = s3.env → AtK p K' Γ L' (restrict Γ Γ') { s4 with env := kept s1.env envA } →
      Hoare (· = s4) (k a) Q E) :
    Hoare (· = s3) (lookup h >>= fun bb => rel ((bb.val.map units).getD []) >>= k) Q E := by
  have := Hoare.bind' (Hoare.conseq (with_out hunits hU hrel h0 hfr hT henv hpre hext hno hKb) (fun _ h => h)
    (fun _ _ h => h) (fun e s h => by rcases h with rfl | rfl; exact hE s; exact hE' s)) fun a =>
    Hoare.intro fun s4 ⟨he4, hap⟩ => hk a s4 he4 hap
  simpa only [bind_assoc] using this

/-- A `return` seen from outside a scope: the scope's bindings (and the moved destination) are gone. -/
theorem retP_out {p : Program} {fc : FnCx} {Γ Γ' : Env} {L : List HandleId} {b : List Stmt} {v : Val} {t : Ty}
    {s1 s4 : St} {envA : List (String × Binding)} (hres : ResIn fc Γ) (hrt : fc.fn.result = some t)
    (hw : WT p t v) (hext' : Ext (Kof b) Γ Γ') (hnd : NDE Γ') (hndA : ND envA) (hvt : ValTy envA t v)
    (hml : MutLive fc.fn Γ') (hlen : s1.env.length ≤ envA.length)
    (hap : AtP p b Γ (handleOf (some v) ++ L) (restrict Γ Γ') { s4 with env := kept s1.env envA })
    (hcfr : Conformed t v ∨ t.hasHandle = false) (hout : OuterIn (restrict Γ Γ') (kept s1.env envA) L) :
    RetP p fc Γ L b v { s4 with env := kept s1.env envA } := by
  have hkn : (kept s1.env envA).map Prod.fst = Γ.map Prod.fst :=
    hap.1.names.trans (ext_restrict hext').rv_names
  refine ⟨t, restrict Γ Γ', [], kept s1.env envA, hrt, hw, by simp, by simp, fun y hy => by simp at hy, hap, ?_, ?_,
    hcfr, hout⟩
  · refine ValTy.move (hres.res t hrt).1 (fun xs hxs c hc => ?_) hvt
    have hxk : xs ∈ (kept s1.env envA).map Prod.fst :=
      hkn ▸ isSome_iff_mem.mp ((hres.res t hrt).2 xs hxs)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxk)
    have := lookup_of_suffix (pre := pushed s1.env envA) (by rw [pushed_kept]; exact hndA) hc'
    rw [pushed_kept, hc] at this; cases this; exact hc'
  · intro q hq hm
    obtain ⟨vi, hl, hd⟩ := hml q hq hm
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (hres.params q hq)
    exact ⟨vi, restrict_lookup_of hext' hnd hl0 hl, hd⟩

theorem lift_post {α : Type} {r : Except Signal α} {s : St} :
    (ExceptT.run (liftExcept r)).run s = (r, s) := by cases r <;> rfl

theorem withScope_hoare {α : Type} {x : M α} {s1 : St} {Q : α → St → Prop} {E : Signal → St → Prop}
    (h : Hoare (· = s1) x (fun a s' => Q a { s' with env := kept s1.env s'.env })
      (fun e s' => E e { s' with env := kept s1.env s'.env })) : Hoare (· = s1) (withScope x) Q E := by
  intro s hs; subst hs
  rw [withScope_run]
  have := h s rfl
  revert this
  generalize (ExceptT.run x).run s = q
  obtain ⟨r, s'⟩ := q
  cases r <;> exact id

/-- Handles created and not (yet) owned in the frame count as owned outside it. -/
theorem TInvN.addOuters {p : Program} {Γ : Env} {s s' : St} {L H : List HandleId}
    (h : TInvN p Γ s L) (he : s'.env = s.env) (hl : s'.live.Perm (H ++ s.live)) (ho : OwnInv s') :
    TInvN p Γ s' (H ++ L) where
  nd := h.nd
  names := he ▸ h.names
  nores := h.nores
  bind x vi b hx hb := by rw [he] at hb ⊢; exact h.bind x vi b hx hb
  wf := h.wf
  own := by
    rw [he]
    refine (hl.trans (List.Perm.append_left H h.own)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right L
  outer x vi b j hx hr hn hc hb hv i hi := List.mem_append_right _ (h.outer x vi b j hx hr hn hc (he ▸ hb) hv i hi)
  borrow x vi src b v hx hr hd hb hv :=
    (h.borrow x vi src b v hx hr hd (he ▸ hb) hv).mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
      (fun _ _ _ => by rw [he]) fun j hj => List.mem_append_right _ hj
  deep := h.deep
  ownInv := ho

theorem hoare_of_tpost {α : Type} {x : M α} {s : St} {P : Except Signal α × St → Prop} (h : P ((ExceptT.run x).run s)) :
    Hoare (· = s) x (fun a s' => P (.ok a, s')) (fun e s' => P (.error e, s')) := by
  intro s0 h0; subst h0
  revert h
  generalize (ExceptT.run x).run s0 = q
  obtain ⟨r, s'⟩ := q
  cases r <;> exact id

theorem markDead_nil (Γ : Env) : markDead Γ [] = Γ := by
  unfold markDead
  induction Γ with
  | nil => rfl
  | cons q Γ ih => obtain ⟨y, vi⟩ := q; simp [ih]

theorem markDead_modify (Γ : Env) (D : List String) (x : String) :
    (markDead Γ D).modify x (fun vi => { vi with dead := true }) = markDead Γ (D ++ [x]) := by
  unfold markDead Env.modify
  rw [List.map_map]
  congr 1
  funext q
  obtain ⟨y, vi⟩ := q
  by_cases hD : y ∈ D <;> by_cases hx : y = x <;> simp_all

theorem filter_owner_cons {Γ : Env} {x : String} (h : isOwnerIn Γ x = true) (pre : List String) :
    (pre ++ [x]).filter (isOwnerIn Γ) = pre.filter (isOwnerIn Γ) ++ [x] := by
  simp [List.filter_append, h]

theorem filter_owner_cons' {Γ : Env} {x : String} (h : isOwnerIn Γ x = false) (pre : List String) :
    (pre ++ [x]).filter (isOwnerIn Γ) = pre.filter (isOwnerIn Γ) := by
  simp [List.filter_append, h]

/-- **Moving the owners a construction names**: each moved owner dies, its handles now owned
outside the frame (until the new owner takes them); the plain bindings named are copied. -/
theorem moveAll_t1 {p : Program} {Γ : Env} {L : List HandleId} {s0 : St} (hs0 : TInvN p Γ s0 L) :
    ∀ (xs pre : List String) (s : St),
      (∀ x ∈ pre ++ xs, TransitLive Γ x) → ((pre ++ xs).filter (isOwnerIn Γ)).Nodup →
      TInvN p (markDead Γ (pre.filter (isOwnerIn Γ))) s (movedHandles Γ s0.env pre ++ L) →
      s.live = s0.live →
      (∀ y, y ∉ pre.filter (isOwnerIn Γ) → s.env.lookup y = s0.env.lookup y) →
      Hoare (· = s) (moveAll xs)
        (fun _ s' => TInvN p (markDead Γ ((pre ++ xs).filter (isOwnerIn Γ))) s'
            (movedHandles Γ s0.env (pre ++ xs) ++ L) ∧ s'.live = s0.live ∧
          ∀ y, y ∉ (pre ++ xs).filter (isOwnerIn Γ) → s'.env.lookup y = s0.env.lookup y)
        (fun _ _ => False)
  | [], pre, s, _, _, hT, hl, he => by
      rw [moveAll]; simp only [List.append_nil]; exact Hoare.pure' fun s' h => by subst h; exact ⟨hT, hl, he⟩
  | x :: xs, pre, s, htl, hnd, hT, hl, he => by
      rw [moveAll]
      obtain ⟨vi, hlx, hdx, hrx, hlfx⟩ := htl x (by simp)
      obtain ⟨b, hb0⟩ := hs0.inEnv hlx
      have hB := hs0.bind x vi b hlx hb0
      have hxnot : x ∉ pre.filter (isOwnerIn Γ) := by
        intro hm
        have hown : isOwnerIn Γ x = true := (List.mem_filter.mp hm).2
        have : (pre ++ x :: xs).filter (isOwnerIn Γ) = pre.filter (isOwnerIn Γ) ++ x :: xs.filter (isOwnerIn Γ) := by
          simp [List.filter_append, List.filter_cons, hown]
        rw [this] at hnd
        exact (List.nodup_append.mp hnd).2.2 x hm x (.head _) rfl
      have hb : s.env.lookup x = some b := by rw [he x hxnot]; exact hb0
      have e3 : pre ++ [x] ++ xs = pre ++ x :: xs := by simp
      refine Hoare.bind' (R := fun _ s1 =>
          TInvN p (markDead Γ ((pre ++ [x]).filter (isOwnerIn Γ))) s1 (movedHandles Γ s0.env (pre ++ [x]) ++ L) ∧
            s1.live = s0.live ∧
            ∀ y, y ∉ (pre ++ [x]).filter (isOwnerIn Γ) → s1.env.lookup y = s0.env.lookup y) ?_ fun _ => ?_
      · unfold moveOne
        refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
        subst s1; subst b'
        rcases hrx with hr | ⟨hp, hnh⟩
        · have hown : isOwnerIn Γ x = true := by simp [isOwnerIn, hlx, hr]
          have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hr]; decide))
          have hhh := ((hs0.wf x vi hlx).owner hr).1
          rw [if_pos (by rw [hbt]; simp [hhh])]
          refine Hoare.post setVal_eq.anyE fun _ s2 h2 => ?_
          subst h2
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hB.live hdx)
          have hlm : (markDead Γ (pre.filter (isOwnerIn Γ))).lookup x = some vi := by
            rw [lookup_markDead, hlx]
            simp only [Option.map_some, Option.some.injEq]
            split
            · rename_i hc; exact absurd (by simpa using hc) hxnot
            · rfl
          have hT' := TInvN.moveOut (s' := { s with env := updateEnv x (fun b => { b with val := none }) s.env })
            hT hlm hr (Env.lentFrom_markDead hlfx _) hb hw rfl rfl hT.ownInv
          refine ⟨?_, hl, fun y hy => ?_⟩
          · rw [filter_owner_cons hown, ← markDead_modify]
            refine hT'.permL ?_
            rw [movedHandles_append, List.append_assoc]
            have : movedHandles Γ s0.env [x] = w.handles := by
              simp [movedHandles, hown, hb0, hw, handleOf]
            rw [this, ← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right L
          · rw [filter_owner_cons hown] at hy
            have hyx : y ≠ x := fun e => hy (by simp [e])
            have hyp : y ∉ pre.filter (isOwnerIn Γ) := fun h => hy (List.mem_append_left _ h)
            show (updateEnv x _ s.env).lookup y = _
            rw [lookup_update_ne hyx]; exact he y hyp
        · have hown : isOwnerIn Γ x = false := by simp [isOwnerIn, hlx, hp]
          have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hp]; decide))
          rw [if_neg (by rw [hbt]; simp [hnh])]
          refine Hoare.pure' fun s1 h => ?_
          subst h
          refine ⟨?_, hl, ?_⟩
          · rw [filter_owner_cons' hown, movedHandles_append]
            have : movedHandles Γ s0.env [x] = [] := by simp [movedHandles, hown]
            rw [this, List.append_nil]; exact hT
          · rw [filter_owner_cons' hown]; exact he
      · refine Hoare.intro fun s1 ⟨hT1, hl1, he1⟩ => ?_
        have := moveAll_t1 hs0 xs (pre ++ [x]) s1 (by rw [e3]; exact htl) (by rw [e3]; exact hnd) hT1 hl1 he1
        rw [e3] at this
        exact this


theorem AtP.ofMarked {p : Program} {b : List Stmt} {Γ Γ' : Env} {L : List HandleId} {s : St} {D : List String}
    (h : AtP p b (markDead Γ D) L Γ' s) (hext : Ext (Kof b) Γ (markDead Γ D)) : AtP p b Γ L Γ' s :=
  ⟨h.1, hext.trans h.2.1, fun x vi hx hΓ => h.2.2 x vi hx (markDead_lookup_none hΓ)⟩

theorem AtPP.ofMarked {p : Program} {b : List Stmt} {Γ Γ' : Env} {L : List HandleId} {s : St} {D : List String}
    (h : AtPP p b (markDead Γ D) L Γ' s) (hext : Ext (Kof b) Γ (markDead Γ D)) : AtPP p b Γ L Γ' s :=
  ⟨h.1, hext.toPan.trans h.2.1, fun x vi hx hΓ => h.2.2 x vi hx (markDead_lookup_none hΓ)⟩

theorem RetP.ofMarked {p : Program} {fc : FnCx} {Γ : Env} {L : List HandleId} {b : List Stmt} {v : Val} {s : St}
    {D : List String} (h : RetP p fc (markDead Γ D) L b v s) (hext : Ext (Kof b) Γ (markDead Γ D)) :
    RetP p fc Γ L b v s := by
  obtain ⟨t, Γ', pre, envA, h1, h2, h3, h4, h5, ha, h6, h7, h8⟩ := h
  exact ⟨t, Γ', pre, envA, h1, h2, h3, h4, h5, ha.ofMarked hext, h6, h7, h8⟩

theorem AtP.ofSub {p : Program} {b : List Stmt} {Γ Γm Γ' : Env} {L : List HandleId} {s : St}
    (h : AtP p b Γm L Γ' s) (hext : Ext (Kof b) Γ Γm) (hn : ∀ x, Γ.lookup x = none → Γm.lookup x = none) :
    AtP p b Γ L Γ' s :=
  ⟨h.1, hext.trans h.2.1, fun x vi hx hΓ => h.2.2 x vi hx (hn x hΓ)⟩

theorem AtPP.ofSub {p : Program} {b : List Stmt} {Γ Γm Γ' : Env} {L : List HandleId} {s : St}
    (h : AtPP p b Γm L Γ' s) (hext : Ext (Kof b) Γ Γm) (hn : ∀ x, Γ.lookup x = none → Γm.lookup x = none) :
    AtPP p b Γ L Γ' s :=
  ⟨h.1, hext.toPan.trans h.2.1, fun x vi hx hΓ => h.2.2 x vi hx (hn x hΓ)⟩

theorem RetP.ofSub {p : Program} {fc : FnCx} {Γ Γm : Env} {L : List HandleId} {b : List Stmt} {v : Val} {s : St}
    (h : RetP p fc Γm L b v s) (hext : Ext (Kof b) Γ Γm) (hn : ∀ x, Γ.lookup x = none → Γm.lookup x = none) :
    RetP p fc Γ L b v s := by
  obtain ⟨t, Γ', pre, envA, h1, h2, h3, h4, h5, ha, h6, h7, h8⟩ := h
  exact ⟨t, Γ', pre, envA, h1, h2, h3, h4, h5, ha.ofSub hext hn, h6, h7, h8⟩

/-- The tail of a `with`-style scope (`with`, `mapTake`): the owner `h` of `v` is declared over `Γm`,
the body runs, and `h` is released on every exit unless moved (R-15-WITH-8, R-15-WITH-13). -/
theorem with_tail1 {cx : Ctx} {n : Nat} {fc : FnCx} {Γ Γm : Env} {s3 : St} {L L0 : List HandleId} {h : String}
    {t : Ty} {v : Val} {body : List Stmt} {rb : Option Env} {S : Stmt}
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hrtW : relTyOk cx.prog t = true) (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog)
    (hKb : KSub body (Kof [S])) (hextm : Ext (Kof [S]) Γ Γm)
    (hnone : ∀ x, Γ.lookup x = none → Γm.lookup x = none) (hres : ResIn fc Γ) (hndm : NDE Γm)
    (hhm : Γm.lookup h = none) (h0 : TInvN cx.prog Γm s3 L0)
    (hTb : TInvN cx.prog ((h, ⟨t, .withOwner, false⟩) :: Γm) { s3 with env := (h, ⟨some t, some v⟩) :: s3.env } L)
    (hrb : checkBlock fc ((h, ⟨t, .withOwner, false⟩) :: Γm) body = .ok rb) :
    Hoare (· = s3) (withScope do
        declare h (some t) v
        let r ← attempt (execBlock cx n body)
        withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r)
      (fun a s' => TPost cx.prog fc Γ L [S] (rb.map (restrict Γm)) (.ok a, s'))
      (fun er s' => TPost cx.prog fc Γ L [S] (rb.map (restrict Γm)) (.error er, s')) := by
  refine withScope_hoare ?_
  refine Hoare.bind' (declare_fresh (h0.envNone hhm)).anyE fun _ => Hoare.intro fun s4 e4 => ?_
  subst e4
  let vh : VarInfo := ⟨t, .withOwner, false⟩
  have hresb : ResIn fc ((h, vh) :: Γm) := hres.ext (Ext.cons _ hextm) (hndm.cons_fresh hhm)

  have hB := ihB fc ((h, vh) :: Γm) _ L body rb hP hTb hresb hrb
  refine Hoare.bind' (Hoare.attempt' (Q := fun r s' =>
      TPost cx.prog fc ((h, vh) :: Γm) L body rb (r, s'))
    (hoare_of_tpost hB)) fun rr => Hoare.intro fun s5 hB5 => ?_
  have hrelA : ∀ (us : List RelUnit) (s0 : St), (∀ u ∈ us, UnitOK cx.prog u) →
      (us.flatMap RelUnit.handles).Nodup → (∀ i ∈ us.flatMap RelUnit.handles, i ∈ s0.live) → OwnInv s0 →
      Hoare (· = s0) (releaseAll (relStepOf cx (callRelease cx n)) us)
        (fun _ s => RelPost (us.flatMap RelUnit.handles) s0 s) (fun e _ => e = .fatal ∨ e = .fuel) :=
    fun _ _ hU hnd hl ho => releaseAll_liveG ihR hU hnd hl ho
  have hUo : ∀ v, WT cx.prog t v → Conformed t v → ∀ u ∈ Val.relUnits cx.prog v, UnitOK cx.prog u :=
    fun v hw hc => relUnits_ok v hrtW hw fun _ => hc
  have eN : ∀ r : Except Signal Unit, withNormal (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r = (lookup h >>= fun bb =>
      releaseAll (relStepOf cx (callRelease cx n)) ((bb.val.map (Val.relUnits cx.prog)).getD []) >>= fun q => (match q with
        | none => liftExcept r
        | some q => match r with
          | .error (.ret v) => releaseUnwind (relStepOf cx (callRelease cx n)) q (v.relUnits cx.prog) >>= fun p' => throw (.panic p')
          | _ => throw (.panic q) : M Unit)) := fun _ => rfl
  -- the body completed normally (fall through, `next`, `exit`): released, or a release panic
  have normal : ∀ (r : Except Signal Unit) (Γ' : Env),
      (∀ v, r ≠ .error (.ret v)) →
      AtP cx.prog body ((h, vh) :: Γm) L Γ' s5 →
      (∀ s7 : St, AtP cx.prog [S] Γ L (restrict (Γm) Γ')
          { s7 with env := kept s3.env s7.env } →
        Post (fun a s' => TPost cx.prog fc Γ L [S] (rb.map (restrict (Γm)))
            (.ok a, { s' with env := kept s3.env s'.env }))
          (fun er s' => TPost cx.prog fc Γ L [S] (rb.map (restrict (Γm)))
            (.error er, { s' with env := kept s3.env s'.env })) (r, s7)) →
      Hoare (· = s5) (withNormal (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r)
        (fun a s' => TPost cx.prog fc Γ L [S] (rb.map (restrict (Γm)))
          (.ok a, { s' with env := kept s3.env s'.env }))
        (fun er s' => TPost cx.prog fc Γ L [S] (rb.map (restrict (Γm)))
          (.error er, { s' with env := kept s3.env s'.env })) := by
    intro r Γ' hnr ha hfin
    rw [eN]
    refine with_out_k (pre := []) (envA := s5.env) (relUnits_handles cx.prog) hUo hrelA h0 hhm ha.1 (by simp)
      (by simp) ha.2.1 ha.2.2 (Ext.mono hKb) (fun _ => trivial) (fun _ => trivial) fun q s6 he6 hap => ?_
    have hap' : AtP cx.prog [S] Γ L (restrict (Γm) Γ')
          { s6 with env := kept s3.env s6.env } :=
      (by rw [he6]; exact hap : AtP _ _ _ _ _ _).ofSub hextm hnone
    cases q with
    | none =>
        exact Hoare.pre Hoare.liftExcept' fun s7 e7 => by subst e7; exact hfin _ hap'
    | some q =>
        dsimp only
        rcases r with er | u
        · cases er
          all_goals first
            | exact (hnr _ rfl).elim
            | exact Hoare.throw' fun s7 e7 => by subst e7; exact ⟨_, hap'.toP⟩
        · exact Hoare.throw' fun s7 e7 => by subst e7; exact ⟨_, hap'.toP⟩
  cases rr with
  | ok u =>
      obtain ⟨Γ', rfl, ha⟩ := hB5
      show Hoare _ (withNormal (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h (.ok u)) _ _
      exact normal (.ok u) Γ' (fun _ h => by cases h) ha fun s7 hat => ⟨_, rfl, hat⟩
  | error er =>
      cases er with
      | fatal => exact Hoare.pre (show Hoare _ (liftExcept (.error .fatal)) _ _ from Hoare.liftExcept') fun _ _ => trivial
      | fuel => exact Hoare.pre (show Hoare _ (liftExcept (.error .fuel)) _ _ from Hoare.liftExcept') fun _ _ => trivial
      | stuck m => exact hB5.elim
      | next =>
          obtain ⟨hd, Γ', hbl, ha⟩ := hB5
          show Hoare _ (withNormal (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h (.error .next)) _ _
          exact normal (.error .next) Γ' (fun _ h => by cases h) ha fun s7 hat =>
            ⟨hd, _, hbl.pop ha.1.nd, hat⟩
      | exit =>
          obtain ⟨hd, Γ', hbl, ha⟩ := hB5
          show Hoare _ (withNormal (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h (.error .exit)) _ _
          exact normal (.error .exit) Γ' (fun _ h => by cases h) ha fun s7 hat =>
            ⟨hd, _, hbl.pop ha.1.nd, hat⟩
      | panic q =>
          obtain ⟨Γ', ha⟩ := hB5
          show Hoare _ (withUnwind (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h q) _ _
          unfold withUnwind
          refine with_out_k (pre := []) (envA := s5.env) (relUnits_handles cx.prog) hUo
            (fun _ _ hU hnd hl ho => releaseUnwind_liveG ihR hU hnd hl ho) h0 hhm
            ha.1 (by simp) (by simp) ha.2.1 ha.2.2 (Ext.monoP hKb) (fun _ => trivial) (fun _ => trivial)
            fun p' s6 he6 hap => ?_
          exact Hoare.throw' fun s7 e7 => by
            subst e7; exact ⟨_, (by rw [he6]; exact hap : AtPP _ _ _ _ _ _).ofSub hextm hnone⟩
      | ret rv =>
          obtain ⟨t', Γ', pre, envA, hrt, hw, henv, hpl, hpre, ha, hvt, hml, hcfr, hout⟩ := hB5
          have hext' : Ext (Kof [S]) (Γm) Γ' :=
            (Ext.cons _ (Ext.refl _ _)).trans (Ext.mono hKb ha.2.1)
          have hlen : s3.env.length ≤ envA.length := by
            obtain ⟨fr, m, hfm, hall⟩ := hext'
            have e1 : envA.length = Γ'.length := by simpa using congrArg List.length ha.1.names
            have e2 : s3.env.length = (Γm).length := by
              simpa using congrArg List.length h0.names
            rw [e1, e2, hfm, List.length_append, ← hall.length']; omega
          have hout' : OuterIn (restrict (Γm) Γ') (kept s3.env envA) L :=
            hout.pop hext' ha.1.nd (by simpa using congrArg List.length h0.names) ha.1.names
          show Hoare _ (withNormal (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h (.error (.ret rv))) _ _
          rw [eN]
          refine with_out_k (pre := pre) (envA := envA) (relUnits_handles cx.prog) hUo hrelA h0 hhm ha.1 henv
            (fun y hy => (hpre y hy).1) ha.2.1
            ha.2.2 (Ext.mono hKb) (fun _ => trivial) (fun _ => trivial) fun q s6 he6 hap => ?_
          have hk : ∀ s7 : St, s7.env = s6.env → kept s3.env s7.env = kept s3.env envA := fun s7 e7 => by
            rw [e7, he6, henv]; exact kept_append hlen
          cases q with
          | none =>
              refine Hoare.pre Hoare.liftExcept' fun s7 e7 => ?_
              subst e7
              show RetP _ _ _ _ _ _ { s7 with env := kept s3.env s7.env }
              rw [hk s7 rfl]
              exact (retP_out (hres.ext hextm hndm) hrt hw hext' ha.1.nd ha.1.ndEnv hvt hml hlen hap hcfr
                hout').ofSub hextm hnone
          | some q =>
              dsimp only
              -- R-15-WITH-13, R-15-WITH-20: the abandoned returned value is released in the unwind
              have hT6 := hap.1
              have hnd6 : (ownedOf (restrict (Γm) Γ') (kept s3.env envA) ++
                  (rv.handles ++ L)).Nodup := hT6.own.nodup_iff.mp hT6.ownInv.nodup
              have hndv : rv.handles.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd6).2.1).1
              have hlv : ∀ i ∈ rv.handles, i ∈ s6.live := fun i hi =>
                hT6.own.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hi))
              have hUv : ∀ u ∈ rv.relUnits cx.prog, UnitOK cx.prog u :=
                relUnits_ok rv (by rw [← hP]; exact hres.relRes t' hrt) hw (fun hh => hcfr.resolve_right (by simp [hh]))
              refine Hoare.bind' (Hoare.conseq (releaseUnwind_liveG (p := q) (s0 := s6) ihR hUv
                (by rw [relUnits_handles]; exact hndv) (by rw [relUnits_handles]; exact hlv) hT6.ownInv)
                (fun _ h => h) (fun _ _ h => h) (fun e _ h => by rcases h with rfl | rfl <;> trivial)) fun p' =>
                Hoare.intro fun s7 ⟨he7, hp7, ho7⟩ => ?_
              rw [relUnits_handles] at hp7
              refine Hoare.throw' fun s8 e8 => ?_
              subst e8
              have hT7 : TInvN cx.prog (restrict (Γm) Γ') { s8 with env := kept s3.env envA } L :=
                TInvN.dropOuters (s := { s6 with env := kept s3.env envA }) hT6 rfl hp7 (ho7 hT6.ownInv) hout'.1 hout'.2
              refine ⟨restrict (Γm) Γ', ?_⟩
              rw [hk s8 he7]
              exact (AtP.ofSub ⟨hT7, hap.2.1, hap.2.2⟩ hextm hnone).toP

theorem stmt1_with {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {h : String} {t : Ty}
    {e : Expr} {body : List Stmt} {r : Option Env} (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hrtW : relTyOk cx.prog t = true) (ihW : WithOK1 cx n)
    (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ)
    (hc : checkStmt fc Γ (.with h t e body) = .ok r) :
    TPost cx.prog fc Γ L [.with h t e body] r ((ExceptT.run (execStmt cx (n + 1) (.with h t e body))).run s) := by
  obtain ⟨_, rb, hfr, hhh, hnp, hwi, hrb, rfl⟩ := checkWith_ok hc
  obtain ⟨hhΓ, hhr⟩ := fresh_ok1 hfr
  obtain ⟨htl, hmnd⟩ := checkWithInit_transit hwi
  have hKb : KSub body (Kof [.with h t e body]) := KSub.of_flat (fun _ h => flat_with h) (KSub.self _)
  have hextm : Ext (Kof [.with h t e body]) Γ (markDead Γ (movedBy Γ t e)) :=
    ext_markOwners (Ext.refl _ Γ) hs.nd fun x hx => by
      obtain ⟨ht, hvi⟩ := mem_movedBy hx
      exact ⟨hvi, by simp [Kof, ownersTouched, flattenBlock, Stmt.flatten, ht]⟩
  have hndm : NDE (markDead Γ (movedBy Γ t e)) := hs.nd.markDead _
  have hhm : (markDead Γ (movedBy Γ t e)).lookup h = none := markDead_lookup_none hhΓ
  have : execStmt cx (n + 1) (.with h t e body) = (do
      let v ← conform t (← evalExpr cx n e)
      moveAll (withTransit t e)
      withScope do
        declare h (some t) v
        let r ← attempt (execBlock cx n body)
        withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r) := by rw [execStmt]
  rw [this]
  apply tpost_of_hoare
  have hW := ihW fc Γ s e t hP hs.einv hwi
  refine Hoare.bind' (hoare_of_tpost (P := WPost cx.prog Γ t e s) hW |> fun H => Hoare.conseq H (fun _ h => h)
    (fun v s1 h => h) (fun er s1 ⟨he, ho, hsig, hl⟩ => tpost_quiet hs he hl ho hsig)) fun v0 => ?_
  refine Hoare.intro fun s1 ⟨he1, ho1, hw1, H, hcf1, hl1, hh1⟩ => ?_
  -- bound to the owner's type: a value holding the same handles
  refine Hoare.bind' (R := fun v s2 => s2 = s1 ∧ WT cx.prog t v ∧ v.handles = v0.handles ∧ Conformed t v) ?_
    fun v => ?_
  · rcases hcf1 with hcf | rfl
    · intro s0 h0; subst h0
      show Post _ _ ((ExceptT.run (conform t v0)).run s0)
      rw [hcf s0]; exact ⟨rfl, hw1, rfl, hcf⟩
    · refine Hoare.conseq (Hoare.and (Hoare.and (conform_ok s1 hw1) (conform_handles s1 hw1)) (conform_idem s1 hw1))
        (fun _ h => h) (fun w s ⟨⟨⟨e, hc⟩, ⟨_, hh⟩⟩, ⟨_, hi⟩⟩ => ⟨e, hc.1, hh, hi⟩) (fun er s ⟨⟨⟨e, he⟩, _⟩, _⟩ => ?_)
      subst e; subst he
      exact tpost_quiet hs he1 (fun _ _ => by simpa using hl1) ho1 trivial
  refine Hoare.intro fun s2 ⟨h2, hw2, hh2, hcf2⟩ => ?_
  subst s2
  have hs1 : TInvN cx.prog Γ s1 (H ++ L) := hs.addOuters he1 hl1 ho1
  -- the owners named in transit position move out
  have hmv := moveAll_t1 hs1 (withTransit t e) [] s1 (by simpa using htl) (by simp only [List.nil_append]; exact hmnd)
    (by simp only [List.filter_nil, markDead_nil, movedHandles, List.flatMap_nil, List.nil_append]; exact hs1)
    rfl (fun _ _ => rfl)
  refine Hoare.bind' hmv.anyE fun _ => Hoare.intro fun s3 ⟨hT3, hl3, he3⟩ => ?_
  simp only [List.nil_append] at hT3 he3
  change TInvN cx.prog (markDead Γ (movedBy Γ t e)) s3 _ at hT3
  let vh : VarInfo := ⟨t, .withOwner, false⟩
  have hTb : TInvN cx.prog ((h, vh) :: markDead Γ (movedBy Γ t e))
      { s3 with env := (h, ⟨some t, some v⟩) :: s3.env } L := by
    have hBh : BindOK cx.prog ((h, ⟨some t, some v⟩) :: s3.env) vh ⟨some t, some v⟩ := by
      refine ⟨fun _ w hw => ?_, fun _ => rfl, fun _ w hw => ?_, fun _ => rfl, fun hr => ?_, fun _ => ?_,
        fun _ w hw => by cases hw; exact hcf2⟩
      · cases hw; exact hw2
      · cases hw; exact .free hnp
      · rcases hr with hr | hr <;> cases hr
      · simp [vh]
    have hWh : WFVar ((h, vh) :: markDead Γ (movedBy Γ t e)) vh := by
      refine ⟨positionOk_sub hnp, fun xs hxs => ?_, fun hr => ?_, fun _ => ⟨hhh, hnp⟩, fun xs _ hxs => ?_⟩
      · rw [positionList_none hnp] at hxs; cases hxs
      · cases hr
      · rw [positionList_none hnp] at hxs; cases hxs
    refine hT3.push' hhm hhr rfl hBh hWh ?_ (fun hr _ => absurd rfl hr) ?_ ?_ hT3.ownInv
    · rw [ownedOf_push hhm]
      simp only [vh, ownerItem, ↓reduceIte, List.lookup_cons, beq_self_eq_true]
      have hv' : v.handles.Perm (H ++ movedHandles Γ s1.env (withTransit t e)) := by rw [hh2, he1]; exact hh1
      refine hT3.own.trans ?_
      rw [show ∀ (O M H' L' : List HandleId), O ++ (M ++ (H' ++ L')) = (O ++ (M ++ H')) ++ L' by
        intros; simp]
      exact List.Perm.append_right L (List.perm_append_comm.trans
        (List.Perm.append_right _ (List.perm_append_comm.trans hv'.symm)))
    · intro y w c u hy hr hno hd hc hu i hi
      rw [lookup_markDead] at hy
      obtain ⟨w0, hy0, hw0⟩ := Option.map_eq_some_iff.mp hy
      have hro : w.role = w0.role := by rw [← hw0]; split <;> rfl
      have hym : y ∉ movedBy Γ t e := by
        intro hm
        obtain ⟨_, vi1, hl1', hr1⟩ := mem_movedBy hm
        rw [hy0] at hl1'; cases hl1'
        exact hr (hro.trans hr1)
      have hww : w = w0 := by
        rw [← hw0, if_neg (by simpa using hym)]
      subst hww
      have hc' : s.env.lookup y = some c := by
        rw [← he1, ← he3 y hym]; exact hc
      exact hs.outer y w c u hy0 hr hno hd hc' hu i hi
    · -- a borrower keeps its borrow: its source is no owner moved here (R-15-WITH-17)
      intro y w src c u hy hr hd hc hu
      rw [lookup_markDead] at hy
      obtain ⟨w0, hy0, hw0⟩ := Option.map_eq_some_iff.mp hy
      have hro : w.role = w0.role := by rw [← hw0]; split <;> rfl
      have hym : y ∉ movedBy Γ t e := by
        intro hm
        obtain ⟨_, vi1, hl1', hr1⟩ := mem_movedBy hm
        rw [hy0] at hl1'; cases hl1'
        rw [hro, hr1] at hr; cases hr
      have hww : w = w0 := by
        rw [← hw0, if_neg (by simpa using hym)]
      subst hww
      have hc' : s.env.lookup y = some c := by
        rw [← he1, ← he3 y hym]; exact hc
      have hsm : src ∉ movedBy Γ t e := by
        intro hm
        obtain ⟨_, _, _, _, hlf⟩ := htl src (mem_movedBy hm).1
        rw [Env.lentFrom_dead hlf hy0 hr] at hd; cases hd
      refine (hs.borrow y w src c u hy0 hr hd hc' hu).mono ?_ (fun vs hls hrs =>
          ⟨_, by rw [lookup_markDead, hls]; rfl, by dsimp only; split <;> exact hrs⟩)
        (fun _ _ _ => by rw [he3 src hsm, he1]) fun _ h => h
      unfold markDead; rw [List.map_map]
      exact List.map_congr_left fun q _ => by simp only [Function.comp_apply]; split <;> rfl
  exact with_tail1 ihR hrtW ihB hP hKb hextm (fun _ hx => markDead_lookup_none hx) hres hndm hhm hT3 hTb hrb

end Core
