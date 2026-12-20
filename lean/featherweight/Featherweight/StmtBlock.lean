
/-
Featherweight Brava — blocks, and the fuel bundle for statements (towards
T7).
-/
import Featherweight.StmtLoan
import Featherweight.MapT7
import Featherweight.MergeT7
import Featherweight.StmtAlts

namespace Core

open Core.Proof

/-- Unsetting a binding no position refers to keeps the invariant. -/
theorem SInv.unsetNoPos {st : AState} {Γ : Env} {env : List (String × Binding)} {x : String}
    (h : SInv pg st Γ env)
    (hnp : ∀ y vy, Γ.lookup y = some vy → vy.ty.positionList? ≠ some x) :
    SInv pg st Γ (updateEnv x (fun b => { b with val := none }) env) := by
  have L : ∀ y, (updateEnv x (fun b => { b with val := none }) env).lookup y =
      if y = x then (env.lookup x).map (fun b => { b with val := none }) else env.lookup y :=
    lookup_updateEnv x _ env
  refine ⟨⟨EnvFits.update (fun w hw => by cases hw) h.r.fits, by unfold ND; rw [updateEnv_fst]; exact h.r.nd,
    ?_, ?_, ?_, h.r.posok, h.r.posList, h.r.posOwn, ?_, ?_⟩, ?_, h.agree, h.stPos, ?_, h.stΓ⟩
  · intro y b t v hb ht hv hok
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, _, rfl⟩ := hb
      cases hv
    · exact h.r.hasTy y b t v hb ht hv hok
  · intro y vy b hly hr hb
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb
      rename_i hy; subst hy
      exact h.r.plain _ vy b0 hly hr hb0
    · exact h.r.plain y vy b hly hr hb
  · intro y vy b w hly hdy hb hw
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, _, rfl⟩ := hb
      cases hw
    refine ValTy.move (h.r.posok y vy hly) (fun xs hxs b' hb' => ?_) (h.r.valty y vy b w hly hdy hb hw)
    have : xs ≠ x := fun he => hnp y vy hly (he ▸ hxs)
    rw [L, if_neg this]; exact hb'
  · intro y hy
    rw [L]
    split
    · rename_i hyx; subst hyx; simpa using h.r.inEnv _ hy
    · exact h.r.inEnv y hy
  · intro y vy b w hly hb hw
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, _, rfl⟩ := hb
      cases hw
    · exact h.r.clo y vy b w hly hb hw
  · intro y b v hb hv
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, _, rfl⟩ := hb
      cases hv
    · exact h.covers y b v hb hv
  · intro y b t t' a hb ht hsa
    rw [L] at hb
    split at hb
    · simp only [Option.map_eq_some_iff] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb
      rename_i hy; subst hy
      exact h.tyEq _ b0 t t' a hb0 ht hsa
    · exact h.tyEq y b t t' a hb ht hsa

/-- A runtime binding neither `Check` nor the analysis sees (a `move`
destination) keeps the invariant. -/
theorem SInv.pushRt {st : AState} {Γ : Env} {env : List (String × Binding)} {x : String} {ty : Option Ty}
    {v : Val} (h : SInv pg st Γ env) (hΓ : Γ.lookup x = none) (henv : env.lookup x = none) (hf : Fits v)
    (hhas : ∀ t, ty = some t → t.positionOk = true → HasTy t v) :
    SInv pg st Γ ((x, ⟨ty, some v⟩) :: env) := by
  have hst : st.lookup x = none := by
    cases hsx : st.lookup x with
    | none => rfl
    | some p => have := h.stΓ x (by rw [hsx]; rfl); rw [hΓ] at this; cases this
  have L : ∀ {y}, y ≠ x → ((x, (⟨ty, some v⟩ : Binding)) :: env).lookup y = env.lookup y := by
    intro y hy
    have : (y == x) = false := by simpa using hy
    simp only [List.lookup_cons, this]
  have Lx : ((x, (⟨ty, some v⟩ : Binding)) :: env).lookup x = some ⟨ty, some v⟩ := by simp
  have hnx : ∀ {y} {vi : VarInfo}, Γ.lookup y = some vi → y ≠ x := by
    rintro y vi hl rfl; rw [hΓ] at hl; cases hl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, h.r.posok, h.r.posList, h.r.posOwn, ?_, ?_⟩, ?_, h.agree, h.stPos, ?_, h.stΓ⟩
  · intro p hp w hw
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hw; exact hf
    · exact h.r.fits p hp w hw
  · unfold ND
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.r.nd⟩
    obtain ⟨⟨y, b⟩, hm', rfl⟩ := List.mem_map.mp hm
    have := List.lookup_isSome_of_mem' hm'
    rw [henv] at this; cases this
  · intro y b t w hb ht hw hok
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb; cases hb; cases hw; exact hhas t ht hok
    · rw [L hy] at hb; exact h.r.hasTy y b t w hb ht hw hok
  · intro y vi b hl hr hb
    rw [L (hnx hl)] at hb; exact h.r.plain y vi b hl hr hb
  · intro y vi b w hl hd hb hw
    rw [L (hnx hl)] at hb
    refine ValTy.move (h.r.posok y vi hl) (fun xs _ b' hb' => ?_) (h.r.valty y vi b w hl hd hb hw)
    have : xs ≠ x := by rintro rfl; rw [henv] at hb'; cases hb'
    rw [L this]; exact hb'
  · intro y hy
    have := h.r.inEnv y hy
    by_cases hyx : y = x
    · subst hyx; rw [Lx]; rfl
    · rw [L hyx]; exact this
  · intro y vi b w hl hb hw
    rw [L (hnx hl)] at hb; exact h.r.clo y vi b w hl hb hw
  · intro y b w hb hw
    by_cases hy : y = x
    · subst hy
      have : st.get y = .top := by unfold AState.get; rw [hst]
      rw [this]; exact .top w
    · rw [L hy] at hb; exact h.covers y b w hb hw
  · intro y b t t' a hb ht hsa
    by_cases hy : y = x
    · subst hy; rw [hst] at hsa; cases hsa
    · rw [L hy] at hb; exact h.tyEq y b t t' a hb ht hsa


theorem aligned_rt' (st : AState) {env env' : List (String × Binding)} (q : String × Binding)
    (h : env'.map Prod.fst = env.map Prod.fst) : Aligned st env st (q :: env') := by
  have hl : env'.length = env.length := by simpa using congrArg List.length h
  refine ⟨Nat.le_refl _, by simp [kept], ?_, by simp; omega, ?_⟩
  · intro y hy; simp [pushed] at hy
  · simp [kept, hl, h]

theorem block_nil {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {fl : Flow}
    {r : Option Env} (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : ablock fcP st [] = .ok fl)
    (hc : checkBlock fcC Γ [] = .ok r) :
    SPost cx.prog fcP st Γ s.env [] fl r ((ExceptT.run (execBlock cx (n + 1) [])).run s) := by
  simp only [ablock, except_pure_eq_ok] at ha
  simp only [checkBlock, except_pure_eq_ok] at hc
  subst ha; subst hc
  simp only [execBlock]
  exact ⟨st, Γ, rfl, rfl, hfh, atPoint_refl _ hs hnd⟩

theorem check_moveRet {fc : FnCx} {Γ : Env} {dst src rv : String} {rest : List Stmt} {r : Option Env}
    (h : checkBlock fc Γ (.move dst src :: .ret (.var rv) :: rest) = .ok r) :
    rest = [] ∧ rv = dst ∧ Γ.lookup dst = none ∧ ∃ vi, Γ.lookup src = some vi ∧ vi.dead = false ∧
      vi.role = .withOwner ∧ vi.ty.hasPosition = false ∧ fc.fn.result = some vi.ty ∧
      Env.lentFrom Γ src = false := by
  simp only [checkBlock] at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hr
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hd
  simp only [except_bind_eq_ok] at h
  obtain ⟨u, hfr, vi, hlv, h⟩ := h
  obtain ⟨hl, hdd⟩ := lookupVar_ok hlv
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hro
  split at h
  · exact (F _ _ _ h).elim
  rename_i hty
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hres
  refine ⟨by simpa using hr, (by simpa using hd : dst = rv).symm, fresh_ok hfr, vi, hl, hdd, (by simpa using hro : (_ ∧ _) ∧ _).1.1,
    by simpa using hty, by simpa using hres, (by simpa using hro : (_ ∧ _) ∧ _).1.2⟩


/-- The transferred owner must bind to the function result and satisfy its postcondition. -/
theorem ablock_moveRet {fc : PCx} {st : AFState} {dst src : String} {fl : Flow} {t : Ty}
    (hres : fc.fn.result = some t) (h : ablock fc st [.move dst src, .ret (.var dst)] = .ok fl) :
    ∃ a', bindTo "return" t (st.b.get src) = .ok a' ∧
      proveEnsures fc [] none st.b (some a') [] = .ok () := by
  simp only [ablock, List.isEmpty, beq_self_eq_true, Bool.true_and, ↓reduceIte, hres,
    except_bind_eq_ok, except_pure_eq_ok] at h
  obtain ⟨a', hb, _, he, _⟩ := h
  exact ⟨a', hb, he⟩

theorem block_moveRet {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {dst src rv : String} {rest : List Stmt} {fl : Flow} {r : Option Env} (hfn : fcC.fn = fcP.fn)
    (hs : SInv cx.prog st.b Γ s.env) (hnd : NDE Γ)
    (ha : ablock fcP st (.move dst src :: .ret (.var rv) :: rest) = .ok fl)
    (hc : checkBlock fcC Γ (.move dst src :: .ret (.var rv) :: rest) = .ok r) :
    SPost cx.prog fcP st Γ s.env (.move dst src :: .ret (.var rv) :: rest) fl r
      ((ExceptT.run (execBlock cx (n + 1) (.move dst src :: .ret (.var rv) :: rest))).run s) := by
  obtain ⟨rfl, rfl, hdst, vi, hsrc, hd, hrole, hty, hres, -⟩ := check_moveRet hc
  have ht : fcP.fn.result = some vi.ty := hfn ▸ hres
  obtain ⟨a', hb, hens⟩ := ablock_moveRet ht ha
  have hne : rv ≠ src := by rintro rfl; rw [hdst] at hsrc; cases hsrc
  rcases n with _ | n
  · exact trivial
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
  have quiet : ∀ (m : String) (s' : St), SPost cx.prog fcP st Γ s.env [Stmt.move rv src, Stmt.ret (Expr.var rv)] fl r
      (.error (.stuck m), s') := fun _ _ => trivial
  refine run_bind_cases (fun b s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · have := lookup_post (x := src) s s rfl
    rw [h1] at this; obtain ⟨_, m, rfl⟩ := this; exact quiet _ _
  have hl1 := lookup_post (x := src) s s rfl
  rw [h1] at hl1
  obtain ⟨hs1, hb0⟩ := hl1
  subst hs1
  cases hv : b.val with
  | none => exact trivial
  | some v =>
  simp only [bind_assoc]
  have hfv : Fits v := hs.r.fits.lookup hb0 hv
  refine run_bind_cases (fun u s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · have := declare_post (x := rv) (ty := b.ty) (v := v) s1 s1 rfl
    rw [h2] at this; obtain ⟨_, m, rfl⟩ := this; exact trivial
  have hd2 := declare_post (x := rv) (ty := b.ty) (v := v) s1 s1 rfl
  rw [h2] at hd2
  obtain ⟨hrv, he2⟩ := hd2
  refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · have := setVal_post (x := src) (o := none) s2 s2 rfl
    rw [h3] at this; exact this.elim
  have he3 := setVal_post (x := src) (o := none) s2 s2 rfl
  rw [h3] at he3
  change s3.env = _ at he3
  rcases n with _ | k
  · exact trivial
  rcases k with _ | j
  · exact trivial
  have e4 : execStmt cx (j + 1 + 1) (Stmt.ret (Expr.var rv)) >>= (fun _ => execBlock cx (j + 1 + 1) []) =
      (readVar rv >>= fun v => (throw (Signal.ret v) : M Unit)) >>= (fun _ => execBlock cx (j + 1 + 1) []) := by
    simp only [execStmt, evalExpr]
  rw [e4]
  -- the frame after the move
  have hcons : updateEnv src (fun b => { b with val := none }) ((rv, (⟨b.ty, some v⟩ : Binding)) :: s1.env) =
      (rv, ⟨b.ty, some v⟩) :: updateEnv src (fun b => { b with val := none }) s1.env := by
    simp [updateEnv, hne]
  rw [he2, hcons] at he3
  have hS4 : SInv cx.prog st.b Γ s3.env := by
    rw [he3]
    refine (hs.unsetNoPos (x := src) fun y vy hl hp => ?_).pushRt hdst ?_ hfv
      (fun t ht hok => hs.r.hasTy src b t v hb0 ht hv hok)
    · exact hs.r.posOwn y vy src vi hl hp hsrc hrole
    · rw [lookup_updateEnv, if_neg hne]; exact hrv
  have hal : Aligned st.b s1.env st.b s3.env := by
    rw [he3]; exact aligned_rt' st.b _ (by rw [updateEnv_fst])
  rw [bind_assoc]
  have hr4 := readVar_post rv s3 s3 rfl
  refine run_bind_cases (fun w s5 h5 => ?_) (fun e5 s5 h5 => ?_)
  · rw [h5] at hr4
    obtain ⟨rfl, b5, hb5, hv5⟩ := hr4
    rw [he3] at hb5
    simp at hb5
    subst hb5
    simp only [Option.some.injEq] at hv5
    subst hv5
    show SPost cx.prog fcP st Γ s1.env [Stmt.move rv src, Stmt.ret (Expr.var rv)] fl r (.error (.ret _), _)
    exact ⟨st.b, Γ, _, [], st.b.get src, a', vi.ty, ⟨hS4, hnd, Ext.refl _ Γ, hal⟩, by simp, hal.2.2.2.1,
      hal.2.2.2.2, ht, hs.covers src b v hb0 hv, hfv, hb,
      fun _ _ _ _ => ⟨[], none, [], RelDom.fholds_nil, knownRet_none, retLin_nil, .inl hens⟩,
      hs.r.clo src vi b v hsrc hb0 hv⟩
  · rw [h5] at hr4
    obtain ⟨rfl, hn⟩ := hr4
    exact spost_quiet' hn hS4.r hnd (Ext.refl _ Γ) hal.2.2.2.1 hal.2.2.2.2


/-! ## The fuel bundle -/

theorem stmtOK_zero (cx : Ctx) : StmtOK cx 0 := by
  intro _ _ _ _ s stm _ _ _ _ _ _ _ _ _ _; rw [execStmt]; trivial

theorem blockOK_zero (cx : Ctx) : BlockOK cx 0 := by
  intro _ _ _ _ s b _ _ _ _ _ _ _ _ _ _; rw [execBlock]; trivial

theorem callOK_zero (cx : Ctx) : CallOK cx 0 := by
  intro fn vs _ _ s _ _ _ _ _ _; rw [callFn]; exact ⟨rfl, trivial⟩

/-- **Statements are sound, one fuel step up.** -/
theorem stmtOK_succ {cx : Ctx} {n : Nat} (G : GlobalOK cx) (ihE : ExprOK cx n) (ihB : BlockOK cx n)
    (ihL : LoopOK cx n) (ihN : LoopNoneOK cx n) (ihW : WithOK cx n) (ihCA : CallArgsOK cx n)
    (ihC : CallOK cx n) (ihR : RelOK cx n) : StmtOK cx (n + 1) := by
  intro fcP fcC st Γ s stm fl r hP hC hfn hs hfh hnd ha hc
  have ho : OracleFits cx := G.oracle.fits
  cases stm with
  | decl x t e => exact stmt_decl ihE hP hC hs hfh hnd ha hc
  | assign x e => exact stmt_assign ihE hP hC hs hfh hnd ha hc
  | loanCall f args => exact stmt_loanCall ho ihCA ihC hP hC hs hfh hnd ha hc
  | cond c t f => exact stmt_cond ho ihE ihB hP hC hfn hs hfh hnd ha hc
  | case scr arms => exact stmt_case ihE ihB hP hC hfn hs hfh hnd ha hc
  | «while» c invs body => exact stmt_while ihL ihN hP hC hfn ho hs hfh hnd ha hc
  | exit => exact stmt_exit hs hfh hnd ha
  | next => exact stmt_next hs hfh hnd ha
  | ret e => exact stmt_ret ho ihE hP hC hfn hs hfh hnd ha hc
  | panic e => exact stmt_panic ihE hP hC hs hfh hnd ha hc
  | raise g => exact stmt_raise hs hnd ha
  | «try» body hs' => exact stmt_try ho ihB hP hC hfn hs hfh hnd ha hc
  | «with» h t e body => exact stmt_with ihR ihW ihB hP hC hfn hs hfh hnd ha hc
  | move dst src => exact (stmt_move hc).elim
  | release h => exact stmt_release ihR hC hs hnd ha hc
  | mapRelease m k => exact stmt_mapRelease ihE ihR hP hC hs hfh hnd ha (by rw [checkStmt] at hc; exact hc)
  | mapClear m => exact stmt_mapClear ihR hP hC hs hfh hnd ha (by rw [checkStmt] at hc; exact hc)
  | mapPut m k x => exact stmt_mapPut ihE ihR hP hC hs hfh hnd ha (checkStmt_mapPut_ok hc)
  | mapMerge a b f => exact stmt_mapMerge ihC ihR hP hC hs hnd ha hc
  | withMatch src x t error f => exact stmt_withMatch ihR ihB hP hC hfn hs hnd ha hc
  | mapTake x m k b => exact stmt_mapTake ihE ihR ihB hP hC hfn hs hfh hnd ha hc
  | «opaque» es as w => simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at hc
  | opaqueBlock b => simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at hc

/-- **Blocks are sound, one fuel step up.** -/
theorem blockOK_succ {cx : Ctx} {n : Nat} (ho : OracleFits cx) (ihS : StmtOK cx n) (ihB : BlockOK cx n)
    (ihL : BlockLOK cx n) : BlockOK cx (n + 1) := by
  intro fcP fcC st Γ s b fl r hP hC hfn hs hfh hnd ha hc
  rcases b with _ | ⟨stm, ss⟩
  · exact block_nil hs hfh hnd ha hc
  by_cases hm : ∃ dst src rv rest, stm = .move dst src ∧ ss = .ret (.var rv) :: rest
  · obtain ⟨dst, src, rv, rest, rfl, rfl⟩ := hm
    exact block_moveRet hfn hs hnd ha hc
  · exact block_cons ho ihS ihB ihL hP hC hfn hs hfh hnd (fun dst src rv rest h1 h2 => hm ⟨dst, src, rv, rest, h1, h2⟩) ha hc

end Core
