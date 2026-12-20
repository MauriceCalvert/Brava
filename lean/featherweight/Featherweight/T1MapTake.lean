import Featherweight.T1Cases2
import Featherweight.T1Map

/-!
# T1 for `mapTake` (HANDLE_CONTAINERS_PLAN D-B2, #713)

`mapTake x m k body` is `with x: @V = take(mutable m, k)` (R-15-WITH-30, R-17-MAP-10): a present
entry leaves the map owner `m` (`TInvN.mapSplit`) and its value's handles pass to `x`; an absent key
leaves `m` unchanged and `x` is `NONE`, holding no handle. The rest is the `with` tail (`with_tail1`).
-/

namespace Core

theorem conformed_mapVal {kt vt : Ty} {es : List (Val × Val)} (hc : Conformed (.map kt vt) (.map es))
    {kv : Val × Val} (hkv : kv ∈ es) : Conformed vt kv.2 := by
  have hst : ∀ kv : Val × Val, StPres ((fun kv => do pure ((← conform kt kv.1), (← conform vt kv.2))) kv :
      M (Val × Val)) := fun _ =>
    StPres.bind' (conform_st _ _) fun _ => StPres.bind' (conform_st _ _) fun _ => StPres.pure' _
  have hm : ∀ s, (ExceptT.run (es.mapM (fun kv => do pure ((← conform kt kv.1), (← conform vt kv.2))))).run s
      = (.ok es, s) := fun s => by
    have h1 := hc s
    simp only [conform] at h1
    exact run_ok_map_inv (g := Val.map) (fun _ e => by cases e; rfl) (StPres.mapM' hst _) h1
  have hel := mapM_conformed_inv hst hm kv hkv
  obtain ⟨k1, k2⟩ := kv
  intro s
  have h := hel s
  have e1 := conform_st kt k1 s
  have e2 := conform_st vt k2 s
  simp only [ExceptT.run_bind, StateT.run_bind] at h ⊢
  revert h e1 e2
  rcases (ExceptT.run (conform kt k1)).run s with ⟨r1, s1⟩
  intro h e1 e2
  simp only at e1; subst e1
  cases r1 with
  | error er =>
      have := congrArg (fun q : Except Signal (Val × Val) × St => match q.1 with | .ok _ => true | .error _ => false) h
      simp [StateT.run, bind, StateT.bind, pure, StateT.pure, ExceptT.bind, ExceptT.mk, ExceptT.bindCont] at this
  | ok a =>
      revert h e2
      cases hc2 : (ExceptT.run (conform vt k2)).run s1 with
      | mk r2 s2 =>
        intro e2 h
        simp only at e2; subst e2
        cases r2 with
        | error er =>
            simp_all [StateT.run, bind, StateT.bind, pure, StateT.pure, ExceptT.bind, ExceptT.mk, ExceptT.bindCont]
            have := congrArg (fun q : Except Signal (Val × Val) × St => match q.1 with | .ok _ => true | .error _ => false) h
            simp at this
        | ok b =>
            simp_all [StateT.run, bind, StateT.bind, pure, StateT.pure, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
              ExceptT.pure, ExceptT.run]
            have := congrArg (fun q : Except Signal (Val × Val) × St => match q.1 with | .ok p => p.2 | .error _ => k2) h
            simp only at this
            rw [this]

theorem flat_mapTake {x m : String} {k : Expr} {b : List Stmt} (h : s' ∈ flattenBlock b) :
    s' ∈ flattenBlock [.mapTake x m k b] := by simp [flattenBlock, Stmt.flatten, h]

/-- The binding facts when a map operation transfers a value into a fresh owner. -/
theorem mapTake_push {p : Program} {Γ : Env} {s : St} {L0 L : List HandleId} {x : String} {t : Ty} {v : Val}
    (h : TInvN p Γ s L0) (hx : Γ.lookup x = none) (hxr : x ≠ "result") (hwt : WT p t v)
    (hcf : Conformed t v) (hhh : t.hasHandle = true) (hnp : t.hasPosition = false)
    (hown : s.live.Perm (v.handles ++ ownedOf Γ s.env ++ L))
    (houtΓ : ∀ y w c u, Γ.lookup y = some w → w.role ≠ .withOwner → (∀ src, w.role ≠ .borrower src) →
      (w.dead = false ∨ w.role ≠ .readOnly) → s.env.lookup y = some c → c.val = some u → ∀ i ∈ u.handles, i ∈ L)
    (hborΓ : ∀ y w src c u, Γ.lookup y = some w → w.role = .borrower src → w.dead = false →
      s.env.lookup y = some c → c.val = some u → BorrowOK Γ s.env L y src u) :
    TInvN p ((x, ⟨t, .withOwner, false⟩) :: Γ) { s with env := (x, ⟨some t, some v⟩) :: s.env } L := by
  let vh : VarInfo := ⟨t, .withOwner, false⟩
  have hBh : BindOK p ((x, ⟨some t, some v⟩) :: s.env) vh ⟨some t, some v⟩ := by
    refine ⟨fun _ w hw => ?_, fun _ => rfl, fun _ w hw => ?_, fun _ => rfl, fun hr => ?_, fun _ => ?_,
      fun _ w hw => by cases hw; exact hcf⟩
    · cases hw; exact hwt
    · cases hw; exact .free hnp
    · rcases hr with hr | hr <;> cases hr
    · simp [vh]
  have hWh : WFVar ((x, vh) :: Γ) vh := by
    refine ⟨positionOk_sub hnp, fun xs hxs => ?_, fun hr => ?_, fun _ => ⟨hhh, hnp⟩, fun xs _ hxs => ?_⟩
    · rw [positionList_none hnp] at hxs; cases hxs
    · cases hr
    · rw [positionList_none hnp] at hxs; cases hxs
  refine h.push' hx hxr rfl hBh hWh ?_ (fun hr _ => absurd rfl hr) houtΓ hborΓ h.ownInv
  rw [ownedOf_push hx]
  simp only [vh, ownerItem, ↓reduceIte, List.lookup_cons, beq_self_eq_true]
  exact hown

/-- **T1 for `mapTake x m k body`** (R-17-MAP-10, R-15-WITH-30): evaluate the key; a present entry
leaves `m` and its value's handles pass to the owner `x : @V`; an absent key leaves `m` unchanged and
`x` is `NONE`; then the body runs and `x` is released on every exit, as a `with` binding. -/
theorem stmt1_mapTake {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId}
    {x m : String} {k : Expr} {body : List Stmt} {vt : Ty} {rb : Option Env} (ihE : ExprOK1 cx n)
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ)
    (hh : checkMapTakeHead fc Γ x m k = .ok vt)
    (hrb : checkBlock fc ((x, ⟨.opt vt, .withOwner, false⟩) :: Γ) body = .ok rb) :
    TPost cx.prog fc Γ L [.mapTake x m k body] (rb.map (restrict Γ))
      ((ExceptT.run (execStmt cx (n + 1) (.mapTake x m k body))).run s) := by
  obtain ⟨vi, kt, hx, hxr, hl, hd, hty, hlent, hr, hrel, hkt, hhh, hrelO, hnp, hk⟩ := checkMapTakeHead_ok hh
  rw [hP] at hrel hrelO
  have hKb : KSub body (Kof [.mapTake x m k body]) := KSub.of_flat (fun _ h => flat_mapTake h) (KSub.self _)
  rw [execStmt]
  have hE := ihE fc Γ s k kt false hP hs.einv (.inr hk)
  refine run_bind_cases (fun kv s1 h1 => ?_) (fun err s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact tpost_expr_err hs h1 hE
  rw [h1] at hE
  obtain ⟨_, _, _, hl1⟩ := hE
  have he1 := env_expr h1
  have hs1 : TInvN cx.prog Γ s1 L := hs.step he1 hl1 (step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hl1).own
  obtain ⟨b, hb⟩ := hs1.inEnv hl
  have hB := hs1.bind m vi b hl hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hwt := hB.wt (.inl hd) v hv
  have hcfm := hB.conf hr v hv
  have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hr]; decide))
  rw [hty] at hwt hcfm hbt
  obtain ⟨es, rfl, hwk, hwv⟩ := WT.map_inv hwt
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s2 ⟨h2, e2⟩ => ?_
  subst s2; subst b'
  simp only [hv, hbt]
  cases hre : removeEntry kv es with
  | none =>
      dsimp only
      refine with_tail1 ihR hrelO ihB hP hKb (Ext.refl _ Γ) (fun _ h => h) hres hs1.nd hx hs1 ?_ hrb
      refine mapTake_push hs1 hx hxr (.none _) (fun _ => by rw [conform]; rfl) hhh hnp ?_ hs1.outer hs1.borrow
      simpa [Val.handles] using hs1.own
  | some pr =>
      obtain ⟨w, rest⟩ := pr
      dsimp only
      obtain ⟨⟨kv0, hkv0, hw0⟩, _⟩ := removeEntry_spec hre
      refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s3 h3 => ?_
      subst h3
      have hs2 := hs1.mapSplit (s' := { s1 with env := updateEnv m (fun b => { b with val := some (.map rest) }) s1.env })
        hl hr hty hkt hlent hb hv hre rfl rfl hs1.ownInv
      have hsx : ∀ {y vs}, Γ.lookup y = some vs → vs.role ≠ .withOwner → y ≠ m := fun hy hro e => by
        subst e; rw [hl] at hy; cases hy; exact hro hr
      refine with_tail1 ihR hrelO ihB hP hKb (Ext.refl _ Γ) (fun _ h => h) hres hs1.nd hx hs2 ?_ hrb
      refine mapTake_push hs2 hx hxr (.some (hw0 ▸ hwv kv0 hkv0)) ?_ hhh hnp ?_ ?_ ?_
      · intro s0
        rw [conform]
        show (ExceptT.run (Val.some <$> conform vt w)).run s0 = _
        rw [← hw0, run_map_eq', conformed_mapVal hcfm hkv0 s0]
      · refine hs2.own.trans ?_
        simp only [Val.handles]
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right L
      · intro y vi0 c' u hy hro hno hd' hc' hu i hi
        rw [lookup_update_ne (hsx hy hro)] at hc'
        exact hs1.outer y vi0 c' u hy hro hno hd' hc' hu i hi
      · intro y vi0 src c' u hy hro hd' hc' hu
        have hym : y ≠ m := by
          intro e; subst e; rw [hl] at hy; cases hy; rw [hr] at hro; cases hro
        rw [lookup_update_ne hym] at hc'
        have hsrc : src ≠ m := by
          intro e; subst e
          rw [Env.lentFrom_dead hlent hy hro] at hd'; cases hd'
        exact (hs1.borrow y vi0 src c' u hy hro hd' hc' hu).mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
          (fun _ _ _ => by rw [lookup_update_ne hsrc]) fun _ h => h

theorem TPost.ofSub {p : Program} {fc : FnCx} {Γ Γm : Env} {L : List HandleId} {b : List Stmt}
    {r : Option Env} {q : Except Signal Unit × St} (h : TPost p fc Γm L b r q)
    (he : Ext (Kof b) Γ Γm) (hn : ∀ x, Γ.lookup x = none → Γm.lookup x = none) :
    TPost p fc Γ L b r q := by
  obtain ⟨q, s⟩ := q
  cases q with
  | ok _ =>
      obtain ⟨g, hg, hp⟩ := h
      exact ⟨g, hg, hp.ofSub he hn⟩
  | error e =>
      cases e with
      | next | exit =>
          obtain ⟨hd, g, hl, hp⟩ := h
          exact ⟨hd, g, hl, hp.ofSub he hn⟩
      | panic _ =>
          obtain ⟨g, hp⟩ := h
          exact ⟨g, hp.ofSub he hn⟩
      | ret _ => exact RetP.ofSub h he hn
      | fatal | fuel | stuck _ => exact h

/-- A handle-free, position-free error can be scoped read-only. -/
theorem TInvN.pushWithError {p : Program} {Γ : Env} {s : St} {L : List HandleId}
    {name : String} {t : Ty} {w : Val} (hs : TInvN p Γ s L) (hn : Γ.lookup name = none)
    (hnr : name ≠ "result") (hh : t.hasHandle = false) (hp : t.hasPosition = false)
    (hw : WT p t w) :
    TInvN p ((name, ⟨t, .readOnly, false⟩) :: Γ)
      { s with env := (name, ⟨none, some w⟩) :: s.env } L := by
  refine hs.push hn hnr rfl ?_ ?_ ?_ ?_ hs.ownInv
  · refine ⟨fun _ v hv => by cases hv; exact hw, fun _ => rfl,
      fun _ v hv => by cases hv; exact .free hp,
      (fun h => by simp [VarInfo.typedB, Role.typedRole] at h), fun _ => rfl,
      (fun h => by cases h), (fun h => by cases h)⟩
  · refine ⟨positionOk_sub hp, fun xs hx => ?_, (fun h => by cases h),
      (fun h => by cases h), fun xs _ hx => ?_⟩
    all_goals rw [positionList_none hp] at hx; cases hx
  · rw [ownedOf_push hn]
    simpa [ownerItem] using hs.own
  · intro _ _ v hv h hm
    cases hv
    rw [WT.handles_nil hw hh] at hm
    cases hm

/-- T1 for a consuming match. Transfer the handles from the wrapper to the fresh success
owner, or confirm that a failure leaves no handles before running its read-only scope. -/
theorem stmt1_withMatch {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId}
    {src x : String} {success failure : List Stmt} {error : Option String} {r : Option Env}
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ)
    (hc : checkStmt fc Γ (.withMatch src x success error failure) = .ok r) :
    TPost cx.prog fc Γ L [.withMatch src x success error failure] r
      ((ExceptT.run (execStmt cx (n + 1) (.withMatch src x success error failure))).run s) := by
  obtain ⟨a, et, rs, rf, hh, hcs, hcf, hj⟩ := checkWithMatch_ok hc
  obtain ⟨vi, hl, hd, hr, hlent, hxf, hty, hah, hrel, hpos, he⟩ := checkWithMatchHead_ok hh
  rw [hP] at hrel
  let S := Stmt.withMatch src x success error failure
  let Γm := markDead Γ [src]
  have markSrc : Γm = Γ.modify src (fun vi => { vi with dead := true }) := by
    simpa [Γm, markDead_nil] using (markDead_modify Γ [] src).symm
  have hm : Ext (Kof [S]) Γ Γm := ext_markOwners (Ext.refl _ Γ) hs.nd fun y hy => by
    simp only [List.mem_singleton] at hy; subst y
    exact ⟨⟨vi, hl, hr⟩, by simp [Kof, S, ownersTouched, flattenBlock, Stmt.flatten]⟩
  have hn : NDE Γm := hs.nd.markDead [src]
  obtain ⟨hxx, hxr⟩ := fresh_ok1 hxf
  have hx := markDead_lookup_none (L := [src]) hxx
  have hKs : KSub success (Kof [S]) := KSub.of_flat
    (fun _ h => by simp [S, flattenBlock, Stmt.flatten, h]) (KSub.self _)
  have hKf : KSub failure (Kof [S]) := KSub.of_flat
    (fun _ h => by simp [S, flattenBlock, Stmt.flatten, h]) (KSub.self _)
  have hrS : ∀ g, rs.map (restrict Γm) = some g → All2 (RV (Kof [S])) Γm g := by
    intro g hg
    cases rs with
    | none => cases hg
    | some e =>
      cases hg
      exact ext_restrict (checkBlock_ext hKs (hn.cons_fresh hx) hcs).1.uncons
  have hfe : Ext (Kof [S]) Γm (withMatchErrorEnv Γm error et) ∧
      NDE (withMatchErrorEnv Γm error et) ∧ NoOwnerPushed Γm (withMatchErrorEnv Γm error et) := by
    cases error <;> cases et <;> simp only [withMatchErrorEnv]
    · exact ⟨Ext.refl _ _, hn, NoOwnerPushed.refl _⟩
    · cases he
    · cases he
    · exact ⟨Ext.cons _ (Ext.refl _ _), hn.cons_fresh (markDead_lookup_none (fresh_ok he.1)),
        fun y vy hy hl => by
          simp only [List.lookup_cons] at hy
          split at hy
          · cases hy; intro hne; cases hne
          · rw [hy] at hl; cases hl⟩
  have hrF : ∀ g, rf.map (restrict Γm) = some g → All2 (RV (Kof [S])) Γm g := by
    intro g hg
    cases rf with
    | none => cases hg
    | some e =>
      cases hg
      exact ext_restrict (hfe.1.trans (checkBlock_ext hKf hfe.2.1 hcf).1)
  have hExt : ∀ Γj, r = some Γj → Ext (Kof [S]) Γ Γj := fun Γj h =>
    (check_ext (KSub.self _) hs.nd (h ▸ hc)).1
  have joinPost : ∀ ro,
      (∀ g, ro = some g → ∃ gj, r = some gj ∧ All2 WRel g gj) →
      ∀ q, TPost cx.prog fc Γ L [S] ro q → TPost cx.prog fc Γ L [S] r q := by
    intro ro hjp q hq
    obtain ⟨q, st⟩ := q
    cases q with
    | error e => exact tpost_err_any hq
    | ok _ =>
      obtain ⟨g, hg, hp⟩ := hq
      obtain ⟨gj, rfl, hw⟩ := hjp g hg
      exact ⟨gj, rfl, atP_weaken hp hw (hExt gj rfl)⟩
  rw [execStmt]
  obtain ⟨b, hb⟩ := hs.inEnv hl
  have hB := hs.bind src vi b hl hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hw := hB.wt (.inl hd) v hv
  have hct := hB.conf hr v hv
  have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hr]; decide))
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s0 ⟨h0, e0⟩ => ?_
  subst s0; subst b'
  simp only [hbt, hv]
  rcases splitOwner_typed hty hw with ⟨w, hsplit, hw'⟩ | hf
  · simp only [hsplit]
    let sm := { s with env := updateEnv src (fun b => { b with val := none }) s.env }
    have hsm : TInvN cx.prog Γm sm (v.handles ++ L) := by
      rw [markSrc]
      exact hs.moveOut hl hr hlent hb hv rfl rfl hs.ownInv
    have hvw := splitOwner_handles hsplit
    have hown : sm.live.Perm (w.handles ++ ownedOf Γm sm.env ++ L) := by
      refine hsm.own.trans ?_
      rw [hvw, ← List.append_assoc]
      exact List.perm_append_comm.append_right L
    have hsrc : Γm.lookup src = some { vi with dead := true } := by
      simp [Γm, lookup_markDead, hl]
    have noSrc : ∀ {y w}, Γm.lookup y = some w → w.role ≠ .withOwner → y ≠ src := by
      intro y w hy hno heq
      subst heq; rw [hsrc] at hy; cases hy
      exact hno hr
    have unchanged : ∀ {y w}, Γm.lookup y = some w → y ≠ src → Γ.lookup y = some w := by
      intro y w hy hne
      simpa [Γm, lookup_markDead, hne] using hy
    have hpush := mapTake_push hsm hx hxr hw' (splitOwner_conformed hct hsplit) hah hpos hown
      (fun y w c u hy hno hnb hd hc hu i hi => by
        have hne := noSrc hy hno
        exact hs.outer y w c u (unchanged hy hne) hno hnb hd (by simpa [sm, lookup_update_ne hne] using hc) hu i hi)
      (fun y w source c u hy hro hd hc hu => by
        have hne := noSrc hy (by rw [hro]; intro he; cases he)
        have hy' := unchanged hy hne
        have hfrom : source ≠ src := by
          intro heq; subst heq; rw [Env.lentFrom_dead hlent hy' hro] at hd; cases hd
        refine (hs.borrow y w source c u hy' hro hd (by simpa [sm, lookup_update_ne hne] using hc) hu).mono
          ?_ (fun v0 hv0 hr0 => ⟨v0, by simp [Γm, lookup_markDead, hfrom, hv0], hr0⟩)
          (fun _ _ _ => by simp [sm, lookup_update_ne hfrom]) (fun _ h => h)
        unfold Γm markDead
        rw [List.map_map]
        exact List.map_congr_left fun q _ => by simp only [Function.comp_apply]; split <;> rfl)
    have ht := with_tail1 ihR hrel ihB hP hKs hm (fun _ h => markDead_lookup_none h)
      hres hn hx hsm hpush hcs
    refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.conseq ht (fun _ h => h) ?_ ?_
    · intro u st ht
      exact joinPost _ (fun g hg => join_left_wrel (hg ▸ hj) (hrS g hg) hrF) _ ht
    · intro e st ht
      exact tpost_err_any ht
  · -- The failure payload has no handles, and no owner is introduced by its branch.
    let sm := { s with env := updateEnv src (fun b => { b with val := none }) s.env }
    have failureTail : ∀ st' t',
        TInvN cx.prog Γm sm L → TInvN cx.prog (withMatchErrorEnv Γm error et) st' L →
        (ExceptT.run (execBlock cx n failure)).run st' = t' →
        TPost cx.prog fc Γ L [S] r (t'.1, { t'.2 with env := kept sm.env t'.2.env }) := by
      intro st' t' hm0 hT hrun
      obtain ⟨q, st⟩ := t'
      have hrm := hres.ext hm hn
      have hb := ihB fc _ st' L failure rf hP hT (hrm.ext hfe.1 hfe.2.1) hcf
      rw [hrun] at hb
      have hsc := tpost_scope hm0 hrm hfe.1 hfe.2.2 hKf hb
      -- The outer scope has the same binding names as the moved scope.
      cases q with
      | ok _ =>
        obtain ⟨g, hg, hgP⟩ := hsc
        obtain ⟨j, rfl, hw⟩ := join_right_wrel (hg ▸ hj) hrS (hrF g hg)
        exact ⟨j, rfl, atP_weaken (hgP.ofSub hm (fun _ h => markDead_lookup_none h)) hw (hExt j rfl)⟩
      | error e => exact tpost_err_any (hsc.ofSub hm (fun _ h => markDead_lookup_none h))
    rcases hf with ⟨rfl, hsp⟩ | ⟨e, w, rfl, hsp, hw'⟩
    · cases error with
      | some _ => cases he
      | none =>
        simp only [hsp]
        have hsm : TInvN cx.prog Γm sm L := by
          have := hs.moveOut (s' := sm) hl hr hlent hb hv rfl rfl hs.ownInv
          have he0 := splitOwner_handles hsp
          rw [he0] at this
          simpa [markSrc] using this
        refine Hoare.bind' setVal_eq.anyE fun _ => ?_
        intro st hst
        subst st
        apply post_tpost
        rw [withScope_run]
        generalize hrw : (ExceptT.run (execBlock cx n failure)).run sm = q
        obtain ⟨q, st⟩ := q
        exact failureTail sm (q, st) hsm hsm hrw
    · cases error with
      | none => cases he
      | some name =>
        simp only [hsp]
        have hsm : TInvN cx.prog Γm sm L := by
          have := hs.moveOut (s' := sm) hl hr hlent hb hv rfl rfl hs.ownInv
          have he0 := splitOwner_handles hsp
          have hvh : v.handles = [] := he0.trans (WT.handles_nil hw' he.2.1)
          rw [hvh] at this
          simpa [markSrc] using this
        obtain ⟨hfr, hnr⟩ := fresh_ok1 he.1
        have hname := markDead_lookup_none (L := [src]) hfr
        have hpush := hsm.pushWithError hname hnr he.2.1 he.2.2 hw'
        refine Hoare.bind' setVal_eq.anyE fun _ => ?_
        intro st hst
        subst st
        apply post_tpost
        rw [withScope_run]
        rw [run_bind_eq']
        have hd : (ExceptT.run (declare name none w)).run sm =
            (.ok (), { sm with env := (name, ⟨none, some w⟩) :: sm.env }) :=
          tpost_of_hoare (P := fun q => q =
            ((.ok () : Except Signal Unit), { sm with env := (name, ⟨none, some w⟩) :: sm.env }))
            (Hoare.conseq (declare_fresh (ty := none) (v := w) (hsm.envNone hname))
              (fun _ h => h) (fun _ _ h => by subst h; rfl) (fun _ _ h => h.elim))
        rw [hd]
        dsimp only
        generalize hrw : (ExceptT.run (execBlock cx n failure)).run
          { sm with env := (name, ⟨none, some w⟩) :: sm.env } = q
        obtain ⟨q, st⟩ := q
        exact failureTail _ (q, st) hsm hpush hrw

end Core
