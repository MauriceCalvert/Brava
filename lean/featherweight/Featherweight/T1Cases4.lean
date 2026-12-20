/-
Featherweight Brava — T1 and T2, statement by statement: `case`, statement calls; all statements.
-/
import Featherweight.T1Cases3
import Featherweight.T1Loan

namespace Core

open Core.Proof

/-! ## `case` -/

/-- A `case` binder: of the member's (or the option's) type, valid for its positions, and
handle-free when the scrutinee is. -/
theorem binder1 {p : Program} {env : List (String × Binding)} {T : Ty} {pat : Pat} {v pv : Val} {x : String}
    (hw : WT p T v) (hv : ValTy env T v)
    (hm : matchPat pat v = some (some (x, pv))) {pb : Option (String × Ty)} (hpb : patBinder T pat = .ok pb) :
    ∃ t', pb = some (x, t') ∧ WT p t' pv ∧ ValTy env t' pv := by
  cases pat with
  | tag tag y =>
      cases v with
      | tagged tag' w =>
          simp only [matchPat] at hm
          split at hm
          · rename_i heq
            have heq : tag = tag' := by simpa using heq
            subst heq
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            cases T with
            | union nm mems =>
                simp only [patBinder] at hpb
                split at hpb
                · rename_i t' ht'
                  simp only [except_pure_eq_ok] at hpb; subst hpb
                  refine ⟨t', rfl, ?_, hv.union_inv t' ht'⟩
                  cases hw with
                  | union hl hw' => rw [ht'] at hl; cases hl; exact hw'
                · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpb
            | named n g =>
                -- a recursive group's union member (#993): its definition's member
                obtain ⟨nm, mems, hu⟩ := patBinder_named_ok hpb
                rw [patBinder_named hu] at hpb
                simp only [patBinder] at hpb
                split at hpb
                · rename_i t' ht'
                  simp only [except_pure_eq_ok] at hpb; subst hpb
                  refine ⟨t', rfl, ?_, (hv.named_inv hu).union_inv t' ht'⟩
                  cases hw.named_to_union hu with
                  | union hl hw' => rw [ht'] at hl; cases hl; exact hw'
                · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpb
            | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at hpb
          · cases hm
      | _ => simp [matchPat] at hm
  | some y =>
      cases v with
      | some w =>
          simp only [matchPat, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          cases T with
          | opt t' =>
              simp only [patBinder, except_pure_eq_ok] at hpb; subst hpb
              refine ⟨t', rfl, ?_, hv.opt_inv⟩
              cases hw with
              | some hw' => exact hw'
          | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at hpb
      | _ => simp [matchPat] at hm
  | none => cases v <;> simp [matchPat] at hm
  | lit e o =>
      cases v with
      | lit e' o' => simp only [matchPat] at hm; split at hm <;> simp at hm
      | _ => simp [matchPat] at hm
  | other => simp [matchPat] at hm

/-- A pattern's binder holds handles of the scrutinee only. -/
theorem matchPat_handles {pat : Pat} {v pv : Val} {x : String} (hm : matchPat pat v = some (some (x, pv))) :
    ∀ i ∈ pv.handles, i ∈ v.handles := by
  intro i hi
  cases pat with
  | tag tag y =>
      cases v with
      | tagged tag' w =>
          simp only [matchPat] at hm
          split at hm
          · simp only [Option.some.injEq, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            simpa [Val.handles] using hi
          · cases hm
      | _ => simp [matchPat] at hm
  | some y =>
      cases v with
      | some w =>
          simp only [matchPat, Option.some.injEq, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          simpa [Val.handles] using hi
      | _ => simp [matchPat] at hm
  | none => cases v <;> simp [matchPat] at hm
  | lit e o =>
      cases v with
      | lit e' o' => simp only [matchPat] at hm; split at hm <;> simp at hm
      | _ => simp [matchPat] at hm
  | other => simp [matchPat] at hm

/-- **A checked `case` is exhaustive**: some arm matches a value of the scrutinee's type. -/
theorem covers_match {p : Program} {T : Ty} {arms : List (Pat × List Stmt)} {v : Val} {u : Unit}
    (hc : covers T (arms.map (·.1)) = .ok u) (hpb : ∀ q ∈ arms, ∃ pb, patBinder T q.1 = .ok pb)
    (hw : WT p T v) : ∃ q ∈ arms, (matchPat q.1 v).isSome := by
  cases T with
  | union nm mems =>
      simp only [covers] at hc
      split at hc
      · rename_i hok
        simp only [List.all_eq_true] at hok
        cases hw with
        | union hl hw' =>
          have hq := hok _ (List.lookup_mem' hl)
          simp only [List.any_map, List.any_eq_true] at hq
          obtain ⟨q, hq, hm⟩ := hq
          refine ⟨q, hq, ?_⟩
          obtain ⟨pat, b⟩ := q
          cases pat with
          | tag t' y =>
              simp only [Function.comp_apply, beq_iff_eq] at hm
              subst hm; simp [matchPat]
          | _ => simp at hm
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at hc
  | named n g =>
      -- a recursive group's union member (#993): its definition's members
      obtain ⟨nm, mems, hu⟩ := covers_named_ok hc
      rw [covers_named hu] at hc
      simp only [covers] at hc
      split at hc
      · rename_i hok
        simp only [List.all_eq_true] at hok
        cases hw.named_to_union hu with
        | union hl hw' =>
          have hq := hok _ (List.lookup_mem' hl)
          simp only [List.any_map, List.any_eq_true] at hq
          obtain ⟨q, hq, hm⟩ := hq
          refine ⟨q, hq, ?_⟩
          obtain ⟨pat, b⟩ := q
          cases pat with
          | tag t' y =>
              simp only [Function.comp_apply, beq_iff_eq] at hm
              subst hm; simp [matchPat]
          | _ => simp at hm
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at hc
  | opt t =>
      simp only [covers] at hc
      split at hc
      · rename_i hok
        simp only [Bool.and_eq_true, List.any_map, List.any_eq_true] at hok
        obtain ⟨⟨q1, hq1, hm1⟩, ⟨q2, hq2, hm2⟩⟩ := hok
        rcases hw.opt_inv with rfl | ⟨w, rfl, _⟩
        · refine ⟨q1, hq1, ?_⟩
          obtain ⟨pat, b⟩ := q1
          cases pat <;> simp [matchPat] at hm1 ⊢
        · refine ⟨q2, hq2, ?_⟩
          obtain ⟨pat, b⟩ := q2
          cases pat <;> simp [matchPat] at hm2 ⊢
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at hc
  | enum nm lits =>
      simp only [covers] at hc
      split at hc
      · rename_i hok
        cases hw with
        | enum ho =>
          simp only [List.all_eq_true, List.mem_range] at hok
          have hq := hok _ ho
          simp only [List.any_map, List.any_eq_true] at hq
          obtain ⟨q, hq, hm⟩ := hq
          refine ⟨q, hq, ?_⟩
          obtain ⟨pat, b⟩ := q
          cases pat with
          | lit e o' =>
              simp only [Function.comp_apply, beq_iff_eq] at hm
              subst hm
              obtain ⟨pb, hpbq⟩ := hpb _ hq
              simp only [patBinder] at hpbq
              split at hpbq
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, _⟩ := hcond
                simp [matchPat]
              · simp [fail, throw, throwThe, MonadExceptOf.throw] at hpbq
          | _ => simp at hm
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at hc
  | _ => simp [covers, fail, throw, throwThe, MonadExceptOf.throw] at hc

section case_
variable {cx : Ctx} {n : Nat}

theorem stmt1_case {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {scr : Expr}
    {arms : List (Pat × List Stmt)} {r : Option Env} (ihE : ExprOK1 cx n) (ihB : BlockOK1 cx n)
    (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ)
    (hc : checkStmt fc Γ (.case scr arms) = .ok r) :
    TPost cx.prog fc Γ L [.case scr arms] r ((ExceptT.run (execStmt cx (n + 1) (.case scr arms))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨T, hT0, _, hcov, rs, hrs, hj⟩ := hc
  obtain ⟨hT, hnhT0⟩ := caseScrut_ok hT0
  have hext_all : ∀ Γj, r = some Γj → Ext (Kof [.case scr arms]) Γ Γj := fun Γj hr =>
    (check_ext (KSub.self _) hs.nd (hr ▸ hc0)).1
  have hKarm : ∀ p b, (p, b) ∈ arms → KSub b (Kof [.case scr arms]) := fun p b hm =>
    KSub.of_flat (fun _ h => flat_arm hm h) (KSub.self _)
  have harmsExt := check_ext_all.2.2.2 fc Γ T _ arms (Kof [.case scr arms]) hKarm hs.nd rs hrs
  have hrs' : ∀ r' ∈ rs.map (·.map (restrict Γ)), ∀ g, r' = some g → All2 (RV (Kof [.case scr arms])) Γ g := by
    intro r' hr' g hg
    obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hg
    exact ext_restrict (harmsExt r1 hr1 g1 hg1).1
  have hpbAll : ∀ q ∈ arms, ∃ pb, patBinder T q.1 = .ok pb := fun q hq => by
    obtain ⟨_, _, pb, hpb, _⟩ := checkArms_mem hrs hq
    exact ⟨pb, hpb⟩
  have : execStmt cx (n + 1) (.case scr arms) = (do
      let v ← evalExpr cx n scr
      match arms.findSome? (fun (p, body) => (matchPat p v).map (·, body)) with
      | some (bound, body) => withScope do
          if let some (x, pv) := bound then declare x none pv
          execBlock cx n body
      | none => stuck "case is not exhaustive") := by rw [execStmt]; rfl
  rw [this]
  apply tpost_of_hoare
  refine stmt_expr_bind ihE hP hs (.inl hT) (fun q s' hT' => ⟨Γ, (AtP.refl hT').toP⟩)
    fun v s2 hw hvt _ hT2 he2 hev => ?_
  intro s3 e3
  subst s3
  apply post_tpost
  split
  rotate_left
  · -- no arm matches: impossible, the case is exhaustive
    rename_i hnone
    exfalso
    obtain ⟨q, hq, hm⟩ := covers_match hcov hpbAll hw
    have := List.findSome?_eq_none_iff.mp hnone q hq
    obtain ⟨pat, b⟩ := q
    simp only [Option.map_eq_none_iff] at this
    rw [this] at hm; cases hm
  rename_i bound body hfind
  obtain ⟨⟨pat, b⟩, hpm, hpb⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hpb
  obtain ⟨bnd, hmatch, rfl, rfl⟩ := hpb
  obtain ⟨r0, hr0, pb, hpbT, hcases⟩ := checkArms_mem hrs hpm
  rw [withScope_run]
  -- the matched arm's block, run in its scope, seen by the `case`
  have finish : ∀ (Γa : Env) (s2' : St), TInvN cx.prog Γa s2' L → ResIn fc Γa → Ext (Kof [.case scr arms]) Γ Γa →
      NoOwnerPushed Γ Γa → checkBlock fc Γa b = .ok r0 →
      TPost cx.prog fc Γ L [.case scr arms] r
        (match (ExceptT.run (execBlock cx n b)).run s2' with
          | (q, s4) => (q, { s4 with env := kept s2.env s4.env })) := by
    intro Γa s2' hTa hresa hΓa hnoa hcb
    have hB := ihB fc Γa s2' L b r0 hP hTa hresa hcb
    generalize (ExceptT.run (execBlock cx n b)).run s2' = q at hB ⊢
    obtain ⟨q, s4⟩ := q
    have hsc := tpost_scope hT2 hres hΓa hnoa (hKarm pat b hpm) hB
    cases q with
    | error e => exact tpost_err_any hsc
    | ok u =>
        obtain ⟨Γ', hr', ha⟩ := hsc
        obtain ⟨Γj, hrj, hw'⟩ := foldl_join_wrel (g0 := Γ') _ none r (fun _ h => by cases h) hrs' hj
          (.inr (by rw [← hr']; exact List.mem_map_of_mem hr0))
        exact ⟨Γj, hrj, atP_weaken ha hw' (hext_all Γj hrj)⟩
  cases bnd with
  | none =>
      have hpb0 := (matchPat_none (t := T) (T := T) (va := .top) hmatch).2 pb hpbT
      have hcb : checkBlock fc Γ b = .ok r0 := by
        rcases hcases with ⟨_, h⟩ | ⟨_, _, _, _, h, _⟩
        · exact h
        · rw [hpb0] at h; cases h
      show TPost _ _ _ _ _ _ (match (ExceptT.run (do pure (); execBlock cx n b)).run s2 with
        | (q, s4) => (q, { s4 with env := kept s2.env s4.env }))
      exact finish Γ s2 hT2 hres (Ext.refl _ Γ) (NoOwnerPushed.refl Γ) hcb
  | some xp =>
      obtain ⟨x, pv⟩ := xp
      obtain ⟨t', hpbe, hwp, hvp⟩ := binder1 hw hvt hmatch hpbT
      have hpvh := matchPat_handles hmatch
      obtain ⟨x', t'', u1, u2, hpb2, hfr, hpt, hbro, hcb⟩ : ∃ x' t'' u1 u2, pb = some (x', t'') ∧ fresh Γ x' = .ok u1 ∧
          checkPositionTy Γ s!"case binder {x'}" t'' = .ok u2 ∧
          (∀ src, caseRole (caseBorrow Γ scr) = .borrower src → t''.isIter = false) ∧
          checkBlock fc ((x', ⟨t'', caseRole (caseBorrow Γ scr), false⟩) :: Γ) b = .ok r0 := by
        rcases hcases with ⟨h1, _⟩ | h
        · rw [hpbe] at h1; cases h1
        · exact h
      rw [hpbe] at hpb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hpb2
      obtain ⟨rfl, rfl⟩ := hpb2
      obtain ⟨hxΓ, hxr⟩ := fresh_ok1 hfr
      obtain ⟨hok', hpl'⟩ := checkPositionTy_ok hpt
      have hxe := hT2.envNone hxΓ
      have hdecl : (ExceptT.run (declare x none pv)).run s2 = (.ok (), { s2 with env := (x, ⟨none, some pv⟩) :: s2.env }) :=
        tpost_of_hoare (P := fun q => q = ((.ok () : Except Signal Unit), { s2 with env := (x, ⟨none, some pv⟩) :: s2.env }))
          (Hoare.conseq (declare_fresh (ty := none) (v := pv) hxe) (fun _ h => h)
            (fun a s' h => by subst h; rfl) (fun _ _ h => h.elim))
      show TPost _ _ _ _ _ _ (match (ExceptT.run (do declare x none pv; execBlock cx n b)).run s2 with
        | (q, s4) => (q, { s4 with env := kept s2.env s4.env }))
      refine run_bind_cases (P := fun q => TPost cx.prog fc Γ L [.case scr arms] r
        (q.1, { q.2 with env := kept s2.env q.2.env })) (fun u s4 h4 => ?_) (fun e4 s4 h4 => ?_)
      rotate_left
      · have := congrArg Prod.fst (hdecl.symm.trans h4); cases this
      have h4' := hdecl.symm.trans h4
      cases h4'
      -- the binder's position facts and its owned handles (it owns none) hold for either role
      have hvp' : ValTy ((x, ⟨none, some pv⟩) :: s2.env) t' pv := by
        refine ValTy.move hok' (fun xs _ c hc => ?_) (he2 ▸ hvp)
        have : xs ≠ x := fun e => by subst e; rw [hxe] at hc; cases hc
        rw [lookup_cons_ne this]; exact hc
      have hwf : ∀ (ρ : Role), ρ ≠ .plain → ρ ≠ .withOwner →
          WFVar ((x, ⟨t', ρ, false⟩) :: Γ) ⟨t', ρ, false⟩ := fun ρ hp hw =>
        ⟨hok', (fun xs hxs => by
            obtain ⟨vl, el, hvl, hel⟩ := hpl' xs hxs
            have : xs ≠ x := fun e => by subst e; rw [hxΓ] at hvl; cases hvl
            exact ⟨vl, el, by rw [lookup_cons_ne this]; exact hvl, hel⟩),
          (fun h => absurd h hp), (fun h => absurd h hw), (fun xs vl hxs hxl => by
            obtain ⟨vl0, el, hvl, _⟩ := hpl' xs hxs
            have hne : xs ≠ x := fun e => by subst e; rw [hxΓ] at hvl; cases hvl
            rw [lookup_cons_ne hne] at hxl
            exact checkPositionTy_own hpt xs vl hxs hxl)⟩
      have hown : ∀ (ρ : Role), ρ ≠ .withOwner → (s2.live).Perm
          (ownedOf ((x, ⟨t', ρ, false⟩) :: Γ) ((x, ⟨none, some pv⟩) :: s2.env) ++ L) := fun ρ hρ => by
        rw [ownedOf_push hxΓ]
        simp only [ownerItem, hρ, ↓reduceIte, Option.toList_none, List.nil_append]
        exact hT2.own
      have hTa : TInvN cx.prog ((x, ⟨t', caseRole (caseBorrow Γ scr), false⟩) :: Γ)
          { s2 with env := (x, ⟨none, some pv⟩) :: s2.env } L := by
        cases hcbw : caseBorrow Γ scr with
        | none =>
            have hnhT := hnhT0 hcbw
            refine hT2.push hxΓ hxr rfl ⟨fun _ v hv => by cases hv; exact hwp, fun _ => rfl, fun _ v hv => ?_,
              (fun h => by simp [VarInfo.typedB, caseRole, Role.typedRole] at h), fun _ => rfl, (fun h => by cases h),
              fun h => by cases h⟩
              (hwf .readOnly (by decide) (by decide)) (hown .readOnly (by decide))
              (fun _ _ v hv i hi => by
                simp only [Option.some.injEq] at hv; subst hv
                rw [WT.handles_nil hw hnhT] at hpvh; exact absurd (hpvh i hi) (by simp)) hT2.ownInv
            cases hv; exact hvp'
        | some src =>
            obtain ⟨it, vit, rfl, hlit, hrit, hdit⟩ := caseBorrow_some hcbw
            obtain ⟨bit, wit, hbit, hwit, hsub⟩ := eval_iterVar_handles (Or.inr (Or.inl rfl)) hev
            have hdeep := hT2.deep it vit src hlit hrit hdit
            have hsrc : src ∈ Γ.map Prod.fst := by
              obtain ⟨Γ1, Γ2, he, _, hs2⟩ := hdeep
              rw [he, List.map_append]; exact List.mem_append_right _ hs2
            have hbit2 : s2.env.lookup it = some bit := by rw [he2]; exact hbit
            have hbo := hT2.borrow it vit src bit wit hlit hrit hdit hbit2 hwit
            have hsx : src ≠ x := fun e => by
              subst e; have := isSome_iff_mem.mpr hsrc; rw [hxΓ] at this; cases this
            have hni : t'.isIter = false := hbro src (by rw [hcbw]; rfl)
            refine hT2.pushB (src := src) hxΓ hxr rfl ⟨fun _ v hv => by cases hv; exact hwp, fun _ => rfl,
              fun _ v hv => ?_,
              (fun h => by simp [VarInfo.typedB, caseRole, Role.typedRole, hni] at h),
              (fun h => by rcases h with h | h <;> cases h), (fun h => by cases h), (fun h => by cases h)⟩
              (hwf (.borrower src) (by simp) (by simp)) (hown (.borrower src) (by simp)) rfl hsrc
              (fun _ v hv => ?_) hT2.ownInv
            · cases hv; exact hvp'
            · simp only [Option.some.injEq] at hv; subst hv
              rcases hbo with hL | ⟨_, vs, bs, ws, hls, hro, hbs, hws, hin⟩
              · exact .inl fun i hi => hL i (hsub i (hpvh i hi))
              · exact .inr ⟨Deeper.front _ hsrc, vs, bs, ws, by rw [lookup_cons_ne hsx]; exact hls, hro,
                  by rw [lookup_cons_ne hsx]; exact hbs, hws, fun i hi => hin i (hsub i (hpvh i hi))⟩
      have hresa : ResIn fc ((x, ⟨t', caseRole (caseBorrow Γ scr), false⟩) :: Γ) :=
        hres.ext (Ext.cons _ (Ext.refl (Kof [.case scr arms]) Γ)) (hs.nd.cons_fresh hxΓ)
      have hnoa : NoOwnerPushed Γ ((x, ⟨t', caseRole (caseBorrow Γ scr), false⟩) :: Γ) := fun y vi hy hn => by
        by_cases e : y = x
        · subst e; simp at hy; subst hy; cases caseBorrow Γ scr <;> simp [caseRole]
        · rw [lookup_cons_ne e] at hy; rw [hy] at hn; cases hn
      exact finish _ _ hTa hresa (Ext.cons _ (Ext.refl _ Γ)) hnoa hcb

end case_

/-! ## Statement calls -/

/-- An argument as the expression `Check` types it. -/
def argExpr : Arg → Expr
  | .value e => e
  | .loan x => .var x

theorem argExprs_eq (args : List Arg) :
    (args.map fun | .value e => e | .loan x => .var x) = args.map argExpr := by
  congr 1

/-- The variable an argument lends. -/
def loanOf : Arg → Option String := fun x =>
  match x with
  | Arg.loan x => some x
  | _ => none

/-- A list of loans written with another matcher is `args.filterMap loanOf`. -/
theorem loans_conv {args : List Arg} {P : List String → Prop} (g : Arg → Option String)
    (hg : ∀ a, g a = loanOf a) (h : P (args.filterMap g)) : P (args.filterMap loanOf) := by
  have : g = loanOf := funext hg
  subst this; exact h

/-- The binding a loan lends (`checkLoanCall`, #811): an assignable handle-free one, or, with
`lendHandles` on, a `with` owner of handles nobody borrows from, lent to a callee whose `mutable`
parameters are exactly its handle-carrying ones (`sh`). -/
def LoanRole (Γ : Env) (sh : Bool) (x : String) (vi : VarInfo) : Prop :=
  (vi.role = .plain ∧ vi.ty.hasHandle = false) ∨
  (lendHandles = true ∧ vi.ty.hasHandle = true ∧ vi.role = .withOwner ∧ Γ.lentFrom x = false ∧ sh = true)

/-- What `checkLoanRole` admits. -/
theorem checkLoanRole_ok {fn : Fn} {f : String} {Γ : Env} {x : String} {vi : VarInfo} {u : Unit}
    (h : checkLoanRole fn f Γ x vi = .ok u) :
    LoanRole Γ (fn.params.all fun q => q.isMutable == q.ty.hasHandle) x vi := by
  unfold checkLoanRole at h
  by_cases hLH : (lendHandles && vi.ty.hasHandle) = true
  · have hLH' := hLH
    simp only [Bool.and_eq_true] at hLH'
    by_cases hr : (vi.role == Role.withOwner && !Γ.lentFrom x) = true
    · by_cases hsh : (fn.params.all fun q => q.isMutable == q.ty.hasHandle) = true
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
        exact .inr ⟨hLH'.1, hLH'.2, hr.1, hr.2, hsh⟩
      · simp [hLH, hr, hsh, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
    · simp [hLH, hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hLH, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hr : (vi.role == Role.plain) = true
    · by_cases hh : vi.ty.hasHandle = true
      · simp [hr, hh, noHandle, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
      · exact .inl ⟨beq_iff_eq.mp hr, by simpa using hh⟩
    · simp [hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- What `checkLoanCall` checked of one argument. -/
def ArgOK1 (fc : FnCx) (Γ : Env) (sh : Bool) (p : Param) (pty : Ty) : Arg → Prop
  | .value e => p.isMutable = false ∧ check fc Γ true e pty = .ok ()
  | .loan x => p.isMutable = true ∧ ∃ vi, lookupVar Γ x = .ok vi ∧ LoanRole Γ sh x vi ∧
      vi.ty.hasPosition = false ∧ fits vi.ty p.ty = true ∧ fits p.ty vi.ty = true ∧
      (vi.ty.hasHandle = true → vi.ty = p.ty)

theorem checkLoanCall_spec1 {fc : FnCx} {Γ : Env} {f : String} {args : List Arg} {u : Unit}
    (h : checkLoanCall fc Γ f args = .ok u) :
    ∃ fn ptys, fc.prog.fns.find? (·.name == f) = some fn ∧ fn.params.length = args.length ∧
      paramTys fn (argSubst fn (args.map argExpr)) = .ok ptys ∧
      (∀ (i : Nat) (p : Param) (pty : Ty) (a : Arg), fn.params[i]? = some p → ptys[i]? = some pty → args[i]? = some a →
        ArgOK1 fc Γ (fn.params.all fun q => q.isMutable == q.ty.hasHandle) p pty a) ∧
      (args.filterMap loanOf).eraseDups.length = (args.filterMap loanOf).length ∧
      fn.result.any (·.hasHandle) = false ∧ fn.releases = none := by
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
  obtain ⟨ptys, hp, _, hfor, h⟩ := h
  have hlen : fn.params.length = args.length := by simpa using hlen
  have hpl := paramTys_length hp
  have FF : ∀ {α : Type} (m : String) (k : Unit → C α) (r : α), (fail m >>= k : C α) ≠ .ok r := by
    intro α m k r h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  have body : ∀ (i : Nat) (p : Param) (pty : Ty) (a : Arg), fn.params[i]? = some p → ptys[i]? = some pty →
      args[i]? = some a → ArgOK1 fc Γ (fn.params.all fun q => q.isMutable == q.ty.hasHandle) p pty a := by
    intro i p pty a hpi hti hai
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
        · simp only [hmut, ↓reduceIte] at hb; exact absurd hb (FF _ _ _)
        · refine ⟨by simpa using hmut, ?_⟩
          simp only [hmut, Bool.false_eq_true, ↓reduceIte] at hb
          cases hce : check fc Γ true e pty with
          | error m => rw [hce] at hb; simp [bind, Except.bind] at hb
          | ok v => rfl
    | loan x =>
        by_cases hmut : p.isMutable = true
        · refine ⟨hmut, ?_⟩
          simp only [hmut, ↓reduceIte] at hb
          cases hl : lookupVar Γ x with
          | error m => rw [hl] at hb; simp [bind, Except.bind] at hb
          | ok vi =>
              rw [hl] at hb
              simp only [bind, Except.bind] at hb
              cases hcr : checkLoanRole fn f Γ x vi with
              | error m => rw [hcr] at hb; simp at hb
              | ok u0 =>
                  rw [hcr] at hb
                  simp only at hb
                  by_cases hpos : vi.ty.hasPosition = true
                  · simp [hpos, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hb
                  · by_cases hfit : (fits vi.ty p.ty && fits p.ty vi.ty && (!vi.ty.hasHandle || vi.ty == p.ty)) = true
                    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hfit
                      exact ⟨vi, rfl, checkLoanRole_ok hcr, by simpa using hpos, hfit.1.1, hfit.1.2,
                        fun hh => hfit.2.resolve_left (by rw [hh]; decide)⟩
                    · simp [hpos, hfit, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hb
        · simp [hmut, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
  split at h
  · exact absurd h (FF _ _ _)
  rename_i hnd
  have hnd' := hnd
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnd'
  have hres : fn.result.any (·.hasHandle) = false := by
    cases hr : fn.result.any (·.hasHandle)
    · rfl
    · simp [hr, fail, throw, throwThe, MonadExceptOf.throw] at h
  have hrel : fn.releases = none := by
    cases hr : fn.releases with
    | none => rfl
    | some _ => simp [hr, fail, throw, throwThe, MonadExceptOf.throw] at h
  refine ⟨fn, ptys, hfind, hlen, by rw [← argExprs_eq]; exact hp, body,
    loans_conv (P := fun l => l.eraseDups.length = l.length) _ (fun a => by cases a <;> rfl) hnd',
    hres, hrel⟩

mutual
/-- A type a handle-free type fits is handle-free. -/
theorem fits_noHandle : ∀ {a b : Ty}, fits a b = true → a.hasHandle = false → b.hasHandle = false
  | a, b, h, ha => by
    unfold fits at h
    split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;> (try simp [Ty.hasHandle] at ha ⊢)
    all_goals first
      | rfl
      | (cases h; simp_all [Ty.hasHandle])
      | (obtain ⟨rfl, h⟩ := h; exact fieldsFit_noHandle h ha)
      | exact fits_noHandle h ha
      | (obtain ⟨h1, h2⟩ := h; exact ⟨fits_noHandle h1 ha.1, fits_noHandle h2 ha.2⟩)
      | (subst h; simp_all [Ty.hasHandle])
      | simp_all [Ty.hasHandle]

theorem fieldsFit_noHandle : ∀ {fa fb : List (String × Ty)}, fieldsFit fa fb = true →
    fieldsHaveHandle fa = false → fieldsHaveHandle fb = false
  | [], [], _, _ => rfl
  | (f, a) :: fa, (g, b) :: fb, h, ha => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      simp only [fieldsHaveHandle, Bool.or_eq_false_iff] at ha ⊢
      exact ⟨fits_noHandle h.1.2 ha.1, fieldsFit_noHandle h.2 ha.2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [fieldsFit] at h
end

/-- A loaned variable, as an argument expression of its parameter's type. -/
theorem loan_check {fc : FnCx} {Γ : Env} {p : Param} {pty : Ty} {x : String} {sub : List (String × String)}
    {sh : Bool} (h : ArgOK1 fc Γ sh p pty (.loan x)) (hi : instTy sub p.ty = some pty) :
    check fc Γ true (.var x) pty = .ok () := by
  obtain ⟨_, vi, hlv, _, hpos, hf1, _⟩ := h
  have : pty = p.ty := by rw [instTy_free sub p.ty (fits_free hf1 hpos)] at hi; cases hi; rfl
  subst this
  simp [check, infer, hlv, hf1, bind, Except.bind, pure, Except.pure]

theorem checkArgs_of {fc : FnCx} {Γ : Env} : ∀ {as : List Expr} {ts : List Ty}, as.length = ts.length →
    (∀ (i : Nat) a t, as[i]? = some a → ts[i]? = some t → check fc Γ true a t = .ok ()) →
    checkArgs fc Γ as ts = .ok ()
  | [], [], _, _ => by unfold checkArgs; rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, t :: ts, hl, h => by
      simp only [checkArgs, except_bind_eq_ok]
      exact ⟨(), h 0 a t rfl rfl, checkArgs_of (by simpa using hl) fun i a' t' h1 h2 => h (i + 1) a' t' h1 h2⟩

/-- **A checked statement call, as an expression call**: its arguments (loans read as variables)
check against the instantiated parameter types. -/
theorem loan_checkArgs {fc : FnCx} {Γ : Env} {sh : Bool} {fn : Fn} {args : List Arg} {ptys : List Ty}
    (hlen : fn.params.length = args.length) (hpt : paramTys fn (argSubst fn (args.map argExpr)) = .ok ptys)
    (hok : ∀ (i : Nat) (p : Param) (pty : Ty) (a : Arg), fn.params[i]? = some p → ptys[i]? = some pty →
      args[i]? = some a → ArgOK1 fc Γ sh p pty a) :
    checkArgs fc Γ (args.map argExpr) ptys = .ok () := by
  have hpl := paramTys_length' hpt
  refine checkArgs_of (by simp; omega) fun i a' t ha ht => ?_
  rw [List.getElem?_map] at ha
  obtain ⟨a, hai, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hlt : i < fn.params.length := by
    have := (List.getElem?_eq_some_iff.mp hai).1; omega
  obtain ⟨p, hpi⟩ : ∃ p, fn.params[i]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
  have h := hok i p t a hpi ht hai
  obtain ⟨t', hi', ht'⟩ := paramTys_getElem? hpt hpi
  rw [ht] at ht'; cases ht'
  cases a with
  | value e => exact h.2
  | loan x => exact loan_check h hi'

theorem readVar_env {x : String} : EnvPres (readVar x) := by
  intro s
  have := readVar_post x s s rfl
  revert this
  generalize (ExceptT.run (readVar x)).run s = q
  obtain ⟨r, s'⟩ := q
  cases r <;> (intro h; rw [h.1])

theorem callArgs_env (cx : Ctx) : ∀ n as, EnvPres (evalCallArgs cx n as)
  | 0, as => by unfold evalCallArgs; exact EnvPres.throw' _
  | n + 1, [] => by unfold evalCallArgs; exact EnvPres.pure' _
  | n + 1, a :: as => by
      cases a with
      | value e =>
          simp only [evalCallArgs]
          exact EnvPres.bind' ((eval_env cx n).1 e) fun v =>
            EnvPres.bind' (callArgs_env cx n as) fun vs => EnvPres.pure' _
      | loan x =>
          simp only [evalCallArgs]
          exact EnvPres.bind' readVar_env fun v =>
            EnvPres.bind' (callArgs_env cx n as) fun vs => EnvPres.pure' _

/-- A loan call's arguments of fuel `n` are never stuck: the values of the argument expressions
(a loan is read as its variable). -/
def CallArgsOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (args : List Arg),
    fc.prog = cx.prog → EInv1 cx.prog Γ s → (∀ a ∈ args, ∃ ap Ta, TypedAt fc Γ ap (argExpr a) Ta) →
    APost1 cx.prog fc Γ s (args.map argExpr) ((ExceptT.run (evalCallArgs cx n args)).run s)

theorem callArgsOK1_zero (cx : Ctx) : CallArgsOK1 cx 0 := by
  intro _ _ s _ _ _ _
  rw [evalCallArgs]
  exact ⟨trivial, fun _ h => by cases h⟩

theorem readVar_post1 {cx : Ctx} {fc : FnCx} {Γ : Env} {s : St} {x : String} {T : Ty} {ap : Bool}
    (hinv : EInv1 cx.prog Γ s) (hty : TypedAt fc Γ ap (.var x) T) :
    EPost1 cx.prog s T ((ExceptT.run (readVar x)).run s) := by
  have := expr1_var (cx := cx) (n := 0) hinv hty
  rwa [show evalExpr cx (0 + 1) (.var x) = readVar x by rw [evalExpr]] at this

theorem callArgsOK1_succ {cx : Ctx} {n : Nat} (ihE : ExprOK1 cx n) (ihCA : CallArgsOK1 cx n) :
    CallArgsOK1 cx (n + 1) := by
  intro fc Γ s args hP hinv hty
  cases args with
  | nil => simp only [evalCallArgs]; exact ⟨.nil, List.Perm.refl _⟩
  | cons a as =>
      obtain ⟨ap, Ta, hta⟩ := hty a (List.mem_cons_self ..)
      rw [List.map_cons]
      have tail : ∀ (v : Val) (s1 : St), ArgFacts cx.prog fc Γ s (argExpr a) v → s1.env = s.env →
          s1.live.Perm s.live → OwnInv s1 →
          APost1 cx.prog fc Γ s (argExpr a :: as.map argExpr)
            ((ExceptT.run (do pure (v :: (← evalCallArgs cx n as)) : M (List Val))).run s1) := by
        intro v s1 hAF he1 hl1 ho1
        have hinv1 := hinv.step he1 hl1 ho1
        have hA := ihCA fc Γ s1 as hP hinv1 (fun b hb => hty b (List.mem_cons_of_mem _ hb))
        refine run_bind_cases (fun vs s2 h2 => ?_) (fun e s2 h2 => ?_)
        · rw [h2] at hA
          obtain ⟨hall, hl2⟩ := hA
          refine ⟨.cons hAF ?_, hl2.trans hl1⟩
          refine All2.imp (fun b w h => ?_) hall
          obtain ⟨h1', h2', h3'⟩ := h
          exact ⟨fun ap Ta ht => by rw [← he1]; exact h1' ap Ta ht, fun x hx => by
            rw [← he1]; exact h2' x hx, fun i hi => hl1.mem_iff.mp (h3' i hi)⟩
        · rw [h2] at hA
          exact ⟨hA.1, fun q hq => (hA.2 q hq).trans hl1⟩
      cases a with
      | value e =>
          simp only [evalCallArgs]
          have hE := ihE fc Γ s e Ta ap hP hinv hta
          refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
          · rw [h1] at hE
            obtain ⟨_, _, hhl, hl1⟩ := hE
            have hinv1 := step_expr h1 hinv hl1
            refine tail v s1 ⟨fun ap' Ta' ht' => ?_, fun x hx => ?_, hhl⟩ (env_expr h1) hl1 hinv1.own
            · have := ihE fc Γ s e Ta' ap' hP hinv ht'
              rw [h1] at this
              exact ⟨this.1, this.2.1⟩
            · cases hx
              have hv := readVar_post x s s rfl
              have : evalExpr cx n (.var x) = readVar x := by
                cases n with
                | zero => rw [evalExpr] at h1; cases h1
                | succ m => rw [evalExpr]
              rw [this] at h1
              rw [h1] at hv
              obtain ⟨_, b, hb, hbv⟩ := hv
              exact ⟨b, hb, hbv⟩
          · rw [h1] at hE; exact hE
      | loan x =>
          simp only [evalCallArgs]
          have hE := readVar_post1 (cx := cx) hinv hta
          refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
          · have hv := readVar_post x s s rfl
            rw [h1] at hv
            obtain ⟨rfl, b, hb, hbv⟩ := hv
            rw [h1] at hE
            refine tail v _ ⟨fun ap' Ta' ht' => ?_, fun y hy => ?_, hE.2.2.1⟩ rfl (List.Perm.refl _) hinv.own
            · have := readVar_post1 (cx := cx) hinv ht'
              rw [h1] at this
              exact ⟨this.1, this.2.1⟩
            · cases hy; exact ⟨b, hb, hbv⟩
          · rw [h1] at hE; exact hE

theorem callArgsOK1 (cx : Ctx) (ihE : ∀ m, ExprOK1 cx m) : ∀ m, CallArgsOK1 cx m
  | 0 => callArgsOK1_zero cx
  | m + 1 => callArgsOK1_succ (ihE m) (callArgsOK1 cx ihE m)

/-- The `k`-th loan is the argument of the `k`-th `mutable` parameter. -/
theorem loans_params : ∀ (ps : List Param) (as : List Arg), ps.length = as.length →
    (∀ (i : Nat) p a, ps[i]? = some p → as[i]? = some a → (p.isMutable = true ↔ ∃ x, a = .loan x)) →
    ∀ (k : Nat) x, (as.filterMap loanOf)[k]? = some x →
      ∃ (i : Nat) (p : Param), ps[i]? = some p ∧ as[i]? = some (.loan x) ∧ (ps.filter (·.isMutable))[k]? = some p
  | [], [], _, _, k, x, h => by simp at h
  | [], _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | p :: ps, a :: as, hl, hm, k, x, h => by
      have hl' : ps.length = as.length := by simpa using hl
      have hm' : ∀ (i : Nat) p a, ps[i]? = some p → as[i]? = some a → (p.isMutable = true ↔ ∃ x, a = .loan x) :=
        fun i p a h1 h2 => hm (i + 1) p a h1 h2
      cases a with
      | loan y =>
          have hp : p.isMutable = true := (hm 0 p (.loan y) rfl rfl).mpr ⟨y, rfl⟩
          simp only [List.filterMap_cons, loanOf] at h
          cases k with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h
              subst h
              exact ⟨0, p, rfl, rfl, by simp [hp]⟩
          | succ k =>
              simp only [List.getElem?_cons_succ] at h
              obtain ⟨i, q, h1, h2, h3⟩ := loans_params ps as hl' hm' k x h
              exact ⟨i + 1, q, h1, h2, by simp [hp, h3]⟩
      | value e =>
          have hp : p.isMutable = false := by
            cases hq : p.isMutable
            · rfl
            · obtain ⟨_, h'⟩ := (hm 0 p (.value e) rfl rfl).mp hq; cases h'
          simp only [List.filterMap_cons, loanOf] at h
          obtain ⟨i, q, h1, h2, h3⟩ := loans_params ps as hl' hm' k x h
          exact ⟨i + 1, q, h1, h2, by simp [hp, h3]⟩

theorem checkModes_ok1 {fn : Fn} {args : List Arg} (s0 : St) (hlen : fn.params.length = args.length)
    (hm : ∀ p a, (p, a) ∈ fn.params.zip args → (p.isMutable = true ↔ ∃ x, a = .loan x))
    (hnd : (args.filterMap loanOf).eraseDups.length = (args.filterMap loanOf).length) :
    Hoare (· = s0) (checkModes fn args) (fun _ s => s = s0) (fun _ _ => False) := by
  unfold checkModes
  dsimp only
  split
  · rename_i h; simp [hlen] at h
  refine Hoare.bind' (R := fun _ s => s = s0) (Hoare.forIn' fun a ha => ?_) fun _ => ?_
  · obtain ⟨p, a⟩ := a
    have hpa := hm p a ha
    cases a with
    | loan x =>
        simp only
        split
        · exact Hoare.pure' fun _ h => h
        · rename_i hc; exact absurd (hpa.mpr ⟨x, rfl⟩) hc
    | value e =>
        simp only
        split
        · rename_i hc; obtain ⟨_, h⟩ := hpa.mp hc; cases h
        · exact Hoare.pure' fun _ h => h
  · split
    · rename_i hc
      have hc' : ((args.filterMap loanOf).eraseDups.length != (args.filterMap loanOf).length) = true := hc
      simp [hnd] at hc'
    · exact Hoare.pure' fun _ h => h

theorem posList_none {t : Ty} (h : t.hasPosition = false) : t.positionList? = none := by
  cases t with
  | position _ => simp [Ty.hasPosition] at h
  | opt t => cases t <;> simp_all [Ty.positionList?, Ty.hasPosition]
  | _ => rfl

theorem lookup_kill_nopos {Γ : Env} {L : List String} {x : String} {vi : VarInfo} (hnd : NDE Γ)
    (hl : Γ.lookup x = some vi) (hp : vi.ty.positionList? = none) : (killPositions Γ L).lookup x = some vi := by
  unfold killPositions
  rw [lookup_markDead, hl]
  simp only [Option.map_some, Option.some.injEq]
  split
  · rename_i hc
    obtain ⟨l, _, hy⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hc)
    obtain ⟨vi1, hl1, hp1⟩ := positionsOf_mem hnd hy
    rw [hl] at hl1; cases hl1; rw [hp] at hp1; cases hp1
  · rfl

theorem lookup_some {x : String} {s0 : St} {b0 : Binding} (h : s0.env.lookup x = some b0) :
    Hoare (· = s0) (lookup x) (fun b s => s = s0 ∧ b = b0) (fun _ _ => False) := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · rename_i b hb
    exact Hoare.pure' fun _ ⟨h1, h2⟩ => by subst h1; subst h2; rw [h] at hb; cases hb; exact ⟨rfl, rfl⟩
  · rename_i hb
    exact Hoare.stuck' fun _ ⟨h1, h2⟩ => by subst h1; subst h2; rw [h] at hb; cases hb

/-! ## The accounting of a loan of handles (#811)

A call lending `with mutable` owners of handles (`LoanRole`'s second form) moves the lenders'
handles to the callee for the call: the caller's live set splits as `lentH ++ L'`, with `L'` the
owner table once the lenders are killed (`ownedOf_killEnv`), and the copy-back or, on a panic,
the kill of the lenders restores the owner invariant (`TInvR.loanBackL`, `TInvR.markDeadL`). -/

/-- The handles a variable's current value holds in `env` (none when unbound or without value). -/
def loanG (env : List (String × Binding)) (x : String) : List HandleId :=
  (((env.lookup x).bind (·.val)).map Val.handles).getD []

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h a (.head _), flatMap_congr' fun x hx => h x (.tail _ hx)]

theorem flatMap_snd {α β γ : Type} (f : β → List γ) : ∀ l : List (α × β),
    l.flatMap (fun p => f p.2) = (l.map Prod.snd).flatMap f
  | [] => rfl
  | p :: l => by rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, flatMap_snd f l]

theorem loanOldH_eq (env : List (String × Binding)) : ∀ ps : List (String × Val),
    loanOldH ps env = (ps.map Prod.fst).flatMap (loanG env)
  | [] => rfl
  | xw :: ps => by
      rw [List.map_cons, List.flatMap_cons, ← loanOldH_eq env ps]
      unfold loanOldH; rw [List.flatMap_cons]; rfl

theorem killEnv_append : ∀ (pre : List String) (x : String) (env : List (String × Binding)),
    killEnv (pre ++ [x]) env = updateEnv x (fun b => { b with val := none }) (killEnv pre env)
  | [], _, _ => rfl
  | _ :: pre, x, _ => killEnv_append pre x _

theorem loanBackEnv_append : ∀ (pre : List (String × Val)) (x : String) (w : Val) (env : List (String × Binding)),
    loanBackEnv (pre ++ [(x, w)]) env = updateEnv x (fun b => { b with val := some w }) (loanBackEnv pre env)
  | [], _, _, _ => rfl
  | _ :: pre, x, w, _ => loanBackEnv_append pre x w _

theorem lookup_loanBackEnv_ne {x : String} : ∀ {ps : List (String × Val)} {env : List (String × Binding)},
    x ∉ ps.map Prod.fst → (loanBackEnv ps env).lookup x = env.lookup x
  | [], _, _ => rfl
  | (y, w) :: ps, env, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      show (loanBackEnv ps (updateEnv y _ env)).lookup x = _
      rw [lookup_loanBackEnv_ne h.2, lookup_update_ne h.1]

/-- Killing marks bindings dead and leaves roles alone, so the owner table reads the same. -/
theorem ownedOf_markDead (xs : List String) (env : List (String × Binding)) :
    ∀ Γ : Env, ownedOf (markDead Γ xs) env = ownedOf Γ env
  | [] => rfl
  | (y, vi) :: Γ => by
      have h : markDead ((y, vi) :: Γ) xs =
          (if xs.contains y then (y, { vi with dead := true }) else (y, vi)) :: markDead Γ xs := rfl
      rw [h, ownerItem_toList, ownerItem_toList, ownedOf_markDead xs env Γ]
      split <;> rfl

/-- **Killing distinct owners takes their handles out of the owner table.** -/
theorem ownedOf_killEnv {Γ : Env} (hnd : NDE Γ) : ∀ (xs : List String) (env : List (String × Binding)),
    xs.Nodup → (∀ x ∈ xs, ∃ vi, Γ.lookup x = some vi ∧ vi.role = .withOwner) →
    (∀ x ∈ xs, ∃ b v, env.lookup x = some b ∧ b.val = some v) →
    (ownedOf Γ env).Perm (xs.flatMap (loanG env) ++ ownedOf Γ (killEnv xs env))
  | [], env, _, _, _ => by simp [killEnv]
  | x :: xs, env, hn, hΓ, hb => by
      obtain ⟨vi, hl, hr⟩ := hΓ x (.head _)
      obtain ⟨b, v, hbx, hv⟩ := hb x (.head _)
      have hn' := List.nodup_cons.mp hn
      have hne : ∀ y ∈ xs, y ≠ x := fun y hy e => hn'.1 (e ▸ hy)
      have h1 := ownedOf_release hbx hv hnd hl hr
      have ih := ownedOf_killEnv hnd xs (updateEnv x (fun b => { b with val := none }) env) hn'.2
        (fun y hy => hΓ y (.tail _ hy))
        (fun y hy => by
          obtain ⟨b', v', h1, h2⟩ := hb y (.tail _ hy)
          exact ⟨b', v', by rw [lookup_update_ne (hne y hy)]; exact h1, h2⟩)
      have hg : xs.flatMap (loanG (updateEnv x (fun b => { b with val := none }) env)) = xs.flatMap (loanG env) :=
        flatMap_congr' fun y hy => by unfold loanG; rw [lookup_update_ne (hne y hy)]
      have hgx : loanG env x = v.handles := by simp [loanG, hbx, hv]
      rw [List.flatMap_cons, hgx, List.append_assoc, ← hg]
      exact h1.trans (ih.append_left _)

/-- The handles lent to the parameters are those the lent variables hold. -/
theorem lentH_loans {env : List (String × Binding)} : ∀ (ps : List Param) (as : List Arg) (vs : List Val),
    All2 (fun e w => ∀ x, e = Expr.var x → ∃ b, env.lookup x = some b ∧ b.val = some w) (as.map argExpr) vs →
    (∀ q a, (q, a) ∈ ps.zip as → (q.lent = true ↔ ∃ x, a = .loan x)) → ps.length = as.length →
    lentH ps vs = (as.filterMap loanOf).flatMap (loanG env)
  | [], [], _, _, _, _ => by cases ‹All2 _ _ _›; rfl
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | q :: ps, a :: as, vs, hA, hm, hl => by
      cases hA with
      | cons hh ht =>
          rename_i v vs'
          have hm' : ∀ q a, (q, a) ∈ ps.zip as → (q.lent = true ↔ ∃ x, a = .loan x) :=
            fun q a h => hm q a (by rw [List.zip_cons_cons]; exact .tail _ h)
          have ih := lentH_loans ps as vs' ht hm' (by simpa using hl)
          have h0 := hm q a (by rw [List.zip_cons_cons]; exact .head _)
          cases a with
          | loan x =>
              have hq : q.lent = true := h0.mpr ⟨x, rfl⟩
              obtain ⟨b, hb, hv⟩ := hh x rfl
              have hg : loanG env x = v.handles := by simp [loanG, hb, hv]
              simp only [lentH, hq, ↓reduceIte, List.filterMap_cons, loanOf, List.flatMap_cons, hg, ih]
          | value e =>
              have hq : q.lent = false := by
                cases hq : q.lent
                · rfl
                · obtain ⟨_, h⟩ := h0.mp hq; cases h
              simp only [lentH, hq, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.filterMap_cons, loanOf, ih]

theorem filterMut_length : ∀ (ps : List Param) (as : List Arg), ps.length = as.length →
    (∀ q a, (q, a) ∈ ps.zip as → (q.isMutable = true ↔ ∃ x, a = .loan x)) →
    (ps.filter (·.isMutable)).length = (as.filterMap loanOf).length
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | q :: ps, a :: as, hl, hm => by
      have hm' : ∀ q a, (q, a) ∈ ps.zip as → (q.isMutable = true ↔ ∃ x, a = .loan x) :=
        fun q a h => hm q a (by rw [List.zip_cons_cons]; exact .tail _ h)
      have ih := filterMut_length ps as (by simpa using hl) hm'
      have h0 := hm q a (by rw [List.zip_cons_cons]; exact .head _)
      cases a with
      | loan x =>
          have hq : q.isMutable = true := h0.mpr ⟨x, rfl⟩
          rw [List.filter_cons_of_pos hq]; simp only [List.filterMap_cons, loanOf, List.length_cons, ih]
      | value e =>
          have hq : q.isMutable = false := by
            cases hq : q.isMutable
            · rfl
            · obtain ⟨_, h⟩ := h0.mp hq; cases h
          rw [List.filter_cons_of_neg (by simp [hq])]; simp only [List.filterMap_cons, loanOf]; exact ih

/-- `conform` returns a conformed value unchanged. -/
theorem conformed_hoare {t : Ty} {v : Val} {s0 : St} {E : Signal → St → Prop} (h : Conformed t v) :
    Hoare (· = s0) (conform t v) (fun w s => s = s0 ∧ w = v) E := fun s hs => by
  subst hs
  show Post _ _ ((ExceptT.run (conform t v)).run s)
  rw [h s]; exact (⟨rfl, rfl⟩ : s = s ∧ v = v)


section loan
variable {cx : Ctx} {n : Nat}

theorem stmt1_loanCall {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {f : String} {args : List Arg}
    {r : Option Env} (G : GlobalOK1 cx) (ihCA : CallArgsOK1 cx n) (ihC : CallOK1 cx n) (hP : fc.prog = cx.prog)
    (hs : TInvN cx.prog Γ s L) (hc : checkStmt fc Γ (.loanCall f args) = .ok r) :
    TPost cx.prog fc Γ L [.loanCall f args] r
      ((ExceptT.run (execStmt cx (n + 1) (.loanCall f args))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨u, hcl, rfl⟩ := hc
  obtain ⟨hext, hndK⟩ := check_ext (KSub.self _) hs.nd hc0
  have hext' : Ext (Kof [Stmt.loanCall f args]) Γ (killPositions Γ (args.filterMap loanOf)) := hext
  obtain ⟨fn, ptys, hfindC, hlen, hpt, hok, hnd, hrh, hnrel⟩ := checkLoanCall_spec1 hcl
  rw [hP] at hfindC
  have hname : fn.name = f := by simpa using List.find?_some hfindC
  have hfind' : cx.prog.fns.find? (·.name == fn.name) = some fn := by rw [hname]; exact hfindC
  have hca := loan_checkArgs hlen hpt hok
  have hpl := paramTys_length' hpt
  -- what the arguments are, by index
  have hpar : ∀ (i : Nat) (p : Param) (a : Arg), fn.params[i]? = some p → args[i]? = some a →
      ∃ pty, ptys[i]? = some pty ∧ ArgOK1 fc Γ (fn.params.all fun q => q.isMutable == q.ty.hasHandle) p pty a := by
    intro i p a hpi hai
    have hlt : i < ptys.length := by have := (List.getElem?_eq_some_iff.mp hpi).1; omega
    obtain ⟨pty, hti⟩ : ∃ t, ptys[i]? = some t := ⟨_, List.getElem?_eq_getElem hlt⟩
    exact ⟨pty, hti, hok i p pty a hpi hti hai⟩
  have hmodeI : ∀ (i : Nat) p a, fn.params[i]? = some p → args[i]? = some a →
      (p.isMutable = true ↔ ∃ x, a = .loan x) := by
    intro i p a hpi hai
    obtain ⟨pty, _, h⟩ := hpar i p a hpi hai
    cases a with
    | value e => simp [h.1]
    | loan x => simp [h.1]
  have hmode : ∀ p a, (p, a) ∈ fn.params.zip args → (p.isMutable = true ↔ ∃ x, a = .loan x) := by
    intro p a hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rw [List.getElem?_zip_eq_some] at hi
    exact hmodeI i p a hi.1 hi.2
  have hmemL : ∀ x ∈ args.filterMap loanOf, Arg.loan x ∈ args := by
    intro x hx
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hx
    cases a with
    | loan y => simp only [loanOf, Option.some.injEq] at he; subst he; exact ha
    | value _ => simp [loanOf] at he
  have hlentK : ∀ x ∈ args.filterMap loanOf, x ∈ (Kof [Stmt.loanCall f args]).pan.lent := by
    intro x hx
    simp only [Kof, loanedIn, flattenBlock, Stmt.flatten, List.append_nil, List.flatMap_cons, List.flatMap_nil]
    exact hx
  have hlcK : ∀ x ∈ args.filterMap loanOf, x ∈ (Kof [Stmt.loanCall f args]).lc := by
    intro x hx
    simp only [Kof, lengthChangedIn, flattenBlock, Stmt.flatten, List.append_nil, List.flatMap_cons,
      List.flatMap_nil]
    exact hx
  by_cases hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false
  -- no `mutable` parameter carries a handle: a loan of handle-free plain variables
  · have hoffA : ∀ p ∈ fn.params, p.isMutable = true → ∀ {x : String} {vi : VarInfo},
        LoanRole Γ (fn.params.all fun q => q.isMutable == q.ty.hasHandle) x vi →
        (vi.ty.hasHandle = true → vi.ty = p.ty) → vi.role = .plain ∧ vi.ty.hasHandle = false := by
      intro p hp hm x vi hr heq
      rcases hr with h | ⟨_, hh, _⟩
      · exact h
      · have h1 := hmh p hp hm; rw [← heq hh, hh] at h1; cases h1
    -- a lent variable: a live plain binding with no position, fitting its parameter both ways
    have hlentV : ∀ x, Arg.loan x ∈ args → ∃ vi, Γ.lookup x = some vi ∧ vi.dead = false ∧ vi.role = .plain ∧
        vi.ty.hasPosition = false := by
      intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      have hlt : i < fn.params.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      obtain ⟨p, hpi⟩ : ∃ p, fn.params[i]? = some p := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨_, _, hpm, vi, hlv, hlr, hpos, _, _, heq⟩ := hpar i p _ hpi hi
      have hro := (hoffA p (List.mem_of_getElem? hpi) hpm hlr heq).1
      obtain ⟨hl, hd⟩ := lookupVar_ok hlv
      exact ⟨vi, hl, hd, hro, hpos⟩
    have hLΓ : ∀ x ∈ args.filterMap loanOf, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner := by
      intro x hx vi hl
      obtain ⟨vi0, hl0, _, hro, _⟩ := hlentV x (hmemL x hx)
      rw [hl] at hl0; cases hl0; rw [hro]; decide
    rw [execStmt]
    simp only []
    have hff : findFn cx f = pure fn := by unfold findFn; rw [hfindC]
    rw [hff, pure_bind]
    -- checkModes
    have hcm := checkModes_ok1 (fn := fn) (args := args) s hlen hmode hnd
    refine run_bind_cases (fun _ s1 h1 => ?_) (fun e1 s1 h1 => ?_)
    rotate_left
    · have := hcm s rfl; rw [h1] at this; exact this.elim
    have hs1e : s1 = s := by have := hcm s rfl; rw [h1] at this; exact this
    subst hs1e
    -- the arguments
    have hA := ihCA fc Γ s1 args hP hs.einv (fun a ha => checkArgs_typed hca _ (List.mem_map_of_mem ha))
    have heA := callArgs_env cx n args s1
    have hoA := (ownAt cx n).callArgs args s1 hs.ownInv
    refine run_bind_cases (fun vs s2 h2 => ?_) (fun e2 s2 h2 => ?_)
    rotate_left
    · rw [h2] at hA heA hoA
      exact tpost_quiet hs heA hA.2 hoA hA.1
    rw [h2] at hA heA hoA
    obtain ⟨hall, hl2⟩ := hA
    have hs2 : TInvN cx.prog Γ s2 L := hs.step heA hl2 hoA
    have hlenv : fn.params.length = vs.length := by
      have := hall.length'; simp at this; omega
    -- the call
    have hK := CallOK1.nH ihC fn vs s2 hfind' hnrel hlenv (args_wt hpt hca hall) (posArgs_of hpt hca hall)
      (args_live hall hl2) hoA hmh
    have heC := callFn_env cx n fn vs s2
    have hoC := (ownAt cx n).call fn vs s2 hoA
    refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
    rotate_left
    · rw [attempt_run] at h3; cases h3
    rw [attempt_run] at h3
    revert hK heC hoC h3
    generalize (ExceptT.run (callFn cx n fn vs)).run s2 = pr
    obtain ⟨qc, sc⟩ := pr
    intro hK heC hoC h3
    have hq : q = qc := by have := congrArg Prod.fst h3; simp only at this; cases this; rfl
    have hs3 : s3 = sc := (congrArg Prod.snd h3).symm
    subst hq; subst hs3
    simp only at heC hoC
    cases q with
    | ok pr =>
        obtain ⟨res, finals⟩ := pr
        obtain ⟨hr1, _, hfin, _, hl3⟩ := hK
        have hnoh : handleOf res = [] := by
          cases hres : fn.result with
          | none =>
              rw [hres] at hr1
              cases res with
              | none => rfl
              | some _ => exact hr1.elim
          | some t =>
              rw [hres] at hr1
              cases res with
              | none => exact hr1.elim
              | some v =>
                  have ht : t.hasHandle = false := by rw [hres] at hrh; simpa using hrh
                  exact handleOf_nil (WT.handles_nil hr1 ht)
        rw [hnoh, List.nil_append] at hl3
        have hs3 : TInvN cx.prog Γ s3 L := hs2.step heC hl3 hoC
        have hΓ' : TInvN cx.prog (killPositions Γ (args.filterMap loanOf)) s3 L := hs3.killPositions _
        dsimp only
        apply tpost_of_hoare
        refine Hoare.bind' (Hoare.conseq (Hoare.forIn' (I := fun s' => TInvN cx.prog
            (killPositions Γ (args.filterMap loanOf)) s' L) fun a ha => ?_) (fun s' h => h ▸ hΓ')
          (fun _ _ h => h) (fun _ _ h => h))
          fun _ => Hoare.pure' fun s' h => ⟨_, rfl, h, hext', NoOwnerPushed.of_names (names_killPositions _ _)⟩
        obtain ⟨x, v⟩ := a
        have ha' : (x, v) ∈ (args.filterMap loanOf).zip finals := ha
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha'
        rw [List.getElem?_zip_eq_some] at hk
        obtain ⟨hxk, hvk⟩ := hk
        obtain ⟨i, p, hpi, hai, hfk⟩ := loans_params fn.params args hlen hmodeI k x hxk
        have hwv : WT cx.prog p.ty v := (All2.getElem? (R := fun (q : Param) w => WT cx.prog q.ty w ∧ (q.lent = true → Conformed q.ty w)) hfin hfk hvk).1
        obtain ⟨pty, _, hpm, vi, hlv, hlr, hpos, _, hf2, heq⟩ := hpar i p _ hpi hai
        have hro := (hoffA p (List.mem_of_getElem? hpi) hpm hlr heq).1
        obtain ⟨hlx, _⟩ := lookupVar_ok hlv
        have hxL : x ∈ args.filterMap loanOf := List.mem_filterMap.mpr ⟨.loan x, List.mem_of_getElem? hai, rfl⟩
        have hlx' := lookup_kill_nopos (L := args.filterMap loanOf) hs.nd hlx (posList_none hpos)
        dsimp only
        refine Hoare.intro fun s' hI => ?_
        obtain ⟨b, hb⟩ := hI.inEnv hlx'
        have hty : b.ty = some vi.ty := (hI.bind x vi b hlx' hb).typed (VarInfo.typedB_of_role (by rw [hro]; decide))
        refine Hoare.bind' (lookup_some hb).anyE fun b' => Hoare.intro fun s4 ⟨e4, eb⟩ => ?_
        subst e4; subst eb
        rw [hty]
        dsimp only
        refine Hoare.bind' (Hoare.conseq (conform_ok s4 (fits_wt hwv hf2)) (fun _ h => h) (fun _ _ h => h)
          (fun er s5 ⟨e5, her⟩ => ?_)) fun w => Hoare.intro fun s5 ⟨e5, hcw⟩ => ?_
        · subst e5; subst her
          exact ⟨_, hI, hext'.toPan, NoOwnerPushed.of_names (names_killPositions _ _)⟩
        subst e5
        refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s6 e6 => ?_
        subst e6
        refine Hoare.pure' fun s7 e7 => ?_
        subst e7
        refine TInvN.update hI hlx' hro hb rfl rfl hI.ownInv (fun v' h => by cases h; exact hcw.1)
          (All2.refl'' (fun _ => ⟨rfl, rfl, rfl⟩) _) fun y vi' vi0 hy h0 => ?_
        rw [hy] at h0; cases h0
        exact ⟨fun _ => rfl, fun _ hd => hd, fun _ hd hp => absurd hxL (kill_live hy hd hp),
          fun _ _ => ⟨w, rfl, .free hpos⟩⟩
    | error e =>
        cases e with
        | panic p =>
            have hs3 : TInvN cx.prog Γ s3 L := hs2.step heC (hK.2 p rfl) hoC
            have hnmL : NDE (markDead Γ (args.filterMap loanOf)) := hs.nd.map fun _ => by dsimp only; split <;> rfl
            have hΓ'' : TInvN cx.prog (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)) s3 L :=
              (hs3.markDead hLΓ).killPositions _
            have hextP : Ext (Kof [Stmt.loanCall f args]).pan Γ
                (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)) :=
              ext_killPositions (ext_markDead (Ext.refl _ Γ) hlentK) hnmL hlcK
            have hnoP : NoOwnerPushed Γ (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)) :=
              NoOwnerPushed.of_names ((names_killPositions _ _).trans (same_markDead Γ _).same_names)
            dsimp only
            apply tpost_of_hoare
            refine Hoare.bind' (Hoare.conseq (Hoare.forIn' (I := fun s' => TInvN cx.prog
                (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)) s' L) fun x hx => ?_)
              (fun s' h => h ▸ hΓ'') (fun _ _ h => h) (fun _ _ h => h)) fun _ => ?_
            · have hx' : x ∈ args.filterMap loanOf := hx
              obtain ⟨vi, hl, _, hro, hpos⟩ := hlentV x (hmemL x hx')
              have hl'' : (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)).lookup x =
                  some { vi with dead := true } := by
                unfold killPositions
                rw [lookup_markDead, lookup_markDead, hl]
                simp only [Option.map_some, Option.some.injEq, List.contains_iff_mem.mpr hx', ↓reduceIte]
                split <;> rfl
              refine Hoare.intro fun s' hI => ?_
              obtain ⟨b, hb⟩ := hI.inEnv hl''
              refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s6 e6 => ?_
              subst e6
              refine Hoare.pure' fun s7 e7 => ?_
              subst e7
              refine TInvN.update hI hl'' hro hb rfl rfl hI.ownInv (fun v' h => by cases h)
                (All2.refl'' (fun _ => ⟨rfl, rfl, rfl⟩) _) fun y vi' vi0 hy h0 => ?_
              rw [hy] at h0; cases h0
              refine ⟨fun _ => rfl, fun _ hd => hd, fun _ hd hp => absurd hx' (kill_live hy hd hp), fun hyx hd => ?_⟩
              subst hyx; rw [hl''] at hy; cases hy; simp at hd
            · exact Hoare.throw' fun s' h => ⟨_, h, hextP, hnoP⟩
        | _ => exact tpost_quiet hs2 heC hK.2 hoC hK.1

  · -- a `mutable` parameter carries a handle: the call lends `with mutable` owners of handles (#811)
    simp only [Classical.not_forall, Bool.not_eq_false] at hmh
    obtain ⟨q0, hq0, hm0, hh0⟩ := hmh
    have hW0 : ∀ (i : Nat) (p : Param) (x : String), fn.params[i]? = some p → args[i]? = some (.loan x) →
        ∃ vi, lookupVar Γ x = .ok vi ∧ LoanRole Γ (fn.params.all fun q => q.isMutable == q.ty.hasHandle) x vi ∧
          vi.ty.hasPosition = false ∧ fits vi.ty p.ty = true ∧ (vi.ty.hasHandle = true → vi.ty = p.ty) := by
      intro i p x hpi hai
      obtain ⟨_, _, _, vi, hlv, hlr, hpos, hf1, _, heq⟩ := hpar i p _ hpi hai
      exact ⟨vi, hlv, hlr, hpos, hf1, heq⟩
    have hsh : (fn.params.all fun q => q.isMutable == q.ty.hasHandle) = true := by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq0
      have hlt : i < args.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      obtain ⟨a, hai⟩ : ∃ a, args[i]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨x, rfl⟩ := (hmodeI i q0 a hi hai).mp hm0
      obtain ⟨vi, _, hlr, _, hf1, _⟩ := hW0 i q0 x hi hai
      rcases hlr with ⟨_, hnh⟩ | ⟨_, _, _, _, hs⟩
      · rw [fits_noHandle hf1 hnh] at hh0; cases hh0
      · exact hs
    have hmeq : ∀ q ∈ fn.params, q.isMutable = q.ty.hasHandle := fun q hq => by
      have := List.all_eq_true.mp hsh q hq; simpa using this
    have hlentQ : ∀ q ∈ fn.params, q.lent = q.isMutable := fun q hq => by
      unfold Param.lent; rw [← hmeq q hq, Bool.and_self]
    have hW : ∀ (i : Nat) (p : Param) (x : String), fn.params[i]? = some p → args[i]? = some (.loan x) →
        ∃ vi, Γ.lookup x = some vi ∧ vi.dead = false ∧ vi.role = .withOwner ∧ Γ.lentFrom x = false ∧
          vi.ty.hasPosition = false ∧ vi.ty = p.ty := by
      intro i p x hpi hai
      obtain ⟨vi, hlv, hlr, hpos, hf1, heq⟩ := hW0 i p x hpi hai
      obtain ⟨hl, hd⟩ := lookupVar_ok hlv
      have hpm : p.isMutable = true := (hmodeI i p _ hpi hai).mpr ⟨x, rfl⟩
      have hph : p.ty.hasHandle = true := by rw [← hmeq p (List.mem_of_getElem? hpi)]; exact hpm
      rcases hlr with ⟨_, hnh⟩ | ⟨_, hvh, hro, hlf, _⟩
      · rw [fits_noHandle hf1 hnh] at hph; cases hph
      · exact ⟨vi, hl, hd, hro, hlf, hpos, heq hvh⟩
    have hWm : ∀ x ∈ args.filterMap loanOf, ∃ (i : Nat) (p : Param), fn.params[i]? = some p ∧ args[i]? = some (Arg.loan x) := by
      intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hmemL x hx)
      have hlt : i < fn.params.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      exact ⟨i, _, List.getElem?_eq_getElem hlt, hi⟩
    have hnodup : (args.filterMap loanOf).Nodup :=
      nodup_of_eraseDups_length _ _ (Nat.le_refl _) hnd
    rw [execStmt]
    simp only []
    have hff : findFn cx f = pure fn := by unfold findFn; rw [hfindC]
    rw [hff, pure_bind]
    have hcm := checkModes_ok1 (fn := fn) (args := args) s hlen hmode hnd
    refine run_bind_cases (fun _ s1 h1 => ?_) (fun e1 s1 h1 => ?_)
    rotate_left
    · have := hcm s rfl; rw [h1] at this; exact this.elim
    have hs1e : s1 = s := by have := hcm s rfl; rw [h1] at this; exact this
    subst hs1e
    have hA := ihCA fc Γ s1 args hP hs.einv (fun a ha => checkArgs_typed hca _ (List.mem_map_of_mem ha))
    have heA := callArgs_env cx n args s1
    have hoA := (ownAt cx n).callArgs args s1 hs.ownInv
    refine run_bind_cases (fun vs s2 h2 => ?_) (fun e2 s2 h2 => ?_)
    rotate_left
    · rw [h2] at hA heA hoA
      exact tpost_quiet hs heA hA.2 hoA hA.1
    rw [h2] at hA heA hoA
    obtain ⟨hall, hl2⟩ := hA
    have hs2 : TInvN cx.prog Γ s2 L := hs.step heA hl2 hoA
    have hlenv : fn.params.length = vs.length := by
      have := hall.length'; simp at this; omega
    -- the value of a lent variable is its current value
    have hval : ∀ (i : Nat) x v, args[i]? = some (.loan x) → vs[i]? = some v →
        ∃ b, s2.env.lookup x = some b ∧ b.val = some v := by
      intro i x v hai hvi
      have hei : (args.map argExpr)[i]? = some (.var x) := by rw [List.getElem?_map, hai]; rfl
      rw [heA]
      exact (All2.getElem? (R := ArgFacts cx.prog fc Γ s1) hall hei hvi).2.1 x rfl
    have hown : ∀ x ∈ args.filterMap loanOf, ∃ vi, Γ.lookup x = some vi ∧ vi.role = .withOwner ∧
        Γ.lentFrom x = false ∧ ∃ b v, s2.env.lookup x = some b ∧ b.val = some v := by
      intro x hx
      obtain ⟨i, p, hpi, hai⟩ := hWm x hx
      obtain ⟨vi, hl, _, hro, hlf, _, _⟩ := hW i p x hpi hai
      have hlt : i < vs.length := by have := (List.getElem?_eq_some_iff.mp hpi).1; omega
      obtain ⟨b, hb, hv⟩ := hval i x _ hai (List.getElem?_eq_getElem hlt)
      exact ⟨vi, hl, hro, hlf, b, _, hb, hv⟩
    have hkill := ownedOf_killEnv hs.nd (args.filterMap loanOf) s2.env hnodup
      (fun x hx => let ⟨vi, h1, h2, _⟩ := hown x hx; ⟨vi, h1, h2⟩)
      (fun x hx => let ⟨_, _, _, _, h⟩ := hown x hx; h)
    have hlentEq : lentH fn.params vs = (args.filterMap loanOf).flatMap (loanG s2.env) :=
      lentH_loans fn.params args vs
        (All2.imp (fun e w h x he => by rw [heA]; exact h.2.1 x he) hall)
        (fun q a hm => by rw [hlentQ q (List.of_mem_zip hm).1]; exact hmode q a hm) hlen
    have hperm : (lentH fn.params vs ++ (ownedOf Γ (killEnv (args.filterMap loanOf) s2.env) ++ L)).Perm s2.live := by
      rw [hlentEq, ← List.append_assoc]; exact (hkill.append_right L).symm.trans hs2.own.symm
    have hwt := args_wt hpt hca hall
    -- the call, over the caller's live set split as the lent handles and the rest
    have hK := ihC fn vs s2 _ hfind' hnrel hlenv hwt (posArgs_of hpt hca hall) hperm
      (fun q v hm hlq i hi => by
        exfalso
        have hq := (List.of_mem_zip hm).1
        have hnm : q.isMutable = false := by rw [← hlentQ q hq]; exact hlq
        have hnh : q.ty.hasHandle = false := by rw [← hmeq q hq]; exact hnm
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
        rw [List.getElem?_zip_eq_some] at hk
        have hwv := All2.getElem? (R := fun (q : Param) v => WT cx.prog q.ty v) hwt hk.1 hk.2
        rw [WT.handles_nil hwv hnh] at hi; cases hi)
      (fun q v hm hlq => by
        have hq := (List.of_mem_zip hm).1
        have hpm : q.isMutable = true := by rw [← hlentQ q hq]; exact hlq
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
        rw [List.getElem?_zip_eq_some] at hk
        have hlt : k < args.length := by have := (List.getElem?_eq_some_iff.mp hk.1).1; omega
        obtain ⟨a, hak⟩ : ∃ a, args[k]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨x, rfl⟩ := (hmodeI k q a hk.1 hak).mp hpm
        obtain ⟨vi, hl, _, hro, _, _, heq⟩ := hW k q x hk.1 hak
        obtain ⟨b, hb, hv⟩ := hval k x v hak hk.2
        rw [← heq]; exact (hs2.bind x vi b hl hb).conf hro v hv)
      hoA
    have heC := callFn_env cx n fn vs s2
    have hoC := (ownAt cx n).call fn vs s2 hoA
    refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
    rotate_left
    · rw [attempt_run] at h3; cases h3
    rw [attempt_run] at h3
    revert hK heC hoC h3
    generalize (ExceptT.run (callFn cx n fn vs)).run s2 = pr
    obtain ⟨qc, sc⟩ := pr
    intro hK heC hoC h3
    have hq : q = qc := by have := congrArg Prod.fst h3; simp only at this; cases this; rfl
    have hs3 : s3 = sc := (congrArg Prod.snd h3).symm
    subst hq; subst hs3
    simp only at heC hoC
    cases q with
    | ok pr =>
        obtain ⟨res, finals⟩ := pr
        obtain ⟨hr1, _, hfin, _, hl3⟩ := hK
        have hnoh : handleOf res = [] := by
          cases hres : fn.result with
          | none =>
              rw [hres] at hr1
              cases res with
              | none => rfl
              | some _ => exact hr1.elim
          | some t =>
              rw [hres] at hr1
              cases res with
              | none => exact hr1.elim
              | some v =>
                  have ht : t.hasHandle = false := by rw [hres] at hrh; simpa using hrh
                  exact handleOf_nil (WT.handles_nil hr1 ht)
        rw [hnoh, List.nil_append] at hl3
        have hflen : finals.length = (args.filterMap loanOf).length := by
          rw [← hfin.length']; exact filterMut_length fn.params args hlen hmode
        have hpsf : ((args.filterMap loanOf).zip finals).map Prod.fst = args.filterMap loanOf :=
          List.map_fst_zip (by omega)
        have hpss : ((args.filterMap loanOf).zip finals).map Prod.snd = finals :=
          List.map_snd_zip (by omega)
        have hnd2 : (((args.filterMap loanOf).zip finals).map Prod.fst).Nodup := by rw [hpsf]; exact hnodup
        -- each copy-back: a `with mutable` owner receiving a final value of its own type, conformed
        have hfact : ∀ xw ∈ (args.filterMap loanOf).zip finals, ∃ vi, Γ.lookup xw.1 = some vi ∧
            vi.role = .withOwner ∧ Env.lentFrom Γ xw.1 = false ∧ vi.ty.hasPosition = false ∧
            WT cx.prog vi.ty xw.2 ∧ Conformed vi.ty xw.2 ∧
            ∃ b v, s2.env.lookup xw.1 = some b ∧ b.val = some v := by
          intro ⟨x, w⟩ hm
          obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
          rw [List.getElem?_zip_eq_some] at hk
          obtain ⟨i, p, hpi, hai, hfk⟩ := loans_params fn.params args hlen hmodeI k x hk.1
          have hfw := All2.getElem? (R := fun (q : Param) w => WT cx.prog q.ty w ∧ (q.lent = true → Conformed q.ty w))
            hfin hfk hk.2
          obtain ⟨vi, hl, _, hro, hlf, hpos, heq⟩ := hW i p x hpi hai
          have hpl : p.lent = true := by
            rw [hlentQ p (List.mem_of_getElem? hpi)]; exact (hmodeI i p _ hpi hai).mpr ⟨x, rfl⟩
          obtain ⟨_, _, _, _, hbv⟩ := hown x (List.mem_filterMap.mpr ⟨.loan x, List.mem_of_getElem? hai, rfl⟩)
          exact ⟨vi, hl, hro, hlf, hpos, by rw [heq]; exact hfw.1, by rw [heq]; exact hfw.2 hpl, hbv⟩
        dsimp only
        apply tpost_of_hoare
        refine Hoare.bind' (Hoare.conseq (Hoare.forInL (E := fun _ _ => False)
            (I := fun rest st => ∃ pre, pre ++ rest = (args.filterMap loanOf).zip finals ∧
              st = { s3 with env := loanBackEnv pre s3.env }) fun a rest => ?_)
          (fun st h => ⟨[], rfl, by subst h; rfl⟩) (fun _ _ h => h) (fun _ _ h => h.elim))
          fun _ => Hoare.pure' fun st h => ?_
        · obtain ⟨x, w⟩ := a
          refine Hoare.intro fun st ⟨pre, hpre, hst⟩ => ?_
          subst hst
          have hmem : (x, w) ∈ (args.filterMap loanOf).zip finals := by
            rw [← hpre]; exact List.mem_append_right _ (.head _)
          have hxpre : x ∉ pre.map Prod.fst := by
            have h0 := hnd2
            rw [← hpre, List.map_append, List.map_cons] at h0
            intro hx
            obtain ⟨_, _, hd⟩ := List.nodup_append.mp h0
            first | exact hd hx (.head _) | exact hd x hx x (.head _) rfl
          obtain ⟨vi, hl, hro, _, _, _, hconf, b, _, hb, _⟩ := hfact (x, w) hmem
          have hb3 : (loanBackEnv pre s3.env).lookup x = some b := by
            rw [lookup_loanBackEnv_ne hxpre, heC]; exact hb
          have hty : b.ty = some vi.ty :=
            (hs2.bind x vi b hl hb).typed (VarInfo.typedB_of_role (by rw [hro]; rfl))
          dsimp only
          refine Hoare.bind' (lookup_some (s0 := { s3 with env := loanBackEnv pre s3.env }) hb3).anyE
            fun b' => Hoare.intro fun s4 ⟨e4, eb⟩ => ?_
          subst e4; subst eb
          rw [hty]
          dsimp only
          refine Hoare.bind' (conformed_hoare hconf) fun w' => Hoare.intro fun s5 ⟨e5, ew⟩ => ?_
          subst e5; subst w'
          refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s6 e6 => ?_
          subst e6
          refine Hoare.pure' fun s7 e7 => ?_
          subst e7
          exact ⟨rfl, pre ++ [(x, w)], by rw [List.append_assoc]; exact hpre, by rw [loanBackEnv_append]⟩
        · obtain ⟨pre, hpre, hst⟩ := h
          rw [List.append_nil] at hpre
          subst hpre; subst hst
          have hlive : (loanOldH ((args.filterMap loanOf).zip finals) s2.env ++ s3.live).Perm
              (((args.filterMap loanOf).zip finals).flatMap (·.2.handles) ++ s2.live) := by
            rw [loanOldH_eq, hpsf, ← hlentEq, flatMap_snd Val.handles, hpss]; exact hl3
          have hR := TInvR.loanBackL (s := s2) (s' := { s3 with env := loanBackEnv ((args.filterMap loanOf).zip finals) s3.env })
            hs2.toTInvB.toR hnd2 hfact (by show loanBackEnv _ s3.env = _; rw [heC]) hlive
          have hN : TInvN cx.prog Γ { s3 with env := loanBackEnv ((args.filterMap loanOf).zip finals) s3.env } L :=
            ⟨hR.toB hoC⟩
          exact ⟨_, rfl, hN.killPositions _, hext', NoOwnerPushed.of_names (names_killPositions _ _)⟩
    | error e =>
        cases e with
        | panic p =>
            have hlv3 : s3.live.Perm (ownedOf Γ (killEnv (args.filterMap loanOf) s2.env) ++ L) :=
              (List.perm_append_left_iff _).mp ((hK.2 p rfl).trans hperm.symm)
            have hnmL : NDE (markDead Γ (args.filterMap loanOf)) := hs.nd.map fun _ => by dsimp only; split <;> rfl
            have hextP : Ext (Kof [Stmt.loanCall f args]).pan Γ
                (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)) :=
              ext_killPositions (ext_markDead (Ext.refl _ Γ) hlentK) hnmL hlcK
            have hnoP : NoOwnerPushed Γ (killPositions (markDead Γ (args.filterMap loanOf)) (args.filterMap loanOf)) :=
              NoOwnerPushed.of_names ((names_killPositions _ _).trans (same_markDead Γ _).same_names)
            dsimp only
            apply tpost_of_hoare
            refine Hoare.bind' (Hoare.conseq (Hoare.forInL (E := fun _ _ => False)
                (I := fun rest st => ∃ pre, pre ++ rest = args.filterMap loanOf ∧
                  st = { s3 with env := killEnv pre s3.env }) fun x rest => ?_)
              (fun st h => ⟨[], rfl, by subst h; rfl⟩) (fun _ _ h => h) (fun _ _ h => h.elim)) fun _ => ?_
            · refine Hoare.intro fun st ⟨pre, hpre, hst⟩ => ?_
              subst hst
              refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s6 e6 => ?_
              subst e6
              refine Hoare.pure' fun s7 e7 => ?_
              subst e7
              exact ⟨rfl, pre ++ [x], by rw [List.append_assoc]; exact hpre, by rw [killEnv_append]⟩
            · refine Hoare.throw' fun st ⟨pre, hpre, hst⟩ => ?_
              rw [List.append_nil] at hpre
              subst hpre; subst hst
              have hR := TInvR.markDeadL (xs := args.filterMap loanOf) (s := s2)
                (s' := { s3 with env := killEnv (args.filterMap loanOf) s3.env }) hs2.toTInvB.toR
                (fun x hx => let ⟨vi, h1, h2, h3, b, _, hb, _⟩ := hown x hx; ⟨vi, h1, h2, h3, b, hb⟩)
                (by show killEnv _ s3.env = _; rw [heC])
                (by show s3.live.Perm _; rw [ownedOf_markDead]; show s3.live.Perm (ownedOf Γ (killEnv _ s3.env) ++ L)
                    rw [heC]; exact hlv3)
              have hN : TInvN cx.prog (markDead Γ (args.filterMap loanOf))
                  { s3 with env := killEnv (args.filterMap loanOf) s3.env } L := ⟨hR.toB hoC⟩
              exact ⟨_, hN.killPositions _, hextP, hnoP⟩
        | _ => exact tpost_quiet hs2 heC (fun _ h => by cases h) hoC hK.1
end loan

end Core
