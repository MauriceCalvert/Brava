/-
Featherweight Brava — T1 and T2 for statements: what each completion guarantees.

`TPost`: a statement or block `b`, run from a frame where `TInvN p Γ s L` (`TInvB` without borrowers, stage C3 of
`HANDLE_CONTAINERS_PLAN.md`) holds and checked as `r`,
is never stuck; it falls through only when `Check` said it could (`r = some Γ'`), leaves a loop only
inside one, returns only a value of the declared result type, and on every completion the
invariant holds again for some `Γ'` that `Check`'s rules reach from `Γ` (`Ext`).
-/
import Featherweight.T1Borrow

namespace Core

open Core.Proof

/-! ## Definitions -/

/-- No owner was pushed: a binding of `Γ'` that `Γ` lacks owns nothing. -/
def NoOwnerPushed (Γ Γ' : Env) : Prop := ∀ x vi, Γ'.lookup x = some vi → Γ.lookup x = none → vi.role ≠ .withOwner

/-- Every `mutable` parameter is live (finding #412). -/
def MutLive (fn : Fn) (Γ : Env) : Prop :=
  ∀ q ∈ fn.params, q.isMutable = true → ∃ vi, Γ.lookup q.name = some vi ∧ vi.dead = false

/-- The names `xs` are live in `Γ`: at a loop-back, those the loop's head takes live (`fc.back`), at an
`exit`, those its end takes live (`fc.exitBack`) (`liveIn`, R-00-MUTABLE-20). -/
def LiveAt (xs : List String) (Γ : Env) : Prop := ∀ x ∈ xs, ∀ vi, Γ.lookup x = some vi → vi.dead = false

theorem liveIn_ok {xs : List String} {Γ : Env} {u : Unit} (h : liveIn xs Γ = .ok u) : LiveAt xs Γ := by
  intro x hx vi hl
  unfold liveIn at h
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hf
    have := List.find?_eq_none.mp hf x hx
    rw [hl] at this
    simpa using this

theorem atJump_live {xs : List String} {Γ : Env} {r : Option Env} (h : atJump xs Γ = .ok r) : LiveAt xs Γ := by
  unfold atJump at h
  cases hl : liveIn xs Γ with
  | error e => simp [hl, bind, Except.bind] at h
  | ok u => exact liveIn_ok hl

/-- A point reached inside `b`, started from `Γ`. -/
def AtP (p : Program) (b : List Stmt) (Γ : Env) (L : List HandleId) (Γ' : Env) (s' : St) : Prop :=
  TInvN p Γ' s' L ∧ Ext (Kof b) Γ Γ' ∧ NoOwnerPushed Γ Γ'

/-- A point reached, for the kills `K` (`AtP` and `AtPP` are instances). -/
def AtK (p : Program) (K : Kills) (Γ : Env) (L : List HandleId) (Γ' : Env) (s' : St) : Prop :=
  TInvN p Γ' s' L ∧ Ext K Γ Γ' ∧ NoOwnerPushed Γ Γ'

/-- A panic point reached inside `b`: as `AtP`, with every name `b` lends possibly dead
(R-00-MUTABLE-20). -/
def AtPP (p : Program) (b : List Stmt) (Γ : Env) (L : List HandleId) (Γ' : Env) (s' : St) : Prop :=
  TInvN p Γ' s' L ∧ Ext (Kof b).pan Γ Γ' ∧ NoOwnerPushed Γ Γ'

theorem AtP.toP {p : Program} {b : List Stmt} {Γ Γ' : Env} {L : List HandleId} {s' : St}
    (h : AtP p b Γ L Γ' s') : AtPP p b Γ L Γ' s' := ⟨h.1, h.2.1.toPan, h.2.2⟩

/-- The handles the bindings of a frame hold that are not its owners' lie in `L` (`TInv.outer`,
with `L` given separately). A `return` keeps it for the frame without the returned handles, so a
release panic that abandons the returned value can release it (R-15-WITH-20). -/
def OuterIn (Γ : Env) (env : List (String × Binding)) (L : List HandleId) : Prop :=
  (∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
    (vi.dead = false ∨ vi.role ≠ .readOnly) → env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L) ∧
  BorrowIn Γ env L

/-- `OuterIn` seen from outside a scope. -/
theorem OuterIn.pop {Γ Γ' : Env} {env0 env : List (String × Binding)} {L : List HandleId} {K : Kills}
    (h : OuterIn Γ' env L) (hext : Ext K Γ Γ') (hnd : NDE Γ') (hn0 : env0.length = Γ.length)
    (hn : env.map Prod.fst = Γ'.map Prod.fst) :
    OuterIn (restrict Γ Γ') (kept env0 env) L := by
  have hnde : ND env := by unfold ND; rw [hn]; exact hnd
  refine ⟨fun x vi b v hx hr hno hd hb hv => h.1 x vi b v ?_ hr hno hd ?_ hv, h.2.pop hext hnd hn0 hn⟩
  · have := lookup_of_suffix (pre := pushed Γ Γ') (by
      unfold NDE at hnd; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd) hx
    rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this
  · have := lookup_of_suffix (pre := pushed env0 env) (by rw [pushed_kept]; exact hnde) hb
    rwa [pushed_kept] at this

/-- A `return v` from inside `b`: a value of the declared type, valid for its positions, the
`mutable` parameters live, the value already bound to the type unless it holds no handle (a returned
owner's value was bound by its `with`), and the owner table holding the returned handles (if any) beside what the
frame owns. In front of the frame there may be the destination of a `move`. -/
def RetP (p : Program) (fc : FnCx) (Γ : Env) (L : List HandleId) (b : List Stmt) (v : Val) (s' : St) : Prop :=
  ∃ t Γ' pre envA, fc.fn.result = some t ∧ WT p t v ∧ s'.env = pre ++ envA ∧ pre.length ≤ 1 ∧
    (∀ y ∈ pre.map Prod.fst, Γ'.lookup y = none ∧ y ≠ "result") ∧
    AtP p b Γ (handleOf (some v) ++ L) Γ' { s' with env := envA } ∧ ValTy envA t v ∧ MutLive fc.fn Γ' ∧
    (Conformed t v ∨ t.hasHandle = false) ∧ OuterIn Γ' envA L

/-- What a run of `b`, checked as `r`, guarantees on each completion. -/
def TPost (p : Program) (fc : FnCx) (Γ : Env) (L : List HandleId) (b : List Stmt) (r : Option Env) :
    Except Signal Unit × St → Prop
  | (.ok _, s') => ∃ Γ', r = some Γ' ∧ AtP p b Γ L Γ' s'
  | (.error .next, s') => fc.loopDepth ≠ 0 ∧ ∃ Γ', LiveAt fc.back Γ' ∧ AtP p b Γ L Γ' s'
  | (.error .exit, s') => fc.loopDepth ≠ 0 ∧ ∃ Γ', LiveAt fc.exitBack Γ' ∧ AtP p b Γ L Γ' s'
  | (.error (.panic _), s') => ∃ Γ', AtPP p b Γ L Γ' s'
  | (.error (.ret v), s') => RetP p fc Γ L b v s'
  | (.error .fatal, _) => True
  | (.error .fuel, _) => True
  | (.error (.stuck _), _) => False


/-! ## Points -/

theorem pushed_self {β : Type} (l : List (String × β)) : pushed l l = [] := by simp [pushed]

theorem NoOwnerPushed.refl (Γ : Env) : NoOwnerPushed Γ Γ := fun _ _ h h' => by rw [h'] at h; cases h

theorem pushed_cons {β : Type} (l : List (String × β)) (q : String × β) : pushed l (q :: l) = [q] := by
  simp [pushed]

theorem AtP.refl {p : Program} {b : List Stmt} {Γ : Env} {L : List HandleId} {s : St} (h : TInvN p Γ s L) :
    AtP p b Γ L Γ s := ⟨h, Ext.refl _ Γ, NoOwnerPushed.refl Γ⟩

/-- A quiet completion that keeps the frame and the owner table. -/
theorem tpost_quiet {p : Program} {fc : FnCx} {Γ : Env} {L : List HandleId} {b : List Stmt} {r : Option Env}
    {s s' : St} {e : Signal} (h : TInvN p Γ s L) (he : s'.env = s.env) (hl : ∀ q, e = .panic q → s'.live.Perm s.live)
    (ho : OwnInv s') (hs : ESig e) : TPost p fc Γ L b r (.error e, s') := by
  cases e with
  | panic q => exact ⟨Γ, (AtP.refl (b := b) (h.step he (hl q rfl) ho)).toP⟩
  | fatal => trivial
  | fuel => trivial
  | _ => exact hs.elim

theorem handleOf_none_of {p : Program} {t : Ty} {v : Val} (ht : t.hasHandle = false) (hw : WT p t v) :
    handleOf (some v) = [] := handleOf_nil (WT.handles_nil hw ht)

theorem NoOwnerPushed.trans {K : Kills} {Γ Γb Γ' : Env} (h1 : NoOwnerPushed Γ Γb) (h2 : NoOwnerPushed Γb Γ')
    (hext : Ext K Γb Γ') (hnd : NDE Γ') : NoOwnerPushed Γ Γ' := by
  intro x vi hx hΓ
  cases hb : Γb.lookup x with
  | none => exact h2 x vi hx hb
  | some w =>
      obtain ⟨w', hw', _, _, hro, _⟩ := hext.lookup hnd hb
      rw [hx] at hw'; cases hw'
      simp only at hro
      rw [hro]; exact h1 x w hb hΓ

theorem lookup_append_some {β : Type} {x : String} {b : β} :
    ∀ {l1 l2 : List (String × β)}, l1.lookup x = some b → (l1 ++ l2).lookup x = some b
  | [], _, h => by simp at h
  | (y, c) :: l1, l2, h => by
      by_cases hy : x = y
      · subst hy; simp at h ⊢; exact h
      · rw [List.cons_append, lookup_cons_ne hy]; rw [lookup_cons_ne hy] at h; exact lookup_append_some h

/-- A binding pushed in front of `Γ` is found in `Γ'` and not in `Γ`. -/
theorem pushed_mem {K : Kills} {Γ Γ' : Env} (hext : Ext K Γ Γ') (hnd : NDE Γ') {x : String} {vi : VarInfo}
    (h : (x, vi) ∈ pushed Γ Γ') : Γ'.lookup x = some vi ∧ Γ.lookup x = none := by
  have hsplit : pushed Γ Γ' ++ restrict Γ Γ' = Γ' := pushed_kept Γ Γ'
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := (ext_restrict hext).rv_names
  have hnd' := hnd
  unfold NDE at hnd'
  rw [← hsplit, List.map_append] at hnd'
  have hxp : x ∈ (pushed Γ Γ').map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h
  refine ⟨?_, ?_⟩
  · have hl : (pushed Γ Γ').lookup x = some vi := lookup_of_mem_nd (List.nodup_append.mp hnd').1 h
    rw [← hsplit]; exact lookup_append_some hl
  · cases hΓ : Γ.lookup x with
    | none => rfl
    | some w =>
        exfalso
        have hxr : x ∈ (restrict Γ Γ').map Prod.fst := hmn ▸ mem_names_of_lookup hΓ
        exact (List.nodup_append.mp hnd').2.2 x hxp x hxr rfl

/-- The function's parameters are bindings of `Γ`, and so is the list of a position result
(`checkFn`). -/
structure ResIn (fc : FnCx) (Γ : Env) : Prop where
  res : ∀ t, fc.fn.result = some t → t.positionOk = true ∧ ∀ xs, t.positionList? = some xs → (Γ.lookup xs).isSome
  params : ∀ q ∈ fc.fn.params, (Γ.lookup q.name).isSome
  /-- A `mutable` parameter is `plain`, or a lent owner (`FnCx.lentParam`, #811). -/
  mutPlain : ∀ q ∈ fc.fn.params, q.isMutable = true → ∀ vi, Γ.lookup q.name = some vi →
    vi.role = .plain ∨ (vi.role = .withOwner ∧ fc.lentParam q.name = true)
  /-- The result type's records are released by their own `release` (`relTyOk`): a returned value a
  release panic abandons is released by its units (R-15-WITH-20). -/
  relRes : ∀ t, fc.fn.result = some t → relTyOk fc.prog t = true

theorem isSome_ext {K : Kills} {Γ Γ' : Env} (hext : Ext K Γ Γ') (hnd : NDE Γ') {x : String}
    (h : (Γ.lookup x).isSome) : (Γ'.lookup x).isSome := by
  obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨vi', hl, _⟩ := hext.lookup hnd hvi
  rw [hl]; rfl

theorem ResIn.ext {fc : FnCx} {K : Kills} {Γ Γ' : Env} (h : ResIn fc Γ) (hext : Ext K Γ Γ') (hnd : NDE Γ') :
    ResIn fc Γ' :=
  ⟨fun t ht => ⟨(h.res t ht).1, fun xs hx => isSome_ext hext hnd ((h.res t ht).2 xs hx)⟩,
    fun q hq => isSome_ext hext hnd (h.params q hq), fun q hq hm vi' hl' => by
      obtain ⟨vi, hl⟩ := Option.isSome_iff_exists.mp (h.params q hq)
      obtain ⟨vi'', hl'', _, _, hro, _⟩ := hext.lookup hnd hl
      rw [hl'] at hl''; cases hl''
      simp only at hro; rw [hro]; exact h.mutPlain q hq hm vi hl, h.relRes⟩

/-- Statements of fuel `n` are never stuck. -/
def StmtOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (L : List HandleId) (stm : Stmt) (r : Option Env),
    fc.prog = cx.prog → TInvN cx.prog Γ s L → ResIn fc Γ → checkStmt fc Γ stm = .ok r →
    TPost cx.prog fc Γ L [stm] r ((ExceptT.run (execStmt cx n stm)).run s)

/-- Blocks of fuel `n` are never stuck. -/
def BlockOK1 (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fc : FnCx) (Γ : Env) (s : St) (L : List HandleId) (b : List Stmt) (r : Option Env),
    fc.prog = cx.prog → TInvN cx.prog Γ s L → ResIn fc Γ → checkBlock fc Γ b = .ok r →
    TPost cx.prog fc Γ L b r ((ExceptT.run (execBlock cx n b)).run s)

/-! ## Leaving a scope -/

/-- **A point inside a scope, seen from outside once the scope is left.** -/
theorem atP_pop {p : Program} {b b' : List Stmt} {Γ Γb Γ' : Env} {L L0 : List HandleId} {s0 s1 : St}
    (h0 : TInvN p Γ s0 L0) (hΓb : Ext (Kof b') Γ Γb) (hnob : NoOwnerPushed Γ Γb) (hK : KSub b (Kof b'))
    (ha : AtP p b Γb L Γ' s1) :
    AtP p b' Γ L (restrict Γ Γ') { s1 with env := kept s0.env s1.env } := by
  obtain ⟨hT, he, hno⟩ := ha
  have hext' : Ext (Kof b') Γ Γ' := hΓb.trans (Ext.mono hK he)
  have hno' : NoOwnerPushed Γ Γ' := hnob.trans hno he hT.nd
  refine ⟨TInvN.pop h0 hT hext' fun x vi c hm hr _ => ?_, ⟨[], _, rfl, ext_restrict hext'⟩, fun x vi hx hΓ => ?_⟩
  · obtain ⟨h1, h2⟩ := pushed_mem hext' hT.nd hm
    exact absurd hr (hno' x vi h1 h2)
  · have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := (ext_restrict hext').rv_names
    have := isSome_iff_mem.mpr (hmn ▸ mem_names_of_lookup hx)
    rw [hΓ] at this; cases this

/-- `atP_pop` for a panic point. -/
theorem atPP_pop {p : Program} {b b' : List Stmt} {Γ Γb Γ' : Env} {L L0 : List HandleId} {s0 s1 : St}
    (h0 : TInvN p Γ s0 L0) (hΓb : Ext (Kof b') Γ Γb) (hnob : NoOwnerPushed Γ Γb) (hK : KSub b (Kof b'))
    (ha : AtPP p b Γb L Γ' s1) :
    AtPP p b' Γ L (restrict Γ Γ') { s1 with env := kept s0.env s1.env } := by
  obtain ⟨hT, he, hno⟩ := ha
  have hext' : Ext (Kof b').pan Γ Γ' := hΓb.toPan.trans (Ext.monoP hK he)
  have hno' : NoOwnerPushed Γ Γ' := hnob.trans hno he hT.nd
  refine ⟨TInvN.pop h0 hT hext' fun x vi c hm hr _ => ?_, ⟨[], _, rfl, ext_restrict hext'⟩, fun x vi hx hΓ => ?_⟩
  · obtain ⟨h1, h2⟩ := pushed_mem hext' hT.nd hm
    exact absurd hr (hno' x vi h1 h2)
  · have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := (ext_restrict hext').rv_names
    have := isSome_iff_mem.mpr (hmn ▸ mem_names_of_lookup hx)
    rw [hΓ] at this; cases this

theorem kept_append {β : Type} {l0 pre l : List (String × β)} (h : l0.length ≤ l.length) :
    kept l0 (pre ++ l) = kept l0 l := by
  unfold kept
  simp only [List.length_append]
  rw [show pre.length + l.length - l0.length = pre.length + (l.length - l0.length) by omega]
  exact List.drop_length_add_append (l.length - l0.length)

theorem LiveAt.pop {xs : List String} {Γ Γ' : Env} (h : LiveAt xs Γ') (hnd : NDE Γ') :
    LiveAt xs (restrict Γ Γ') := fun x hx vi hl => h x hx vi (by
  have := lookup_of_suffix (pre := pushed Γ Γ') (by
    unfold NDE at hnd; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd) hl
  rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this)

/-- **Completions through a scope.** What a block run in a scope opened in frame `Γ` guarantees,
seen by the statement around it once the scope's bindings are dropped. -/
theorem tpost_scope {p : Program} {fc : FnCx} {Γ Γb : Env} {L : List HandleId} {b b' : List Stmt}
    {rb : Option Env} {s0 s1 : St} {q : Except Signal Unit}
    (h0 : TInvN p Γ s0 L) (hres : ResIn fc Γ) (hΓb : Ext (Kof b') Γ Γb) (hnob : NoOwnerPushed Γ Γb)
    (hK : KSub b (Kof b')) (hB : TPost p fc Γb L b rb (q, s1)) :
    TPost p fc Γ L b' (rb.map (restrict Γ)) (q, { s1 with env := kept s0.env s1.env }) := by
  cases q with
  | ok u =>
      obtain ⟨Γ', rfl, ha⟩ := hB
      exact ⟨_, rfl, atP_pop h0 hΓb hnob hK ha⟩
  | error e =>
      cases e with
      | next =>
          obtain ⟨hd, Γ', hbl, ha⟩ := hB
          exact ⟨hd, _, hbl.pop ha.1.nd, atP_pop h0 hΓb hnob hK ha⟩
      | exit =>
          obtain ⟨hd, Γ', hbl, ha⟩ := hB
          exact ⟨hd, _, hbl.pop ha.1.nd, atP_pop h0 hΓb hnob hK ha⟩
      | panic q => exact ⟨_, atPP_pop h0 hΓb hnob hK hB.choose_spec⟩
      | fatal => trivial
      | fuel => trivial
      | stuck m => exact hB.elim
      | ret v =>
          obtain ⟨t, Γ', pre, envA, hrt, hw, henv, hpl, hpre, ha, hvt, hml, hcfr, hout⟩ := hB
          have hext' : Ext (Kof b') Γ Γ' := hΓb.trans (Ext.mono hK ha.2.1)
          have hlenA : s0.env.length ≤ envA.length := by
            obtain ⟨fr, m, hfm, hall⟩ := hext'
            have e1 : envA.length = Γ'.length := by simpa using congrArg List.length ha.1.names
            have e2 : s0.env.length = Γ.length := by simpa using congrArg List.length h0.names
            rw [e1, e2, hfm, List.length_append, ← hall.length']; omega
          have hk : kept s0.env s1.env = kept s0.env envA := by rw [henv]; exact kept_append hlenA
          have hap := atP_pop (s1 := { s1 with env := envA }) h0 hΓb hnob hK ha
          refine ⟨t, restrict Γ Γ', [], kept s0.env envA, hrt, hw, by simp [hk], by simp,
            fun y hy => by simp at hy, by simpa [hk] using hap, ?_, ?_, hcfr, ?_⟩
          · have hnd := ha.1.ndEnv
            have hkn : (kept s0.env envA).map Prod.fst = Γ.map Prod.fst :=
              hap.1.names.trans (ext_restrict hext').rv_names
            refine ValTy.move (hres.res t hrt).1 (fun xs hxs c hc => ?_) hvt
            have hxk : xs ∈ (kept s0.env envA).map Prod.fst :=
              hkn ▸ isSome_iff_mem.mp ((hres.res t hrt).2 xs hxs)
            obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxk)
            have := lookup_of_suffix (pre := pushed s0.env envA) (by rw [pushed_kept]; exact hnd) hc'
            rw [pushed_kept, hc] at this; cases this; exact hc'
          · intro q hq hm
            obtain ⟨vi, hl, hd⟩ := hml q hq hm
            obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (hres.params q hq)
            exact ⟨vi, restrict_lookup_of hext' ha.1.nd hl0 hl, hd⟩
          · exact hout.pop hext' ha.1.nd (by simpa using congrArg List.length h0.names) ha.1.names

/-- An expression's abrupt completion, as a statement's. -/
theorem tpost_expr_err {p : Program} {fc : FnCx} {Γ : Env} {L : List HandleId} {b : List Stmt} {r : Option Env}
    {cx : Ctx} {n : Nat} {e : Expr} {s s1 : St} {err : Signal} {T : Ty} (hs : TInvN p Γ s L)
    (h1 : (ExceptT.run (evalExpr cx n e)).run s = (.error err, s1)) (hE : EPost1 p s T (.error err, s1)) :
    TPost p fc Γ L b r (.error err, s1) := by
  have ho := (ownAt cx n).expr e s hs.ownInv
  rw [h1] at ho
  exact tpost_quiet hs (env_expr h1) hE.2 ho hE.1

end Core
