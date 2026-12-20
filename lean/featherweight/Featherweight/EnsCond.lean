/-
Featherweight Brava — a callee's `ensure` at the binding of its result and at every occurrence of
its call atom (findings #804, #756, #814 item 3 and (c)(2), R-11-ENSURE-1, R-11-PARAM).

A call returns only after every `ensure` evaluated to `true` in the frame where `result` holds the
returned value and each parameter the body does not assign holds its argument bound to the
parameter's type (`callFn_run`). The facts of the callee's `ensure` therefore hold there
(`condF_ok`) and, renamed to the caller (`result` to the variable bound or to the call atom,
each such parameter to its argument variable), of the caller's frame (`ens_facts_hold`,
`atomEns_holds`). `condFactsC_sound` proves the facts `condFactsC` gives an evaluated condition.
-/
import Featherweight.ExprRen
import Featherweight.Frame

namespace Core

open Core.Proof Core.Proof.RelDom

/-- Related frames have related bindings, name by name. -/
theorem All2.lookup_vrel {A : List String} : ∀ {e e' : List (String × Binding)}, All2 (VRel A) e e' →
    ∀ {x : String} {b' : Binding}, e'.lookup x = some b' → ∃ b, e.lookup x = some b ∧ VRel A (x, b) (x, b')
  | _, _, .nil, _, _, h => by simp at h
  | (y, b) :: _, (y', b') :: _, .cons hv rs, x, c, h => by
      obtain ⟨hn, ht, hval⟩ := hv
      have hn : y' = y := hn
      subst y'
      simp only [List.lookup_cons] at h ⊢
      split at h
      · rename_i hx
        have hx : x = y := by simpa using hx
        subst hx
        cases h
        exact ⟨b, by simp, rfl, ht, hval⟩
      · exact All2.lookup_vrel rs h


/-! ## Small facts -/

theorem checkPos_stp : ∀ (t : Ty) (v : Val), StPres (checkPos t v)
  | .position xs, .int n => by
      unfold checkPos
      exact StPres.bind' (lookup_st _) fun _ => by stp
  | .opt t, .some v => by unfold checkPos; exact checkPos_stp t v
  | t, v => by
      unfold checkPos
      split
      · exact StPres.bind' (lookup_st _) fun _ => by stp
      · exact checkPos_stp _ _
      · exact StPres.pure' _

theorem lookup_append_of_not_mem' {β : Type} {x : String} :
    ∀ {l1 l2 : List (String × β)}, x ∉ l1.map Prod.fst → (l1 ++ l2).lookup x = l2.lookup x
  | [], _, _ => rfl
  | (y, a) :: l1, l2, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, List.lookup_cons]
      have : (x == y) = false := by simpa using h.1
      simp only [this]
      exact lookup_append_of_not_mem' h.2

theorem mem_names_of_lookup' {β : Type} {l : List (String × β)} {x : String} {b : β}
    (h : l.lookup x = some b) : x ∈ l.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) (List.lookup_mem' h)

theorem All2.vrel_names' {A : List String} : ∀ {e e' : List (String × Binding)}, All2 (VRel A) e e' →
    e'.map Prod.fst = e.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons r rs => by simp [r.1, All2.vrel_names' rs]

/-- A binding of the frame at the end of a block is related to the one at its start. -/
theorem end_lookup' {A : List String} {env1 envs : List (String × Binding)} (hfr : Frame A env1 envs)
    {x : String} (hx : x ∈ env1.map Prod.fst) {b : Binding} (hb : envs.lookup x = some b) :
    ∃ b0, env1.lookup x = some b0 ∧ VRel A (x, b0) (x, b) := by
  obtain ⟨⟨pre, rest, rfl, hall⟩, hnd⟩ := hfr
  have hxr : x ∈ rest.map Prod.fst := by rw [All2.vrel_names' hall]; exact hx
  have hxp : x ∉ pre.map Prod.fst := by
    intro hp
    have hnd' : ((pre ++ rest).map Prod.fst).Nodup := hnd
    rw [List.map_append] at hnd'
    exact (List.nodup_append.mp hnd').2.2 x hp x hxr rfl
  rw [lookup_append_of_not_mem' hxp] at hb
  exact All2.lookup_vrel hall hb

theorem nd_cons_of_lookup {x : String} {b : Binding} {env : List (String × Binding)} (hnd : ND env)
    (hl : env.lookup x = none) : ND ((x, b) :: env) := by
  unfold ND at *
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, hnd⟩
  obtain ⟨⟨y, c⟩, hmem, hy⟩ := List.mem_map.mp hm
  simp only at hy
  subst hy
  have := List.lookup_isSome_of_mem' hmem
  rw [hl] at this
  cases this

theorem numRen_confId {t : Ty} (h : t.numRen = true) : t.confId = true := by
  cases t <;> simp_all [Ty.numRen, Ty.confId]

theorem numAV_powAV (v : AVal) : numAV (powAV v) = true := by
  unfold powAV
  split
  · split <;> simp [numAV, Itv.pt]
  · simp [numAV]

theorem numRen_not_lenRen {t : Ty} (h : t.numRen = true) : t.lenRen = false := by
  cases t <;> simp_all [Ty.numRen, Ty.lenRen]

/-- Binding to a numeric type yields a number. -/
theorem conf_numeric {t : Ty} {v w : Val} (ht : t.numRen = true) (h : ConfOK t v w) :
    ∃ m, RelDom.numOf w = some m := by
  have hw := conf_num ht h
  subst hw
  obtain ⟨s1, s2, h⟩ := h
  cases w with
  | int n => exact ⟨n, rfl⟩
  | dec u p => exact ⟨u, rfl⟩
  | _ =>
    exfalso
    cases t <;> simp [Ty.numRen] at ht <;>
      simp [conform, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
        StateT.pure] at h <;> exact absurd (congrArg Prod.fst h) (by simp)

/-- Binding to a list type (a string is one) yields a list. -/
theorem conf_lenshape {t : Ty} {v w : Val} (ht : t.lenRen = true) (h : ConfOK t v w) :
    ∃ ls, w = .list ls := by
  obtain ⟨s1, s2, h⟩ := h
  cases t with
  | list el =>
    cases v with
    | list ls =>
        obtain ⟨ls', rfl, _⟩ := conform_list_len h
        exact ⟨ls', rfl⟩
    | _ =>
        simp [conform, stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure,
          StateT.pure] at h
        exact absurd (congrArg Prod.fst h) (by simp)
  | _ => simp [Ty.lenRen] at ht

theorem numAV_count {w : Val} (h : ∃ ls, w = .list ls) :
    numAV (fieldAV (avalOf w) countF) = true ∧ ∃ m, stepV (some w) countF = some (.int m) := by
  obtain ⟨ls, rfl⟩ := h
  exact ⟨by simp [avalOf, fieldAV, numAV, Itv.pt], _, by simp [stepV]; rfl⟩

theorem lookup_map_key {β γ : Type} (g : String → β → γ) :
    ∀ (l : List (String × β)) (p : String),
      (l.map fun e => (e.1, g e.1 e.2)).lookup p = (l.lookup p).map (g p)
  | [], _ => rfl
  | (k, b) :: l, p => by
      simp only [List.map_cons, List.lookup_cons]
      by_cases h : p = k
      · subst h; simp
      · have : (p == k) = false := beq_false_of_ne h
        simp only [this]
        exact lookup_map_key g l p

theorem lookup_filter_key {β : Type} (g : String → Bool) :
    ∀ (l : List (String × β)) (p : String) (b : β),
      (l.filter fun e => g e.1).lookup p = some b → l.lookup p = some b ∧ g p = true
  | [], _, _, h => by simp at h
  | (k, c) :: l, p, b, h => by
      by_cases hk : g k = true
      · rw [List.filter_cons_of_pos (by simpa using hk)] at h
        simp only [List.lookup_cons] at h
        split at h
        · rename_i hpk
          cases h
          have : p = k := by simpa using hpk
          subst this
          exact ⟨by simp, hk⟩
        · rename_i hpk
          have hpk' : (p == k) = false := by simpa using hpk
          obtain ⟨h1, h2⟩ := lookup_filter_key g l p b h
          refine ⟨?_, h2⟩
          simp only [List.lookup_cons, hpk']
          exact h1
      · rw [List.filter_cons_of_neg (by simpa using hk)] at h
        obtain ⟨h1, h2⟩ := lookup_filter_key g l p b h
        refine ⟨?_, h2⟩
        simp only [List.lookup_cons]
        have hpk : (p == k) = false := by
          apply beq_false_of_ne; rintro rfl; exact hk h2
        simp only [hpk]
        exact h1

/-- A caller variable a call's renaming names is an argument of the call. -/
theorem argRen_names {fn : Fn} {names : List (Option String)} {p y : String} {t : Ty}
    (h : (argRen fn names).lookup p = some (y, t)) : some y ∈ names := by
  obtain ⟨⟨q, o⟩, hm, he⟩ := List.mem_filterMap.mp (lookup_mem_str h)
  obtain ⟨y', rfl, hy⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at hy
  obtain ⟨_, rfl, _⟩ := hy
  exact (List.of_mem_zip hm).2

/-- The facts that rename, renamed, hold of a valuation through which each renamed atom reads
the caller's: only the facts that rename need to hold. -/
theorem renFacts_holds' {σ : List (String × String × Ty)} {ρ ρ' : Atom → Int}
    (hr : ∀ a b, renAtom σ a = some b → ρ a = ρ' b) {fs : Facts}
    (h : ∀ f ∈ fs, ∀ f', renLin σ f = some f' → f.eval ρ ≤ 0) :
    Holds ρ' (renFacts σ fs) := by
  intro f' hf'
  obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp hf'
  have := h f hf f' hfe
  unfold renLin at hfe
  obtain ⟨ts', hts, rfl⟩ := Option.map_eq_some_iff.mp hfe
  simp only [Lin.eval] at this ⊢
  rw [renTs_eval hr _ _ hts]
  exact this

/-! ## The run of a call -/

/-- Binding parameters keeps the names distinct and every value already in the frame, and binds
each parameter to its argument as `conform` binds it. -/
theorem bp_vals : ∀ (L : List (Param × Val)) (s s' : St) (u : PUnit),
    ND s.env →
    (ExceptT.run (forIn L PUnit.unit bpStep)).run s = (.ok u, s') →
    ND s'.env ∧
    (∀ x v, (s.env.lookup x).bind (·.val) = some v → (s'.env.lookup x).bind (·.val) = some v) ∧
    ∀ qv ∈ L, ∃ w, ConfOK qv.1.ty qv.2 w ∧ (s'.env.lookup qv.1.name).bind (·.val) = some w
  | [], s, s', u, hnd, h => by
      simp only [List.forIn_nil] at h
      cases h
      exact ⟨hnd, fun _ _ h => h, fun _ h => by cases h⟩
  | (q, va) :: L, s, s', u, hnd, h => by
      rw [List.forIn_cons] at h
      obtain ⟨r, s1, h1, h2⟩ := bind_ok h
      unfold bpStep at h1
      obtain ⟨w, s2, hc, h3⟩ := bind_ok h1
      have hcf : ConfOK q.ty va w := ⟨s, s2, hc⟩
      have hs2 := stpres_ok (conform_st q.ty va) hc
      rw [hs2] at h3
      obtain ⟨_, s3, hp, h4⟩ := bind_ok h3
      have hs3 := stpres_ok (checkPos_stp q.ty w) hp
      rw [hs3] at h4
      obtain ⟨_, s4, hd1, h5⟩ := bind_ok h4
      obtain ⟨hn1, he1⟩ := declare_run hd1
      obtain ⟨_, s5, hd2, h6⟩ := bind_ok h5
      obtain ⟨hn2, he2⟩ := declare_run hd2
      cases h6
      simp only at h2
      have hnd1 : ND s1.env := by
        rw [he2]; refine nd_cons_of_lookup ?_ hn2; rw [he1]; exact nd_cons_of_lookup hnd hn1
      obtain ⟨ihn, ihp, ihl⟩ := bp_vals L s1 s' u hnd1 h2
      have hne : q.name ++ "'old" ≠ q.name := by
        intro e; rw [he1, e] at hn2; simp at hn2
      have keep : ∀ x v, (s.env.lookup x).bind (·.val) = some v → (s1.env.lookup x).bind (·.val) = some v := by
        intro x v hx
        have h1x : x ≠ q.name := by rintro rfl; rw [hn1] at hx; cases hx
        have h2x : x ≠ q.name ++ "'old" := by
          rintro rfl
          rw [he1, List.lookup_cons, beq_false_of_ne hne] at hn2
          simp only at hn2
          rw [hn2] at hx; cases hx
        rw [he2, List.lookup_cons, beq_false_of_ne h2x, he1, List.lookup_cons, beq_false_of_ne h1x]
        exact hx
      refine ⟨ihn, fun x v hx => ihp x v (keep x v hx), ?_⟩
      intro qv hm
      rcases List.mem_cons.mp hm with rfl | hm
      · refine ⟨w, hcf, ihp _ _ ?_⟩
        rw [he2, List.lookup_cons, beq_false_of_ne (Ne.symm hne), he1, List.lookup_cons]
        simp
      · exact ihl qv hm

/-- A loop over conditions each of which must evaluate to `true` (`require`, `ensure`): when it
completes, the frame is unchanged and each condition evaluated to `true` in it. -/
theorem renTs_some {σ : List (String × String × Ty)} : ∀ (ts ts' : Terms),
    ts.mapM (fun t => (renAtom σ t.1).map fun b => (b, t.2)) = some ts' →
      ∀ p ∈ ts, ∃ b, renAtom σ p.1 = some b
  | [], _, _, p, hp => by cases hp
  | (a, k) :: ts, ts', h, p, hp => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨⟨b, k'⟩, ⟨b', hb, hbk⟩, ts'', hts, rfl⟩ := h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨b', hb⟩
      · exact renTs_some ts ts'' hts p hp

/-- Facts that hold in the callee's frame at its return (each where `ensSt` guards it), renamed,
hold of the caller's frame. -/
theorem ens_facts_hold' {cx : Ctx} {fn : Fn} {x : String} {t : Ty} {names : List (Option String)}
    {vs : List Val} {v0 v u : Val} {F : Facts} {env0 env6 env8 env' : List (String × Binding)}
    (htn : t.numRen = true ∨ (t.lenRen = true ∧ v = v0) ∨ (t.confId = true ∧ v = v0)) (hnx : names.contains (some x) = false)
    (hl : ∀ y, y ≠ x → env'.lookup y = env0.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hvv : ∀ m, RelDom.numOf v0 = some m → v = v0)
    (hargv : ∀ (i : Nat) y, names[i]? = some (some y) →
      ∃ w, vs[i]? = some w ∧ (env0.lookup y).bind (·.val) = some w)
    (hpv : ParamVals fn vs env6)
    (hFr : Frame (assignedIn fn.body) env6 env8)
    (hconf : ConfOK t u v0)
    (hF : ∀ f ∈ F, FactOK cx.prog (ensSt (ensRen fn x t names) (("result", (⟨none, some v0⟩ : Binding)) :: env8))
      (("result", (⟨none, some v0⟩ : Binding)) :: env8) f) :
    FHolds cx.prog (renFacts (ensRen fn x t names) F) env' := by
  have hP : ∀ p y ty, (ensRen fn x t names).lookup p = some (y, ty) → ∀ w,
      ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup p).bind (·.val) = some w →
      (ty.numRen = true → ∃ m, RelDom.numOf w = some m ∧ ∀ ρc, PathAgree cx.prog ρc env' → ρc (y, []) = m) ∧
      (∀ fs t', ty.atPath fs = some t' → t'.lenRen = true → ∃ w', fs.foldl stepV (some w) = some w' ∧
        (∃ ls, w' = .list ls) ∧ (callF ∉ fs → mulF ∉ fs → powF ∉ fs → powFm ∉ fs →
        ∀ m, stepV (some w') countF = some (.int m) → ∀ ρc, PathAgree cx.prog ρc env' →
          ρc (y, fs ++ [countF]) = m)) ∧
      (ty.confId = true → (env'.lookup y).bind (·.val) = some w) ∧
      (∀ fs t', ty.atPath fs = some t' → t'.numRen = true →
        ∃ w', fs.foldl stepV (some w) = some w' ∧ ∃ m, RelDom.numOf w' = some m) := by
    intro p y ty hp w hw
    by_cases hpr : p = "result"
    · subst hpr
      simp only [ensRen, List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [List.lookup_cons, beq_self_eq_true, Option.bind_some, Option.some.injEq] at hw
      subst hw
      rcases htn with htn | ⟨hlt, hv0⟩ | ⟨hct, hv0⟩
      rotate_left
      · -- a list or string the caller's `x` holds (finding #996): only its length renames
        subst hv0
        have hnn : t.numRen = false := by
          cases t <;> simp_all [Ty.lenRen, Ty.numRen]
        refine ⟨fun hn => (by rw [hnn] at hn; cases hn), fun fs t' hat hlr => ?_,
          fun _ => hx, fun fs t' hat hnr => ?_⟩
        · cases fs with
          | nil =>
              simp only [Ty.atPath, Option.some.injEq] at hat; subst hat
              refine ⟨v, rfl, conf_lenshape hlr hconf, fun _ _ _ _ m hm ρc hρ => ?_⟩
              exact hρ.1 (.prim .count [.var x]) (x, [countF]) (.int m) m rfl
                (by simp only [pathVal]; rw [hx]; exact hm) rfl
          | cons f fs => cases t <;> simp_all [Ty.lenRen, Ty.atPath]
        · exfalso
          cases fs with
          | nil => simp only [Ty.atPath, Option.some.injEq] at hat; subst hat; rw [hnn] at hnr; cases hnr
          | cons f fs => cases t <;> simp_all [Ty.lenRen, Ty.atPath]
      · -- a value the caller's `x` holds identically (`Ty.confId`, finding #1353): a record result
        -- reads at every path as in the callee's frame
        subst hv0
        have hu : v = u := conf_id hct hconf
        have hxu : (env'.lookup x).bind (·.val) = some u := by rw [← hu]; exact hx
        refine ⟨fun hn => ?_, fun fs t' hat hlr => ?_, fun _ => hx, fun fs t' hat hnr => ?_⟩
        · obtain ⟨m, hm⟩ := conf_numeric hn hconf
          exact ⟨m, hm, fun ρc hρ => hρ.1 (.var x) (x, []) v m rfl (by simpa [pathVal] using hx) hm⟩
        · obtain ⟨v', w', hv', hw', hc'⟩ := conf_path fs t t' u v hconf hat
          refine ⟨w', hw', conf_lenshape hlr hc', fun hnc hnm hnp hnq m hm ρc hρ => ?_⟩
          refine hρ.1 (.prim .count [extPath (.var x) fs]) (x, fs ++ [countF]) (.int m) m ?_ ?_ rfl
          · simp [atomOf, extPath_atom fs (.var x) (x, []) hnc hnm hnp hnq rfl]
          · simp only [pathVal]
            rw [extPath_val, show pathVal env' (.var x) = some u by simpa [pathVal] using hxu, hv',
              ← conf_len hlr hc']
            exact hm
        · obtain ⟨v', w', hv', hw', hc'⟩ := conf_path fs t t' u v hconf hat
          exact ⟨w', hw', conf_numeric hnr hc'⟩
      refine ⟨fun _ => ?_, fun fs t' hat hlr => ?_,
        fun _ => (conf_numeric htn hconf).elim fun m hm => by rw [hx, hvv m hm], fun fs t' hat hnr => ?_⟩
      rotate_left 2
      · cases fs with
        | nil =>
            simp only [Ty.atPath, Option.some.injEq] at hat; subst hat
            exact ⟨v0, rfl, conf_numeric htn hconf⟩
        | cons f fs => cases t <;> simp_all [Ty.numRen, Ty.atPath]
      obtain ⟨m, hm⟩ := conf_numeric htn hconf
      · refine ⟨m, hm, fun ρc hρ => hρ.1 (.var x) (x, []) v m rfl (by simpa [pathVal] using hx) ?_⟩
        simpa [hvv m hm] using hm
      · exfalso
        cases fs with
        | nil =>
            simp only [Ty.atPath, Option.some.injEq] at hat; subst hat
            rw [numRen_not_lenRen htn] at hlr; cases hlr
        | cons f fs => cases t <;> simp_all [Ty.numRen, Ty.atPath]
    · have hpb : (p == "result") = false := beq_false_of_ne hpr
      have hp' : ((argRen fn names).filter fun e => !((assignedIn fn.body).contains e.1)).lookup p =
          some (y, ty) := by
        unfold ensRen at hp
        rw [List.lookup_cons, hpb] at hp
        exact hp
      obtain ⟨hal, hnA⟩ := lookup_filter_key (fun k => !((assignedIn fn.body).contains k)) _ p (y, ty) hp'
      have hnA' : p ∉ assignedIn fn.body := by
        intro hm
        simp at hnA
        exact hnA hm
      obtain ⟨va, wa, hya, hwa, hcw⟩ := argRen_link hargv hpv p y ty hal
      have hyx : y ≠ x := by
        rintro rfl
        have : names.contains (some y) = true := List.contains_iff_mem.mpr (argRen_names hal)
        rw [this] at hnx; cases hnx
      have hw8 : (env8.lookup p).bind (·.val) = some w := by
        rw [List.lookup_cons, hpb] at hw; exact hw
      -- the parameter still holds its argument
      have hww : w = wa := by
        cases hb : env8.lookup p with
        | none => rw [hb] at hw8; cases hw8
        | some b =>
          rw [hb] at hw8
          simp only [Option.bind_some] at hw8
          cases hb6 : env6.lookup p with
          | none => rw [hb6] at hwa; cases hwa
          | some b6 =>
            obtain ⟨b0, hb0, _, _, hval⟩ := end_lookup' hFr (mem_names_of_lookup' hb6) hb
            rw [hb6] at hb0; cases hb0
            rw [hb6] at hwa; simp only [Option.bind_some] at hwa
            rcases hval with hval | hval | hval
            · rw [hval, hwa] at hw8; cases hw8; rfl
            · rw [hval] at hw8; cases hw8
            · exact absurd hval hnA'
      subst hww
      have hyv : (env'.lookup y).bind (·.val) = some va := by rw [hl y hyx]; exact hya
      refine ⟨fun hn => ?_, fun fs t' hat hlr => ?_,
        fun hcid => by rw [hyv, conf_id hcid hcw], fun fs t' hat hnr => ?_⟩
      rotate_left 2
      · obtain ⟨v', w', hv', hw', hc'⟩ := conf_path fs ty t' va _ hcw hat
        exact ⟨w', hw', conf_numeric hnr hc'⟩
      · have := conf_num hn hcw
        subst this
        obtain ⟨m, hm⟩ := conf_numeric hn hcw
        exact ⟨m, hm, fun ρc hρ => hρ.1 (.var y) (y, []) _ m rfl (by simpa [pathVal] using hyv) hm⟩
      · obtain ⟨v', w', hv', hw', hc'⟩ := conf_path fs ty t' va _ hcw hat
        refine ⟨w', hw', conf_lenshape hlr hc', fun hnc hnm hnp hnq m hm ρc hρ => ?_⟩
        refine hρ.1 (.prim .count [extPath (.var y) fs]) (y, fs ++ [countF]) (.int m) m ?_ ?_ rfl
        · simp [atomOf, extPath_atom fs (.var y) (y, []) hnc hnm hnp hnq rfl]
        · simp only [pathVal]
          rw [extPath_val, show pathVal env' (.var y) = some va by simpa [pathVal] using hyv, hv',
            ← conf_len hlr hc']
          exact hm
  intro ρc hρc
  have hcovE := ensSt_covers (ensRen fn x t names) (("result", (⟨none, some v0⟩ : Binding)) :: env8)
  obtain ⟨ρ0, h0, _⟩ := exists_agree (pg := cx.prog) hcovE
  let ρ : Atom → Int := fun a => match renAtom (ensRen fn x t names) a with
    | some b => ρc b
    | none => ρ0 a
  have hr : ∀ a b, renAtom (ensRen fn x t names) a = some b → ρ a = ρc b := fun a b h => by
    simp only [ρ, h]
  have hagree0 : VarAgree ρ (("result", (⟨none, some v0⟩ : Binding)) :: env8) ∧
      CallAgree cx.prog ρ (("result", (⟨none, some v0⟩ : Binding)) :: env8) := by
    refine ⟨fun p a w m hpa hpw hm => ?_, fun f ys vs m hc ha hv => by
      cases hb : renAtom (ensRen fn x t names) (f, callF :: ys) with
      | none => simp only [ρ, hb]; exact h0.2.1 f ys vs m hc ha hv
      | some b =>
        simp only [ρ, hb]
        obtain ⟨zs, hzs, rfl⟩ := renAtom_call hb
        exact hρc.2.1 f zs vs m hc
          (renArgs_vals (fun p z ty w hl hcid hw => (hP p z ty hl w hw).2.2.1 hcid) hzs ha) hv⟩
    have hpw' := hpw
    rw [pathVal_atom _ p a hpa] at hpw
    cases hra : renAtom (ensRen fn x t names) a with
    | none => simp only [ρ, hra]; exact h0.1 p a w m hpa hpw' hm
    | some b =>
      simp only [ρ, hra]
      obtain ⟨y, ty, hly, rfl, hk⟩ := renAtom_some (atomOf_not_call p _ hpa) (mulDec_atomOf hpa) hra
      obtain ⟨a1, a2⟩ := a
      simp only at hly hk ⊢
      rcases hk with ⟨rfl | ⟨rfl, hky⟩, hn⟩ | ⟨fs, t', rfl, hnp, hnq, hat, hlr⟩ | ⟨hci, -, hnp, hnq, -⟩
      rotate_left 3
      · -- a numeric path of a parameter that binds identically (finding #856)
        have hnc : callF ∉ a2 := fun hm' => atomOf_noCall p _ hpa hm'
        have hnm : mulF ∉ a2 := atomOf_noMul p _ hpa
        simp only [pathValA] at hpw
        cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => rw [hw0, foldl_stepV_none] at hpw; cases hpw
        | some w0 =>
          rw [hw0] at hpw
          have hy := (hP a1 y ty hly w0 hw0).2.2.1 hci
          exact hρc.1 (extPath (.var y) a2) (y, a2) w m
            (by simpa using extPath_atom a2 (.var y) (y, []) hnc hnm hnp hnq rfl)
            (by rw [extPath_val, show pathVal env' (.var y) = some w0 by simpa [pathVal] using hy]; exact hpw) hm
      · simp only [pathValA, List.foldl_nil] at hpw
        obtain ⟨m', hm', hy⟩ := (hP a1 y ty hly w hpw).1 hn
        rw [hy ρc hρc]; rw [hm] at hm'; cases hm'; rfl
      · -- a power of a parameter that keeps numbers (finding #996)
        simp only [pathValA, List.foldl_cons, List.foldl_nil] at hpw
        cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => rw [hw0] at hpw; simp [stepV] at hpw
        | some w0 =>
          rw [hw0] at hpw
          have hy := (hP a1 y ty hly w0 hw0).2.2.1 (numRen_confId hn)
          exact hρc.1 (.prim .ipow [.val (.int 2), .var y]) (y, [powF]) w m (by simp [atomOf, hky])
            (by simp only [pathVal]; rw [hy]; exact hpw) hm
      · have hnc : callF ∉ fs := fun hm' =>
          atomOf_noCall p _ hpa (List.mem_append_left _ hm')
        have hnm : mulF ∉ fs := fun hm' =>
          atomOf_noMul p _ hpa (List.mem_append_left _ hm')
        simp only [pathValA, List.foldl_append, List.foldl_cons, List.foldl_nil] at hpw
        cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => rw [hw0, foldl_stepV_none] at hpw; simp [stepV] at hpw
        | some w0 =>
          rw [hw0] at hpw
          obtain ⟨w', hw', hsh, hy⟩ := (hP a1 y ty hly w0 hw0).2.1 fs t' hat hlr
          rw [hw'] at hpw
          obtain ⟨_, m', hm'⟩ := numAV_count hsh
          rw [hm'] at hpw; cases hpw
          simp only [RelDom.numOf, Option.some.injEq] at hm; subst hm
          exact hy hnc hnm hnp hnq m' hm' ρc hρc
  have hagree := withMuls_agree hagree0.1 hagree0.2
  have hr' : ∀ a b, renAtom (ensRen fn x t names) a = some b → withMuls ρ a = ρc b :=
    withMuls_ren (fun a b h _ => hr a b h) hρc.2.2
  refine renFacts_holds' hr' fun f hf f' hf' => ?_
  have hfok := hF f hf
  have hg : guarded (ensSt (ensRen fn x t names) (("result", (⟨none, some v0⟩ : Binding)) :: env8)) f = true := by
    unfold renLin at hf'
    obtain ⟨ts', hts, _⟩ := Option.map_eq_some_iff.mp hf'
    unfold guarded
    refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨b, hb⟩ := renTs_some _ _ hts q hq
    cases hqc : isCallA q.1 with
    | true => exact Bool.or_eq_true_iff.mpr (.inl rfl)
    | false =>
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    have hone : ∀ a b, isCallA a = false → mulDec a = none → renAtom (ensRen fn x t names) a = some b →
        numAV (pathAV (ensSt (ensRen fn x t names) (("result", (⟨none, some v0⟩ : Binding)) :: env8)) a) = true := by
      intro a b hqc hqm hb
      obtain ⟨y, ty, hly, _, hk⟩ := renAtom_some hqc hqm hb
      obtain ⟨a1, a2⟩ := a
      simp only at hly hk ⊢
      unfold pathAV
      rw [ensSt_get, hly]
      simp only
      rcases hk with ⟨rfl | ⟨rfl, -⟩, hn⟩ | ⟨fs, t', rfl, -, -, hat, hlr⟩ | ⟨-, -, -, -, t', hat, hnr⟩
      rotate_left 3
      · cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => simp only [ensAV]; exact dAV_numPath a2 ty t' hat hnr
        | some w0 =>
          obtain ⟨w', hw', m, hm⟩ := (hP a1 y ty hly w0 hw0).2.2.2 a2 t' hat hnr
          simp only [ensAV]
          rw [aval_path a2 w0 w' hw']
          exact numAV_avalOf hm
      · simp only [List.foldl_nil]
        cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => simp [ensAV, dAV_numRen hn, numAV, Itv.pt]
        | some w0 =>
          obtain ⟨m, hm, _⟩ := (hP a1 y ty hly w0 hw0).1 hn
          simp only [ensAV]
          exact numAV_avalOf hm
      · -- a power: what is known of it is a power, a number (finding #996)
        simp only [List.foldl_cons, List.foldl_nil]
        cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => simp [ensAV, dAV_numRen hn, fieldAV, numAV_powAV]
        | some w0 =>
          obtain ⟨m, hm, _⟩ := (hP a1 y ty hly w0 hw0).1 hn
          simp only [ensAV]
          cases w0 <;> simp [RelDom.numOf] at hm <;> simp [avalOf, fieldAV, numAV_powAV]
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases hw0 : ((("result", (⟨none, some v0⟩ : Binding)) :: env8).lookup a1).bind (·.val) with
        | none => simp only [ensAV]; exact dAV_path fs ty t' hat hlr
        | some w0 =>
          obtain ⟨w', hw', hsh, _⟩ := (hP a1 y ty hly w0 hw0).2.1 fs t' hat hlr
          simp only [ensAV]
          rw [aval_path fs w0 w' hw']
          exact (numAV_count hsh).1
    unfold numA
    cases hqm : mulDec q.1 with
    | none => exact hone q.1 b hqc hqm hb
    | some pr =>
      obtain ⟨p1, p2⟩ := pr
      obtain ⟨-, hc1, hc2, hm1, hm2, -, -⟩ := mulDec_some hqm
      have hb' := hb
      unfold renAtom at hb'
      rw [hqc, hqm] at hb'
      simp only [Bool.false_eq_true, if_false] at hb'
      cases h1 : renAtom0 (ensRen fn x t names) p1 with
      | none => rw [h1] at hb'; cases hb'
      | some b1 =>
      cases h2 : renAtom0 (ensRen fn x t names) p2 with
      | none => rw [h1, h2] at hb'; cases hb'
      | some b2 =>
      have e1 : renAtom (ensRen fn x t names) p1 = some b1 := by
        unfold renAtom; rw [hc1, hm1]; simpa using h1
      have e2 : renAtom (ensRen fn x t names) p2 = some b2 := by
        unfold renAtom; rw [hc2, hm2]; simpa using h2
      simp only [Bool.and_eq_true]
      exact ⟨hone p1 b1 hc1 hm1 e1, hone p2 b2 hc2 hm2 e2⟩
  exact hfok hg _ hagree

/-- The facts of the callee's `ensure` at its return, renamed, hold of the caller's frame. -/
theorem ensClauseFacts_ok {cx : Ctx} {st : AState} {s s' : St} {n : Nat}
    {c : Expr} (r : Option Ty) (hc : Covers st s.env)
    (he : (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool true), s'))
    {f : Lin} (hf : f ∈ condF cx.prog c true ++
      (match r with
       | some (.record name _) => if name.startsWith "Ret'" then predCondF cx.prog c true else []
       | _ => [])) : FactOK cx.prog st s.env f := by
  rcases List.mem_append.mp hf with hf | hf
  · exact condF_ok c true n s s' hc he f hf
  · cases r with
    | none => simp at hf
    | some t =>
      cases t <;> simp at hf
      exact predCondF_ok c true n s s' hc he f hf.2

theorem ens_facts_hold {cx : Ctx} {fn : Fn} {x : String} {t : Ty} {names : List (Option String)}
    {vs : List Val} {v0 v u : Val} {j : Nat} {env0 env6 env8 env' : List (String × Binding)}
    (htn : t.numRen = true ∨ (t.lenRen = true ∧ v = v0) ∨ (t.confId = true ∧ v = v0)) (hnx : names.contains (some x) = false)
    (hl : ∀ y, y ≠ x → env'.lookup y = env0.lookup y)
    (hx : (env'.lookup x).bind (·.val) = some v)
    (hvv : ∀ m, RelDom.numOf v0 = some m → v = v0)
    (hargv : ∀ (i : Nat) y, names[i]? = some (some y) →
      ∃ w, vs[i]? = some w ∧ (env0.lookup y).bind (·.val) = some w)
    (hpv : ParamVals fn vs env6)
    (hFr : Frame (assignedIn fn.body) env6 env8)
    (hconf : ConfOK t u v0)
    (hensT : ∀ c ∈ fn.ensure, ∃ sa sb, sa.env = ("result", ⟨none, some v0⟩) :: env8 ∧
        (ExceptT.run (evalExpr cx j c)).run sa = (.ok (.bool true), sb)) :
    FHolds cx.prog (renFacts (ensRen fn x t names) (ensFacts cx.prog fn)) env' :=
  ens_facts_hold' htn hnx hl hx hvv hargv hpv hFr hconf fun f hf => by
    obtain ⟨c, hc, hfc⟩ := List.mem_flatMap.mp hf
    obtain ⟨sa, sb, hsa, hev⟩ := hensT c hc
    have hcov' : Covers (ensSt (ensRen fn x t names) (("result", (⟨none, some v0⟩ : Binding)) :: env8)) sa.env :=
      hsa ▸ ensSt_covers _ _
    have := ensClauseFacts_ok fn.result hcov' hev hfc
    rwa [hsa] at this
/-! ## The `ensure` facts of a call atom hold -/

/-- The body `return c` of the predicate fragment, run (`PredSound.retBody_run` with the final
state): the `return` of `c`'s value from the state `c` evaluated to, or an abrupt completion that
is not a `return`. -/
theorem retBody_run2 {cx : Ctx} {ps : List String} {c : Expr} (hc : predOk ps c = true) (j : Nat) (s : St) :
    (∃ k u s'', (ExceptT.run (evalExpr cx k c)).run s = (.ok u, s'') ∧
        (ExceptT.run (execBlock cx j [.ret c])).run s = (.error (.ret u), s'')) ∨
      ∃ e s'', (∀ u, e ≠ .ret u) ∧ (ExceptT.run (execBlock cx j [.ret c])).run s = (.error e, s'') := by
  cases j with
  | zero => exact .inr ⟨.fuel, s, fun u h => Signal.noConfusion h, rfl⟩
  | succ i =>
    rw [execBlock]
    cases i with
    | zero =>
        exact .inr ⟨.fuel, s, fun u h => Signal.noConfusion h, rfl⟩
    | succ k =>
      have hs : execStmt cx (k + 1) (.ret c) = (do throw (.ret (← evalExpr cx k c)) : M Unit) := by
        rw [execStmt]
      rw [hs]
      have hnr := frag_nr (cx := cx) (ps := ps) k c hc s trivial
      generalize hq : (ExceptT.run (evalExpr cx k c)).run s = q at hnr
      obtain ⟨r, s1⟩ := q
      cases r with
      | ok u =>
          refine .inl ⟨k, u, s1, hq, ?_⟩
          simp only [ExceptT.run_bind, StateT.run_bind, hq]
          rfl
      | error e =>
          refine .inr ⟨e, s1, hnr, ?_⟩
          simp only [ExceptT.run_bind, StateT.run_bind, hq]
          rfl

/-- **The run of a call** (finding #814 (c)(2)): a call that returns `v` bound each parameter
to its argument (`ParamVals`), its body kept every binding it does not assign or lend
(`Frame`), `v` is the returned value bound to the result type, and every `ensure` evaluated
to `true` in the frame where `result` holds `v`. -/
theorem callFn_run {cx : Ctx} {n : Nat} {fn : Fn} {vs : List Val} {s t : St} {v : Val} {r : List Val}
    {ty : Ty} (hres : fn.result = some ty)
    (hcall : (ExceptT.run (callFn cx n fn vs)).run s = (.ok (some v, r), t)) :
    ∃ (j : Nat) (env6 env8 : List (String × Binding)) (u : Val), ParamVals fn vs env6 ∧
      Frame (assignedIn fn.body) env6 env8 ∧ ConfOK ty u v ∧
      (∀ c ∈ fn.ensure, ∃ sa sb, sa.env = ("result", ⟨none, some v⟩) :: env8 ∧
        (ExceptT.run (evalExpr cx j c)).run sa = (.ok (.bool true), sb)) ∧
      (∀ c, fn.body = [.ret c] → predOk (fn.params.map (·.name)) c = true →
        ∃ k sa sb, sa.env = env8 ∧ (ExceptT.run (evalExpr cx k c)).run sa = (.ok u, sb)) := by
  cases n with
  | zero => rw [callFn] at hcall; cases hcall
  | succ j =>
  replace hcall := callFn_inner_ok hcall
  rw [frameCall_run] at hcall
  split at hcall
  · cases hcall
  have hA := congrArg Prod.fst hcall
  try simp only at hA
  obtain ⟨s5, hq⟩ := fst_ok hA
  unfold callInner at hq
  obtain ⟨_, s6, hbp, h1⟩ := bind_ok hq
  rw [bindParams_eq'] at hbp
  obtain ⟨_, s6', hfor, hpu⟩ := bind_ok hbp
  cases hpu
  obtain ⟨hnd6, -, hpar⟩ := bp_vals (fn.params.zip vs) _ _ _ (by simp [ND]) hfor
  have hpv : ParamVals fn vs s6.env := by
    intro i q va hq hva
    exact hpar (q, va) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hq, hva⟩))
  obtain ⟨_, s7, hrq, h2⟩ := bind_ok h1
  have he7 := (ens_loop (k := j) (fun c u sa sb r h => by
    try dsimp only at h
    obtain ⟨w, s', h1, h2⟩ := bind_ok h
    split at h2
    · cases h2; have he := (eval_env cx j).1 c sa; rw [h1] at he; exact ⟨rfl, he, h1⟩
    · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0
    · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0) _ _ _ _ hrq).1
  obtain ⟨ex, s8, hat, h3⟩ := bind_ok h2
  rw [attempt_run'] at hat
  have hbody : (ExceptT.run (execBlock cx j fn.body)).run s7 = (ex, s8) := by
    have h1' := congrArg Prod.fst hat
    have h2' := congrArg Prod.snd hat
    simp only at h1' h2'
    injection h1' with h1'
    exact Prod.ext h1' h2'
  have hFr : Frame (assignedIn fn.body) s6.env s8.env := by
    have := (frameAt cx j).block (assignedIn fn.body) fn.body (fun _ h => h) s6.env s7
      (by show Frame _ s6.env s7.env; rw [he7]; exact Frame.refl _ hnd6)
    rw [hbody] at this
    cases ex <;> exact this
  cases ex with
  | ok u =>
      simp only [hres] at h3
      first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0)
  | error sg =>
    cases sg with
    | ret u =>
        simp only [hres] at h3
        obtain ⟨v'', s10, hcf, hm2⟩ := bind_ok h3
        have hs10 := stpres_ok (conform_st ty u) hcf
        rw [hs10] at hm2
        obtain ⟨_, s11, hcp, hm3⟩ := bind_ok hm2
        have hs11 := stpres_ok (checkPos_stp ty v'') hcp
        rw [hs11] at hm3
        have hconf : ConfOK ty u v'' := ⟨_, _, hcf⟩
        try simp only [pure_bind] at hm3
        obtain ⟨_, s12, hd, h5⟩ := bind_ok hm3
        obtain ⟨hrn, he12⟩ := declare_run hd
        obtain ⟨_, s13, hens, h6⟩ := bind_ok h5
        obtain ⟨-, hensT⟩ := ens_loop (k := j) (fun c u sa sb r h => by
          try dsimp only at h
          obtain ⟨w, s', h1, h2⟩ := bind_ok h
          split at h2
          · cases h2; have he := (eval_env cx j).1 c sa; rw [h1] at he; exact ⟨rfl, he, h1⟩
          · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0
          · obtain ⟨_, _, h0, _⟩ := bind_ok h2; cases h0) _ _ _ _ hens
        obtain ⟨fins, s14, _, h7⟩ := bind_ok h6
        cases h7
        refine ⟨j, s6.env, s8.env, u, hpv, hFr, hconf, fun c hc => by
          obtain ⟨sa, sb, h1, h2⟩ := hensT c hc
          exact ⟨sa, sb, h1.trans he12, h2⟩, fun c hb hpo => ?_⟩
        rw [hb] at hbody
        rcases retBody_run2 (cx := cx) hpo j s7 with ⟨k, u', s'', hev, hrun⟩ | ⟨e, s'', hne, hrun⟩
        · rw [hbody] at hrun
          cases hrun
          have he := (eval_env cx k).1 c s7
          rw [hev] at he
          exact ⟨k, s7, s8, he.symm, hev⟩
        · rw [hbody] at hrun
          cases hrun
          exact absurd rfl (hne u)
    | _ => first | cases h3 | (obtain ⟨_, _, h0, _⟩ := bind_ok h3; cases h0) | (simp only [hres] at h3; cases h3)

theorem resKey_isKey : isKey resKey = true := by decide

/-- **The facts of a body `return c` hold at the return** (finding #856 option (b)): `c` ran in
the frame `env8` of the parameters and returned `u`, the returned number (`ConfOK` keeps a
number), so `c`'s linear form reads it under every valuation agreeing with `env8`
(`lin_eval`, `linOf_sound`), and under every one agreeing with the frame that adds `result`,
since the form does not mention `result` (`fholds_kill`). -/
theorem bodyFacts_hold {pg : Program} {fn : Fn} {env8 : List (String × Binding)} {t : Ty} {u v0 : Val}
    (htn : t.numRen = true) (hconf : ConfOK t u v0)
    (hb : ∀ c, fn.body = [.ret c] → predOk (fn.params.map (·.name)) c = true →
      ∃ (cx : Ctx) (k : Nat) (sa sb : St), cx.prog = pg ∧ sa.env = env8 ∧
        (ExceptT.run (evalExpr cx k c)).run sa = (.ok u, sb)) :
    FHolds pg (bodyFacts pg fn) (("result", (⟨none, some v0⟩ : Binding)) :: env8) := by
  unfold bodyFacts
  split
  · rename_i c hbody
    split
    · rename_i hpo
      split
      · rename_i l hl
        split
        · exact fholds_nil
        · rename_i hmn
          obtain ⟨cx, k, sa, sb, rfl, hsa, hev⟩ := hb c hbody hpo
          have hv := conf_num htn hconf
          subst hv
          obtain ⟨m, hm⟩ := conf_numeric htn hconf
          have hG : FHolds cx.prog [l.sub (.const m), (Lin.const m).sub l] env8 := by
            intro ρ hρ g hg
            obtain ⟨-, hiv, -⟩ := lin_eval ρ k c l sa sb v0 hl hev (hsa ▸ hρ)
            have h1 := hiv m hm
            rw [linOf_sound _ ρ c l hl] at h1
            have h2 : l.eval ρ = m := Option.some.inj h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> simp only [Lin.eval_sub, Lin.eval_const, h2] <;> omega
          have hK := fholds_kill (st := ensSt [] env8) (x := "result")
            (env' := ("result", (⟨none, some v0⟩ : Binding)) :: env8) (ensSt_covers [] env8)
            (fun y hy => lookup_cons_ne hy) hG
          intro ρ hρ g hg
          have hr : ρ ("result", []) = m :=
            hρ.1 (.var "result") ("result", []) v0 m rfl (by simp [pathVal, List.lookup_cons]) hm
          have hmn' : l.mentions "result" = false := by simpa using hmn
          have hk1 : (l.sub (.const m)).eval ρ ≤ 0 := hK ρ hρ _ (by
            simp only [kill, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, true_or, true_and]
            simpa [Lin.mentions, Lin.sub, Lin.add, Lin.scale, Lin.const] using hmn')
          have hk2 : ((Lin.const m).sub l).eval ρ ≤ 0 := hK ρ hρ _ (by
            simp only [kill, List.mem_filter, List.mem_cons, List.not_mem_nil, or_true, true_and]
            simpa [Lin.mentions, Lin.sub, Lin.add, Lin.scale, Lin.const, List.any_map] using hmn')
          simp only [Lin.eval_sub, Lin.eval_const] at hk1 hk2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;>
            simp only [Lin.eval_sub, Lin.eval_scale, Lin.eval_atom, hr] <;> omega
      · exact fholds_nil
    · exact fholds_nil
  · exact fholds_nil

/-- A call atom's argument keys name, through `argName`, variables holding the call's values. -/
theorem argVals_names {pg : Program} {env : List (String × Binding)} : ∀ {ys : List String} {vs : List Val},
    argVals pg env ys = some vs → ∀ (i : Nat) y, (ys.map argName)[i]? = some (some y) →
      ∃ w, vs[i]? = some w ∧ (env.lookup y).bind (·.val) = some w
  | [], _, _, i, y, hi => by simp at hi
  | y0 :: ys, vs, h, i, y, hi => by
      unfold argVals at h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨w0, hw0, ws, hws, rfl⟩ := h
      cases i with
      | zero =>
          simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq, argName] at hi
          split at hi
          · cases hi
          · rename_i hk
            cases hi
            refine ⟨w0, rfl, ?_⟩
            have hk' : isKey y0 = false := by simpa using hk
            rwa [argDec_var _ _ hk'] at hw0
      | succ i =>
          simp only [List.map_cons, List.getElem?_cons_succ] at hi
          obtain ⟨w, hw, hy⟩ := argVals_names (ys := ys) hws i y hi
          exact ⟨w, by simpa using hw, hy⟩

theorem argNames_noRes (ys : List String) : (ys.map argName).contains (some resKey) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨y, _, hy⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  unfold argName at hy
  split at hy
  · cases hy
  · rename_i hk
    cases hy
    exact hk resKey_isKey

/-- An atom read from a name that is no key is not `(resKey, [])`. -/
theorem ne_resKey {b : Atom} (h : isKey b.1 = false) : (b == (resKey, ([] : List String))) = false := by
  rcases hc : b == (resKey, ([] : List String)) with _ | _
  · rfl
  · have := beq_iff_eq.mp hc; subst this; simp [resKey_isKey] at h

/-- Binding the key `resKey` to a number the valuation reads at the atom `a`: the valuation
reading `(resKey, [])` as `a` agrees with the extended frame. -/
theorem agree_res {pg : Program} {ρ : Atom → Int} {env : List (String × Binding)} {v : Val} {m : Int}
    {a : Atom} (hρ : PathAgree pg ρ env) (hv : RelDom.numOf v = some m) (ha : ρ a = m) :
    PathAgree pg (fun b => if b == (resKey, []) then ρ a else ρ b) ((resKey, ⟨none, some v⟩) :: env) := by
  have hdec : argDec pg ((resKey, (⟨none, some v⟩ : Binding)) :: env) = argDec pg env := by
    funext y
    cases hp : argPathDec y with
    | none =>
      unfold argDec
      by_cases hk : isKey y = true
      · simp [hp, hk]
      · have hy : y ≠ resKey := by rintro rfl; exact hk resKey_isKey
        simp [hp, hk, lookup_cons_ne hy]
    | some path =>
      obtain ⟨x, fs⟩ := path
      have hne : x ≠ resKey := by
        have hx := argPathDec_base hp
        intro he
        simp [he, resKey_isKey] at hx
      simp [argDec, hp, lookup_cons_ne hne]
  refine ⟨fun p b w m' hb hpv hm' => ?_, fun f ys vs k hpure hav hcv => ?_, fun b b1 b2 hd => ?_⟩
  rotate_left 2
  · obtain ⟨-, -, -, -, -, e1, -⟩ := mulDec_some hd
    obtain ⟨k1, k2⟩ := mulDec_key hd
    simp only [ne_resKey k1, ne_resKey k2, ne_resKey (b := b) (by rw [← e1]; exact k1)]
    exact hρ.2.2 b b1 b2 hd
  · rw [pathVal_atom _ p b hb] at hpv
    obtain ⟨b1, b2⟩ := b
    by_cases hb1 : b1 = resKey
    · subst hb1
      cases b2 with
      | nil =>
          simp [pathValA, List.lookup_cons] at hpv
          subst hpv
          rw [hv] at hm'; cases hm'
          simp [ha]
      | cons f fs =>
          exfalso
          simp only [pathValA, List.lookup_cons, beq_self_eq_true, Option.bind_some, List.foldl_cons] at hpv
          have hnp := atomOf_pow_root p _ hb (by simp [resKey_isKey])
          have hfp : f ≠ powF := fun e => hnp (by simp [e])
          have hnq := atomOf_powm_root p _ hb (by simp [resKey_isKey])
          have hfq : f ≠ powFm := fun e => hnq (by simp [e])
          have : stepV (some v) f = none := by
            cases v <;> simp_all [RelDom.numOf, stepV]
          rw [this, foldl_stepV_none] at hpv
          cases hpv
    · have hne : ((b1, b2) == (resKey, ([] : List String))) = false := by
        simp [hb1]
      simp only [hne]
      refine hρ.1 p (b1, b2) w m' hb ?_ hm'
      rw [pathVal_atom _ p _ hb]
      simpa only [pathValA, List.lookup_cons, beq_false_of_ne hb1] using hpv
  · have hne : ((f, callF :: ys) == (resKey, ([] : List String))) = false := by simp
    simp only [hne]
    unfold argVals at hav
    rw [hdec] at hav
    exact hρ.2.1 f ys vs k hpure hav hcv

theorem sumT_subst {ρ : Atom → Int} {a : Atom} : ∀ ts : Terms,
    sumT ρ (ts.map fun q => (if q.1 == (resKey, []) then a else q.1, q.2)) =
      sumT (fun b => if b == (resKey, []) then ρ a else ρ b) ts
  | [] => rfl
  | (x, k) :: ts => by
      simp only [List.map_cons, sumT, sumT_subst ts]
      by_cases hx : (x == (resKey, ([] : List String))) = true <;> simp [hx]

/-- **The `ensure` facts of a call atom that returned hold** under every valuation agreeing with
the frame (finding #814 item 3 and (c)(2)): the call's run binds each parameter to its
argument and returns after every `ensure` held (`callFn_run`), so the facts renamed as at a
binding of the call to the key `resKey` hold of the frame extended by `resKey` holding the
returned value (`ens_facts_hold`), under the valuation reading `(resKey, [])` as the atom
(`agree_res`), which is the atom's own reading of the substituted facts (`sumT_subst`). -/
theorem atomEns_holds {cx : Ctx} {env : List (String × Binding)} {a : Atom} (hr : CallRet cx.prog env a)
    {ρ : Atom → Int} (hρ : PathAgree cx.prog ρ env) : ∀ g ∈ atomEns cx.prog a, g.eval ρ ≤ 0 := by
  obtain ⟨f, ys, vs, m, rfl, hpure, hav, hcv⟩ := hr
  have hρa := hρ.2.1 f ys vs m hpure hav hcv
  obtain ⟨cx', fn, k, s, r, t, v, hpx, hfind, hcall, hm⟩ := hcv
  intro g hg
  unfold atomEns at hg
  simp only [isCallA, List.head?_cons, beq_self_eq_true, if_true, hfind, List.tail_cons] at hg
  split at hg
  · rename_i ty hres
    split at hg
    · rename_i htn
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      obtain ⟨cxp, ocx⟩ := cx'
      simp only at hpx; subst hpx
      obtain ⟨j, env6, env8, u, hpv, hFr, hconf, hensT, hbody⟩ := callFn_run hres hcall
      obtain ⟨mv, hmv⟩ := conf_numeric htn hconf
      have hmm : mv = m := by rw [atomNum_of_num hmv] at hm; exact Option.some.inj hm
      subst hmm
      have hB := bodyFacts_hold (pg := cx.prog) (fn := fn) htn hconf
        (fun c hb hpo => (hbody c hb hpo).elim fun k h => h.elim fun sa h => h.elim fun sb h =>
          ⟨⟨cx.prog, ocx⟩, k, sa, sb, rfl, h⟩)
      have hF := ens_facts_hold' (cx := ⟨cx.prog, ocx⟩) (x := resKey) (env0 := env)
        (env' := (resKey, ⟨none, some v⟩) :: env) (v := v) (v0 := v) (vs := vs)
        (F := ensFacts cx.prog fn ++ bodyFacts cx.prog fn)
        (.inl htn) (argNames_noRes ys)
        (fun y hy => by simp only [List.lookup_cons, beq_false_of_ne hy]) (by simp [List.lookup_cons])
        (fun _ _ => rfl) (argVals_names hav) hpv hFr hconf (fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · obtain ⟨c, hc, hfc⟩ := List.mem_flatMap.mp hf
            obtain ⟨sa, sb, hsa, hev⟩ := hensT c hc
            have hcov' : Covers (ensSt (ensRen fn resKey ty (ys.map argName))
                (("result", (⟨none, some v⟩ : Binding)) :: env8)) sa.env := hsa ▸ ensSt_covers _ _
            have := ensClauseFacts_ok fn.result hcov' hev hfc
            rwa [hsa] at this
          · exact fun _ ρ hρ => hB ρ hρ f hf)
      have hl0 := hF _ (agree_res hρ hmv hρa) l hl
      unfold Lin.eval at hl0 ⊢
      simp only
      rw [sumT_subst]
      exact hl0
    · cases hg
  · cases hg

theorem callEns_holds {cx : Ctx} {env : List (String × Binding)} {fs : Facts}
    (hr : ∀ f ∈ fs, LinRet cx.prog env f) {ρ : Atom → Int} (hρ : PathAgree cx.prog ρ env) :
    Holds ρ (callEns cx.prog fs) := by
  intro g hg
  obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨q, hq, hg⟩ := List.mem_flatMap.mp hg
  cases hc : isCallA q.1 with
  | false => simp [atomEns, hc] at hg
  | true => exact atomEns_holds (hr f hf q hq hc) hρ g hg


/-- The `ensure` and body facts of the call atoms of an expression that evaluated hold of the
frame: each call atom of its linear form returned (`lin_ret`, `atomEns_holds`). -/
theorem selfEns_holds {cx : Ctx} {e : Expr} {n : Nat} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s')) : FHolds cx.prog (selfEns cx.prog e) s.env := by
  unfold selfEns
  cases hl : linOf cx.prog e with
  | none => exact fholds_nil
  | some l =>
    have hr := lin_ret n e l s s' v hl h
    intro ρ hρ g hg
    obtain ⟨q, hq, hg⟩ := List.mem_flatMap.mp hg
    cases hc : isCallA q.1 with
    | false => simp [atomEns, hc] at hg
    | true => exact atomEns_holds (hr q hq hc) hρ g hg

/-- The facts `callFs` meets a call's value with hold of the frame (`combos_sound`). -/
theorem callFs_holds {cx : Ctx} {fs : Facts} {e : Expr} {n : Nat} {s s' : St} {v : Val}
    (hf : FHolds cx.prog fs s.env) (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s')) :
    FHolds cx.prog (callFs cx.prog fs e) s.env := by
  unfold callFs
  split
  · exact hf
  · intro ρ hρ
    exact combos_sound (holds_append' (hf ρ hρ) (selfEns_holds h ρ hρ))

namespace Proof.RelDom

/-- The facts `condFactsC` gives a condition evaluated to `b` hold of the frame: the condition's
guarded facts (`condFacts_sound`), the `ensure` facts of their call atoms (`callEns_holds`) and
the power relations of its evaluated powers (`powRels_holds`, finding #996). -/
theorem condFactsC_sound {cx : Ctx} {fc : PCx} {st : AState} {c : Expr} {b : Bool} {n : Nat} {s s' : St}
    (hcov : Covers st s.env) (h : (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s'))
    (hP : fc.prog = cx.prog) : FHolds cx.prog (condFactsC fc st c b) s.env := by
  unfold condFactsC
  split
  · rw [hP]
    intro ρ hρ g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact condFacts_sound hcov h ρ hρ g hg
          · refine callEns_holds (fun f hf => ?_) hρ g hg
            exact condF_ret c b n s s' h f (List.mem_filter.mp hf).1
        · exact callVals_holds (σ := []) (by simp) hρ _ g hg
      · exact powRels_holds h ρ hρ g hg
    · exact (fholds_of_factOK (predCondF_ok c b n s s' hcov h)) ρ hρ g hg
  · exact fholds_nil

end Proof.RelDom

end Core
