import Counted.SimEnv

/-!
# Calls: binding the parameters

A call the validator accepts (`argsOK`, the loans distinct and no other operand) binds the
callee's parameters: each borrowed argument becomes a `bor` binding of a cell the caller keeps
(an owned variable it does not lend, or a cell its own caller keeps), each loan moves the
caller's reference into the callee. The callee's variables then agree with its entry state
`entryA`.
-/

namespace Counted

set_option linter.deprecated false

theorem nodupB_cons {x : Nat} {xs : List Nat} (h : nodupB (x :: xs) = true) :
    x ∉ xs ∧ nodupB xs = true := by
  simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h

theorem entryA_mem : ∀ {PS : List Param} {q : Param}, nodupB (PS.map Param.v) = true → q ∈ PS →
    entryA PS q.v = q.ak
  | [], _, _, hq => by simp at hq
  | q0 :: PS, q, hnd, hq => by
    simp only [List.map_cons] at hnd
    obtain ⟨h1, h2⟩ := nodupB_cons hnd
    unfold entryA
    simp only [List.find?_cons]
    by_cases e : q0.v = q.v
    · simp only [e, beq_self_eq_true]
      rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (e ▸ List.mem_map_of_mem hq') h1
    · have : (q0.v == q.v) = false := by simpa using e
      simp only [this]
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl e
      · have := entryA_mem h2 hq'; unfold entryA at this; exact this

theorem entryA_not : ∀ {PS : List Param} {v : Nat}, v ∉ PS.map Param.v → entryA PS v = .dead
  | [], _, _ => rfl
  | q0 :: PS, v, hv => by
    simp only [List.map_cons, List.mem_cons, not_or] at hv
    unfold entryA
    simp only [List.find?_cons]
    have : (q0.v == v) = false := by simpa using (Ne.symm hv.1)
    simp only [this]
    have := entryA_not (PS := PS) hv.2; unfold entryA at this; exact this

/-- The callee's variables while its parameters are bound: the parameters still to bind are
empty, the others agree with the entry state. -/
def CInv (h : Heap) (Q : Nat → Prop) (m : Nat) (PS : List Param) (cenv : List Bind) (ps : List Param) :
    Prop :=
  cenv.length = m ∧ ∀ v (hv : v < cenv.length),
    (v ∈ ps.map Param.v → cenv[v] = .none) ∧ (v ∉ ps.map Param.v → BindOK h Q (entryA PS v) cenv[v])

theorem CInv.init {h : Heap} {Q : Nat → Prop} {m : Nat} (PS : List Param) :
    CInv h Q m PS (List.replicate m .none) PS := by
  refine ⟨by simp, fun v hv => ⟨fun _ => by simp, fun hn => ?_⟩⟩
  rw [entryA_not hn]; simp [BindOK, Bind.isOwn]

theorem CInv.step {h : Heap} {Q : Nat → Prop} {m : Nat} {PS : List Param} {cenv : List Bind}
    {q : Param} {qs : List Param} (hc : CInv h Q m PS cenv (q :: qs)) (hnd : nodupB (PS.map Param.v) = true)
    (hq : q ∈ PS) (hqs : q.v ∉ qs.map Param.v) (hvm : q.v < m) {b : Bind} (hb : BindOK h Q q.ak b) :
    ∃ c', defv cenv q.v b = some c' ∧ CInv h Q m PS c' qs := by
  have hv' : q.v < cenv.length := hc.1 ▸ hvm
  have hnone : cenv[q.v] = .none := (hc.2 q.v hv').1 (by simp)
  refine ⟨cenv.set q.v b, by simp [defv, List.getElem?_eq_getElem hv', hnone], by simp [hc.1], ?_⟩
  intro v hv
  simp only [List.length_set] at hv
  by_cases e : v = q.v
  · subst e
    refine ⟨fun h1 => absurd h1 hqs, fun _ => ?_⟩
    simp only [List.getElem_set_self]; rw [entryA_mem hnd hq]; exact hb
  · have := hc.2 v hv
    simp only [List.getElem_set_ne (Ne.symm e)]
    refine ⟨fun h1 => this.1 (List.mem_cons_of_mem _ h1), fun h1 => this.2 ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e, h1⟩

theorem bindParams_sim {h : Heap} {P : Nat → Prop} {n m : Nat} {a : AState} {Lall : List Nat}
    {PS : List Param} {env0 : List Bind} (hnd : nodupB (PS.map Param.v) = true) (hvm : ∀ q ∈ PS, q.v < m) :
    ∀ (ps : List Param) (args : List Arg) (env cenv : List Bind) (Lp : List Nat),
    (∀ q ∈ ps, q ∈ PS) → nodupB (ps.map Param.v) = true →
    argsOK n a Lall ps args = true →
    (∀ v ∈ loanVars args, v ∉ Lp ∧ v ∈ Lall) → nodupB (loanVars args) = true → (∀ v ∈ Lp, v ∈ Lall) →
    EnvOK h P n a env Lp → (∀ v, v ∉ Lp → env[v]? = env0[v]?) →
    CInv h (fun x => (∃ v, v ∉ Lall ∧ env0[v]? = some (.own x)) ∨ P x) m PS cenv ps →
    ∃ e1 c1, bindParams env ps args cenv = some (e1, c1) ∧ EnvOK h P n a e1 (Lp ++ loanVars args) ∧
      (∀ v, v ∉ Lp ++ loanVars args → e1[v]? = env0[v]?) ∧
      CInv h (fun x => (∃ v, v ∉ Lall ∧ env0[v]? = some (.own x)) ∨ P x) m PS c1 []
  | [], [], env, cenv, Lp, _, _, _, _, _, _, he, hag, hc =>
    ⟨env, cenv, rfl, by simpa [loanVars] using he, by simpa [loanVars] using hag, hc⟩
  | q :: qs, g :: gs, env, cenv, Lp, hsub, hndq, hargs, hlv, hndl, hLp, he, hag, hc => by
    simp only [argsOK, Bool.and_eq_true] at hargs
    obtain ⟨hg, hgs⟩ := hargs
    simp only [List.map_cons] at hndq
    obtain ⟨hqs, hndqs⟩ := nodupB_cons hndq
    have hqPS : q ∈ PS := hsub q (by simp)
    have hsub' : ∀ q' ∈ qs, q' ∈ PS := fun q' h' => hsub q' (by simp [h'])
    rcases q with ⟨qv, qk, ql⟩
    cases qk with
    | raw =>
      cases ql
      · cases g with
        | val v =>
            simp only [argOK, beq_iff_eq] at hg
            obtain ⟨m', _, hx⟩ := readRaw_sim he hg
            have hq : (⟨qv, .raw, false⟩ : Param).ak = .raw := rfl
            obtain ⟨c', hc1, hc2⟩ := hc.step hnd hqPS hqs (hvm _ hqPS) (b := .raw m') (by rw [hq]; exact ⟨m', rfl⟩)
            obtain ⟨e1, c1, r1, r2, r3, r4⟩ := bindParams_sim hnd hvm qs gs env c' Lp hsub' hndqs hgs
              (by simpa [loanVars] using hlv) (by simpa [loanVars] using hndl) hLp he hag hc2
            refine ⟨e1, c1, ?_, by simpa [loanVars] using r2, by simpa [loanVars] using r3, r4⟩
            simp only [bindParams, hx]; simp only at hc1; rw [hc1]; exact r1
        | loan v => simp [argOK] at hg
      · cases g <;> simp [argOK] at hg
    | ref d =>
      cases ql
      · cases g with
        | val v =>
            simp only [argOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
              List.contains_eq_mem, decide_eq_false_iff_not] at hg
            obtain ⟨hk, hvL⟩ := hg
            have hq : (⟨qv, .ref d, false⟩ : Param).ak = .bor d := rfl
            have hvLp : v ∉ Lp := fun h1 => hvL (hLp v h1)
            rcases hk with hk | hk
            · obtain ⟨hv, hav⟩ := look_eq hk (by simp)
              obtain ⟨b, hb, hkb⟩ := he.at hv hvLp
              rw [hav] at hkb; obtain ⟨x, c, rfl, hx, hd⟩ := hkb
              obtain ⟨c', hc1, hc2⟩ := hc.step hnd hqPS hqs (hvm _ hqPS) (b := .bor x)
                (by rw [hq]; exact ⟨x, c, rfl, hx, hd, .inl (.inl ⟨v, hvL, by rw [← hag v hvLp]; exact hb⟩)⟩)
              obtain ⟨e1, c1, r1, r2, r3, r4⟩ := bindParams_sim hnd hvm qs gs env c' Lp hsub' hndqs hgs
                (by simpa [loanVars] using hlv) (by simpa [loanVars] using hndl) hLp he hag hc2
              refine ⟨e1, c1, ?_, by simpa [loanVars] using r2, by simpa [loanVars] using r3, r4⟩
              simp only [bindParams, hb]; simp only at hc1; rw [hc1]; exact r1
            · obtain ⟨hv, hav⟩ := look_eq hk (by simp)
              obtain ⟨b, hb, hkb⟩ := he.at hv hvLp
              rw [hav] at hkb; obtain ⟨x, c, rfl, hx, hd, hm⟩ := hkb
              obtain ⟨c', hc1, hc2⟩ := hc.step hnd hqPS hqs (hvm _ hqPS) (b := .bor x)
                (by rw [hq]; exact ⟨x, c, rfl, hx, hd, hm.imp_left .inr⟩)
              obtain ⟨e1, c1, r1, r2, r3, r4⟩ := bindParams_sim hnd hvm qs gs env c' Lp hsub' hndqs hgs
                (by simpa [loanVars] using hlv) (by simpa [loanVars] using hndl) hLp he hag hc2
              refine ⟨e1, c1, ?_, by simpa [loanVars] using r2, by simpa [loanVars] using r3, r4⟩
              simp only [bindParams, hb]; simp only at hc1; rw [hc1]; exact r1
        | loan v => simp [argOK] at hg
      · cases g with
        | val v => simp [argOK] at hg
        | loan v =>
            simp only [argOK, beq_iff_eq] at hg
            have hq : (⟨qv, .ref d, true⟩ : Param).ak = .own d := rfl
            simp only [loanVars, List.mem_cons] at hlv
            have hvLp : v ∉ Lp := (hlv v (.inl rfl)).1
            have hvL : v ∈ Lall := (hlv v (.inl rfl)).2
            obtain ⟨hndv, hndl'⟩ := nodupB_cons (by simpa [loanVars] using hndl)
            obtain ⟨hv, hav⟩ := look_eq hg (by simp)
            obtain ⟨b, hb, hkb⟩ := he.at hv hvLp
            rw [hav] at hkb; obtain ⟨x, c, rfl, hx, hd⟩ := hkb
            obtain ⟨c', hc1, hc2⟩ := hc.step hnd hqPS hqs (hvm _ hqPS) (b := .own x)
              (by rw [hq]; exact ⟨x, c, rfl, hx, hd⟩)
            have hv' : v < env.length := he.1 ▸ hv
            -- the caller's environment with `v` lent
            have he' : EnvOK h P n a (env.set v .none) (Lp ++ [v]) := by
              refine ⟨by simp [he.1], fun w hw => ?_⟩
              simp only [List.length_set] at hw
              by_cases e : w = v
              · subst e
                exact ⟨fun _ => ⟨by simp, d, hav⟩, fun h1 => absurd (by simp) h1⟩
              · have := he.2 w hw
                simp only [List.getElem_set_ne (Ne.symm e), List.mem_append, List.mem_singleton, e,
                  or_false]
                exact this
            have hag' : ∀ w, w ∉ Lp ++ [v] → (env.set v .none)[w]? = env0[w]? := by
              intro w hw
              simp only [List.mem_append, List.mem_singleton, not_or] at hw
              rw [List.getElem?_set_ne (Ne.symm hw.2)]; exact hag w hw.1
            obtain ⟨e1, c1, r1, r2, r3, r4⟩ := bindParams_sim hnd hvm qs gs (env.set v .none) c' (Lp ++ [v]) hsub'
              hndqs hgs
              (fun w hw => ⟨by
                  simp only [List.mem_append, List.mem_singleton, not_or]
                  exact ⟨(hlv w (.inr hw)).1, fun e => hndv (e ▸ hw)⟩, (hlv w (.inr hw)).2⟩)
              hndl' (fun w hw => by
                simp only [List.mem_append, List.mem_singleton] at hw
                rcases hw with hw | rfl
                · exact hLp w hw
                · exact hvL) he' hag' hc2
            refine ⟨e1, c1, ?_, by simpa [loanVars] using r2, by simpa [loanVars] using r3, r4⟩
            simp only [bindParams]
            have ht : takeOwn env v = some (x, env.set v .none) := by simp [takeOwn, hb]
            rw [ht]; simp only at hc1 ⊢; rw [hc1]; exact r1
  | [], _ :: _, _, _, _, _, _, hargs, _, _, _, _, _, _ => by simp [argsOK] at hargs
  | _ :: _, [], _, _, _, _, _, hargs, _, _, _, _, _, _ => by simp [argsOK] at hargs

end Counted
