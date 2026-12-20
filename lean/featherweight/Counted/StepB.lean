import Counted.Facts

/-!
# An accepted program's instructions never get stuck, and keep the validator's invariant
-/

namespace Counted

set_option linter.deprecated false

section
variable {p : Prog} {ann : Ann} {s : St} {fr : Frame} {frs : List Frame} {rest : List Instr}

theorem InvB.finish (hb : InvB p ann s) (hs : s.stack = fr :: frs) {s' : St} {F : Fn} {a' : AState}
    {e : List Bind} (hA : InvA s') (hH : HeapOK p s'.heap) (hg : Grow s.heap s'.heap)
    (hstk : s'.stack = { fr with env := e, rest := rest } :: frs)
    (hF : p.fns[fr.fn]? = some F) (hchk : checkSeq p F (ann fr.fn) a' rest fr.term = true)
    (he : EnvOK s'.heap (· ∈ stackHolds frs) F.nvars a' e []) : InvB p ann s' where
  a := hA
  heap := hH
  stack := by
    have hst := hb.stack; rw [hs] at hst
    rw [hstk]; exact ⟨⟨F, a', hF, hchk, he⟩, hst.2.grow hg⟩
  lit k l hl := by
    obtain ⟨c', h1, _, _, h4⟩ := hg k _ (hb.lit k l hl)
    rw [h1, h4 rfl]

theorem FieldsOK.length {h : Heap} : ∀ {ks : List Kind} {ws : List Word}, FieldsOK h ks ws →
    ks.length = ws.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h2⟩ => by simp [FieldsOK.length h2]
  | [], _ :: _, hf => hf.elim
  | _ :: _, [], hf => hf.elim

theorem inc_eq_incAll (h : Heap) (a : Nat) : inc h a = incAll h [a] := rfl

theorem inc_desc {h : Heap} {y : Nat} {c : Cell} (hy : h y = some c) :
    ∃ c', inc h y y = some c' ∧ c'.desc = c.desc := by
  rw [inc_eq_incAll, incAll_apply, hy]; exact ⟨_, rfl, incCell_desc _ _⟩

theorem stepB_instr (hp : checkProg p ann = true) (hb : InvB p ann s) (hs : s.stack = fr :: frs)
    {i : Instr} (hr : fr.rest = i :: rest) :
    ∃ s', execInstr p s fr frs i rest = some s' ∧ InvB p ann s' := by
  have hst := hb.stack; rw [hs] at hst
  obtain ⟨⟨F, a, hF, hchk, he⟩, hrest⟩ := hst
  rw [hr] at hchk
  obtain ⟨a', hx, hchk'⟩ := checkSeq_cons hchk
  cases i with
  | raw t n =>
    simp only [xfer] at hx
    obtain ⟨e', hd, he'⟩ := aDef_sim he hx (b := .raw n) ⟨n, rfl⟩
    have hexec : execInstr p s fr frs (.raw t n) rest = some (setTop s { fr with env := e', rest := rest } frs) := by
      simp [execInstr, hd]
    exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF hchk' he'⟩
  | prim t op x y =>
    simp only [xfer] at hx
    split at hx
    next hc =>
      obtain ⟨m, hm, _⟩ := readRaw_sim he hc.1
      obtain ⟨m', hm', _⟩ := readRaw_sim he hc.2
      obtain ⟨e', hd, he'⟩ := aDef_sim he hx (b := .raw (op.eval m m')) ⟨_, rfl⟩
      have hexec : execInstr p s fr frs (.prim t op x y) rest =
          some (setTop s { fr with env := e', rest := rest } frs) := by
        simp [execInstr, hm, hm', hd]
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF hchk' he'⟩
    next => simp at hx
  | const t k =>
    simp only [xfer] at hx
    split at hx
    next l hl =>
      have hk := hb.lit k l hl
      obtain ⟨e', hd, he'⟩ := aDef_sim he hx (b := .own k) ⟨k, _, rfl, hk, rfl⟩
      have hexec : execInstr p s fr frs (.const t k) rest =
          some (setTop s { fr with env := e', rest := rest } frs) := by
        simp [execInstr, hk, hd]
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF hchk' he'⟩
    next => simp at hx
  | copy t x =>
    simp only [xfer] at hx
    split at hx
    next hl =>
      obtain ⟨m, _, hxx⟩ := readRaw_sim he hl
      obtain ⟨e', hd, he'⟩ := aDef_sim he hx (b := .raw m) ⟨m, rfl⟩
      have hexec : execInstr p s fr frs (.copy t x) rest =
          some (setTop s { fr with env := e', rest := rest } frs) := by
        simp [execInstr, hxx, hd]
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF hchk' he'⟩
    all_goals first
      | (simp at hx; done)
      | skip
    all_goals
      rename_i d hl
      obtain ⟨y, c, _, hy, hdy, hxx⟩ := readRef_sim he (by first | exact .inl hl | exact .inr hl)
      have hg : Grow s.heap (inc s.heap y) := by rw [inc_eq_incAll]; exact Grow.incAll _ _
      obtain ⟨c', hc', hdc'⟩ := inc_desc hy
      obtain ⟨e', hd, he'⟩ := aDef_sim (he.grow hg) hx (b := .own y) ⟨y, c', rfl, hc', hdc'.trans hdy⟩
      have hexec : execInstr p s fr frs (.copy t x) rest =
          some { setTop s { fr with env := e', rest := rest } frs with heap := inc s.heap y } := by
        rcases hxx with hxx | hxx <;> simp [execInstr, hxx, hy, hd]
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1
        (by rw [inc_eq_incAll]; exact hb.heap.incAll _) hg rfl hF hchk' he'⟩
  | move t x =>
    simp only [xfer] at hx
    split at hx
    next d a1 ht =>
      obtain ⟨y, c, e1, ht', _, hy, hdy, he1⟩ := aTake_sim he ht
      obtain ⟨e', hd, he'⟩ := aDef_sim he1 hx (b := .own y) ⟨y, c, rfl, hy, hdy⟩
      have hexec : execInstr p s fr frs (.move t x) rest =
          some (setTop s { fr with env := e', rest := rest } frs) := by
        simp [execInstr, ht', hd]
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF hchk' he'⟩
    next => simp at hx
  | drop x =>
    simp only [xfer] at hx
    cases ht : aTake F.nvars a x with
    | none => simp [ht] at hx
    | some r =>
      obtain ⟨d, a1⟩ := r
      simp [ht] at hx; subst hx
      obtain ⟨y, c, e1, ht', _, _, _, he1⟩ := aTake_sim he ht
      have hexec : execInstr p s fr frs (.drop x) rest =
          some { setTop s { fr with env := e1, rest := rest } frs with queue := y :: s.queue } := by
        simp [execInstr, ht']
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF hchk' he1⟩
  | new t d xs =>
    simp only [xfer] at hx
    split at hx
    next a1 hv =>
      obtain ⟨ws, e1, htv, hfs, he1⟩ := aVals_sim he hv
      have hn := hb.a.next_free
      let cell : Cell := ⟨d, 1, false, ws⟩
      have hg := Grow.alloc hn cell
      obtain ⟨e', hd, he'⟩ := aDef_sim (he1.grow hg) hx (b := .own s.next)
        ⟨s.next, cell, rfl, by simp [upd_apply], rfl⟩
      have hexec : execInstr p s fr frs (.new t d xs) rest =
          some { setTop s { fr with env := e', rest := rest } frs with
            heap := upd s.heap s.next (some cell), next := s.next + 1 } := by
        simp [execInstr, htv, hd, cell]
      exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 (hb.heap.alloc hn cell hfs) hg rfl
        hF hchk' he'⟩
    next => simp at hx
  | get t x i =>
    simp only [xfer] at hx
    cases hl : look F.nvars a x with
    | dead => simp [hl] at hx
    | raw => simp [hl] at hx
    | own d | bor d =>
      simp only [hl] at hx
      split at hx
      next k hk =>
        obtain ⟨y, c, hrr, hy, hdy, _⟩ := readRef_sim he (by first | exact .inl hl | exact .inr hl)
        have hfc := hb.heap y c hy
        rw [hdy] at hfc
        obtain ⟨w, hw, hkw⟩ := hfc.get hk
        cases k with
        | raw =>
          obtain ⟨m, rfl⟩ := hkw
          obtain ⟨e', hd, he'⟩ := aDef_sim he hx (b := .raw m) ⟨m, rfl⟩
          have hexec : execInstr p s fr frs (.get t x i) rest =
              some (setTop s { fr with env := e', rest := rest } frs) := by
            simp [execInstr, hrr, hy, hw, hd]
          exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1 hb.heap (Grow.refl _) rfl hF
            hchk' he'⟩
        | ref d' =>
          obtain ⟨b, cb, rfl, hbb, hdb⟩ := hkw
          have hg : Grow s.heap (inc s.heap b) := by rw [inc_eq_incAll]; exact Grow.incAll _ _
          obtain ⟨c', hc', hdc'⟩ := inc_desc hbb
          obtain ⟨e', hd, he'⟩ := aDef_sim (he.grow hg) hx (b := .own b) ⟨b, c', rfl, hc', hdc'.trans hdb⟩
          have hexec : execInstr p s fr frs (.get t x i) rest =
              some { setTop s { fr with env := e', rest := rest } frs with heap := inc s.heap b } := by
            simp [execInstr, hrr, hy, hw, hbb, hd]
          exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1
            (by rw [inc_eq_incAll]; exact hb.heap.incAll _) hg rfl hF hchk' he'⟩
      next => simp at hx
  | update t x i y =>
    simp only [xfer] at hx
    split at hx
    next d a1 ht =>
      split at hx
      next k hk =>
        split at hx
        next a2 hv =>
          obtain ⟨ya, c, e1, ht', _, hya, hdc, he1⟩ := aTake_sim he ht
          obtain ⟨ws, e2, htv, hfw, he2⟩ := aVals_sim he1 hv
          obtain ⟨w, rfl, htv1⟩ := takeVal_of_takeVals htv
          have hkw : FieldOK s.heap k w := hfw.1
          have hfc := hb.heap ya c hya
          rw [hdc] at hfc
          have hl : i < c.fields.length := by
            have hl1 := (List.getElem?_eq_some_iff.mp hk).1
            have := hfc.length; omega
          have hold : c.fields[i]? = some c.fields[i] := List.getElem?_eq_getElem hl
          have hfs' : FieldsOK s.heap (p.slots c.desc) (c.fields.set i w) := by
            rw [hdc]; exact hfc.set hk hkw
          by_cases hu : c.immortal = false ∧ c.count = 1
          · -- in place
            have hg := Grow.inplace hya hu.1 (c.fields.set i w)
            obtain ⟨e', hd, he'⟩ := aDef_sim (he2.grow hg) hx (b := .own ya)
              ⟨ya, { c with fields := c.fields.set i w }, rfl, by simp [upd_apply], hdc⟩
            have hexec : execInstr p s fr frs (.update t x i y) rest =
                some { setTop s { fr with env := e', rest := rest } frs with
                  heap := upd s.heap ya (some { c with fields := c.fields.set i w }),
                  queue := c.fields[i].refs ++ s.queue } := by
              simp only [execInstr, ht', hya, htv1, hold, if_pos hu, hd, Option.map_some]
            exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1
              (hb.heap.inplace hya hu.1 _ hfs') hg rfl hF hchk' he'⟩
          · -- copy
            let L := refsOf (c.fields.set i (.raw 0))
            let cell : Cell := ⟨c.desc, 1, false, c.fields.set i w⟩
            have hn : incAll s.heap L s.next = none := by
              rw [incAll_apply, hb.a.next_free]; rfl
            have hg : Grow s.heap (upd (incAll s.heap L) s.next (some cell)) :=
              (Grow.incAll _ _).trans (Grow.alloc hn cell)
            obtain ⟨e', hd, he'⟩ := aDef_sim (he2.grow hg) hx (b := .own s.next)
              ⟨s.next, cell, rfl, by simp [upd_apply], hdc⟩
            have hexec : execInstr p s fr frs (.update t x i y) rest =
                some { setTop s { fr with env := e', rest := rest } frs with
                  heap := upd (incAll s.heap L) s.next (some cell),
                  next := s.next + 1, queue := ya :: s.queue } := by
              simp only [execInstr, ht', hya, htv1, hold, if_neg hu, hd, Option.map_some]; rfl
            exact ⟨_, hexec, hb.finish hs (invA_execInstr hb.a hs hexec).1
              ((hb.heap.incAll L).alloc hn cell (hfs'.grow (Grow.incAll _ _))) hg rfl hF hchk' he'⟩
        next => simp at hx
      next => simp at hx
    next => simp at hx
  | call ts f args pv pb =>
    simp only [xfer] at hx
    split at hx
    next G hG =>
      split at hx
      next hc =>
        obtain ⟨hbl, hnd, hargs⟩ := hc
        split at hx
        next ap hap =>
          split at hx
          next hpb =>
            have hcG := checkProg_fn hp hG
            obtain ⟨hpnd, hpv⟩ := paramsOK_spec (checkFn_params hcG)
            obtain ⟨hbl0, hfit0⟩ := checkFn_entry hcG
            obtain ⟨blk, hblk⟩ : ∃ blk, G.blocks[0]? = some blk :=
              ⟨G.blocks[0], List.getElem?_eq_getElem hbl0⟩
            have hchk0 := checkFn_block hcG hblk
            obtain ⟨e1, c1, hbp, heC, hagree, hC⟩ :=
              bindParams_sim (P := (· ∈ stackHolds frs)) (Lall := loanVars args) (env0 := fr.env) hpnd hpv
                G.params args fr.env (List.replicate G.nvars .none) [] (fun _ h => h) hpnd hargs
                (fun v hv => ⟨by simp, hv⟩) hnd (by simp) he (fun _ _ => rfl) (CInv.init G.params)
            let caller : Frame := { fr with env := e1 }
            let callee : Frame := ⟨f, c1, blk.instrs, blk.term⟩
            have hexec : execInstr p s fr frs (.call ts f args pv pb) rest =
                some { s with stack := callee :: caller :: frs } := by
              simp [execInstr, hG, hblk, hbp, callee, caller]
            refine ⟨_, hexec, ⟨(invA_execInstr hb.a hs hexec).1, hb.heap, ?_, hb.lit⟩⟩
            refine ⟨⟨G, ann f 0, hG, hchk0, ?_⟩, ⟨ts, args, pv, pb, rest, hr, F, a, hF,
              (by show checkSeq p F (ann fr.fn) a fr.rest fr.term = true; rw [hr]; exact hchk), ?_⟩, hrest⟩
            · refine fits_sim (EnvOK.mono ?_ (EnvOK.of_CInv hC)) hfit0
              intro x hx
              rcases hx with ⟨v, hv, hv'⟩ | hx
              · have h1 := hagree v (by simpa using hv)
                rw [hv'] at h1
                have hvl : v < e1.length := (List.getElem?_eq_some_iff.mp h1).1
                have h2 : e1[v] = .own x := by
                  rw [List.getElem?_eq_getElem hvl] at h1; simpa using h1
                simp [stackHolds_cons, caller, mem_holdsOf hvl h2]
              · simp [stackHolds_cons, hx]
            · simpa using heC
          next => simp at hx
        next => simp at hx
      next => simp at hx
    next => simp at hx

end

end Counted
