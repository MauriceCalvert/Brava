import Counted.StepB

/-!
# Validator soundness (docs/spec/design/rc_reliability.md §4.2, T8e)

`Counted.validate_sound`: every reachable state of a program the validator accepts can step: it
is never stuck. Since every violation of the ownership discipline is a stuck state of the
semantics (a read or release of a freed cell, a drop or consumption of a variable that owns
nothing, a leak at a return or panic exit, an overwritten reference), an accepted program
commits none of them, on any path, panic paths included. With the counting invariant
(`invA_reach`) and `exit_no_leak`, it ends with only immortal cells live.
-/

namespace Counted

set_option linter.deprecated false

section
variable {p : Prog} {ann : Ann} {s : St} {fr : Frame} {frs : List Frame}

theorem InvB.finish2 (hb : InvB p ann s) (hs : s.stack = fr :: frs) {s' : St} {F : Fn} {a' : AState}
    {fr' : Frame} (hA : InvA s') (hH : HeapOK p s'.heap) (hg : Grow s.heap s'.heap)
    (hstk : s'.stack = fr' :: frs) (hfn : fr'.fn = fr.fn)
    (hF : p.fns[fr.fn]? = some F) (hchk : checkSeq p F (ann fr.fn) a' fr'.rest fr'.term = true)
    (he : EnvOK s'.heap (· ∈ stackHolds frs) F.nvars a' fr'.env []) : InvB p ann s' where
  a := hA
  heap := hH
  stack := by
    have hst := hb.stack; rw [hs] at hst
    rw [hstk]; exact ⟨⟨F, a', hfn ▸ hF, hfn ▸ hchk, he⟩, hfn ▸ hst.2.grow hg⟩
  lit k l hl := by
    obtain ⟨c', h1, _, _, h4⟩ := hg k _ (hb.lit k l hl)
    rw [h1, h4 rfl]

theorem jump_some {fr : Frame} {F : Fn} (hF : p.fns[fr.fn]? = some F) {b : Nat} {blk : Block}
    (hblk : F.blocks[b]? = some blk) : jump p fr b = some { fr with rest := blk.instrs, term := blk.term } := by
  simp [jump, hF, hblk]

theorem block_of_lt {F : Fn} {b : Nat} (hb : b < F.blocks.length) : ∃ blk, F.blocks[b]? = some blk :=
  ⟨F.blocks[b], List.getElem?_eq_getElem hb⟩

theorem stepB_term (hp : checkProg p ann = true) (hb : InvB p ann s) (hs : s.stack = fr :: frs)
    (hr : fr.rest = []) : ∃ s', execTerm p s fr frs fr.term = some s' ∧ InvB p ann s' := by
  have hst := hb.stack; rw [hs] at hst
  obtain ⟨⟨F, a, hF, hchk, he⟩, hrest⟩ := hst
  rw [hr] at hchk
  simp only [checkSeq] at hchk
  have hcF := checkProg_fn hp hF
  cases ht : fr.term with
  | goto b =>
    rw [ht] at hchk
    simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hbl, hfit⟩ := hchk
    obtain ⟨blk, hblk⟩ := block_of_lt hbl
    have hexec : execTerm p s fr frs (.goto b) =
        some (setTop s { fr with rest := blk.instrs, term := blk.term } frs) := by
      simp [execTerm, jump_some hF hblk]
    exact ⟨_, hexec, hb.finish2 hs (invA_execTerm hb.a hs hexec).1 hb.heap (Grow.refl _) rfl rfl hF
      (checkFn_block hcF hblk) (fits_sim he hfit)⟩
  | cbr x b1 b2 =>
    rw [ht] at hchk
    simp only [checkTerm, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨hxr, hb1⟩, hf1⟩, hb2⟩, hf2⟩ := hchk
    obtain ⟨m, hm, _⟩ := readRaw_sim he hxr
    let b := if m ≠ 0 then b1 else b2
    have hbl : b < F.blocks.length := by simp only [b]; split <;> assumption
    have hfit : fits F.nvars a (ann fr.fn b) = true := by simp only [b]; split <;> assumption
    obtain ⟨blk, hblk⟩ := block_of_lt hbl
    have hexec : execTerm p s fr frs (.cbr x b1 b2) =
        some (setTop s { fr with rest := blk.instrs, term := blk.term } frs) := by
      simp only [execTerm, hm]; rw [jump_some hF hblk]; rfl
    exact ⟨_, hexec, hb.finish2 hs (invA_execTerm hb.a hs hexec).1 hb.heap (Grow.refl _) rfl rfl hF
      (checkFn_block hcF hblk) (fits_sim he hfit)⟩
  | ret xs =>
    rw [ht] at hchk
    simp only [checkTerm] at hchk
    split at hchk
    next a1 hv =>
      split at hchk
      next a2 hl =>
        obtain ⟨ws, e1, htv, hfws, he1⟩ := aVals_sim he hv
        obtain ⟨ls, e2, htl, hfls, he2⟩ := aLoans_sim he1 hl
        have hno := aNoOwn_sim he2 hchk
        cases frs with
        | nil =>
          have hexec : execTerm p s fr [] (.ret xs) =
              some { s with stack := [], queue := refsOf ws ++ ls ++ s.queue, fin := some (.returned ws) } := by
            simp [execTerm, hF, htv, htl, hno]
          exact ⟨_, hexec, ⟨(invA_execTerm hb.a hs hexec).1, hb.heap, trivial, hb.lit⟩⟩
        | cons g gs =>
          obtain ⟨⟨ts, args, pv, pb, rest', hgr, Fg, ag, hFg, hchkg, heg⟩, hgs⟩ := hrest
          rw [hgr] at hchkg
          obtain ⟨ag', hxg, hchkg'⟩ := checkSeq_cons hchkg
          simp only [xfer, hF] at hxg
          split at hxg
          next hc =>
            obtain ⟨_, hnd, hargs⟩ := hc
            split at hxg
            next ap hap =>
              split at hxg
              next hpb =>
                obtain ⟨e3, hd3, he3⟩ := aDefs_sim heg hxg hfws
                have hal := LoanAlign.of_own (fun v hv => aDefs_own hxg hv) (argsOK_align hargs)
                obtain ⟨e4, hre, he4⟩ := restoreLoans_sim he3 hal hnd hfls
                have hexec : execTerm p s fr (g :: gs) (.ret xs) =
                    some { s with stack := { g with env := e4, rest := rest' } :: gs } := by
                  simp [execTerm, hF, htv, htl, hno, hgr, hd3, hre]
                refine ⟨_, hexec, ⟨(invA_execTerm hb.a hs hexec).1, hb.heap, ?_, hb.lit⟩⟩
                exact ⟨⟨Fg, ag', hFg, hchkg', he4⟩, hgs⟩
              next => simp at hxg
            next => simp at hxg
          next => simp at hxg
      next => simp at hchk
    next => simp at hchk
  | panic x =>
    rw [ht] at hchk
    simp only [checkTerm] at hchk
    split at hchk
    next a1 hv =>
      split at hchk
      next a2 hl =>
        obtain ⟨ws, e1, htv, hfws, he1⟩ := aVals_sim he hv
        obtain ⟨w, rfl, htv1⟩ := takeVal_of_takeVals htv
        have hkw : FieldOK s.heap p.panicKind w := hfws.1
        obtain ⟨ls, e2, htl, hfls, he2⟩ := aLoans_sim he1 hl
        have hno := aNoOwn_sim he2 hchk
        cases frs with
        | nil =>
          have hexec : execTerm p s fr [] (.panic x) =
              some { s with stack := [], queue := w.refs ++ ls ++ s.queue, fin := some (.panicked w) } := by
            simp [execTerm, hF, htv1, htl, hno]
          exact ⟨_, hexec, ⟨(invA_execTerm hb.a hs hexec).1, hb.heap, trivial, hb.lit⟩⟩
        | cons g gs =>
          obtain ⟨⟨ts, args, pv, pb, rest', hgr, Fg, ag, hFg, hchkg, heg⟩, hgs⟩ := hrest
          rw [hgr] at hchkg
          obtain ⟨ag', hxg, _⟩ := checkSeq_cons hchkg
          simp only [xfer, hF] at hxg
          split at hxg
          next hc =>
            obtain ⟨_, hnd, hargs⟩ := hc
            split at hxg
            next ap hap =>
              split at hxg
              next hpb =>
                obtain ⟨hpbl, hfit⟩ := hpb
                obtain ⟨e3, hd3, he3⟩ := aDef_sim heg hap (b := w.toBind) hkw.bind
                have hal := LoanAlign.of_own (fun v hv => aDef_own hap hv) (argsOK_align hargs)
                obtain ⟨e4, hre, he4⟩ := restoreLoans_sim he3 hal hnd hfls
                obtain ⟨blk, hblk⟩ := block_of_lt hpbl
                have hexec : execTerm p s fr (g :: gs) (.panic x) =
                    some { s with stack := { g with env := e4, rest := blk.instrs, term := blk.term } :: gs } := by
                  simp [execTerm, hF, htv1, htl, hno, hgr, hd3, hre, jump, hFg, hblk]
                refine ⟨_, hexec, ⟨(invA_execTerm hb.a hs hexec).1, hb.heap, ?_, hb.lit⟩⟩
                exact ⟨⟨Fg, ann g.fn pb, hFg, checkFn_block (checkProg_fn hp hFg) hblk, fits_sim he4 hfit⟩, hgs⟩
              next => simp at hxg
            next => simp at hxg
          next => simp at hxg
      next => simp at hchk
    next => simp at hchk

end

/-! ## Drain steps -/

theorem drain_cells {s s' : St} {a : Nat} {q : List Nat} (h : drain s a q = some s') :
    s'.stack = s.stack ∧ s'.next = s.next ∧
      ∀ z c', s'.heap z = some c' → ∃ c, s.heap z = some c ∧ c'.fields = c.fields ∧ c'.desc = c.desc := by
  unfold drain at h
  cases ha : s.heap a with
  | none => simp [ha] at h
  | some c =>
    simp only [ha] at h
    by_cases hm : c.immortal
    · rw [if_pos hm] at h; cases h; exact ⟨rfl, rfl, fun z c' hz => ⟨c', hz, rfl, rfl⟩⟩
    · by_cases hle : c.count ≤ 1
      · rw [if_neg hm, if_pos hle] at h; cases h
        refine ⟨rfl, rfl, fun z c' hz => ?_⟩
        simp only [upd_apply] at hz; split at hz
        · cases hz
        · exact ⟨c', hz, rfl, rfl⟩
      · rw [if_neg hm, if_neg hle] at h; cases h
        refine ⟨rfl, rfl, fun z c' hz => ?_⟩
        simp only [upd_apply] at hz; split at hz
        · rename_i e; subst e; cases hz; exact ⟨c, ha, rfl, rfl⟩
        · exact ⟨c', hz, rfl, rfl⟩

theorem FieldOK.keep {h h' : Heap} (g : Keep h h') : ∀ {k : Kind} {w : Word},
    (∀ b ∈ w.refs, (h' b).isSome = true) → FieldOK h k w → FieldOK h' k w
  | .raw, _, _, hw => hw
  | .ref _, _, hl, ⟨b, c, e, hb, hd⟩ => by
    subst e
    obtain ⟨c', h1⟩ := isSome_iff'.mp (hl b (by simp [Word.refs]))
    exact ⟨b, c', rfl, h1, ((g.1 b c c' hb h1).1).trans hd⟩

theorem FieldsOK.keep {h h' : Heap} (g : Keep h h') : ∀ {ks : List Kind} {ws : List Word},
    (∀ b ∈ refsOf ws, (h' b).isSome = true) → FieldsOK h ks ws → FieldsOK h' ks ws
  | [], [], _, _ => trivial
  | _ :: _, w :: ws, hl, ⟨h1, h2⟩ =>
    ⟨h1.keep g (fun b hb => hl b (by simp [hb])), FieldsOK.keep g (fun b hb => hl b (by simp [hb])) h2⟩
  | [], _ :: _, _, hf => hf.elim
  | _ :: _, [], _, hf => hf.elim

theorem invB_drain {p : Prog} {ann : Ann} {s s' : St} {a : Nat} {q : List Nat} (hb : InvB p ann s)
    (hq : s.queue = a :: q) (h : drain s a q = some s') : InvB p ann s' := by
  have hA := hb.a.of_drain hq h
  have hE := Evo.of_drain h
  obtain ⟨hstk, hnx, hcells⟩ := drain_cells h
  have g := Keep.of_evo hE
  refine ⟨hA, ?_, ?_, ?_⟩
  · intro z c' hz
    obtain ⟨c, h1, h2, h3⟩ := hcells z c' hz
    rw [h2, h3]
    refine (hb.heap z c h1).keep g fun b hb' => hA.live b ?_
    rw [← h2] at hb'
    have : b ∈ cellRefs s'.heap s'.next := mem_cellRefs_of (hA.bound z c' hz) hz hb'
    simp [holders, this]
  · rw [hstk]
    refine hb.stack.keep g fun x hx => hA.live x ?_
    rw [← hstk] at hx; simp [holders, hx]
  · intro k l hl; exact hE.imm k _ (hb.lit k l hl) rfl

/-! ## Every step -/

theorem invB_step {p : Prog} {ann : Ann} {s : St} (hp : checkProg p ann = true) (hb : InvB p ann s) :
    (∀ m, step p s ≠ .stuck m) ∧ ∀ s', step p s = .next s' → InvB p ann s' := by
  cases hq : s.queue with
  | cons a q =>
    have hl : (s.heap a).isSome = true := hb.a.live a (by simp [holders, hq])
    obtain ⟨c, hc⟩ := isSome_iff'.mp hl
    have hd : ∃ s', drain s a q = some s' := by
      unfold drain; rw [hc]; simp only
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    obtain ⟨s', hs'⟩ := hd
    have hstep : step p s = .next s' := by unfold step; rw [hq]; simp only [hs']
    refine ⟨fun m h => (by rw [hstep] at h; cases h), fun s'' h => ?_⟩
    rw [hstep] at h; cases h; exact invB_drain hb hq hs'
  | nil =>
    cases hs : s.stack with
    | nil =>
      have hstep : step p s = .done s.fin := by unfold step; rw [hq, hs]
      exact ⟨fun m h => (by rw [hstep] at h; cases h), fun s' h => (by rw [hstep] at h; cases h)⟩
    | cons fr frs =>
      cases hr : fr.rest with
      | cons i rest =>
        obtain ⟨s', he, hb'⟩ := stepB_instr hp hb hs hr
        have hstep : step p s = .next s' := by unfold step; rw [hq, hs]; simp only [hr, he]
        refine ⟨fun m h => (by rw [hstep] at h; cases h), fun s'' h => ?_⟩
        rw [hstep] at h; cases h; exact hb'
      | nil =>
        obtain ⟨s', he, hb'⟩ := stepB_term hp hb hs hr
        have hstep : step p s = .next s' := by unfold step; rw [hq, hs]; simp only [hr, he]
        refine ⟨fun m h => (by rw [hstep] at h; cases h), fun s'' h => ?_⟩
        rw [hstep] at h; cases h; exact hb'

/-! ## The initial state -/

theorem litFieldsOK_sound {p : Prog} {k : Nat} : ∀ {ws : List Word} {ks : List Kind},
    litFieldsOK p k ws ks = true → FieldsOK (initHeap p.lits) ks ws
  | [], [], _ => trivial
  | .raw n :: ws, .raw :: ks, h => by
    simp only [litFieldsOK] at h; exact ⟨⟨n, rfl⟩, litFieldsOK_sound h⟩
  | .ref b :: ws, .ref d :: ks, h => by
    simp only [litFieldsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨_, hd⟩, hr⟩ := h
    unfold Prog.litKind at hd
    cases hb : p.lits[b]? with
    | none => simp [hb] at hd
    | some lb =>
      simp [hb] at hd
      exact ⟨⟨b, ⟨lb.desc, 0, true, lb.fields⟩, rfl, by simp [initHeap, hb], hd⟩, litFieldsOK_sound hr⟩
  | [], _ :: _, h => by simp [litFieldsOK] at h
  | _ :: _, [], h => by cases ‹Word› <;> simp [litFieldsOK] at h
  | .raw _ :: _, .ref _ :: _, h => by simp [litFieldsOK] at h
  | .ref _ :: _, .raw :: _, h => by simp [litFieldsOK] at h

theorem invB_init {p : Prog} {ann : Ann} (hp : checkProg p ann = true) :
    ∃ s, init p = some s ∧ InvB p ann s := by
  obtain ⟨F, hF, hpar⟩ := checkProg_main hp
  have hcF := checkProg_fn hp hF
  obtain ⟨hbl0, hfit0⟩ := checkFn_entry hcF
  obtain ⟨blk, hblk⟩ := block_of_lt hbl0
  have hlits := checkProg_lits hp
  simp only [litsOK, Bool.and_eq_true, List.all_eq_true] at hlits
  let s0 : St := St.mk (initHeap p.lits) p.lits.length []
    [Frame.mk p.main (List.replicate F.nvars Bind.none) blk.instrs blk.term] none
  have hinit : init p = some s0 := by
    simp [init, hF, hblk, hpar, hlits.1, s0]
  refine ⟨s0, hinit, ⟨invA_init hinit, ?_, ?_, ?_⟩⟩
  · intro a c ha
    simp only [s0, initHeap] at ha
    cases hl : p.lits[a]? with
    | none => simp [hl] at ha
    | some l =>
      simp [hl] at ha; subst ha
      have ha' : a < p.lits.length := (List.getElem?_eq_some_iff.mp hl).1
      have := hlits.2 a (List.mem_range.mpr ha')
      rw [hl] at this
      exact litFieldsOK_sound this
  · refine ⟨⟨F, ann p.main 0, hF, checkFn_block hcF hblk, ?_⟩, trivial⟩
    have hC0 := CInv.init (h := initHeap p.lits) (Q := (· ∈ stackHolds [])) (m := F.nvars) F.params
    rw [hpar] at hC0 hfit0
    exact fits_sim (EnvOK.of_CInv hC0) hfit0
  · intro k l hl; simp [s0, initHeap, hl]

/-! ## The theorems -/

/-- The validator's invariant holds in every reachable state of an accepted program. -/
theorem invB_reach {p : Prog} {ann : Ann} (hp : checkProg p ann = true) {s : St} (hr : Reach p s) :
    InvB p ann s := by
  induction hr with
  | init h =>
    obtain ⟨s0, h0, hb0⟩ := invB_init hp
    rw [h] at h0; cases h0; exact hb0
  | step _ hs ih => exact (invB_step hp ih).2 _ hs

/-- **Validator soundness (T8e).** A program whose OIR `checkProg` accepts, for any block entry
states, is never stuck: no reachable state's step is a stuck state. -/
theorem checkProg_sound {p : Prog} {ann : Ann} (hp : checkProg p ann = true) {s : St} (hr : Reach p s) :
    ∀ m, step p s ≠ .stuck m :=
  (invB_step hp (invB_reach hp hr)).1

/-- **Validator soundness**, for the executable validator: a program `validate` accepts is never
stuck on any reachable state, panic paths included. -/
theorem validate_sound {p : Prog} (hv : validate p = true) {s : St} (hr : Reach p s) :
    ∀ m, step p s ≠ .stuck m :=
  checkProg_sound hv hr

/-- An accepted program has an initial state. -/
theorem validate_init {p : Prog} (hv : validate p = true) : ∃ s, init p = some s :=
  (invB_init hv).imp fun _ h => h.1

theorem runFrom_not_stuck {p : Prog} (hv : validate p = true) :
    ∀ (n : Nat) {s : St}, Reach p s → ∀ m, runFrom p n s ≠ .stuck m
  | 0, _, _, m, h => by simp [runFrom] at h
  | n + 1, s, hr, m, h => by
    simp only [runFrom] at h
    cases hst : step p s with
    | next s' => rw [hst] at h; exact runFrom_not_stuck hv n (.step hr hst) m h
    | done o => rw [hst] at h; cases h
    | stuck m' => exact validate_sound hv hr m' hst

/-- **A run of an accepted program is never stuck**, for any fuel. -/
theorem validate_run {p : Prog} (hv : validate p = true) (fuel : Nat) : ∀ m, run p fuel ≠ .stuck m := by
  obtain ⟨s0, h0⟩ := validate_init hv
  intro m h
  simp only [run, h0] at h
  exact runFrom_not_stuck hv fuel (.init h0) m h

/-- **No leak at exit for an accepted program (T8c).** A reachable state of an accepted program
where the run is done (normal return or panic of `main`, the queue drained) has only immortal
cells live. -/
theorem validate_no_leak {p : Prog} (_ : validate p = true) {s : St} (hr : Reach p s) {o : Option Outcome}
    (h : step p s = .done o) : ∀ a c, s.heap a = some c → c.immortal = true :=
  exit_no_leak hr h

/-- **No use after free (T8b)**: in every reachable state of an accepted program, every reference
a variable owns is to a live cell, and the next step accesses only live cells (an access to a freed
cell is a stuck state, which `validate_sound` excludes). -/
theorem validate_refs_live {p : Prog} (hv : validate p = true) {s : St} (hr : Reach p s) :
    ∀ fr ∈ s.stack, ∀ x, Bind.own x ∈ fr.env → (s.heap x).isSome = true := by
  have hb := invB_reach hv hr
  intro fr hfr x hbm
  apply hb.a.live x
  have : x ∈ stackHolds s.stack := by
    simp only [stackHolds, List.mem_flatMap]
    exact ⟨fr, hfr, by simp only [frameHolds, holdsOf, List.mem_flatMap]; exact ⟨_, hbm, by simp [Bind.owned]⟩⟩
  simp [holders, this]

end Counted
