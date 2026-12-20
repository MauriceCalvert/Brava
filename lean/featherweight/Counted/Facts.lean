import Counted.SimCall

/-!
# Facts of an accepted program, and the heap typing under each heap change
-/

namespace Counted

set_option linter.deprecated false

/-! ## What `checkProg` gives -/

theorem checkProg_fn {p : Prog} {ann : Ann} (hp : checkProg p ann = true) {f : Nat} {F : Fn}
    (hF : p.fns[f]? = some F) : checkFn p F (ann f) = true := by
  simp only [checkProg, Bool.and_eq_true, List.all_eq_true] at hp
  have hf : f < p.fns.length := (List.getElem?_eq_some_iff.mp hF).1
  have := hp.2 f (List.mem_range.mpr hf)
  rw [hF] at this; exact this

theorem checkProg_main {p : Prog} {ann : Ann} (hp : checkProg p ann = true) :
    ∃ F, p.fns[p.main]? = some F ∧ F.params = [] := by
  simp only [checkProg, Bool.and_eq_true] at hp
  have := hp.1.2
  split at this
  next F hF => exact ⟨F, hF, by simpa using this⟩
  next => simp at this

theorem checkProg_lits {p : Prog} {ann : Ann} (hp : checkProg p ann = true) : litsOK p = true := by
  simp only [checkProg, Bool.and_eq_true] at hp; exact hp.1.1

theorem checkFn_params {p : Prog} {F : Fn} {an : Nat → AState} (h : checkFn p F an = true) :
    paramsOK F.nvars F.params = true := by
  simp only [checkFn, Bool.and_eq_true] at h; exact h.1.1.1

theorem checkFn_entry {p : Prog} {F : Fn} {an : Nat → AState} (h : checkFn p F an = true) :
    0 < F.blocks.length ∧ fits F.nvars (entryA F.params) (an 0) = true := by
  simp only [checkFn, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.2, h.1.2⟩

theorem checkFn_block {p : Prog} {F : Fn} {an : Nat → AState} (h : checkFn p F an = true) {b : Nat}
    {blk : Block} (hb : F.blocks[b]? = some blk) : checkSeq p F an (an b) blk.instrs blk.term = true := by
  simp only [checkFn, Bool.and_eq_true, List.all_eq_true] at h
  have hbl : b < F.blocks.length := (List.getElem?_eq_some_iff.mp hb).1
  have := h.2 b (List.mem_range.mpr hbl)
  rw [hb] at this; exact this

theorem paramsOK_spec {n : Nat} {ps : List Param} (h : paramsOK n ps = true) :
    nodupB (ps.map Param.v) = true ∧ ∀ q ∈ ps, q.v < n := by
  simp only [paramsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun q hq => (h.2 q hq).1⟩

theorem checkSeq_cons {p : Prog} {F : Fn} {an : Nat → AState} {a : AState} {i : Instr}
    {is : List Instr} {t : Term} (h : checkSeq p F an a (i :: is) t = true) :
    ∃ a', xfer p F an a i = some a' ∧ checkSeq p F an a' is t = true := by
  simp only [checkSeq] at h
  split at h
  next a' h1 => exact ⟨a', h1, h⟩
  next => simp at h

/-! ## Fields -/

theorem FieldsOK.get {h : Heap} : ∀ {ks : List Kind} {ws : List Word} {i : Nat} {k : Kind},
    FieldsOK h ks ws → ks[i]? = some k → ∃ w, ws[i]? = some w ∧ FieldOK h k w
  | [], _, _, _, _, hk => by simp at hk
  | _ :: _, [], _, _, hf, _ => hf.elim
  | k0 :: ks, w0 :: ws, 0, k, ⟨h1, _⟩, hk => by simp at hk; subst hk; exact ⟨w0, rfl, h1⟩
  | _ :: ks, _ :: ws, i + 1, k, ⟨_, h2⟩, hk => by simp at hk ⊢; exact FieldsOK.get h2 hk

theorem FieldsOK.set {h : Heap} : ∀ {ks : List Kind} {ws : List Word} {i : Nat} {k : Kind} {w : Word},
    FieldsOK h ks ws → ks[i]? = some k → FieldOK h k w → FieldsOK h ks (ws.set i w)
  | [], _, _, _, _, _, hk, _ => by simp at hk
  | _ :: _, [], _, _, _, hf, _, _ => hf.elim
  | k0 :: ks, w0 :: ws, 0, k, w, ⟨_, h2⟩, hk, hw => by simp at hk; subst hk; exact ⟨hw, h2⟩
  | _ :: ks, _ :: ws, i + 1, k, w, ⟨h1, h2⟩, hk, hw => by
    simp at hk; exact ⟨h1, FieldsOK.set h2 hk hw⟩

theorem HeapOK.grow_same {p : Prog} {h h' : Heap} (hh : HeapOK p h) (g : Grow h h')
    (hs : ∀ a c', h' a = some c' → (∃ c, h a = some c ∧ c'.fields = c.fields ∧ c'.desc = c.desc) ∨
      FieldsOK h' (p.slots c'.desc) c'.fields) : HeapOK p h' := by
  intro a c' ha
  rcases hs a c' ha with ⟨c, h1, h2, h3⟩ | h4
  · rw [h2, h3]; exact (hh a c h1).grow g
  · exact h4

theorem HeapOK.incAll {p : Prog} {h : Heap} (hh : HeapOK p h) (L : List Nat) : HeapOK p (incAll h L) :=
  hh.grow_same (Grow.incAll h L) fun a c' ha => by
    rw [incAll_apply] at ha
    cases h1 : h a with
    | none => simp [h1] at ha
    | some c => simp [h1] at ha; subst ha; exact .inl ⟨c, rfl, incCell_fields _ _, incCell_desc _ _⟩

theorem HeapOK.alloc {p : Prog} {h : Heap} (hh : HeapOK p h) {n : Nat} (hn : h n = none) (c : Cell)
    (hc : FieldsOK h (p.slots c.desc) c.fields) : HeapOK p (upd h n (some c)) :=
  hh.grow_same (Grow.alloc hn c) fun a c' ha => by
    simp only [upd_apply] at ha
    split at ha
    · cases ha; exact .inr (hc.grow (Grow.alloc hn c))
    · exact .inl ⟨c', ha, rfl, rfl⟩

theorem HeapOK.inplace {p : Prog} {h : Heap} (hh : HeapOK p h) {a : Nat} {c : Cell}
    (ha : h a = some c) (hci : c.immortal = false) (fs : List Word)
    (hc : FieldsOK h (p.slots c.desc) fs) : HeapOK p (upd h a (some { c with fields := fs })) :=
  hh.grow_same (Grow.inplace ha hci fs) fun z c' hz => by
    simp only [upd_apply] at hz
    split at hz
    · cases hz; exact .inr (hc.grow (Grow.inplace ha hci fs))
    · exact .inl ⟨c', hz, rfl, rfl⟩

/-! ## Abstract definitions keep owned variables -/

theorem aDef_own {n : Nat} {a a' : AState} {t : Nat} {k : AK} (h : aDef n a t k = some a') {v : Nat}
    (hv : (a v).isOwn = true) : a' v = a v := by
  unfold aDef at h
  split at h
  next hc =>
    simp at h; subst h
    simp only [setA]
    split
    · rename_i e; subst e; rw [hc.2] at hv; cases hv
    · rfl
  next => simp at h

theorem aDefs_own {n : Nat} : ∀ {a a' : AState} {ts : List Nat} {ks : List Kind},
    aDefs n a ts ks = some a' → ∀ {v : Nat}, (a v).isOwn = true → a' v = a v
  | a, a', [], [], h, v, hv => by simp [aDefs] at h; subst h; rfl
  | a, a', t :: ts, k :: ks, h, v, hv => by
    simp only [aDefs] at h
    cases h1 : aDef n a t k.ak with
    | none => simp [h1] at h
    | some a1 =>
      simp [h1] at h
      have e1 := aDef_own h1 hv
      rw [aDefs_own h (by rw [e1]; exact hv), e1]
  | _, _, [], _ :: _, h, _, _ => by simp [aDefs] at h
  | _, _, _ :: _, [], h, _, _ => by simp [aDefs] at h

theorem LoanAlign.of_own {n : Nat} {a a' : AState} (h : ∀ v, (a v).isOwn = true → a' v = a v) :
    ∀ {vs : List Nat} {ks : List Kind}, LoanAlign n a vs ks → LoanAlign n a' vs ks
  | [], [], _ => trivial
  | v :: vs, k :: ks, ⟨⟨d, hk, hl⟩, hr⟩ => by
    refine ⟨⟨d, hk, ?_⟩, LoanAlign.of_own h hr⟩
    obtain ⟨hv, hav⟩ := look_eq hl (by simp)
    unfold look; simp only [hv, ite_true]; rw [h v (by simp [hav, AK.isOwn]), hav]
  | [], _ :: _, hal => hal.elim
  | _ :: _, [], hal => hal.elim

/-! ## Callee frames -/

theorem EnvOK.of_CInv {h : Heap} {Q : Nat → Prop} {m : Nat} {PS : List Param} {c : List Bind}
    (hc : CInv h Q m PS c []) : EnvOK h Q m (entryA PS) c [] :=
  ⟨hc.1, fun v hv => ⟨fun hL => by simp at hL, fun _ => (hc.2 v hv).2 (by simp)⟩⟩

theorem EnvOK.mono {h : Heap} {P Q : Nat → Prop} (hPQ : ∀ x, P x → Q x) {n : Nat} {a : AState}
    {env : List Bind} {L : List Nat} (he : EnvOK h P n a env L) : EnvOK h Q n a env L :=
  ⟨he.1, fun v hv => ⟨(he.2 v hv).1, fun hL => ((he.2 v hv).2 hL).mono hPQ⟩⟩

theorem readRef_sim {h : Heap} {P : Nat → Prop} {n : Nat} {a : AState} {env : List Bind}
    (he : EnvOK h P n a env []) {x d : Nat} (hl : look n a x = .own d ∨ look n a x = .bor d) :
    ∃ y c, readRef env x = some y ∧ h y = some c ∧ c.desc = d ∧
      (env[x]? = some (.own y) ∨ env[x]? = some (.bor y)) := by
  rcases hl with hl | hl
  · obtain ⟨hx, hax⟩ := look_eq hl (by simp)
    obtain ⟨b, hb, hk⟩ := he.at hx (by simp)
    rw [hax] at hk; obtain ⟨y, c, rfl, hy, hd⟩ := hk
    exact ⟨y, c, by simp [readRef, hb], hy, hd, .inl hb⟩
  · obtain ⟨hx, hax⟩ := look_eq hl (by simp)
    obtain ⟨b, hb, hk⟩ := he.at hx (by simp)
    rw [hax] at hk; obtain ⟨y, c, rfl, hy, hd, _⟩ := hk
    exact ⟨y, c, by simp [readRef, hb], hy, hd, .inr hb⟩

end Counted
