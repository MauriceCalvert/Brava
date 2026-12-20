import Counted.Exit
import Counted.Validate

/-!
# The validator's invariant

For a program accepted with block entry states `ann` (`checkProg p ann = true`), `InvB p ann s`
says: the counting invariant holds; every cell's fields have the kinds its descriptor gives; and
every frame is at a point the validator checked from some abstract state `a`, whose kinds its
variables have (`EnvOK`): a `raw` variable holds a scalar, an `own d` variable owns a live cell of
descriptor `d`, a `bor d` variable borrows a live cell of descriptor `d` that a caller's frame
owns (or an immortal one), and a `dead` variable owns nothing. A caller suspended in a call has
lent its loaned variables to the callee (`L`).
-/

namespace Counted

set_option linter.deprecated false

/-- A binding against its abstract kind; `held` says which cells a caller's frame owns (a borrow
must point to one of them, or to an immortal cell). -/
def BindOK (h : Heap) (held : Nat → Prop) : AK → Bind → Prop
  | .dead, b => b.isOwn = false
  | .raw, b => ∃ n, b = .raw n
  | .own d, b => ∃ x c, b = .own x ∧ h x = some c ∧ c.desc = d
  | .bor d, b => ∃ x c, b = .bor x ∧ h x = some c ∧ c.desc = d ∧ (held x ∨ c.immortal = true)

def EnvOK (h : Heap) (held : Nat → Prop) (n : Nat) (a : AState) (env : List Bind) (L : List Nat) : Prop :=
  env.length = n ∧ ∀ v (hv : v < env.length),
    (v ∈ L → env[v] = .none ∧ ∃ d, a v = .own d) ∧ (v ∉ L → BindOK h held (a v) env[v])

def FrameOK (p : Prog) (ann : Ann) (h : Heap) (below : List Nat) (L : List Nat) (fr : Frame) : Prop :=
  ∃ F a, p.fns[fr.fn]? = some F ∧ checkSeq p F (ann fr.fn) a fr.rest fr.term = true ∧
    EnvOK h (· ∈ below) F.nvars a fr.env L

/-- The stack: the top frame runs (no loan outstanding); each frame below is suspended in a call
of the function of the frame above it, with that call's loans outstanding. -/
def StackOK (p : Prog) (ann : Ann) (h : Heap) : Option Nat → List Frame → Prop
  | _, [] => True
  | none, fr :: frs => FrameOK p ann h (stackHolds frs) [] fr ∧ StackOK p ann h (some fr.fn) frs
  | some f, fr :: frs =>
    (∃ ts args pv pb rest, fr.rest = .call ts f args pv pb :: rest ∧
      FrameOK p ann h (stackHolds frs) (loanVars args) fr) ∧ StackOK p ann h (some fr.fn) frs

def FieldOK (h : Heap) : Kind → Word → Prop
  | .raw, w => ∃ n, w = .raw n
  | .ref d, w => ∃ b c, w = .ref b ∧ h b = some c ∧ c.desc = d

def FieldsOK (h : Heap) : List Kind → List Word → Prop
  | [], [] => True
  | k :: ks, w :: ws => FieldOK h k w ∧ FieldsOK h ks ws
  | _, _ => False

def HeapOK (p : Prog) (h : Heap) : Prop :=
  ∀ a c, h a = some c → FieldsOK h (p.slots c.desc) c.fields

structure InvB (p : Prog) (ann : Ann) (s : St) : Prop where
  a : InvA s
  heap : HeapOK p s.heap
  stack : StackOK p ann s.heap none s.stack
  /-- the literal pool stays in place, immortal -/
  lit : ∀ k l, p.lits[k]? = some l → s.heap k = some ⟨l.desc, 0, true, l.fields⟩

/-! ## The heap grows during an instruction -/

/-- `h'` keeps every cell of `h`, with its descriptor and immortal mark; an immortal cell is
unchanged. (No instruction frees: cells are freed only by the queue's drain.) -/
def Grow (h h' : Heap) : Prop :=
  ∀ a c, h a = some c → ∃ c', h' a = some c' ∧ c'.desc = c.desc ∧ c'.immortal = c.immortal ∧
    (c.immortal = true → c' = c)

theorem Grow.refl (h : Heap) : Grow h h := fun _ c hc => ⟨c, hc, rfl, rfl, fun _ => rfl⟩

theorem Grow.trans {h1 h2 h3 : Heap} (g1 : Grow h1 h2) (g2 : Grow h2 h3) : Grow h1 h3 := by
  intro a c hc
  obtain ⟨c2, h2a, d2, i2, m2⟩ := g1 a c hc
  obtain ⟨c3, h3a, d3, i3, m3⟩ := g2 a c2 h2a
  refine ⟨c3, h3a, d3.trans d2, i3.trans i2, fun hm => ?_⟩
  rw [m3 (i2 ▸ hm), m2 hm]

theorem Grow.incAll (h : Heap) (L : List Nat) : Grow h (incAll h L) := by
  intro a c hc
  refine ⟨incCell (L.count a) c, by rw [incAll_apply, hc]; rfl, incCell_desc _ _, incCell_immortal _ _,
    fun hm => by simp [incCell, hm]⟩

theorem Grow.alloc {h : Heap} {n : Nat} (hn : h n = none) (c : Cell) : Grow h (upd h n (some c)) := by
  intro a c0 hc
  have : a ≠ n := by intro e; subst e; rw [hn] at hc; cases hc
  exact ⟨c0, by simp [upd_apply, this, hc], rfl, rfl, fun _ => rfl⟩

theorem Grow.inplace {h : Heap} {a : Nat} {c : Cell} (ha : h a = some c) (hci : c.immortal = false)
    (fs : List Word) : Grow h (upd h a (some { c with fields := fs })) := by
  intro z c0 hc
  by_cases e : z = a
  · subst e; rw [ha] at hc; cases hc
    exact ⟨{ c with fields := fs }, by simp [upd_apply], rfl, rfl, fun hm => absurd hm (by simp [hci])⟩
  · exact ⟨c0, by simp [upd_apply, e, hc], rfl, rfl, fun _ => rfl⟩

theorem BindOK.grow {h h' : Heap} (g : Grow h h') {below : Nat → Prop} :
    ∀ {k : AK} {b : Bind}, BindOK h below k b → BindOK h' below k b
  | .dead, _, hb => hb
  | .raw, _, hb => hb
  | .own _, _, ⟨x, c, e, hx, hd⟩ => by
    obtain ⟨c', h1, h2, _, _⟩ := g x c hx; exact ⟨x, c', e, h1, h2.trans hd⟩
  | .bor _, _, ⟨x, c, e, hx, hd, hm⟩ => by
    obtain ⟨c', h1, h2, h3, _⟩ := g x c hx; exact ⟨x, c', e, h1, h2.trans hd, h3 ▸ hm⟩

theorem EnvOK.grow {h h' : Heap} (g : Grow h h') {below : Nat → Prop} {n : Nat} {a : AState}
    {env : List Bind} {L : List Nat} (he : EnvOK h below n a env L) : EnvOK h' below n a env L :=
  ⟨he.1, fun v hv => ⟨(he.2 v hv).1, fun hL => ((he.2 v hv).2 hL).grow g⟩⟩

theorem FrameOK.grow {p : Prog} {ann : Ann} {h h' : Heap} (g : Grow h h') {below L : List Nat}
    {fr : Frame} (hf : FrameOK p ann h below L fr) : FrameOK p ann h' below L fr := by
  obtain ⟨F, a, h1, h2, h3⟩ := hf; exact ⟨F, a, h1, h2, h3.grow g⟩

theorem StackOK.grow {p : Prog} {ann : Ann} {h h' : Heap} (g : Grow h h') :
    ∀ {c : Option Nat} {frs : List Frame}, StackOK p ann h c frs → StackOK p ann h' c frs
  | _, [], _ => trivial
  | none, _ :: _, ⟨h1, h2⟩ => ⟨h1.grow g, StackOK.grow g h2⟩
  | some _, _ :: _, ⟨⟨ts, args, pv, pb, rest, e, h1⟩, h2⟩ =>
    ⟨⟨ts, args, pv, pb, rest, e, h1.grow g⟩, StackOK.grow g h2⟩

theorem FieldOK.grow {h h' : Heap} (g : Grow h h') : ∀ {k : Kind} {w : Word}, FieldOK h k w → FieldOK h' k w
  | .raw, _, hw => hw
  | .ref _, _, ⟨b, c, e, hb, hd⟩ => by
    obtain ⟨c', h1, h2, _, _⟩ := g b c hb; exact ⟨b, c', e, h1, h2.trans hd⟩

theorem FieldsOK.grow {h h' : Heap} (g : Grow h h') : ∀ {ks : List Kind} {ws : List Word},
    FieldsOK h ks ws → FieldsOK h' ks ws
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.grow g, FieldsOK.grow g h2⟩
  | [], _ :: _, hf => hf.elim
  | _ :: _, [], hf => hf.elim

/-! ## Transport across a drain step: the stack is unchanged, live holders stay live -/

/-- `h'` keeps the descriptor of every cell it keeps, and an immortal cell is unchanged. -/
def Keep (h h' : Heap) : Prop :=
  (∀ a c c', h a = some c → h' a = some c' → c'.desc = c.desc ∧ c'.immortal = c.immortal) ∧
    (∀ a c, h a = some c → c.immortal = true → h' a = some c)

theorem Keep.of_evo {s s' : St} (e : Evo s s') : Keep s.heap s'.heap := ⟨e.keep, e.imm⟩

theorem Grow.keep {h h' : Heap} (g : Grow h h') : Keep h h' := by
  refine ⟨fun a c c' h1 h2 => ?_, fun a c h1 hm => ?_⟩
  · obtain ⟨c'', h3, h4, h5, _⟩ := g a c h1; rw [h2] at h3; cases h3; exact ⟨h4, h5⟩
  · obtain ⟨c'', h3, _, _, h6⟩ := g a c h1; rw [h3, h6 hm]

theorem BindOK.keep {h h' : Heap} (g : Keep h h') {below : Nat → Prop} {live : Nat → Prop}
    (hl : ∀ x, live x → (h' x).isSome = true) :
    ∀ {k : AK} {b : Bind}, BindOK h below k b → (∀ x, b = .own x → live x) →
      (∀ x, b = .bor x → below x → live x) → BindOK h' below k b
  | .dead, _, hb, _, _ => hb
  | .raw, _, hb, _, _ => hb
  | .own _, _, ⟨x, c, e, hx, hd⟩, ho, _ => by
    obtain ⟨c', h1⟩ := isSome_iff'.mp (hl x (ho x e))
    exact ⟨x, c', e, h1, ((g.1 x c c' hx h1).1).trans hd⟩
  | .bor _, _, ⟨x, c, e, hx, hd, hm⟩, _, hbo => by
    rcases hm with hm | hm
    · obtain ⟨c', h1⟩ := isSome_iff'.mp (hl x (hbo x e hm))
      obtain ⟨d1, _⟩ := g.1 x c c' hx h1
      exact ⟨x, c', e, h1, d1.trans hd, .inl hm⟩
    · exact ⟨x, c, e, g.2 x c hx hm, hd, .inr hm⟩

theorem mem_holdsOf {env : List Bind} {v x : Nat} (hv : v < env.length) (h : env[v] = .own x) :
    x ∈ holdsOf env := by
  simp only [holdsOf, List.mem_flatMap]
  exact ⟨env[v], List.getElem_mem hv, by simp [h, Bind.owned]⟩

theorem EnvOK.keep {h h' : Heap} (g : Keep h h') {below : Nat → Prop} {n : Nat} {a : AState}
    {env : List Bind} {L : List Nat} (hl : ∀ x, x ∈ holdsOf env ∨ below x → (h' x).isSome = true)
    (he : EnvOK h below n a env L) : EnvOK h' below n a env L :=
  ⟨he.1, fun v hv => ⟨(he.2 v hv).1, fun hL => ((he.2 v hv).2 hL).keep g
    (live := fun x => x ∈ holdsOf env ∨ below x) hl
    (fun x e => .inl (mem_holdsOf hv e)) (fun x _ hm => .inr hm)⟩⟩

theorem BindOK.mono {h : Heap} {P Q : Nat → Prop} (hPQ : ∀ x, P x → Q x) :
    ∀ {k : AK} {b : Bind}, BindOK h P k b → BindOK h Q k b
  | .dead, _, hb => hb
  | .raw, _, hb => hb
  | .own _, _, hb => hb
  | .bor _, _, ⟨x, c, e, hx, hd, hm⟩ => ⟨x, c, e, hx, hd, hm.imp_left (hPQ x)⟩

theorem StackOK.keep {p : Prog} {ann : Ann} {h h' : Heap} (g : Keep h h') :
    ∀ {c : Option Nat} {frs : List Frame}, (∀ x ∈ stackHolds frs, (h' x).isSome = true) →
      StackOK p ann h c frs → StackOK p ann h' c frs
  | _, [], _, _ => trivial
  | none, fr :: frs, hs, ⟨⟨F, a, h1, h2, h3⟩, h4⟩ =>
    ⟨⟨F, a, h1, h2, h3.keep g fun x hx => hs x (by
        rcases hx with hx | hx <;> simp [hx])⟩,
      StackOK.keep g (fun x hx => hs x (by simp [hx])) h4⟩
  | some _, fr :: frs, hs, ⟨⟨ts, args, pv, pb, rest, e, F, a, h1, h2, h3⟩, h4⟩ =>
    ⟨⟨ts, args, pv, pb, rest, e, F, a, h1, h2, h3.keep g fun x hx => hs x (by
        rcases hx with hx | hx <;> simp [hx])⟩,
      StackOK.keep g (fun x hx => hs x (by simp [hx])) h4⟩

end Counted
