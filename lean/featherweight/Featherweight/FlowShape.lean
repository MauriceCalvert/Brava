
/-
Featherweight Brava — the proof layer keeps the shape of the state (towards
T7).

Every state `astmt` or `ablock` hands back (falling through, at a `next`, at
an `exit`) extends the entry state: binders pushed in front, and below them
the entry state's names and types. Joins of two branches therefore line up
binding by binding.
-/
import Featherweight.StmtProof
import Featherweight.AltsBase

namespace Core

open Core.Proof

/-- `x` extends `st`: at least as long, and the old bindings keep their names
and types. -/
def SExt (st x : AState) : Prop := st.length ≤ x.length ∧ AState.shape (kept st x) = AState.shape st

/-- Every state of a flow extends `st`. -/
def FlowOK (st : AState) (f : Flow) : Prop :=
  (∀ x, f.fall = some x → SExt st x.b) ∧ (∀ x ∈ f.next, SExt st x.b) ∧ (∀ x ∈ f.exits, SExt st x.b)

theorem SExt.refl (st : AState) : SExt st st := ⟨Nat.le_refl _, by simp [kept]⟩

theorem SExt.same {st x : AState} (hs : AState.shape x = AState.shape st) : SExt st x := by
  have hl : x.length = st.length := by simpa [AState.shape] using congrArg List.length hs
  exact ⟨by omega, by simp [kept, hl, hs]⟩

theorem SExt.trans {a b c : AState} (h1 : SExt a b) (h2 : SExt b c) : SExt a c := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  rw [← kept_kept h1.1 h2.1]
  show AState.shape ((kept b c).drop ((kept b c).length - a.length)) = _
  rw [shape_drop, h2.2, kept_length h2.1, ← shape_drop]
  exact h1.2

theorem SExt.cons (st : AState) (p : String × Ty × AVal) : SExt st (p :: st) :=
  ⟨by simp, by simp [kept]⟩

/-- An extension of `st` seen at `st`'s depth has `st`'s shape. -/
theorem SExt.outer {st x : AState} (h : SExt st x) : AState.shape (x.outer st.length) = AState.shape st := h.2

theorem SExt.shape_keep {st x y : AState} (h : SExt st x) (hs : AState.shape y = AState.shape x) : SExt st y := by
  have hl : y.length = x.length := by simpa [AState.shape] using congrArg List.length hs
  refine ⟨hl ▸ h.1, ?_⟩
  unfold kept
  rw [hl, shape_drop, hs, ← shape_drop]
  exact h.2

theorem FlowOK.stop (st : AState) : FlowOK st Flow.stop :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem FlowOK.fall {st : AState} {x : AFState} (h : SExt st x.b) : FlowOK st { fall := some x } :=
  ⟨fun _ e => (by cases e; exact h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- Assuming conditions keeps the shape. -/
theorem assumeAll_shape : ∀ (cs : List Expr) (st st' : AState), assumeAll st cs = some st' →
    AState.shape st' = AState.shape st
  | [], st, st', h => by simp [assumeAll] at h; subst h; rfl
  | c :: cs, st, st', h => by
      unfold assumeAll at h
      simp only [List.foldlM_cons] at h
      cases hr : refine st c true with
      | none => rw [hr] at h; cases h
      | some s1 =>
          rw [hr] at h
          have := assumeAll_shape cs s1 st' h
          rw [this]
          exact refine_shape (sizeOf c + 1) c true st s1 (Nat.lt_succ_self _) hr

theorem acheckAll_shape {fc : PCx} : ∀ (cs : List Expr) (st st' : AState), acheckAll fc st cs = .ok (some st') →
    AState.shape st' = AState.shape st
  | [], st, st', h => by simp [acheckAll] at h; subst h; rfl
  | c :: cs, st, st', h => by
      simp only [acheckAll, except_bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
      split at h
      · rename_i s1 hr
        rw [acheckAll_shape cs s1 st' h]
        exact refine_shape (sizeOf (expandC fc.prog c) + 1) _ true st s1 (Nat.lt_succ_self _) hr
      · simp at h

/-- Every state of a flow has exactly `st`'s shape. -/
def FlowEq (st : AState) (f : Flow) : Prop :=
  (∀ x, f.fall = some x → AState.shape x.b = AState.shape st) ∧
  (∀ x ∈ f.next, AState.shape x.b = AState.shape st) ∧ (∀ x ∈ f.exits, AState.shape x.b = AState.shape st)

theorem FlowEq.ok {st : AState} {f : Flow} (h : FlowEq st f) : FlowOK st f :=
  ⟨fun x hx => SExt.same (h.1 x hx), fun x hx => SExt.same (h.2.1 x hx), fun x hx => SExt.same (h.2.2 x hx)⟩

theorem FlowOK.outer {st : AState} {f : Flow} (h : FlowOK st f) : FlowEq st (f.outer st.length) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Flow.outer, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact (h.1 y hy).outer
  · simp only [Flow.outer, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact (h.2.1 y hy).outer
  · simp only [Flow.outer, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact (h.2.2 y hy).outer

theorem joinOpt_shape' {S : List (String × Ty)} {a b : Option AState}
    (ha : ∀ x, a = some x → AState.shape x = S) (hb : ∀ x, b = some x → AState.shape x = S) :
    ∀ x, joinOpt a b = some x → AState.shape x = S := by
  intro x hx
  cases a with
  | none => exact hb x hx
  | some a =>
      cases b with
      | none => exact ha x hx
      | some b =>
          simp only [joinOpt, Option.some.injEq] at hx
          subst hx
          rw [AState.shape_join ((ha a rfl).trans (hb b rfl).symm)]
          exact ha a rfl

theorem joinOptF_shape' {S : List (String × Ty)} {a b : Option AFState}
    (ha : ∀ x, a = some x → AState.shape x.b = S) (hb : ∀ x, b = some x → AState.shape x.b = S) :
    ∀ x, joinOptF a b = some x → AState.shape x.b = S := by
  intro x hx
  simp only [joinOptF, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine joinOpt_shape' (fun z hz => ?_) (fun z hz => ?_) y hy
  · cases a with
    | none => cases hz
    | some a' => cases hz; exact ha a' rfl
  · cases b with
    | none => cases hz
    | some b' => cases hz; exact hb b' rfl

theorem FlowEq.merge {st : AState} {a b : Flow} (ha : FlowEq st a) (hb : FlowEq st b) : FlowEq st (a.merge b) := by
  refine ⟨joinOptF_shape' ha.1 hb.1, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact ha.2.1 x h
    · exact hb.2.1 x h
  · rcases List.mem_append.mp hx with h | h
    · exact ha.2.2 x h
    · exact hb.2.2 x h

theorem FlowOK.outerK {st : AState} {f : Flow} (h : FlowOK st f) : FlowEq st (f.outerK st) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Flow.outerK, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact (h.1 y hy).outer
  · simp only [Flow.outerK, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact (h.2.1 y hy).outer
  · simp only [Flow.outerK, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact (h.2.2 y hy).outer

theorem joinFall_shape' {S : List (String × Ty)} {a b : Option AFState}
    (ha : ∀ x, a = some x → AState.shape x.b = S) (hb : ∀ x, b = some x → AState.shape x.b = S) :
    ∀ x, joinFall a b = some x → AState.shape x.b = S := by
  intro x hx
  cases a with
  | none => exact hb x hx
  | some a =>
      cases b with
      | none => exact ha x hx
      | some b =>
          simp only [joinFall, Option.some.injEq] at hx
          subst hx
          show AState.shape (a.b.join b.b) = S
          rw [AState.shape_join ((ha a rfl).trans (hb b rfl).symm)]
          exact ha a rfl

theorem FlowEq.mergeK {st : AState} {a b : Flow} (ha : FlowEq st a) (hb : FlowEq st b) : FlowEq st (a.mergeK b) := by
  refine ⟨joinFall_shape' ha.1 hb.1, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact ha.2.1 x h
    · exact hb.2.1 x h
  · rcases List.mem_append.mp hx with h | h
    · exact ha.2.2 x h
    · exact hb.2.2 x h

theorem FlowEq.condJoin {st : AState} {ft ff : Flow} (ht : FlowOK st ft) (hf : FlowOK st ff) :
    FlowEq st (Flow.condJoin st ft ff) :=
  ht.outerK.mergeK hf.outerK

theorem FlowEq.stop (st : AState) : FlowEq st Flow.stop :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem foldl_mergeK {st : AState} : ∀ (fs : List Flow) (acc : Flow), FlowEq st acc → (∀ f ∈ fs, FlowOK st f) →
    FlowEq st (fs.foldl (fun acc f => acc.mergeK (f.outerK st)) acc)
  | [], acc, h, _ => h
  | f :: fs, acc, h, hf => foldl_mergeK fs _ (h.mergeK (hf f (.head _)).outerK) fun g hg => hf g (.tail _ hg)

theorem foldl_merge {st : AState} : ∀ (fs : List Flow) (acc : Flow), FlowEq st acc → (∀ f ∈ fs, FlowOK st f) →
    FlowEq st (fs.foldl (fun acc f => acc.merge (f.outer st.length)) acc)
  | [], acc, h, _ => h
  | f :: fs, acc, h, hf => foldl_merge fs _ (h.merge (hf f (.head _)).outer) fun g hg => hf g (.tail _ hg)

theorem foldl_joinOpt {S : List (String × Ty)} : ∀ (xs : List AState) (acc : Option AState),
    (∀ x, acc = some x → AState.shape x = S) → (∀ x ∈ xs, AState.shape x = S) →
    ∀ x, xs.foldl (fun acc s => joinOpt acc (some s)) acc = some x → AState.shape x = S
  | [], acc, h, _ => h
  | y :: xs, acc, h, hx => foldl_joinOpt xs _ (joinOpt_shape' h fun x e => by cases e; exact hx y (.head _))
      fun z hz => hx z (.tail _ hz)

theorem havoc_shape' (st : AState) (xs : List String) : AState.shape (st.havoc xs) = AState.shape st :=
  AState.shape_havoc st xs

theorem AState.shape_growHead (h st0 : AState) (G : List String) :
    AState.shape (h.growHead st0 G) = AState.shape h := by
  unfold AState.growHead AState.shape
  rw [List.map_map]
  congr 1
  funext p
  obtain ⟨y, t, v⟩ := p
  simp only [Function.comp]
  split <;> rfl

theorem loopHead0_shape (st : AState) (body : List Stmt) :
    AState.shape (loopHead0 st body) = AState.shape st :=
  (AState.shape_growHead _ st _).trans (havoc_shape' st _)

theorem forIn_inv {α β ε : Type} {f : α → β → Except ε (ForInStep β)} {I : β → Prop}
    (hf : ∀ a b r, I b → f a b = .ok r → I (match r with | .done b => b | .yield b => b)) :
    ∀ (l : List α) (b : β) (r : β), I b → forIn l b f = .ok r → I r
  | [], b, r, hb, h => by simp only [List.forIn_nil] at h; cases h; exact hb
  | a :: l, b, r, hb, h => by
      rw [List.forIn_cons] at h
      cases hr : f a b with
      | error e => rw [hr] at h; cases h
      | ok q =>
          rw [hr] at h
          have hq := hf a b q hb hr
          cases q with
          | done c => cases h; exact hq
          | yield c => exact forIn_inv hf l c r hq h

theorem aloan_shape {fc : PCx} {st st' : AState} {f : String} {args : List Arg}
    (h : aloan fc st f args = .ok st') : AState.shape st' = AState.shape st := by
  unfold aloan at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, r, hfor, hr⟩ := h
  simp only [except_pure_eq_ok] at hr
  subst hr
  refine forIn_inv (I := fun s => AState.shape s = AState.shape st) ?_ _ st r rfl hfor
  intro a b q hb hq
  split at hq
  · split at hq
    · simp only [except_bind_eq_ok, except_pure_eq_ok] at hq
      obtain ⟨v, _, rfl⟩ := hq
      simp only; rw [AState.shape_set]; exact hb
    · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hq
  · simp only [except_pure_eq_ok] at hq; subst hq; exact hb

theorem FlowOK.trans {st st' : AState} {f : Flow} (h : SExt st st') (hf : FlowOK st' f) : FlowOK st f :=
  ⟨fun x hx => h.trans (hf.1 x hx), fun x hx => h.trans (hf.2.1 x hx), fun x hx => h.trans (hf.2.2 x hx)⟩

/-! ## Loops -/

theorem aloop_spec {fc : PCx} {c : Expr} {invs : List Expr} {carry : RelDom.Facts} {n : Nat} {blk : AFState → P Flow} {head : AFState}
    {counted : Bool} {leave : AState → AState} {fl : Flow} (h : aloop fc c invs carry n blk head counted leave = .ok fl) :
    ∃ fb0, (∃ a, aexpr (fc.withF []) head.b c = .ok a) ∧
      (∀ s', refine head.b c true = some s' →
        blk { b := s', f := carry ++ reqFacts fc head.b invs ++ condFactsC fc head.b c true } = .ok fb0) ∧
      (refine head.b c true = none → fb0 = Flow.stop) ∧
      (counted = true → (fb0.outer n).next = []) ∧
      (∀ x ∈ fb0.fall.toList ++ fb0.next, carryKept carry (x.outerF n).f = true) ∧
      (∀ x ∈ fb0.fall.toList ++ fb0.next, ∀ inv ∈ invs, provenF fc (x.outerF n).f (x.outerF n).b inv = true) ∧
      fl = { fall := loopLeave fc invs carry head.b c fb0 n leave } := by
  unfold aloop at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨a, ha, fb, hfb, h⟩ := h
  refine ⟨fb, ⟨a, ha⟩, fun s' hs => ?_, fun hs => ?_, ?_⟩
  · unfold aloopBody at hfb; rw [hs] at hfb; exact hfb
  · unfold aloopBody at hfb; rw [hs] at hfb; simpa [pure, Except.pure] using hfb.symm
  unfold aloopTail at h
  split at h
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h
  rename_i hc
  split at h
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h
  rename_i hk
  simp only [except_bind_eq_ok, except_pure_eq_ok] at h
  obtain ⟨u, hfor, rfl⟩ := h
  have hk' : ∀ x ∈ fb.fall.toList ++ fb.next, carryKept carry (x.outerF n).f = true := by
    intro x hx
    simp at hk
    rcases List.mem_append.mp hx with h1 | h1
    · exact hk.1 x (by simpa using h1)
    · exact hk.2 x h1
  refine ⟨fun hct => ?_, hk', ?_, rfl⟩
  · simp only [hct, Bool.true_and, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    cases hn : (fb.outer n).next with
    | nil => rfl
    | cons _ _ => exact absurd (by rw [hn]; simp) hc
  · intro x hx inv hi
    have key : ∀ (y : P PUnit) (r : ForInStep PUnit), (y >>= fun _ => pure (ForInStep.yield PUnit.unit)) =
        Except.ok r → (∃ u, y = .ok u) ∧ r = .yield PUnit.unit := by
      intro y r h; cases y <;> simp_all [bind, Except.bind, pure, Except.pure]
    obtain ⟨r, hr⟩ := forIn_ok (fun a r h => (key _ r h).2) hfor x hx
    obtain ⟨⟨v, hr⟩, _⟩ := key _ _ hr
    obtain ⟨r', hr'⟩ := forIn_ok (by
        intro a r h; revert h
        split
        · simp [pure, Except.pure]; intro h; exact h.symm
        · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]) hr inv hi
    revert hr'
    split
    · intro _; assumption
    · simp [unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem aloopRun_spec {fc : PCx} {c : Expr} {invs : List Expr} {n : Nat} {blk : AFState → P Flow}
    {st0 head0 : AState} {body : List Stmt} {carry : RelDom.Facts} {fl : Flow}
    (h : aloopRun fc c invs n blk st0 head0 body carry = .ok fl) :
    ∃ head leave counted, ((head = head0 ∧ leave = id ∧ counted = false) ∨
      (tripHead fc.fn st0 head0 body = some head ∧ leave = tripLeave fc.fn st0 head0 body ∧ counted = true)) ∧
      aloop fc c invs carry n blk (.ofB head) counted leave = .ok fl := by
  unfold aloopRun at h
  split at h
  · rename_i head ht
    split at h
    · rename_i f hf
      simp only [except_pure_eq_ok] at h; subst h
      exact ⟨head, _, true, .inr ⟨ht, rfl, rfl⟩, hf⟩
    · exact ⟨head0, id, false, .inl ⟨rfl, rfl, rfl⟩, h⟩
  · exact ⟨head0, id, false, .inl ⟨rfl, rfl, rfl⟩, h⟩

theorem tripHead_eq {fn : Fn} {st0 head0 : AState} {body : List Stmt} {head : AState} (h : tripHead fn st0 head0 body = some head) :
    ∃ pre hx i k down J, countedLoop body = some (pre, hx, i, k, down) ∧ tripMax fn st0 head0 pre hx i k down = some J ∧
      head = (condAccs [] pre).foldl (tripNarrow st0 head0 J) ((accumulators [] pre).foldl (tripNarrow st0 head0 J) head0) := by
  unfold tripHead at h
  cases hc : countedLoop body with
  | none => simp [hc] at h
  | some q =>
      obtain ⟨pre, hx, i, k, down⟩ := q
      cases hJ : tripMax fn st0 head0 pre hx i k down with
      | none => simp [hc, hJ] at h
      | some J =>
          simp only [hc, bind, Option.bind, hJ] at h
          split at h
          · cases h
          · exact ⟨pre, hx, i, k, down, J, rfl, hJ, by simpa [pure] using h.symm⟩

theorem tripNarrow_shape (st0 head0 : AState) (J : Nat) :
    ∀ (l : List (String × Expr × Bool × List Stmt)) (hd : AState),
      AState.shape (l.foldl (tripNarrow st0 head0 J) hd) = AState.shape hd
  | [], _ => rfl
  | q :: l, hd => by
      rw [List.foldl_cons, tripNarrow_shape st0 head0 J l]
      unfold tripNarrow
      split
      · exact AState.shape_set _ _ _
      · rfl

theorem tripHead_shape {fn : Fn} {st0 head0 : AState} {body : List Stmt} {head : AState}
    (h : tripHead fn st0 head0 body = some head) : AState.shape head = AState.shape head0 := by
  obtain ⟨_, _, _, _, _, J, _, _, rfl⟩ := tripHead_eq h
  rw [tripNarrow_shape st0 head0 J _ _]
  exact tripNarrow_shape st0 head0 J _ head0

theorem tripExitNarrow_shape (st0 head0 : AState) (J m : Nat) :
    ∀ (l : List (String × Expr × Bool × List Stmt)) (hd : AState),
      AState.shape (l.foldl (tripExitNarrow st0 head0 J m) hd) = AState.shape hd
  | [], _ => rfl
  | q :: l, hd => by
      rw [List.foldl_cons, tripExitNarrow_shape st0 head0 J m l]
      unfold tripExitNarrow
      split
      · exact AState.shape_set _ _ _
      · rfl

theorem tripExitNarrowC_shape (st0 head0 : AState) (J : Nat) :
    ∀ (l : List (String × Expr × Bool × List Stmt)) (hd : AState),
      AState.shape (l.foldl (tripExitNarrowC st0 head0 J) hd) = AState.shape hd
  | [], _ => rfl
  | q :: l, hd => by
      rw [List.foldl_cons, tripExitNarrowC_shape st0 head0 J l]
      unfold tripExitNarrowC
      split
      · exact AState.shape_set _ _ _
      · rfl

/-- Narrowing where a counted loop is left keeps the shape. -/
theorem tripLeave_shape (fn : Fn) (st0 head0 : AState) (body : List Stmt) (s : AState) :
    AState.shape (tripLeave fn st0 head0 body s) = AState.shape s := by
  unfold tripLeave
  split
  · split
    · split
      · rw [tripExitNarrowC_shape st0 head0 _ _ _]
        exact tripExitNarrow_shape st0 head0 _ _ _ s
      · rfl
    · rfl
  · rfl

theorem foldl_loopLeaveStep_shape {S : List (String × Ty)} {n : Nat} {leave : AState → AState}
    (hl : ∀ x, AState.shape (leave x) = AState.shape x) (exits : List AFState)
    (hx : ∀ y ∈ exits, AState.shape (y.outerF n).b = S) :
    ∀ acc : Option AFState, (∀ x, acc = some x → AState.shape x.b = S) →
      ∀ x, exits.foldl (loopLeaveStep n leave) acc = some x → AState.shape x.b = S := by
  induction exits with
  | nil => intro acc h x hx'; exact h x hx'
  | cons y ys ih =>
      intro acc h x hx'
      refine ih (fun z hz => hx z (List.mem_cons_of_mem _ hz)) _ (fun z hz => ?_) x hx'
      have hy := hx y (List.mem_cons_self ..)
      unfold loopLeaveStep at hz
      cases hacc : acc with
      | none =>
          rw [hacc] at hz
          simp only [Option.some.injEq] at hz; subst hz
          exact (hl _).trans hy
      | some a =>
          rw [hacc] at hz
          simp only [Option.some.injEq] at hz; subst hz
          have ha := h a hacc
          show AState.shape (a.b.join _) = S
          rw [AState.shape_join (ha.trans (((hl _).trans hy).symm))]
          exact ha

/-- The rest of a block after a call (`splitRest`) keeps the shape when the plain analysis and each
analysis from alternatives do. -/
theorem splitRest_flowOK {fc : PCx} {s' : AFState} {cs : List Expr} {plain : P Flow} {go : List AFState → P Flow}
    {rest : Flow} (hp : ∀ r, plain = .ok r → FlowOK s'.b r)
    (hg : ∀ alts : List AFState, (∀ a ∈ alts, SExt s'.b a.b) → ∀ f, go alts = .ok f → FlowOK s'.b f)
    (h : splitRest fc s' cs plain go = .ok rest) : FlowOK s'.b rest := by
  unfold splitRest at h
  cases hpl : plain with
  | ok r => rw [hpl] at h; simp only [except_pure_eq_ok] at h; subst h; exact hp r hpl
  | error e =>
      rw [hpl] at h
      by_cases hc : cs.isEmpty = true
      · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        exact hg (entryAlts fc maxEntryAltsHigh { b := s'.b, f := s'.f ++ reqFacts fc s'.b cs } cs)
          (fun a ha => SExt.same ((entryAlts_shape a ha).trans rfl)) _ h

theorem flowOK_append {st : AState} {fs : List Flow} {rest : Flow} (hfs : ∀ f' ∈ fs, FlowOK st f')
    (hr : FlowOK st rest) :
    FlowOK st { fall := rest.fall, next := fs.flatMap (·.next) ++ rest.next,
                exits := fs.flatMap (·.exits) ++ rest.exits } := by
  refine ⟨hr.1, fun x hx => ?_, fun x hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨f', hf', hx⟩ := List.mem_flatMap.mp hx
      exact (hfs f' hf').2.1 x hx
    · exact hr.2.1 x hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨f', hf', hx⟩ := List.mem_flatMap.mp hx
      exact (hfs f' hf').2.2 x hx
    · exact hr.2.2 x hx

section flows
variable (fc : PCx)

def FM1 (st : AFState) (s : Stmt) : Prop := ∀ f, astmt fc st s = .ok f → FlowOK st.b f
def FM2 (st : AFState) (hs : List (Catch × String × List Stmt)) : Prop :=
  ∀ fs, ahandlers fc st hs = .ok fs → ∀ f ∈ fs, FlowOK st.b f
def FM3 (st : AFState) (b : List Stmt) : Prop := ∀ f, ablock fc st b = .ok f → FlowOK st.b f
def FM4 (st : AFState) (t : Ty) (v : AVal) (arms : List (Pat × List Stmt)) : Prop :=
  ∀ fs, aarms fc st t v arms = .ok fs → ∀ f ∈ fs, FlowOK st.b f
def FM5 (as : List AFState) (b : List Stmt) : Prop :=
  ∀ (st : AFState), (∀ a ∈ as, SExt st.b a.b) → ∀ f, ablockL fc as b = .ok f → FlowOK st.b f

theorem flow_ok_all :
    (∀ st s, FM1 fc st s) ∧ (∀ st hs, FM2 fc st hs) ∧ (∀ st b, FM3 fc st b) ∧
      (∀ st t v arms, FM4 fc st t v arms) ∧ (∀ as b, FM5 fc as b) := by
  suffices H : (∀ st s, FM1 fc st s) ∧ (∀ st hs, FM2 fc st hs) ∧ (∀ st b, FM3 fc st b) ∧
      (∀ as b, FM5 fc as b) ∧ (∀ st t v arms, FM4 fc st t v arms) from
    ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.2, H.2.2.2.1⟩
  apply astmt.mutual_induct fc (motive_1 := FM1 fc) (motive_2 := FM2 fc) (motive_3 := FM3 fc)
    (motive_4 := FM5 fc) (motive_5 := FM4 fc)
  -- decl
  · intro st x t e f h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact FlowOK.fall (SExt.cons _ _)
  -- assign
  · intro st x e t ht f h
    simp only [astmt, ht, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact FlowOK.fall (SExt.same (AState.shape_set _ _ _))
  · intro st x e ht f h
    cases hx : st.b.tyOf x with
    | none => simp [astmt, hx] at h
    | some t => exact (ht t hx).elim
  -- loanCall
  · intro st fn args f h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨st', hl, rfl⟩ := h
    exact FlowOK.fall (SExt.same (aloan_shape hl))
  -- cond
  · intro st c t f ihf iht fl h
    simp only [astmt, except_bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    have side : ∀ {b s fb F} {bl : List Stmt}, (∀ s, FM3 fc { b := s, f := F } bl) →
        refineF fc st.f st.b c b = some s →
        ablock fc { b := s, f := F } bl = .ok fb → FlowOK st.b fb := fun ih hs hb =>
      FlowOK.trans (SExt.same (refine_shape (sizeOf (expandC fc.prog c) + 1) _ _ st.b _ (Nat.lt_succ_self _)
        (RelDom.refineF_some hs))) (ih _ _ hb)
    split at h <;> rename_i h1
    all_goals simp only [except_bind_eq_ok, except_pure_eq_ok] at h
    · obtain ⟨ft, hft, h⟩ := h
      split at h <;> rename_i h2
      all_goals simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      · obtain ⟨ff, hff, rfl⟩ := h
        exact (FlowEq.condJoin (side iht h1 hft) (side ihf h2 hff)).ok
      · obtain ⟨_, rfl, rfl⟩ := h
        exact (FlowEq.condJoin (side iht h1 hft) (FlowOK.stop st.b)).ok
    · obtain ⟨_, rfl, h⟩ := h
      split at h <;> rename_i h2
      all_goals simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      · obtain ⟨ff, hff, rfl⟩ := h
        exact (FlowEq.condJoin (FlowOK.stop st.b) (side ihf h2 hff)).ok
      · obtain ⟨_, rfl, rfl⟩ := h
        exact (FlowEq.condJoin (FlowOK.stop st.b) (FlowOK.stop st.b)).ok
  -- case
  · intro st scr arms iha fl h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨v, _, fs, hfs, rfl⟩ := h
    exact (foldl_mergeK fs _ (FlowEq.stop st.b) (iha v fs hfs)).ok
  -- while
  · intro st c invs body ihb fl h
    simp only [astmt, except_bind_eq_ok] at h
    obtain ⟨_, _, oh, hoh, h⟩ := h
    split at h
    · simp only [except_pure_eq_ok] at h; subst h; exact FlowOK.stop st.b
    · rename_i head0
      have hhead0 : AState.shape head0 = AState.shape st.b :=
        (acheckAll_shape invs _ head0 hoh).trans (loopHead0_shape st.b _)
      have key : ∀ head counted leave, AState.shape head = AState.shape st.b →
          (∀ s, AState.shape (leave s) = AState.shape s) →
          (∀ carry, aloop fc c invs carry st.b.length (fun s => ablock fc s body) (.ofB head) counted leave = .ok fl →
          FlowOK st.b fl) := by
        intro head counted leave hhead hleave carry hal
        obtain ⟨fb, _, hfb, hfb0, _, _, _, rfl⟩ := aloop_spec hal
        have hfbok : FlowOK head fb := by
          cases hr : refine head c true with
          | none => rw [hfb0 hr]; exact FlowOK.stop _
          | some s =>
              exact FlowOK.trans (SExt.same (refine_shape (sizeOf c + 1) c true head s (Nat.lt_succ_self _) hr))
                (ihb _ fb (hfb s hr))
        have hl : head.length = st.b.length := by simpa [AState.shape] using congrArg List.length hhead
        have hout : FlowEq head (fb.outer head.length) := hfbok.outer
        rw [hl] at hout
        refine ⟨fun x hx => SExt.same ?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
        unfold loopLeave at hx
        refine foldl_loopLeaveStep_shape hleave _ (fun y hy => ?_) _ (fun z hz => ?_) _ hx
        · exact (hout.2.2 (y.outer st.b.length) (List.mem_map_of_mem hy)).trans hhead
        · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hz
          exact (refine_shape (sizeOf c + 1) c false head w (Nat.lt_succ_self _) hw).trans hhead
      have run : ∀ carry, aloopRun fc c invs st.b.length (fun s => ablock fc s body) st.b head0 body carry = .ok fl →
          FlowOK st.b fl := by
        intro carry hr
        obtain ⟨head, leave, counted, hh, hal⟩ := aloopRun_spec hr
        rcases hh with ⟨hh1, hl, _⟩ | ⟨ht, hl, _⟩
        · subst hl; rw [hh1] at hal
          exact key head0 counted id hhead0 (fun _ => rfl) carry hal
        · subst hl
          exact key head counted _ ((tripHead_shape ht).trans hhead0) (tripLeave_shape _ st.b head0 body) carry hal
      split at h
      · rename_i f hf
        simp only [except_pure_eq_ok] at h; subst h
        exact run _ hf
      · split at h
        · exact run [] h
        · split at h
          · rename_i f hf
            simp only [except_pure_eq_ok] at h; subst h
            exact run _ hf
          · exact run [] h
  -- exit, next
  · intro st f h; simp only [astmt, except_pure_eq_ok] at h; subst h
    refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun x hx => ?_⟩
    simp at hx; subst hx; exact SExt.refl _
  · intro st f h; simp only [astmt, except_pure_eq_ok] at h; subst h
    refine ⟨fun _ h => (by cases h), fun x hx => ?_, fun _ h => (by cases h)⟩
    simp at hx; subst hx; exact SExt.refl _
  -- ret
  · intro st e f h
    simp only [astmt, except_bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · split at h
      · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨_, _, _, _, rfl⟩ := h; exact FlowOK.stop st.b
      · split at h
        · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
          obtain ⟨_, _, _, _, rfl⟩ := h; exact FlowOK.stop st.b
        · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
          obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact FlowOK.stop st.b
    · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨_, _, rfl⟩ := h; exact FlowOK.stop st.b
  -- panic
  · intro st e _ site f h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, rfl⟩ := h; exact FlowOK.stop st.b
  -- raise: a logic group is not proven; any other group stops the flow
  · intro st g hg f h
    simp [astmt, hg, unproven, throw, throwThe, MonadExceptOf.throw] at h
  · intro st g hg f h
    simp [astmt, hg, pure, Except.pure] at h
    subst h; exact FlowOK.stop st.b
  -- try
  · intro st body handlers ihb ihh fl h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨fb, hfb, fh, hfh, rfl⟩ := h
    have hh : ∀ f ∈ fh, FlowOK st.b f := fun f hf =>
      FlowOK.trans (SExt.same (havoc_shape' st.b _)) (ihh fh hfh f hf)
    exact (foldl_merge fh _ (ihb fb hfb).outer hh).ok
  -- with
  · intro st hn t e body ihb fl h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, v, hv, fb, hfb, rfl⟩ := h
    exact (FlowOK.trans (SExt.cons _ _) (ihb v fb hfb)).outer.ok
  -- move, release
  · intro st dst src f h; simp only [astmt, except_pure_eq_ok] at h; subst h; exact FlowOK.fall (SExt.refl _)
  · intro st hn f h; simp only [astmt, except_pure_eq_ok] at h; subst h; exact FlowOK.fall (SExt.refl _)
  -- mapPut: the map owner havocked
  · intro st m k x f h
    simp only [astmt, except_bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨_, _, rfl⟩ := h
      exact FlowOK.fall (SExt.same (havoc_shape' st.b _))
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h
  -- mapMerge: both map owners havocked
  · intro st a b f fl h
    simp only [astmt, except_bind_eq_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp only [except_pure_eq_ok] at h
      subst h
      exact FlowOK.fall (SExt.same (havoc_shape' st.b _))
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h
  -- mapRelease, mapTake: the map owner havocked
  · intro st m k f h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, rfl⟩ := h
    exact FlowOK.fall (SExt.same (havoc_shape' st.b _))
  -- mapClear: the map owner havocked
  · intro st m f h
    simp only [astmt, except_pure_eq_ok] at h
    subst h
    exact FlowOK.fall (SExt.same (havoc_shape' st.b _))
  -- The successful and failing owners are scoped independently.
  · intro st src x ts error fs ty hty a et hshape
    dsimp only
    intro iht ihf fl h
    simp only [astmt, hty, hshape, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨ft, ht, ff, hf, rfl⟩ := h
    have stt := (FlowOK.trans (SExt.cons _ _) (iht ft ht)).outer
    have stf : FlowEq st.b (ff.outer st.b.length) := by
      cases error <;> cases et
      all_goals first
        | exact (ihf ff hf).outer
        | exact (FlowOK.trans (SExt.cons _ _) (ihf ff hf)).outer
    exact (stt.merge stf).ok
  · intro st src x ts error fs ty hty good fl h
    cases ht : fallibleOwner ty with
    | none => simp [astmt, hty, ht, unproven, throw, throwThe, MonadExceptOf.throw] at h
    | some pair =>
        obtain ⟨a, et⟩ := pair
        exact (good a et ht).elim
  · intro st src x ts error fs live fl h
    cases ht : st.b.tyOf src with
    | none => simp [astmt, ht, unproven, throw, throwThe, MonadExceptOf.throw] at h
    | some ty => exact (live ty ht).elim
  · intro st x m k b ihb f h
    simp only [astmt, except_bind_eq_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨fb, hfb, rfl⟩ := h
      exact (FlowOK.trans ((SExt.same (havoc_shape' st.b _)).trans (SExt.cons _ _)) (ihb _ fb hfb)).outer.ok
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h
  -- proof-mode statements (finding #910): an opaque statement havocs what it assigns; an
  -- opaque block falls through to the state before it
  · intro st es as w f h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨_, _, rfl⟩ := h
    exact FlowOK.fall (SExt.same (havoc_shape' st.b _))
  · intro st b ihb f h
    simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨fb, hfb, rfl⟩ := h
    have hO : FlowOK st.b (fb.outer st.b.length) := by
      first
        | exact (FlowOK.trans (SExt.same (havoc_shape' st.b _)) (ihb fb hfb)).outer.ok
        | exact (FlowOK.trans (SExt.same (havoc_shape' st.b _)) (ihb _ fb hfb)).outer.ok
    refine ⟨fun x hx => ?_, hO.2.1, hO.2.2⟩
    simp at hx; subst hx; exact SExt.refl _
  -- blocks
  · intro st f h; unfold ablock at h; simp only [except_pure_eq_ok] at h; subst h; exact FlowOK.fall (SExt.refl _)
  · intro st dst src rv rest hm f h
    cases ht : fc.fn.result with
    | none => simp [ablock.eq_2, hm, ht, unproven, throw, throwThe, MonadExceptOf.throw] at h
    | some t =>
        simp only [ablock.eq_2, hm, ht, ↓reduceIte, except_bind_eq_ok, except_pure_eq_ok] at h
        obtain ⟨_, _, _, _, rfl⟩ := h
        exact FlowOK.stop _
  · intro st dst src rv rest hm f h
    simp [ablock.eq_2, hm, unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · intro st s ss hnm ihs ihr ihl f h
    rw [ablock.eq_3 _ _ _ _ hnm] at h
    simp only [except_bind_eq_ok] at h
    obtain ⟨f1, hf1, h⟩ := h
    have h1 := ihs f1 hf1
    split at h
    · simp only [except_pure_eq_ok] at h; subst h; exact h1
    · rename_i st' hfall
      simp only [except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨rest, hrest, rfl⟩ := h
      have h2 := FlowOK.trans (h1.1 st' hfall) (splitRest_flowOK (fun r hr => ihr st' r hr)
        (fun alts hs f hf => ihl alts _ hs f hf) hrest)
      refine ⟨h2.1, fun x hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact h1.2.1 x hx
        · exact h2.2.1 x hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact h1.2.2 x hx
        · exact h2.2.2 x hx
  -- blocks from several states
  · intro st _ f h
    simp only [ablockL, except_pure_eq_ok] at h; subst h; exact FlowOK.stop _
  · intro y ys hsh st hs f h
    simp only [ablockL, hsh, ↓reduceIte, except_bind_eq_ok, except_pure_eq_ok] at h
    subst h
    refine FlowOK.fall (SExt.shape_keep (hs y (List.mem_cons_self ..)) ?_)
    exact joinAll_shape ys y rfl (sameShape_spec hsh)
  · intro y ys hsh st hs f h
    simp [ablockL, hsh, unproven, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
  · intro as ss dst src st hs f h
    simp [ablockL, unproven, throw, throwThe, MonadExceptOf.throw] at h
  · intro as stm ss hnm ihs ihy ihj ihl st hs f h
    unfold ablockL at h
    split at h
    · exact absurd rfl (hnm _ _)
    · simp only [except_bind_eq_ok] at h
      obtain ⟨fs, hfs, h⟩ := h
      have hfl : ∀ f' ∈ fs, FlowOK st.b f' := by
        intro f' hf'
        obtain ⟨a, ha, hfa⟩ := mapM_ok_mem hfs f' hf'
        exact FlowOK.trans (hs a ha) (ihs a f' hfa)
      cases hfa : fs.filterMap (·.fall) with
      | nil =>
          rw [hfa] at h
          simp only [except_pure_eq_ok] at h
          subst h
          refine ⟨fun x hx => absurd hx (by simp), fun x hx => ?_, fun x hx => ?_⟩
          · obtain ⟨f', hf', hx⟩ := List.mem_flatMap.mp hx
            exact (hfl f' hf').2.1 x hx
          · obtain ⟨f', hf', hx⟩ := List.mem_flatMap.mp hx
            exact (hfl f' hf').2.2 x hx
      | cons y ys =>
          rw [hfa] at h
          have hfall : ∀ x ∈ y :: ys, SExt st.b x.b := by
            intro x hx
            rw [← hfa] at hx
            obtain ⟨f', hf', hfx⟩ := List.mem_filterMap.mp hx
            exact (hfl f' hf').1 x hfx
          by_cases hsh : sameShape y ys = true
          · simp only [hsh, ↓reduceIte] at h
            have hss : SExt st.b (Proof.joinAll y ys).b :=
              SExt.shape_keep (hfall y (List.mem_cons_self ..))
                (joinAll_shape ys y rfl (sameShape_spec hsh))
            split at h
            · split at h
              · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
                obtain ⟨rest, hrest, rfl⟩ := h
                exact flowOK_append hfl (ihy y ys st hfall rest hrest)
              · simp only [except_bind_eq_ok, except_pure_eq_ok] at h
                obtain ⟨rest, hrest, rfl⟩ := h
                refine flowOK_append hfl (FlowOK.trans hss ?_)
                exact splitRest_flowOK (fun r hr => ihj y ys r hr)
                  (fun alts hs' f hf => ihl alts _ hs' f hf) hrest
            · simp only [List.mapM_nil, except_pure_eq_ok] at hfs
              subst hfs; simp at hfa
          · simp [hsh, unproven, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
  -- arms
  · intro st t v fs h f hf
    simp only [aarms, except_pure_eq_ok] at h; subst h; cases hf
  · intro st t v p body arms st' ihb iha fs h f hf
    simp only [aarms, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨f0, hf0, fs', hfs', rfl⟩ := h
    rcases List.mem_cons.mp hf with rfl | hf
    · have := ihb f hf0
      have hs : SExt st.b st'.b := by
        show SExt st.b (match binderVal t v p with | some b => ({ b := b :: st.b, f := st.f } : AFState) | none => st).b
        split
        · exact SExt.cons _ _
        · exact SExt.refl _
      exact FlowOK.trans hs this
    · exact iha fs' hfs' f hf
  -- handlers
  · intro st fs h f hf
    simp only [ahandlers, except_pure_eq_ok] at h; subst h; cases hf
  · intro st c x body hs bt ihb ihh fs h f hf
    simp only [ahandlers, except_bind_eq_ok, except_pure_eq_ok] at h
    obtain ⟨f0, hf0, fs', hfs', rfl⟩ := h
    rcases List.mem_cons.mp hf with rfl | hf
    · exact FlowOK.trans (SExt.cons _ _) (ihb f hf0)
    · exact ihh fs' hfs' f hf

end flows

end Core
