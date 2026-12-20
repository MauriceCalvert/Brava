/-
Featherweight Brava — T5: calls.

A call runs in a fresh frame and restores the caller's (`frame5`): related frames
of the caller stay related, whatever the callee's frames end as. Inside, the
parameters are bound alike (`bindParams` reads names and types only), `require`
and the body are related by the induction, and the end phase is the same text —
except that a plain copy has no finals to read.
-/
import Featherweight.T5Expr

namespace Core
namespace Deloan

open Core.Proof

/-! ## The call, from outside -/

/-- The end of a callee's frame: related except for the frame itself. -/
def KE : RelK := ⟨Good5, fun s0 s => s = { s0 with env := s.env }, fun e e' _ _ => e = e'⟩

/-- A call: the two runs have the same headroom (it is not part of the frame), so both raise
`StackExhausted` (R-15-CAT-8), or the callee's frame starts empty on both sides with one call
less; the caller's frame and headroom are restored. -/
theorem frame5 {LN : List String} {w : Bool} {X Y : M β} {R : β → β → Prop}
    (hX : ∀ s0 s, s0.env = [] → s = s0 → SimAt KE R s0 s X Y) :
    Sim (KX LN w) R (frameCall X) (frameCall Y) := by
  intro s0 s ⟨hsame, henv⟩
  unfold SimAt
  rw [frameCall_run, frameCall_run]
  have hk : s.stack = s0.stack := by rw [hsame]
  rw [hk]
  by_cases h0 : s0.stack = 0
  · simp only [h0, ↓reduceIte]
    intro _
    exact ⟨by simp [ResR, KX_E], hsame, henv⟩
  · simp only [h0, ↓reduceIte]
    have hs : ({ s with env := [], stack := s0.stack - 1 } : St) = { s0 with env := [], stack := s0.stack - 1 } := by
      rw [hsame]
    have key := hX { s0 with env := [], stack := s0.stack - 1 } { s with env := [], stack := s0.stack - 1 } rfl hs
    unfold SimAt at key
    revert key
    generalize (ExceptT.run X).run { s0 with env := [], stack := s0.stack - 1 } = q0
    generalize (ExceptT.run Y).run { s with env := [], stack := s0.stack - 1 } = q
    obtain ⟨r0, t0⟩ := q0
    obtain ⟨r, t⟩ := q
    intro key hg
    obtain ⟨hr, ht⟩ := key hg
    simp only at hr ht
    refine ⟨?_, ?_, henv⟩
    · cases r0 <;> cases r <;> simp only [ResR] at hr ⊢ <;> first | exact hr | exact KX_E.mpr hr
    · show { t with env := s.env, stack := s0.stack } =
        { { t0 with env := s0.env, stack := s0.stack } with env := s.env }
      rw [ht]

/-! ## Inside: the phases of `callInner` -/

/-- What the body's completion makes the result (copied from `callFn`). -/
def resultOf (fn : Fn) (r : Except Signal Unit) : M (Option Val) :=
  match r with
  | .ok () => match fn.result with
    | none => pure none
    | some _ => stuck s!"{fn.name} ends without return"
  | .error (.ret v) => match fn.result with
    | some t => do
        let v ← conform t v
        checkPos t v
        pure (some v)
    | none => stuck s!"{fn.name} returns a value but declares none"
  | .error .exit => stuck "exit outside a loop"
  | .error .next => stuck "next outside a loop"
  | .error e => throw e

def reqLoop (cx : Ctx) (n : Nat) (fn : Fn) : M PUnit :=
  forIn fn.require PUnit.unit fun c _ => do
    match ← evalExpr cx n c with
    | .bool true => pure (ForInStep.yield PUnit.unit)
    | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
    | _ => do stuck "require is not Boolean"; pure (ForInStep.yield PUnit.unit)

theorem plainParams_noMut (ps : List Param) :
    (plainParams ps).any (fun q => q.isMutable && q.ty.hasHandle) = false := by
  simp [plainParams]


theorem callInner_eq (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) :
    callInner cx n fn vs = (bindParams fn vs >>= fun _ => reqLoop cx n fn >>= fun _ =>
      attempt (execBlock cx n fn.body) >>= fun r => resultOf fn r >>= fun res => endPhase cx n fn res) := by
  unfold callInner reqLoop
  refine congrArg (bindParams fn vs >>= ·) (funext fun _ => ?_)
  refine congrArg (_ >>= ·) (funext fun _ => ?_)
  refine congrArg (attempt (execBlock cx n fn.body) >>= ·) (funext fun r => ?_)
  unfold resultOf endPhase
  rcases r with e | ⟨⟩
  · cases e <;> (try cases fn.result) <;> simp
  · cases fn.result <;> simp

/-! ## Two relations, at an `attempt` -/

theorem SimAt.weakenEnd {K2 K3 : RelK} {R : α → β → Prop} {s0 s : St} {x : M α} {y : M β}
    (h : SimAt K2 R s0 s x y) (hG : ∀ e, K3.G e → K2.G e)
    (hE : ∀ e e' t0 t, K2.E e e' t0 t → K3.E e e' t0 t) (hS : ∀ t0 t, K2.S t0 t → K3.S t0 t) :
    SimAt K3 R s0 s x y := by
  intro hg
  have hg2 : GoodR K2.G ((ExceptT.run x).run s0).1 := by
    revert hg; generalize ((ExceptT.run x).run s0).1 = r; cases r <;> first | exact id | exact hG _
  obtain ⟨h1, h2⟩ := h hg2
  exact ⟨ResR.imp' (fun _ _ h => h) (fun e e' _ he => hE e e' _ _ he) h1, hS _ _ h2⟩

theorem Sim2.attemptTo {K1 K2 : RelK} {x : M α} {y : M β} {f : Except Signal α → M γ} {g : Except Signal β → M δ}
    {R : α → β → Prop} {R' : γ → δ → Prop} (hx : Sim K1 R x y)
    (hf : ∀ r r' t0 t, GoodR K1.G r → K1.S t0 t → ResR R (fun e e' => K1.E e e' t0 t) r r' →
      SimAt K2 R' t0 t (f r) (g r'))
    (hbad : ∀ e, ¬ K1.G e → Bad K2.G (f (.error e))) :
    Sim2 K1 K2 R' (attempt x >>= f) (attempt y >>= g) := by
  intro s0 s hs
  unfold SimAt
  rw [run_bind_eq, run_bind_eq, attempt_run, attempt_run]
  dsimp only
  have h := hx s0 s hs
  unfold SimAt at h
  revert h
  generalize (ExceptT.run x).run s0 = p
  generalize (ExceptT.run y).run s = q
  obtain ⟨r, s1⟩ := p
  obtain ⟨r', t1⟩ := q
  intro h hg
  by_cases hr : GoodR K1.G r
  · obtain ⟨hres, hs1⟩ := h hr
    exact hf r r' s1 t1 hr hs1 hres hg
  · cases r with
    | ok _ => exact (hr trivial).elim
    | error e => exact (hbad e hr s1 hg).elim

/-! ## Frame steps without the invariant -/

theorem SX.declare' {LN : List String} (x : String) (ty : Option Ty) (v : Val) :
    SX LN false (declare x ty v) (declare x ty v) := by
  intro s0 s ⟨hsame, henv⟩ hg
  rw [declare_run] at hg ⊢
  rw [declare_run]
  have hiff : (s.env.lookup x).isSome = (s0.env.lookup x).isSome := by
    rcases EnvRev.lookup henv x with ⟨h1, h2⟩ | ⟨b0, b, h1, h2, _⟩ <;> rw [h1, h2] <;> rfl
  rw [hiff]
  by_cases hn : (s0.env.lookup x).isSome = true
  · simp only [hn, ↓reduceIte] at hg; exact hg.elim
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by simp [ResR, KX_E], by rw [hsame], .cons ⟨rfl, rfl, .inl rfl⟩ henv⟩

/-- `conform`, passing on what it established of its result. -/
theorem SS.bindConform {p : Program} {F : Fn} {L : Option (List Param)} {t : Ty} {v : Val} {k k' : Val → M β}
    (h : ∀ v', ConformOk t v v' → SS p F L (k v') (k' v')) : SS p F L (conform t v >>= k) (conform t v >>= k') := by
  obtain ⟨r, hr⟩ := conform_const t v
  intro s0 s hS hg
  rw [run_bind_eq, hr] at hg ⊢
  rw [run_bind_eq, hr]
  cases r with
  | ok v' =>
      have hok : ConformOk t v v' := by
        have := conform_spec t v s0 s0 rfl
        rw [hr] at this
        exact this.2
      exact h v' hok s0 s hS hg
  | error e =>
      refine ⟨ESig_noCtl (conform_nc t v s0 e (by rw [hr s0])) _ _, hS⟩

/-! ## Binding the parameters -/

theorem bindParams_plain (fn : Fn) (g : Fn) (h : g.params = plainParams fn.params) (vs : List Val) :
    bindParams g vs = bindParams fn vs := by
  unfold bindParams
  rw [h]
  unfold plainParams
  rw [List.zip_map_left, List.forIn_map]
  rfl

theorem pmem_of_zip {ps : List Param} {vs : List Val} {q : Param} {v : Val} (h : (q, v) ∈ ps.zip vs) : q ∈ ps :=
  (List.of_mem_zip h).1

theorem param_eq_of_name : ∀ {ps : List Param}, (ps.map (·.name)).Nodup → ∀ {q q' : Param}, q ∈ ps → q' ∈ ps →
    q.name = q'.name → q = q'
  | [], _, _, _, hq, _, _ => by cases hq
  | r :: ps, hn, q, q', hq, hq', he => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      cases hq with
      | head =>
          cases hq' with
          | head => rfl
          | tail _ h => exact absurd he.symm (hn.1 _ h)
      | tail _ h =>
          cases hq' with
          | head => exact absurd he (hn.1 _ h)
          | tail _ h' => exact param_eq_of_name hn.2 h h' he

theorem oldName_fresh (x : String) (hx : NameOK x) : FreshName (x ++ "'old") := by
  refine ⟨?_, ?_⟩
  · simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨hx.1, by decide⟩
  · intro h
    have : '\'' ∈ (x ++ "'old").toList := by simp [String.toList_append]
    rw [h] at this
    exact absurd this (by decide)

theorem oldName_not_param {x : String} {ps : List Param} (hps : ∀ q ∈ ps, NameOK q.name) :
    x ++ "'old" ∉ ps.map (·.name) := by
  intro hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
  have : '\'' ∈ q.name.toList := by rw [he]; simp [String.toList_append]
  exact (hps q hq).2.1 this

theorem SS.bindParams' {p : Program} (hc : Clean p) {F : Fn} (hF : F ∈ p.fns) (vs : List Val) :
    SS p F none (bindParams F vs) (bindParams F vs) := by
  obtain ⟨_, hps, hnd, _⟩ := hc F hF
  unfold bindParams
  refine SS.bind' (SS.forIn' fun qv hqv => ?_) fun _ => SS.pure' _
  obtain ⟨q, v⟩ := qv
  have hq := pmem_of_zip hqv
  obtain ⟨hname, hlent, _⟩ := hps q hq
  dsimp only
  refine SS.bindConform fun v' hok => SS.bind' (SS.checkPos' _ _) fun _ => SS.bind' ?_ fun _ =>
    SS.bind' ?_ fun _ => SS.pure' _
  · refine SS.declare' ⟨hname.1, hname.2.2⟩ (fun t ht hpos => ?_) (fun hl t ht => ?_) (fun q' hq' he => ?_)
      (fun _ h => by cases h)
    · cases ht; exact hok.1 hpos
    · cases ht; exact hlent hl
    · rw [param_eq_of_name hnd hq hq' he]
  · refine SS.declare' (oldName_fresh _ hname) (fun t ht => by cases ht) (fun _ t ht => by cases ht)
      (fun q' hq' he => ?_) (fun _ h => by cases h)
    exact absurd (he ▸ List.mem_map_of_mem (f := fun q : Param => q.name) hq') (oldName_not_param fun q hq => (hps q hq).1)

end Deloan
end Core
