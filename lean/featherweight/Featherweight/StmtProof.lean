/-
Featherweight Brava — statements of a proven program raise no logic panic
(towards T7): scopes, and the statement-level induction.
-/
import Featherweight.CheckFacts
import Featherweight.RelEval
import Featherweight.CallFacts
import Featherweight.PartKeepRun

namespace Core

open Core.Proof

/-! ## Lookups in a frame with distinct names -/

theorem lookup_append_of_not_mem {β : Type} {x : String} :
    ∀ {l1 l2 : List (String × β)}, x ∉ l1.map Prod.fst → (l1 ++ l2).lookup x = l2.lookup x
  | [], _, _ => rfl
  | (y, a) :: l1, l2, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, List.lookup_cons]
      have : (x == y) = false := by simpa using h.1
      simp only [this]
      exact lookup_append_of_not_mem h.2

theorem mem_names_of_lookup {β : Type} {l : List (String × β)} {x : String} {b : β}
    (h : l.lookup x = some b) : x ∈ l.map Prod.fst :=
  List.mem_map_of_mem (f := Prod.fst) (List.lookup_mem' h)

/-- In a frame with distinct names, a binding of a suffix is the frame's. -/
theorem lookup_of_suffix {β : Type} {pre rest : List (String × β)} (hnd : ((pre ++ rest).map Prod.fst).Nodup)
    {x : String} {b : β} (h : rest.lookup x = some b) : (pre ++ rest).lookup x = some b := by
  rw [lookup_append_of_not_mem]
  · exact h
  · intro hx
    rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 x hx x (mem_names_of_lookup h) rfl

/-! ## Scope alignment -/

/-- The bindings pushed in front of `l0` to give `l`. -/
def pushed {β : Type} (l0 l : List (String × β)) : List (String × β) := l.take (l.length - l0.length)

/-- The bindings of `l` that were already in `l0`'s place. -/
def kept {β : Type} (l0 l : List (String × β)) : List (String × β) := l.drop (l.length - l0.length)

theorem pushed_kept {β : Type} (l0 l : List (String × β)) : pushed l0 l ++ kept l0 l = l :=
  List.take_append_drop _ _

/-- The abstract state and the runtime frame push in step: an abstract binder
pushed since `st` has a runtime binding pushed since `env`, and the abstract
bindings kept have `st`'s names and types. -/
def Aligned (st : AState) (env : List (String × Binding)) (st' : AState) (env' : List (String × Binding)) :
    Prop :=
  st.length ≤ st'.length ∧ AState.shape (kept st st') = AState.shape st ∧
    (∀ y ∈ (pushed st st').map Prod.fst, y ∈ (pushed env env').map Prod.fst) ∧
    env.length ≤ env'.length ∧ (kept env env').map Prod.fst = env.map Prod.fst

theorem isSome_iff_mem {β : Type} {l : List (String × β)} {x : String} :
    (l.lookup x).isSome ↔ x ∈ l.map Prod.fst := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    exact mem_names_of_lookup hb
  · intro h
    obtain ⟨⟨y, b⟩, hm, rfl⟩ := List.mem_map.mp h
    exact List.lookup_isSome_of_mem' hm

theorem names_of_shape {a b : AState} (h : AState.shape a = AState.shape b) :
    a.map Prod.fst = b.map Prod.fst := by
  have := congrArg (List.map Prod.fst) h
  simpa [AState.shape, List.map_map, Function.comp_def] using this

theorem All2.vrel_names {A : List String} : ∀ {e e' : List (String × Binding)}, All2 (VRel A) e e' →
    e'.map Prod.fst = e.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons r rs => by simp [r.1, All2.vrel_names rs]

/-- Validity of a position-confined type moves to a frame that has the same
lists. -/
theorem ValTy.move {env env' : List (String × Binding)} {t : Ty} {w : Val} (hok : t.positionOk = true)
    (hl : ∀ xs, t.positionList? = Option.some xs → ∀ b, env.lookup xs = Option.some b →
      env'.lookup xs = Option.some b)
    (h : ValTy env t w) : ValTy env' t w := by
  by_cases hp : ∃ xs, t = .position xs ∨ t = .opt (.position xs)
  · obtain ⟨xs, rfl | rfl⟩ := hp
    · obtain ⟨n, rfl, b, vs, hb, hv, h1, h2⟩ := h.position_inv
      exact .pos (hl xs rfl b hb) hv h1 h2
    · cases w with
      | none => exact .none _
      | some w =>
          obtain ⟨n, rfl, b, vs, hb, hv, h1, h2⟩ := h.opt_inv.position_inv
          exact .some (.pos (hl xs rfl b hb) hv h1 h2)
      | _ =>
          cases h with
          | free h => exact .free h
  · have hf : t.hasPosition = false := by
      unfold Ty.positionOk at hok
      split at hok
      · exact absurd ⟨_, .inl rfl⟩ hp
      · exact absurd ⟨_, .inr rfl⟩ hp
      · simpa using hok
    exact .free hf

/-! ## Leaving a scope -/

section pop
variable {st st' : AState} {Γ Γ' : Env} {env env' : List (String × Binding)} {A : List String} {K : Kills}

/-- **Leaving a scope keeps the invariant**, for the outer abstract state, the
outer bindings of `Check`'s environment and the popped frame. -/
theorem SInv.pop (h0 : SInv pg st Γ env) (h : SInv pg st' Γ' env') (hal : Aligned st env st' env')
    (hext : Ext K Γ Γ') (hnd' : NDE Γ') :
    SInv pg (kept st st') (restrict Γ Γ') (kept env env') := by
  have hnd : ND env' := h.r.nd
  have hnames : (kept env env').map Prod.fst = env.map Prod.fst := hal.2.2.2.2
  have hm : All2 (RV K) Γ (restrict Γ Γ') := ext_restrict hext
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := hm.rv_names
  have hsn : (kept st st').map Prod.fst = st.map Prod.fst := names_of_shape hal.2.1
  -- the frame's bindings, seen from the popped frame
  have L1 : ∀ {x b}, (kept env env').lookup x = some b → env'.lookup x = some b := fun hb => by
    have := lookup_of_suffix (pre := pushed env env') (by rw [pushed_kept]; exact hnd) hb
    rwa [pushed_kept] at this
  have L5 : ∀ {x vi}, (restrict Γ Γ').lookup x = some vi → Γ'.lookup x = some vi := fun hb => by
    have := lookup_of_suffix (pre := pushed Γ Γ') (by
      unfold NDE at hnd'; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd') hb
    rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this
  -- a name of the outer frame was not pushed, abstractly or at run time
  have L2 : ∀ {x}, x ∈ env.map Prod.fst → x ∉ (pushed st st').map Prod.fst := by
    intro x hx hp
    have hp' := hal.2.2.1 x hp
    have hk : x ∈ (kept env env').map Prod.fst := hnames ▸ hx
    have := pushed_kept env env'
    unfold ND at hnd
    rw [← this, List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.2 x hp' x hk rfl
  have L3 : ∀ {x}, x ∈ env.map Prod.fst → (kept st st').lookup x = st'.lookup x := by
    intro x hx
    have := lookup_append_of_not_mem (l2 := kept st st') (L2 hx)
    rw [pushed_kept] at this
    exact this.symm
  -- a name of the outer abstract state is one of `Γ`, so of the frame
  have Lst : ∀ {x}, ((kept st st').lookup x).isSome → x ∈ env.map Prod.fst := by
    intro x hx
    have h1 : x ∈ st.map Prod.fst := hsn ▸ isSome_iff_mem.mp hx
    have h2 := h0.stΓ x (isSome_iff_mem.mpr h1)
    exact isSome_iff_mem.mp (h0.r.inEnv x h2)
  have LΓ : ∀ {x}, ((restrict Γ Γ').lookup x).isSome → (Γ.lookup x).isSome := fun hx =>
    isSome_iff_mem.mpr (hmn ▸ isSome_iff_mem.mp hx)
  refine ⟨⟨?fits, ?nd, ?hasTy, ?plain, ?valty, ?posok, ?posList, ?posOwn, ?inEnv, ?clo⟩, ?covers, ?agree, ?stPos, ?tyEq, ?stΓ⟩
  · intro p hp v hv; exact h.r.fits p (List.mem_of_mem_drop hp) v hv
  · exact hnd.drop _
  · intro x b t v hb ht hv hok; exact h.r.hasTy x b t v (L1 hb) ht hv hok
  · intro x vi b hl hr hb; exact h.r.plain x vi b (L5 hl) hr (L1 hb)
  · intro x vi b w hl hd hb hw
    refine ValTy.move (h.r.posok x vi (L5 hl)) (fun xs hxs c hc => ?_) (h.r.valty x vi b w (L5 hl) hd (L1 hb) hw)
    -- the list is a binding of `Γ`, so of the outer frame
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl, el, hxl, _⟩ := h0.r.posList x vi0 xs hl0 (by rw [← ht1]; exact hxs)
    have hxs0 : (Γ.lookup xs).isSome := by rw [hxl]; rfl
    have hxe : xs ∈ (kept env env').map Prod.fst := hnames ▸ isSome_iff_mem.mp (h0.r.inEnv xs hxs0)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxe)
    rw [L1 hc'] at hc; cases hc; exact hc'
  · intro x vi hl; exact h.r.posok x vi (L5 hl)
  · intro x vi xs hl hxs
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl, el, hxl, hel⟩ := h0.r.posList x vi0 xs hl0 (by rw [← ht1]; exact hxs)
    obtain ⟨vl', hl', _, ht', _⟩ := hm.rv_lookup hxl
    exact ⟨vl', el, hl', by rw [ht', hel]⟩
  · intro x vi xs vl hl hxs hxl
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl0, el, hxl0, _⟩ := h0.r.posList x vi0 xs hl0 (by rw [← ht1]; exact hxs)
    obtain ⟨vl', hl', _, _, hr', _⟩ := hm.rv_lookup hxl0
    rw [hxl] at hl'; cases hl'
    rw [hr']; exact h0.r.posOwn x vi0 xs vl0 hl0 (by rw [← ht1]; exact hxs) hxl0
  · intro x hx
    exact isSome_iff_mem.mpr (hnames ▸ isSome_iff_mem.mp (h0.r.inEnv x (LΓ hx)))
  · intro x vi b w hl hb hw; exact h.r.clo x vi b w (L5 hl) (L1 hb) hw
  · intro x b v hb hv
    have hx : x ∈ env.map Prod.fst := hnames ▸ mem_names_of_lookup hb
    unfold AState.get; rw [L3 hx]
    exact h.covers x b v (L1 hb) hv
  · intro x vi t a hl hd ha
    have hx := Lst (by rw [ha]; rfl)
    rw [L3 hx] at ha
    exact h.agree x vi t a (L5 hl) hd ha
  · intro x t a ha
    have hx := Lst (by rw [ha]; rfl)
    rw [L3 hx] at ha
    exact h.stPos x t a ha
  · intro x b t t' a hb ht ha
    have hx : x ∈ env.map Prod.fst := hnames ▸ mem_names_of_lookup hb
    rw [L3 hx] at ha
    exact h.tyEq x b t t' a (L1 hb) ht ha
  · intro x hx
    have h1 : x ∈ st.map Prod.fst := hsn ▸ isSome_iff_mem.mp hx
    exact isSome_iff_mem.mpr (hmn ▸ isSome_iff_mem.mp (h0.stΓ x (isSome_iff_mem.mpr h1)))

end pop

/-! ## Binding -/

theorem Hoare.and {α : Type} {P : St → Prop} {x : M α} {Q1 Q2 : α → St → Prop} {E1 E2 : Signal → St → Prop}
    (h1 : Hoare P x Q1 E1) (h2 : Hoare P x Q2 E2) :
    Hoare P x (fun a s => Q1 a s ∧ Q2 a s) (fun e s => E1 e s ∧ E2 e s) := by
  intro s hs
  have a1 := h1 s hs
  have a2 := h2 s hs
  revert a1 a2
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  cases r <;> exact fun a1 a2 => ⟨a1, a2⟩

/-- What `conform` can raise: `RangeOverflow`, or it is stuck. -/
def CSig (e : Signal) : Prop := e = .panic (.runtime .rangeOverflow) ∨ ∃ m, e = .stuck m

macro "cleaf2" : tactic => `(tactic| first
  | exact Hoare.pure' fun _ h => h
  | exact Hoare.stuck' fun _ h => ⟨h, .inr ⟨_, rfl⟩⟩
  | exact Hoare.raise' fun _ h => ⟨h, .inl rfl⟩)

mutual
theorem conform_sig : ∀ (t : Ty) (v : Val) (s0 : St),
    Hoare (· = s0) (conform t v) (fun _ s => s = s0) (fun e s => s = s0 ∧ CSig e)
  | t, v, s0 => by
    unfold conform
    split
    all_goals (try (split <;> cleaf2))
    all_goals (try cleaf2)
    all_goals (try (split <;> (try cleaf2) <;> split <;> cleaf2))
    all_goals (try (split <;> (try cleaf2) <;> split <;> (try cleaf2) <;> split <;> cleaf2))
    · split
      · exact Hoare.map' (conformFields_sig _ _ s0)
      · cleaf2
    · exact Hoare.map' (conformMember_sig _ _ _ s0)
    · -- a member of a recursive group (#897), a record
      split
      · split
        · exact Hoare.map' (conformFields_sig _ _ s0)
        · cleaf2
      · cleaf2
    · -- a member of a recursive group (#897), a union
      split
      · exact Hoare.map' (conformMember_sig _ _ _ s0)
      · cleaf2
    · exact Hoare.map' (conform_sig _ _ s0)
    · exact Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) (R := fun _ => True) fun w _ =>
        Hoare.post (conform_sig _ w s0) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1)
    · exact Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) (R := fun _ => True) fun w _ =>
        Hoare.post (conform_sig _ w s0) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1)
    · refine Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) (R := fun _ => True) fun kv _ => ?_)
        fun _ _ h => h.1)
      refine Hoare.bind' (conform_sig _ _ s0) fun k' => ?_
      refine Hoare.bind' (conform_sig _ _ s0) fun v' => ?_
      exact Hoare.pure' fun _ h => ⟨h, trivial⟩
    · exact Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) (R := fun _ => True) fun w _ =>
        Hoare.post (conform_sig _ w s0) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1)
    all_goals skip
termination_by t v s0 => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)
theorem conformFields_sig : ∀ (fts : List (String × Ty)) (fvs : List (String × Val)) (s0 : St),
    Hoare (· = s0) (conformFields fts fvs) (fun _ s => s = s0) (fun e s => s = s0 ∧ CSig e)
  | fts, fvs, s0 => by
    unfold conformFields
    split
    · cleaf2
    · split
      · rename_i f t fts g v fvs _
        refine Hoare.bind' (conform_sig t v s0) fun v' => ?_
        refine Hoare.bind' (conformFields_sig fts fvs s0) fun fvs' => ?_
        cleaf2
      · cleaf2
    · cleaf2
termination_by fts fvs s0 => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)
theorem conformMember_sig : ∀ (tag : String) (p : Val) (ms : List (String × Ty)) (s0 : St),
    Hoare (· = s0) (conformMember tag p ms) (fun _ s => s = s0) (fun e s => s = s0 ∧ CSig e)
  | tag, p, ms, s0 => by
    unfold conformMember
    split
    · cleaf2
    · split
      · exact conform_sig _ _ s0
      · exact conformMember_sig _ _ _ s0
termination_by tag p ms s0 => (sizeOf p, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end

/-- **Binding raises no logic panic**, and keeps the frame, when the abstract
value admits the value and `bindTo` succeeded. -/
theorem conform_t7 {t : Ty} {what : String} {a a' : AVal} {v : Val} (s0 : St) (hok : t.positionOk = true)
    (hc : Conc a v) (hf : Fits v) (hb : bindTo what t a = .ok a') :
    Hoare (· = s0) (conform t v) (fun v' s => s = s0 ∧ BindPost t a' v' ∧ Fits v')
      (fun e s => s = s0 ∧ NoLogic e) :=
  Hoare.conseq (Hoare.and (Hoare.and (bindTo_sound t what a a' v s0 hok hc hf hb) (conform_sig t v s0))
      (conform_fits t v s0 hf))
    (fun _ h => h) (fun _ _ h => ⟨h.1.1.1, h.1.1.2, h.2.2⟩)
    (fun e _ h => ⟨h.1.1.1, by
      rcases h.1.2.2 with he | ⟨m, rfl⟩
      · exact absurd he h.1.1.2
      · trivial⟩)

/-- The shape `conform` gives a position-confined type's value. -/
def PosShape : Ty → Val → Prop
  | .position _, v => ∃ n, v = .int n
  | .opt (.position _), v => v = .none ∨ ∃ n, v = .some (.int n)
  | _, _ => True

theorem conform_shape {t : Ty} {v : Val} (s0 : St) (hok : t.positionOk = true) :
    Hoare (· = s0) (conform t v) (fun v' _ => PosShape t v') (fun _ _ => True) := by
  by_cases hp : ∃ xs, t = .position xs ∨ t = .opt (.position xs)
  · obtain ⟨xs, rfl | rfl⟩ := hp
    · cases v <;> simp only [conform] <;> first
        | exact Hoare.pure' fun _ _ => ⟨_, rfl⟩
        | exact Hoare.stuck' fun _ _ => trivial
    · cases v with
      | none => simp only [conform]; exact Hoare.pure' fun _ _ => .inl rfl
      | some w =>
          simp only [conform]
          refine Hoare.map' (Q := fun v' _ => PosShape (.opt (.position xs)) v') ?_
          cases w <;> simp only [conform] <;> first
            | exact Hoare.pure' fun _ _ => .inr ⟨_, rfl⟩
            | exact Hoare.stuck' fun _ _ => trivial
      | _ => simp only [conform]; exact Hoare.stuck' fun _ _ => trivial
  · have : ∀ v', PosShape t v' := by
      intro v'
      unfold PosShape
      split
      · exact absurd ⟨_, .inl rfl⟩ hp
      · exact absurd ⟨_, .inr rfl⟩ hp
      · trivial
    intro s _
    generalize (ExceptT.run (conform t v)).run s = p
    obtain ⟨r, _⟩ := p
    cases r
    · trivial
    · exact this _

theorem checkPos_body_sig (xs : String) (n : Int) (s0 : St) :
    Hoare (· = s0) (do
        match (← lookup xs).val with
        | some (.list vs) =>
            unless 1 ≤ n ∧ n ≤ vs.length do
              stuck s!"position {n} is not a position of {xs} (stale or foreign, R51)"
        | _ => stuck s!"position of {xs}, which is not a live list")
      (fun _ s => s = s0) (fun e s => s = s0 ∧ ∃ m, e = .stuck m) := by
  refine Hoare.bind' (R := fun _ s => s = s0) ?_ fun b => ?_
  · unfold lookup
    refine Hoare.bind' Hoare.get' fun st => ?_
    split
    · exact Hoare.pure' fun _ h => h.1
    · exact Hoare.stuck' fun _ h => ⟨h.1, _, rfl⟩
  · split
    · split
      · exact Hoare.pure' fun _ h => h
      · exact Hoare.stuck' fun _ h => ⟨h, _, rfl⟩
    · exact Hoare.stuck' fun _ h => ⟨h, _, rfl⟩

/-- `checkPos` leaves the state alone and can only get stuck. -/
theorem checkPos_sig : ∀ (t : Ty) (v : Val) (s0 : St),
    Hoare (· = s0) (checkPos t v) (fun _ s => s = s0) (fun e s => s = s0 ∧ ∃ m, e = .stuck m)
  | t, v, s0 => by
      unfold checkPos
      split
      · exact checkPos_body_sig _ _ s0
      · exact checkPos_sig _ _ s0
      · exact Hoare.pure' fun _ h => h

/-- `checkPos` raises no logic panic; when it passes, a position is valid for
its list in the frame, and so within `MAX_LENGTH`. -/
theorem checkPos_t7 (t : Ty) (v : Val) (s0 : St) (hok : t.positionOk = true) (hsh : PosShape t v)
    (hfe : EnvFits s0.env) :
    Hoare (· = s0) (checkPos t v) (fun _ s => s = s0 ∧ PosBound t v ∧ ValTy s0.env t v)
      (fun e s => s = s0 ∧ NoLogic e) := by
  have bound : ∀ (xs : String) (n : Int) (b : Binding) (vs : List Val), s0.env.lookup xs = some b →
      b.val = some (.list vs) → 1 ≤ n → n ≤ vs.length → n ≤ (MAX_LENGTH : Int) := by
    intro xs n b vs hb hv h1 h2
    have := (hfe.lookup hb hv).list_inv.1
    omega
  have hpos : ∀ xs n, Hoare (· = s0) (checkPos (.position xs) (.int n))
      (fun _ s => s = s0 ∧ PosBound (.position xs) (.int n) ∧ ValTy s0.env (.position xs) (.int n))
      (fun e s => s = s0 ∧ NoLogic e) := by
    intro xs n
    rw [checkPos]
    refine Hoare.bind' (R := fun b s => s = s0 ∧ s0.env.lookup xs = some b) ?_ fun b => ?_
    · unfold lookup
      refine Hoare.bind' Hoare.get' fun st => ?_
      split
      · rename_i b hb
        exact Hoare.pure' fun _ ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl, hb⟩
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
    · split
      · rename_i vs hv
        split
        · rename_i hb
          exact Hoare.pure' fun _ ⟨h1, h2⟩ =>
            ⟨h1, ⟨n, rfl, hb.1, bound xs n b vs h2 hv hb.1 hb.2⟩, .pos h2 hv hb.1 hb.2⟩
        · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  by_cases hp : ∃ xs, t = .position xs ∨ t = .opt (.position xs)
  · obtain ⟨xs, rfl | rfl⟩ := hp
    · obtain ⟨n, rfl⟩ := hsh
      exact hpos xs n
    · rcases hsh with rfl | ⟨n, rfl⟩
      · show Hoare _ (pure ()) _ _
        exact Hoare.pure' fun _ h => ⟨h, .inl rfl, .none _⟩
      · show Hoare _ (checkPos (.position xs) (.int n)) _ _
        exact Hoare.post (hpos xs n) fun _ _ ⟨h1, ⟨m, hm, h2, h3⟩, h4⟩ =>
          ⟨h1, .inr ⟨n, rfl, by cases hm; exact h2, by cases hm; exact h3⟩, .some h4⟩
  · have hf : t.hasPosition = false := by
      unfold Ty.positionOk at hok
      split at hok
      · exact absurd ⟨_, .inl rfl⟩ hp
      · exact absurd ⟨_, .inr rfl⟩ hp
      · simpa using hok
    exact Hoare.conseq (checkPos_sig t v s0) (fun _ h => h)
      (fun _ _ h => ⟨h, posBound_free hf, .free hf⟩) (fun _ _ ⟨h, m, he⟩ => ⟨h, by subst he; trivial⟩)

/-! ## Declaring a binding -/

theorem lookup_cons_ne {β : Type} {x y : String} {b : β} {l : List (String × β)} (h : y ≠ x) :
    ((x, b) :: l).lookup y = l.lookup y := by
  simp only [List.lookup_cons]
  have : (y == x) = false := by simpa using h
  simp only [this]

theorem ne_of_lookup {β γ : Type} {l : List (String × β)} {l' : List (String × γ)} {x y : String} {b : β}
    (hx : l'.lookup x = none) (hy : l.lookup y = some b) (hn : l.map Prod.fst = l'.map Prod.fst) : y ≠ x := by
  intro e; subst e
  have := isSome_iff_mem.mpr (hn ▸ mem_names_of_lookup hy)
  rw [hx] at this; cases this

/-- **Declaring a fresh binding keeps the invariant**, abstractly, in `Check`'s
environment and at run time at once. -/
theorem SInv.push {st : AState} {Γ : Env} {env : List (String × Binding)} {x : String} {t : Ty}
    {role : Role} {d : Bool} {bty : Option Ty} {a : AVal} {v : Val}
    (h : SInv pg st Γ env) (hΓ : Γ.lookup x = none) (henv : env.lookup x = none)
    (hok : t.positionOk = true) (hc : Conc a v) (hf : Fits v) (hv : ValTy env t v)
    (hpl : ∀ xs, t.positionList? = some xs → ∃ vl el, Γ.lookup xs = some vl ∧ vl.ty = .list el)
    (hpo : ∀ xs vl, t.positionList? = some xs → Γ.lookup xs = some vl → vl.role ≠ .withOwner)
    (hty : ∀ t', bty = some t' → t' = t) (hhas : bty = some t → HasTy t v)
    (hrole : VarInfo.typedB ⟨t, role, d⟩ = true → bty = some t) (hcl : CloTy pg t v) :
    SInv pg ((x, t, a) :: st) ((x, ⟨t, role, d⟩) :: Γ) ((x, ⟨bty, some v⟩) :: env) := by
  have hst : st.lookup x = none := by
    cases hs : st.lookup x with
    | none => rfl
    | some p => have := h.stΓ x (by rw [hs]; rfl); rw [hΓ] at this; cases this
  -- old names differ from `x`
  have neE : ∀ {y b}, env.lookup y = some b → y ≠ x := fun hy e => by
    subst e; rw [henv] at hy; cases hy
  have neΓ : ∀ {y vi}, Γ.lookup y = some vi → y ≠ x := fun hy e => by
    subst e; rw [hΓ] at hy; cases hy
  have neS : ∀ {y p}, st.lookup y = some p → y ≠ x := fun hy e => by
    subst e; rw [hst] at hy; cases hy
  -- validity moves to the larger frame
  have mv : ∀ {T w}, T.positionOk = true →
      ValTy env T w → ValTy ((x, ⟨bty, some v⟩) :: env) T w := fun hT hw =>
    ValTy.move hT (fun xs _ b hb => by rw [lookup_cons_ne (neE hb)]; exact hb) hw
  refine ⟨⟨?fits, ?nd, ?hasTy, ?plain, ?valty, ?posok, ?posList, ?posOwn, ?inEnv, ?clo⟩, ?covers, ?agree, ?stPos, ?tyEq, ?stΓ⟩
  · intro p hp w hw
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hw; exact hf
    · exact h.r.fits p hp w hw
  · unfold ND
    refine List.nodup_cons.mpr ⟨fun hm => ?_, h.r.nd⟩
    have := isSome_iff_mem.mpr hm
    rw [henv] at this; cases this
  · intro y b T w hb ht hw hT
    by_cases hy : y = x
    · subst hy; simp at hb; subst hb; cases hw
      have ht : bty = some T := ht
      have e := hty T ht
      subst e; exact hhas ht
    · rw [lookup_cons_ne hy] at hb; exact h.r.hasTy y b T w hb ht hw hT
  · intro y vi b hl hr hb
    by_cases hy : y = x
    · subst hy; simp at hl hb; subst hl; subst hb; exact hrole hr
    · rw [lookup_cons_ne hy] at hl hb; exact h.r.plain y vi b hl hr hb
  · intro y vi b w hl hd hb hw
    by_cases hy : y = x
    · subst hy; simp at hl hb; subst hl; subst hb; cases hw; exact mv hok hv
    · rw [lookup_cons_ne hy] at hl hb
      exact mv (h.r.posok y vi hl) (h.r.valty y vi b w hl hd hb hw)
  · intro y vi hl
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; exact hok
    · rw [lookup_cons_ne hy] at hl; exact h.r.posok y vi hl
  · intro y vi xs hl hxs
    have hsome : ∀ {z}, (∃ vl el, Γ.lookup z = some vl ∧ vl.ty = .list el) →
        ∃ vl el, ((x, (⟨t, role, d⟩ : VarInfo)) :: Γ).lookup z = some vl ∧ vl.ty = .list el := by
      intro z ⟨vl, el, hz, he⟩
      have hzx : z ≠ x := fun e => by subst e; rw [hΓ] at hz; cases hz
      exact ⟨vl, el, by rw [lookup_cons_ne hzx]; exact hz, he⟩
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; exact hsome (hpl xs hxs)
    · rw [lookup_cons_ne hy] at hl; exact hsome (h.r.posList y vi xs hl hxs)
  · intro y vi xs vl hl hxs hxl
    -- the list is a binding of `Γ`, not the new one
    have hback : ∀ {vl0 el}, Γ.lookup xs = some vl0 → vl0.ty = .list el → vl0.role ≠ .withOwner → vl.role ≠ .withOwner := by
      intro vl0 el hz _ hr
      have hzx : xs ≠ x := fun e => by subst e; rw [hΓ] at hz; cases hz
      rw [lookup_cons_ne hzx, hz] at hxl; cases hxl; exact hr
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl
      obtain ⟨vl0, el, hz, he⟩ := hpl xs hxs
      exact hback hz he (hpo xs vl0 hxs hz)
    · rw [lookup_cons_ne hy] at hl
      obtain ⟨vl0, el, hz, he⟩ := h.r.posList y vi xs hl hxs
      exact hback hz he (h.r.posOwn y vi xs vl0 hl hxs hz)
  · intro y hy'
    by_cases hy : y = x
    · subst hy; simp
    · rw [lookup_cons_ne hy] at hy' ⊢; exact h.r.inEnv y hy'
  · intro y vi b w hl hb hw
    by_cases hy : y = x
    · subst hy; simp at hl hb; subst hl; subst hb; cases hw; exact hcl
    · rw [lookup_cons_ne hy] at hl hb
      exact h.r.clo y vi b w hl hb hw
  · intro y b w hb hw
    by_cases hy : y = x
    · subst hy; simp at hb; subst hb; cases hw
      unfold AState.get; simp; exact hc
    · rw [lookup_cons_ne hy] at hb
      have := h.covers y b w hb hw
      unfold AState.get at this ⊢; rw [lookup_cons_ne hy]; exact this
  · intro y vi T a' hl hd ha
    by_cases hy : y = x
    · subst hy; simp at hl ha; obtain ⟨rfl, rfl⟩ := ha; subst hl; rfl
    · rw [lookup_cons_ne hy] at hl ha; exact h.agree y vi T a' hl hd ha
  · intro y T a' ha
    by_cases hy : y = x
    · subst hy; simp at ha; obtain ⟨rfl, rfl⟩ := ha; exact hok
    · rw [lookup_cons_ne hy] at ha; exact h.stPos y T a' ha
  · intro y b T T' a' hb ht ha
    by_cases hy : y = x
    · subst hy; simp at hb ha; subst hb; obtain ⟨rfl, rfl⟩ := ha; exact (hty T ht).symm
    · rw [lookup_cons_ne hy] at hb ha; exact h.tyEq y b T T' a' hb ht ha
  · intro y hy'
    by_cases hy : y = x
    · subst hy; simp
    · rw [lookup_cons_ne hy] at hy' ⊢; exact h.stΓ y hy'

/-! ## Assignment -/

theorem three_args {cx : Ctx} {n : Nat} {a b c : Expr} {s s1 : St} {vs : List Val}
    (h : (ExceptT.run (evalArgs cx n [a, b, c])).run s = (.ok vs, s1)) :
    ∃ va vb vc, vs = [va, vb, vc] ∧ ArgRun cx n s a va ∧ ArgRun cx n s b vb ∧ ArgRun cx n s c vc := by
  have := args_ok h
  cases this with
  | cons ha t => cases t with
    | cons hb t => cases t with
      | cons hc t => cases t with
        | nil => exact ⟨_, _, _, rfl, ha, hb, hc⟩

/-- An element update evaluates to a list as long as the list it updates. -/
theorem eval_update_length {cx : Ctx} {m : Nat} {x : String} {i w : Expr} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx m (.prim .update [.var x, i, w]))).run s = (.ok v, s')) :
    ∃ b vs vs', s.env.lookup x = some b ∧ b.val = some (.list vs) ∧ v = .list vs' ∧ vs'.length = vs.length := by
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr_prim (by decide) (by decide)] at h
      obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
      obtain ⟨va, vi, vw, rfl, ⟨_, _, s1, s2, he, hrun⟩, _, _⟩ := three_args hargs
      obtain ⟨b, hb, hbv⟩ := eval_var_lookup hrun
      rw [he] at hb
      cases va with
      | list xs =>
          cases vi <;> simp only [evalPrim, run_pure, run_throw, stuck, raise] at hp <;> (try cases hp)
          split at hp
          · cases hp; exact ⟨b, xs, _, hb, hbv, rfl, by simp⟩
          · cases hp
      | _ => simp only [evalPrim, run_pure, run_throw, stuck, raise] at hp <;> cases hp

/-- `append(x, w)` evaluates to `x`'s list one element longer. -/
theorem eval_append_length {cx : Ctx} {m : Nat} {x : String} {w : Expr} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx m (.prim .append [.var x, w]))).run s = (.ok v, s')) :
    ∃ b vs vs', s.env.lookup x = some b ∧ b.val = some (.list vs) ∧ v = .list vs' ∧
      vs'.length = vs.length + 1 := by
  cases m with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr_prim (by decide) (by decide)] at h
      obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
      obtain ⟨va, vw, rfl, ⟨_, _, s1, s2, he, hrun⟩, _⟩ := two_args hargs
      obtain ⟨b, hb, hbv⟩ := eval_var_lookup hrun
      rw [he] at hb
      cases va with
      | list xs =>
          simp only [evalPrim, grown, run_pure, run_throw, stuck, raise] at hp
          split at hp
          · cases hp; exact ⟨b, xs, _, hb, hbv, rfl, by simp⟩
          · cases hp
      | _ => simp only [evalPrim, run_pure, run_throw, stuck, raise] at hp <;> cases hp

theorem growOf_inv {x : String} {e : Expr} (h : RelDom.growOf x e = true) :
    ∃ w, e = .prim .append [.var x, w] := by
  unfold RelDom.growOf at h
  split at h
  · rename_i y w; have : y = x := by simpa using h
    subst this; exact ⟨w, rfl⟩
  · cases h

theorem lookup_updateEnv (x : String) (f : Binding → Binding) :
    ∀ (env : List (String × Binding)) (y : String),
      (updateEnv x f env).lookup y = if y = x then (env.lookup x).map f else env.lookup y
  | [], y => by simp [updateEnv]
  | (z, b) :: env, y => by
      simp only [updateEnv]
      by_cases hz : z = x
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons]
        by_cases hy : y = z
        · subst hy; simp
        · have : (y == z) = false := by simpa using hy
          simp [this, hy]
      · have hzx : (z == x) = false := by simpa using hz
        simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
        rw [lookup_updateEnv x f env y]
        by_cases hy : y = z
        · subst hy
          have : y ≠ x := hz
          simp [this]
        · have : (y == z) = false := by simpa using hy
          simp only [this]
          by_cases hyx : y = x
          · subst hyx
            have : (y == z) = false := by simpa using hy
            simp [this]
          · simp [hyx]

theorem lookup_modify (Γ : Env) (x : String) (f : VarInfo → VarInfo) (y : String) :
    (Γ.modify x f).lookup y = if y = x then (Γ.lookup y).map f else Γ.lookup y := by
  unfold Env.modify
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
      obtain ⟨z, vi⟩ := p
      simp only [List.map_cons]
      by_cases hz : z = x
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons]
        by_cases hy : y = z
        · subst hy; simp
        · have : (y == z) = false := by simpa using hy
          simp only [this, hy, ↓reduceIte]
          rw [ih]; simp [hy]
      · have hzx : (z == x) = false := by simpa using hz
        simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
        by_cases hy : y = z
        · subst hy
          have : y ≠ x := hz
          simp [this]
        · have : (y == z) = false := by simpa using hy
          simp only [this]
          rw [ih]

theorem lookup_set (st : AState) (x : String) (a : AVal) (y : String) :
    (st.set x a).lookup y = (st.lookup y).map fun p => if y = x then (p.1, a) else p := by
  unfold AState.set
  induction st with
  | nil => simp
  | cons p st ih =>
      obtain ⟨z, t, w⟩ := p
      simp only [List.map_cons]
      by_cases hz : z = x
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons]
        by_cases hy : y = z
        · subst hy; simp
        · have : (y == z) = false := by simpa using hy
          simp only [this]; rw [ih]
      · have hzx : (z == x) = false := by simpa using hz
        simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
        by_cases hy : y = z
        · subst hy
          have : y ≠ x := hz
          simp [this]
        · have : (y == z) = false := by simpa using hy
          simp only [this]; rw [ih]

theorem positionList_some {t : Ty} {xs : String} (h : t.positionList? = some xs) :
    t = .position xs ∨ t = .opt (.position xs) := by
  unfold Ty.positionList? at h
  split at h <;> cases h
  · exact .inl rfl
  · exact .inr rfl

theorem set_lookup_ty {st : AState} {x y : String} {a' a : AVal} {T : Ty}
    (h : (st.set x a').lookup y = some (T, a)) : ∃ a0, st.lookup y = some (T, a0) := by
  rw [lookup_set] at h
  obtain ⟨⟨T0, a0⟩, h0, he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a0, ?_⟩
  split at he <;> cases he <;> exact h0

/-- **Rebinding a `plain` name keeps the invariant**, for any `Check`
environment that keeps the bindings' types and roles, revives at most this
name, and keeps alive a position of it only when its length is kept. -/
theorem SInv.set {st : AState} {Γ Γ' : Env} {env : List (String × Binding)} {x : String} {vi : VarInfo}
    {b : Binding} {a' : AVal} {v' : Val}
    (h : SInv pg st Γ env) (hl : Γ.lookup x = some vi) (hpl : vi.typedB = true) (hb : env.lookup x = some b)
    (hc : Conc a' v') (hf : Fits v') (hht : HasTy vi.ty v') (hv : ValTy env vi.ty v')
    (hsome : ∀ y vi0, Γ.lookup y = some vi0 → ∃ vi', Γ'.lookup y = some vi' ∧ vi'.ty = vi0.ty)
    (hrel : ∀ y vi', Γ'.lookup y = some vi' → ∃ vi0, Γ.lookup y = some vi0 ∧ vi'.ty = vi0.ty ∧
      vi'.role = vi0.role ∧ (vi'.dead = false → y ≠ x → vi0.dead = false) ∧
      (vi'.dead = false → y ≠ x → vi0.ty.positionList? = some x →
        ∃ vs vs', b.val = some (.list vs) ∧ v' = .list vs' ∧ vs'.length = vs.length))
    (hcl : CloTy pg vi.ty v') :
    SInv pg (st.set x a') Γ' (updateEnv x (fun b => { b with val := some v' }) env) := by
  have hbt : b.ty = some vi.ty := h.r.plain x vi b hl hpl hb
  have hok : vi.ty.positionOk = true := h.r.posok x vi hl
  have Lx : (updateEnv x (fun b => { b with val := some v' }) env).lookup x = some { b with val := some v' } := by
    rw [lookup_updateEnv]; simp [hb]
  have Ly : ∀ {y}, y ≠ x → (updateEnv x (fun b => { b with val := some v' }) env).lookup y = env.lookup y :=
    fun hy => by rw [lookup_updateEnv]; simp [hy]
  refine ⟨⟨?fits, ?nd, ?hasTy, ?plain, ?valty, ?posok, ?posList, ?posOwn, ?inEnv, ?clo⟩, ?covers, ?agree, ?stPos, ?tyEq, ?stΓ⟩
  · exact EnvFits.update (fun w hw => by cases hw; exact hf) h.r.fits
  · unfold ND; rw [updateEnv_fst]; exact h.r.nd
  · intro y b' T w hb' ht hw hT
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb'; cases hb'; cases hw
      have : vi.ty = T := by rw [hbt] at ht; cases ht; rfl
      subst this; exact hht
    · rw [Ly hy] at hb'; exact h.r.hasTy y b' T w hb' ht hw hT
  · intro y vi' b' hl' hr hb'
    obtain ⟨vi0, hl0, ht, hro, _⟩ := hrel y vi' hl'
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb'; cases hb'; rw [hl] at hl0; cases hl0; rw [ht]; exact hbt
    · rw [Ly hy] at hb'; rw [ht]; exact h.r.plain y vi0 b' hl0 (by first | exact (VarInfo.typedB_congr hro ht).trans hr | exact (VarInfo.typedB_congr hro ht).symm.trans hr) hb'
  · intro y vi' b' w hl' hd hb' hw
    obtain ⟨vi0, hl0, ht, _, hlive, hkeep⟩ := hrel y vi' hl'
    rw [ht]
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb'; cases hb'; cases hw; rw [hl] at hl0; cases hl0
      by_cases hself : vi.ty.positionList? = some y
      · -- a position of its own list: only `none` can be valid
        rcases positionList_some hself with he | he
        · rw [he] at hv
          obtain ⟨n, rfl, b1, vs, hb1, hv1, _⟩ := hv.position_inv
          rw [hb] at hb1; cases hb1
          have := h.r.hasTy y b vi.ty _ hb hbt hv1 hok
          rw [he] at this; cases this
        · rw [he] at hv ⊢
          cases v' with
          | none => exact .none _
          | some w =>
              obtain ⟨n, rfl, b1, vs, hb1, hv1, _⟩ := hv.opt_inv.position_inv
              rw [hb] at hb1; cases hb1
              have := h.r.hasTy y b vi.ty _ hb hbt hv1 hok
              rw [he] at this; cases this
          | _ => cases hv with | free h => simp [Ty.hasPosition] at h
      · exact ValTy.move hok (fun xs hxs c hc => by
          have : xs ≠ y := fun e => hself (e ▸ hxs)
          rw [Ly this]; exact hc) hv
    · rw [Ly hy] at hb'
      have hw0 := h.r.valty y vi0 b' w hl0 (hlive hd hy) hb' hw
      by_cases hpx : vi0.ty.positionList? = some x
      · obtain ⟨vs, vs', hbv, rfl, hlen⟩ := hkeep hd hy hpx
        rcases positionList_some hpx with he | he
        · rw [he] at hw0 ⊢
          obtain ⟨n, rfl, b1, vs1, hb1, hv1, h1, h2⟩ := hw0.position_inv
          rw [hb] at hb1; cases hb1; rw [hbv] at hv1; cases hv1
          exact .pos Lx rfl h1 (by rw [hlen]; exact h2)
        · rw [he] at hw0 ⊢
          cases w with
          | none => exact .none _
          | some w =>
              obtain ⟨n, rfl, b1, vs1, hb1, hv1, h1, h2⟩ := hw0.opt_inv.position_inv
              rw [hb] at hb1; cases hb1; rw [hbv] at hv1; cases hv1
              exact .some (.pos Lx rfl h1 (by rw [hlen]; exact h2))
          | _ => cases hw0 with | free h => simp [Ty.hasPosition] at h
      · exact ValTy.move (h.r.posok y vi0 hl0) (fun xs hxs c hc => by
          have : xs ≠ x := fun e => hpx (e ▸ hxs)
          rw [Ly this]; exact hc) hw0
  · intro y vi' hl'
    obtain ⟨vi0, hl0, ht, _⟩ := hrel y vi' hl'
    rw [ht]; exact h.r.posok y vi0 hl0
  · intro y vi' xs hl' hxs
    obtain ⟨vi0, hl0, ht, _⟩ := hrel y vi' hl'
    obtain ⟨vl, el, hxl, hel⟩ := h.r.posList y vi0 xs hl0 (ht ▸ hxs)
    obtain ⟨vl', hl'', ht''⟩ := hsome xs vl hxl
    exact ⟨vl', el, hl'', by rw [ht'', hel]⟩
  · exact h.r.posOwn.back fun y vi' hl' => by
      obtain ⟨vi0, hl0, ht, hro, _⟩ := hrel y vi' hl'; exact ⟨vi0, hl0, ht, hro⟩
  · intro y hy'
    obtain ⟨vi', hl'⟩ := Option.isSome_iff_exists.mp hy'
    obtain ⟨vi0, hl0, _⟩ := hrel y vi' hl'
    have := h.r.inEnv y (by rw [hl0]; rfl)
    by_cases hy : y = x
    · subst hy; rw [Lx]; rfl
    · rw [Ly hy]; exact this
  · intro y vi' b' w hl' hb' hw
    obtain ⟨vi0, hl0, ht, _⟩ := hrel y vi' hl'
    rw [ht]
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb'; cases hb'; cases hw; rw [hl] at hl0; cases hl0; exact hcl
    · rw [Ly hy] at hb'; exact h.r.clo y vi0 b' w hl0 hb' hw
  · intro y b' w hb' hw
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb'; cases hb'; cases hw
      rcases AState.get_set_self st y a' with e | e <;> rw [e]
      · exact hc
      · exact .top _
    · rw [Ly hy] at hb'; rw [AState.get_set_ne hy]; exact h.covers y b' w hb' hw
  · intro y vi' T a hl' hd ha
    obtain ⟨vi0, hl0, ht, _, hlive, _⟩ := hrel y vi' hl'
    obtain ⟨a0, ha0⟩ := set_lookup_ty ha
    rw [ht]
    by_cases hy : y = x
    · subst hy; rw [hl] at hl0; cases hl0
      exact h.tyEq y b vi.ty T a0 hb hbt ha0
    · exact h.agree y vi0 T a0 hl0 (hlive hd hy) ha0
  · intro y T a ha
    obtain ⟨a0, ha0⟩ := set_lookup_ty ha
    exact h.stPos y T a0 ha0
  · intro y b' T T' a hb' ht ha
    obtain ⟨a0, ha0⟩ := set_lookup_ty ha
    by_cases hy : y = x
    · subst hy; rw [Lx] at hb'; cases hb'; exact h.tyEq y b T T' a0 hb ht ha0
    · rw [Ly hy] at hb'; exact h.tyEq y b' T T' a0 hb' ht ha0
  · intro y hy'
    obtain ⟨⟨T, a⟩, ha⟩ := Option.isSome_iff_exists.mp hy'
    obtain ⟨a0, ha0⟩ := set_lookup_ty ha
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (h.stΓ y (by rw [ha0]; rfl))
    obtain ⟨vi', hl', _⟩ := hsome y vi0 hl0
    rw [hl']; rfl

theorem checkPositionTy_ok {Γ : Env} {what : String} {t : Ty} {u : Unit} (h : checkPositionTy Γ what t = .ok u) :
    t.positionOk = true ∧ ∀ xs, t.positionList? = some xs → ∃ vl el, Γ.lookup xs = some vl ∧ vl.ty = .list el := by
  unfold checkPositionTy at h
  have hp : t.positionOk = true := by
    cases hc : t.positionOk
    · simp [hc, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rfl
  refine ⟨hp, fun xs hxs => ?_⟩
  cases hl : Γ.lookup xs with
  | none => simp [hp, hxs, hl, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
      Except.pure] at h
  | some vl =>
      refine ⟨vl, ?_⟩
      cases ht : vl.ty with
      | list el => exact ⟨el, rfl, rfl⟩
      | _ => simp [hp, hxs, hl, ht, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
          Except.pure] at h

theorem checkPositionTy_own {Γ : Env} {what : String} {t : Ty} {u : Unit} (h : checkPositionTy Γ what t = .ok u) :
    ∀ xs vl, t.positionList? = some xs → Γ.lookup xs = some vl → vl.role ≠ .withOwner := by
  intro xs vl hxs hl hr
  unfold checkPositionTy at h
  have hp : t.positionOk = true := by
    cases hc : t.positionOk
    · simp [hc, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · rfl
  cases ht : vl.ty with
  | list el => simp [hp, hxs, hl, ht, hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | _ => simp [hp, hxs, hl, ht, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
      Except.pure] at h

/-! ## What each completion of a statement guarantees -/

/-- What block `b` may kill. -/
def Kof (b : List Stmt) : Kills := ⟨lengthChangedIn b, tryLoanedIn b, ownersTouched b, loanedIn b⟩

/-- A completion that stays in the block kills no more than a panic may. -/
theorem Ext.toPan {b : List Stmt} {Γ Γ' : Env} (h : Ext (Kof b) Γ Γ') : Ext (Kof b).pan Γ Γ' := by
  obtain ⟨f, m, rfl, a⟩ := h
  refine ⟨f, m, rfl, All2.imp' (fun r => ?_) a⟩
  obtain ⟨n, t, ro, d⟩ := r
  refine ⟨n, t, ro, fun hd hp => ?_⟩
  rcases d hd hp with h | h | h
  · exact .inl h
  · exact .inr (.inl (tryLoaned_loaned h))
  · exact .inr (.inr h)

theorem Ext.monoP {b : List Stmt} {K : Kills} (hK : KSub b K) {Γ Γ' : Env} (h : Ext (Kof b).pan Γ Γ') :
    Ext K.pan Γ Γ' := by
  obtain ⟨f, m, rfl, a⟩ := h
  refine ⟨f, m, rfl, All2.imp' (fun r => ?_) a⟩
  obtain ⟨n, t, ro, d⟩ := r
  refine ⟨n, t, ro, fun hd hp => ?_⟩
  rcases d hd hp with ⟨xs, h1, h2⟩ | h | ⟨h, h'⟩
  · exact .inl ⟨xs, h1, hK.1 xs h2⟩
  · exact .inr (.inl (hK.2.2.2 _ h))
  · exact .inr (.inr ⟨hK.2.2.1 _ h, h'⟩)


/-- A point reached inside block `b` started at `(st, Γ, env)`. -/
def AtPoint (pg : Program) (st : AState) (Γ : Env) (env : List (String × Binding)) (b : List Stmt) (st' : AState) (Γ' : Env)
    (env' : List (String × Binding)) : Prop :=
  SInv pg st' Γ' env' ∧ NDE Γ' ∧ Ext (Kof b) Γ Γ' ∧ Aligned st env st' env'

/-- What a run of block `b` (statement or block), analysed as `fl` and
checked as `r`, guarantees on each completion. -/
def SPost (pg : Program) (fc : PCx) (st : AFState) (Γ : Env) (env : List (String × Binding)) (b : List Stmt) (fl : Flow)
    (r : Option Env) : Except Signal Unit × St → Prop
  | (.ok _, s') => ∃ st' Γ', fl.fall = some st' ∧ r = some Γ' ∧ RelDom.FHolds pg st'.f s'.env ∧
      AtPoint pg st.b Γ env b st'.b Γ' s'.env
  | (.error .next, s') => ∃ st' ∈ fl.next, ∃ Γ', RelDom.FHolds pg st'.f s'.env ∧ AtPoint pg st.b Γ env b st'.b Γ' s'.env
  | (.error .exit, s') => ∃ st' ∈ fl.exits, ∃ Γ', RelDom.FHolds pg st'.f s'.env ∧ AtPoint pg st.b Γ env b st'.b Γ' s'.env
  | (.error (.ret v), s') => ∃ st' Γ' envr pre a a' t, AtPoint pg st.b Γ env b st' Γ' envr ∧ envr = pre ++ s'.env ∧
      env.length ≤ s'.env.length ∧ (kept env s'.env).map Prod.fst = env.map Prod.fst ∧
      fc.fn.result = some t ∧ Conc a v ∧ Fits v ∧ bindTo "return" t a = .ok a' ∧
      (∀ s0 v' s1, (ExceptT.run (conform t v)).run s0 = (.ok v', s1) →
        ∃ fs kv rf, RelDom.FHolds pg fs envr ∧ KnownRet t v kv ∧ RetLin pg t v rf envr ∧
          ReturnEnsuresEvidence fc t v' envr fs kv st' a' rf) ∧
      CloTy pg t v
  | (.error (.panic p), s') => NoLogic (.panic p) ∧ ∃ Γ', RInv pg Γ' s'.env ∧ NDE Γ' ∧ Ext (Kof b).pan Γ Γ' ∧
      env.length ≤ s'.env.length ∧ (kept env s'.env).map Prod.fst = env.map Prod.fst
  | (.error _, _) => True

/-- Statements of fuel `n` are sound. -/
def StmtOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AFState) (Γ : Env) (s : St) (stm : Stmt) (fl : Flow) (r : Option Env),
    fcP.prog = cx.prog → fcC.prog = cx.prog → fcC.fn = fcP.fn → SInv cx.prog st.b Γ s.env →
    RelDom.FHolds cx.prog st.f s.env → NDE Γ →
    astmt fcP st stm = .ok fl → checkStmt fcC Γ stm = .ok r →
    SPost cx.prog fcP st Γ s.env [stm] fl r ((ExceptT.run (execStmt cx n stm)).run s)

/-- Blocks of fuel `n` are sound. -/
def BlockOK (cx : Ctx) (n : Nat) : Prop :=
  ∀ (fcP : PCx) (fcC : FnCx) (st : AFState) (Γ : Env) (s : St) (b : List Stmt) (fl : Flow) (r : Option Env),
    fcP.prog = cx.prog → fcC.prog = cx.prog → fcC.fn = fcP.fn → SInv cx.prog st.b Γ s.env →
    RelDom.FHolds cx.prog st.f s.env → NDE Γ →
    ablock fcP st b = .ok fl → checkBlock fcC Γ b = .ok r →
    SPost cx.prog fcP st Γ s.env b fl r ((ExceptT.run (execBlock cx n b)).run s)

/-- A quiet error leaving a frame where the invariant holds. -/
theorem spost_quiet' {fc : PCx} {st : AFState} {Γ Γ' : Env} {env : List (String × Binding)} {b : List Stmt}
    {fl : Flow} {r : Option Env} {e : Signal} {s' : St} (hn : NoLogic e) (hr : RInv pg Γ' s'.env) (hnd : NDE Γ')
    (hx : Ext (Kof b) Γ Γ') (hle : env.length ≤ s'.env.length)
    (hk : (kept env s'.env).map Prod.fst = env.map Prod.fst) : SPost pg fc st Γ env b fl r (.error e, s') := by
  cases e with
  | ret v => exact hn.elim
  | exit => exact hn.elim
  | next => exact hn.elim
  | panic p => exact ⟨hn, Γ', hr, hnd, hx.toPan, hle, hk⟩
  | fatal => trivial
  | stuck m => trivial
  | fuel => trivial

/-- A quiet error leaving the frame as it was. -/
theorem spost_quiet {fc : PCx} {st : AFState} {Γ : Env} {env : List (String × Binding)} {b : List Stmt}
    {fl : Flow} {r : Option Env} {e : Signal} {s' : St} (hn : NoLogic e) (he : s'.env = env)
    (hr : RInv pg Γ env) (hnd : NDE Γ) : SPost pg fc st Γ env b fl r (.error e, s') :=
  spost_quiet' hn (he ▸ hr) hnd (Ext.refl _ Γ) (by rw [he]; exact Nat.le_refl _) (by rw [he]; simp [kept, Nat.sub_self])

theorem aligned_cons {st : AState} {env : List (String × Binding)} (p : String × Ty × AVal)
    (q : String × Binding) (hq : p.1 = q.1) : Aligned st env (p :: st) (q :: env) := by
  refine ⟨by simp, by simp [kept], ?_, by simp, by simp [kept]⟩
  intro y hy
  simp [pushed] at hy ⊢
  subst hy; exact hq

theorem aligned_refl (st : AState) (env : List (String × Binding)) : Aligned st env st env := by
  refine ⟨Nat.le_refl _, by simp [kept], ?_, Nat.le_refl _, by simp [kept]⟩
  intro y hy; simp [pushed] at hy

theorem declare_post {x : String} {ty : Option Ty} {v : Val} (s0 : St) :
    Hoare (· = s0) (declare x ty v)
      (fun _ s => s0.env.lookup x = none ∧ s.env = (x, ⟨ty, some v⟩) :: s0.env)
      (fun e s => s = s0 ∧ ∃ m, e = .stuck m) := by
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => ?_
  dsimp only
  split
  · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h.1, _, rfl⟩)
      fun _ _ h => h.elim
  next hx =>
    refine Hoare.post Hoare.modify' fun _ _ ⟨s1, ⟨h1, h2⟩, he⟩ => ?_
    subst h1; subst h2; subst he
    refine ⟨?_, rfl⟩
    cases hl : st.env.lookup x with
    | none => rfl
    | some b => rw [hl] at hx; simp at hx

/-- A position of a list that `killPositions` kills is dead. -/
theorem killPositions_dead {Γ : Env} {xs : List String} {y x : String} {vi : VarInfo}
    (hl : Γ.lookup y = some vi) (hp : vi.ty.positionList? = some x) (hx : x ∈ xs) :
    ∃ vi', (killPositions Γ xs).lookup y = some vi' ∧ vi'.dead = true := by
  unfold killPositions
  rw [lookup_markDead, hl]
  have : (xs.flatMap (positionsOf Γ)).contains y = true := by
    simp only [List.contains_iff_mem, List.mem_flatMap]
    refine ⟨x, hx, ?_⟩
    unfold positionsOf
    simp only [List.mem_filterMap]
    exact ⟨(y, vi), List.lookup_mem' hl, by simp [hp]⟩
  refine ⟨{ vi with dead := true }, ?_, rfl⟩
  simp only [Option.map_some, this, ↓reduceIte]

/-- `conform` keeps a list's length. -/
theorem conform_list_length {el : Ty} {ws : List Val} {v' : Val} {s s' : St}
    (h : (ExceptT.run (conform (.list el) (.list ws))).run s = (.ok v', s')) :
    ∃ ws', v' = .list ws' ∧ ws'.length = ws.length := by
  simp only [conform] at h
  have := Hoare.mapM' (I := fun _ => True) (R := fun _ => True) (l := ws) (f := conform el)
    (E := fun _ _ => True) (fun w _ => Hoare.post (Hoare.pre (P := fun _ => True) (fun s _ => by
      generalize (ExceptT.run (conform el w)).run s = p
      obtain ⟨r, _⟩ := p
      cases r <;> trivial) fun _ _ => trivial) fun _ _ h => ⟨h, trivial⟩) s trivial
  revert this
  rw [show (ExceptT.run (Val.list <$> ws.mapM (conform el))).run s =
      (match (ExceptT.run (ws.mapM (conform el))).run s with
       | (.ok a, s1) => (.ok (.list a), s1)
       | (.error e, s1) => (.error e, s1)) from by
    simp only [ExceptT.run_map, StateT.run_map]
    generalize (ExceptT.run (ws.mapM (conform el))).run s = p
    obtain ⟨r, _⟩ := p; cases r <;> rfl] at h
  generalize (ExceptT.run (ws.mapM (conform el))).run s = p at h ⊢
  obtain ⟨r, s1⟩ := p
  cases r with
  | error e => cases h
  | ok a => cases h; intro ⟨_, hl, _⟩; exact ⟨a, rfl, hl⟩

theorem check_assign_inv {fc : FnCx} {Γ : Env} {x : String} {e : Expr} {r : Option Env}
    (h : checkStmt fc Γ (.assign x e) = .ok r) :
    ∃ vi, Γ.lookup x = some vi ∧ vi.role ≠ .readOnly ∧
      ((vi.role = .plain ∧ check fc Γ false e vi.ty = .ok ()) ∨
        (assignBorrow Γ vi e = true ∧ check fc Γ true e vi.ty = .ok ())) ∧
      r = some (if keepsLength x e = true then Γ.modify x (fun vi => { vi with dead := false })
        else killPositions (Γ.modify x (fun vi => { vi with dead := false })) [x]) := by
  cases hl : Γ.lookup x with
  | none => simp [checkStmt, hl, fail, throw, throwThe, MonadExceptOf.throw] at h
  | some vi =>
      simp only [checkStmt, hl, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨_, ha, rfl⟩ := h
      have hc := assignOk_cases ha
      refine ⟨vi, rfl, ?_, hc, rfl⟩
      rcases assignOk_role ha with hr | ⟨_, hr⟩ <;> rw [hr] <;> intro h <;> cases h

theorem lookup_post {x : String} (s0 : St) :
    Hoare (· = s0) (lookup x) (fun b s => s = s0 ∧ s0.env.lookup x = some b)
      (fun e s => s = s0 ∧ ∃ m, e = .stuck m) := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · rename_i b hb
    exact Hoare.pure' fun _ ⟨h1, h2⟩ => by subst h1; subst h2; exact ⟨rfl, hb⟩
  · exact Hoare.stuck' fun _ h => ⟨h.1, _, rfl⟩

/-- Run a computation with a Hoare spec from a fixed state, and continue. -/
theorem run_hoare {α : Type} {x : M α} {s : St} {Q : α → St → Prop} {E : Signal → St → Prop}
    {P : Except Signal α × St → Prop} (h : Hoare (· = s) x Q E)
    (hq : ∀ a s', Q a s' → P (.ok a, s')) (he : ∀ e s', E e s' → P (.error e, s')) :
    P ((ExceptT.run x).run s) := by
  have := h s rfl
  revert this
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  cases r
  · exact he _ _
  · exact hq _ _

/-! ## Composing points -/

section compose
variable {β : Type}

theorem kept_length {l0 l : List (String × β)} (h : l0.length ≤ l.length) : (kept l0 l).length = l0.length := by
  simp [kept]; omega

theorem kept_kept {l0 l1 l : List (String × β)} (h0 : l0.length ≤ l1.length) (h1 : l1.length ≤ l.length) :
    kept l0 (kept l1 l) = kept l0 l := by
  unfold kept
  rw [List.drop_drop, List.length_drop]
  congr 1; omega

theorem pushed_split {l0 l1 l : List (String × β)} (h0 : l0.length ≤ l1.length) (h1 : l1.length ≤ l.length) :
    pushed l0 l = pushed l1 l ++ pushed l0 (kept l1 l) := by
  unfold pushed kept
  rw [List.length_drop]
  have : l.length - l0.length = (l.length - l1.length) + (l.length - (l.length - l1.length) - l0.length) := by
    omega
  rw [this, List.take_add]

theorem names_take {l : List (String × β)} {γ : Type} {m : List (String × γ)}
    (h : l.map Prod.fst = m.map Prod.fst) (k : Nat) : (l.take k).map Prod.fst = (m.take k).map Prod.fst := by
  rw [List.map_take, List.map_take, h]

end compose

theorem shape_drop (a : AState) (k : Nat) : AState.shape (a.drop k) = (AState.shape a).drop k := by
  unfold AState.shape; rw [List.map_drop]

theorem Aligned.trans {st st1 st2 : AState} {env env1 env2 : List (String × Binding)}
    (h1 : Aligned st env st1 env1) (h2 : Aligned st1 env1 st2 env2) : Aligned st env st2 env2 := by
  obtain ⟨l1, s1, p1, e1, n1⟩ := h1
  obtain ⟨l2, s2, p2, e2, n2⟩ := h2
  have hk : kept st st2 = kept st (kept st1 st2) := (kept_kept l1 l2).symm
  have hke : kept env env2 = kept env (kept env1 env2) := (kept_kept e1 e2).symm
  refine ⟨by omega, ?_, ?_, by omega, ?_⟩
  · rw [hk]
    show AState.shape ((kept st1 st2).drop ((kept st1 st2).length - st.length)) = _
    rw [shape_drop, s2, kept_length l2, ← shape_drop]
    exact s1
  · intro y hy
    rw [pushed_split l1 l2, List.map_append] at hy
    rw [pushed_split e1 e2, List.map_append]
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (p2 y hy)
    · refine List.mem_append_right _ ?_
      have hn1 : (kept st1 st2).map Prod.fst = st1.map Prod.fst := names_of_shape s2
      have hy' : y ∈ ((kept st1 st2).take ((kept st1 st2).length - st.length)).map Prod.fst := hy
      rw [kept_length l2, names_take hn1] at hy'
      show y ∈ ((kept env1 env2).take ((kept env1 env2).length - env.length)).map Prod.fst
      rw [kept_length e2, names_take n2]
      exact p1 y hy'
  · rw [hke]
    show ((kept env1 env2).drop ((kept env1 env2).length - env.length)).map Prod.fst = _
    rw [List.map_drop, n2, kept_length e2, ← List.map_drop]
    exact n1

theorem RV.mono {b : List Stmt} {K : Kills} (hK : KSub b K) {p q : String × VarInfo} (h : RV (Kof b) p q) :
    RV K p q := by
  obtain ⟨n, t, r, d⟩ := h
  refine ⟨n, t, r, fun hd hp => ?_⟩
  rcases d hd hp with ⟨xs, h1, h2⟩ | h | ⟨h, h'⟩
  · exact .inl ⟨xs, h1, hK.1 xs h2⟩
  · exact .inr (.inl (hK.2.1 _ h))
  · exact .inr (.inr ⟨hK.2.2.1 _ h, h'⟩)

theorem Ext.mono {b : List Stmt} {K : Kills} (hK : KSub b K) {Γ Γ' : Env} (h : Ext (Kof b) Γ Γ') : Ext K Γ Γ' := by
  obtain ⟨f, m, rfl, a⟩ := h
  exact ⟨f, m, rfl, All2.imp' (fun r => RV.mono hK r) a⟩

theorem AtPoint.mono {st st' : AState} {Γ Γ' : Env} {env env' : List (String × Binding)} {b b' : List Stmt}
    (hK : KSub b (Kof b')) (h : AtPoint pg st Γ env b st' Γ' env') : AtPoint pg st Γ env b' st' Γ' env' :=
  ⟨h.1, h.2.1, Ext.mono hK h.2.2.1, h.2.2.2⟩

theorem AtPoint.trans {st st1 st2 : AState} {Γ Γ1 Γ2 : Env} {env env1 env2 : List (String × Binding)}
    {b1 b2 b : List Stmt} (hK1 : KSub b1 (Kof b)) (hK2 : KSub b2 (Kof b))
    (h1 : AtPoint pg st Γ env b1 st1 Γ1 env1) (h2 : AtPoint pg st1 Γ1 env1 b2 st2 Γ2 env2) :
    AtPoint pg st Γ env b st2 Γ2 env2 :=
  ⟨h2.1, h2.2.1, (Ext.mono hK1 h1.2.2.1).trans (Ext.mono hK2 h2.2.2.1), h1.2.2.2.trans h2.2.2.2⟩

theorem KSub.self (b : List Stmt) : KSub b (Kof b) := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem kept_names_trans {β : Type} {e e1 e2 : List (String × β)} (h1 : e.length ≤ e1.length)
    (h2 : e1.length ≤ e2.length) (n1 : (kept e e1).map Prod.fst = e.map Prod.fst)
    (n2 : (kept e1 e2).map Prod.fst = e1.map Prod.fst) : (kept e e2).map Prod.fst = e.map Prod.fst := by
  rw [← kept_kept h1 h2]
  show ((kept e1 e2).drop ((kept e1 e2).length - e.length)).map Prod.fst = _
  rw [List.map_drop, n2, kept_length h2, ← List.map_drop]
  exact n1

theorem ksub_head (stm : Stmt) (ss : List Stmt) : KSub [stm] (Kof (stm :: ss)) :=
  KSub.of_flat (fun _ h => flat_cons_l h) (KSub.self _)

theorem ksub_tail (stm : Stmt) (ss : List Stmt) : KSub ss (Kof (stm :: ss)) :=
  KSub.of_flat (fun _ h => flat_cons_r h) (KSub.self _)

/-- An early completion of a block's first statement is one of the block. -/
theorem spost_head {fc : PCx} {st : AFState} {Γ : Env} {env : List (String × Binding)} {b b' : List Stmt}
    {f fl : Flow} {c r : Option Env} {e : Signal} {s' : St} (hK : KSub b (Kof b'))
    (hn : ∀ x ∈ f.next, x ∈ fl.next) (hx : ∀ x ∈ f.exits, x ∈ fl.exits)
    (h : SPost pg fc st Γ env b f c (.error e, s')) : SPost pg fc st Γ env b' fl r (.error e, s') := by
  cases e with
  | next => obtain ⟨st', hm, Γ', hf, ha⟩ := h; exact ⟨st', hn _ hm, Γ', hf, ha.mono hK⟩
  | exit => obtain ⟨st', hm, Γ', hf, ha⟩ := h; exact ⟨st', hx _ hm, Γ', hf, ha.mono hK⟩
  | ret v =>
      obtain ⟨st', Γ', envr, pre, a, a', t, ha, rest⟩ := h; exact ⟨st', Γ', envr, pre, a, a', t, ha.mono hK, rest⟩
  | panic p => obtain ⟨hn', Γ', hr, hnd, hext, rest⟩ := h; exact ⟨hn', Γ', hr, hnd, Ext.monoP hK hext, rest⟩
  | fatal | stuck _ | fuel => trivial

/-- After the first statement falls through, the rest's completions are the
block's. -/
theorem spost_tail {fc : PCx} {st st1 : AFState} {Γ Γ1 : Env} {env env1 : List (String × Binding)}
    {stm : Stmt} {ss : List Stmt} {f rest : Flow} {r : Option Env} {p : Except Signal Unit × St}
    (h1 : AtPoint pg st.b Γ env [stm] st1.b Γ1 env1) (h : SPost pg fc st1 Γ1 env1 ss rest r p) :
    SPost pg fc st Γ env (stm :: ss) { rest with next := f.next ++ rest.next, exits := f.exits ++ rest.exits } r p := by
  have tr := fun {st2 Γ2 env2} (h2 : AtPoint pg st1.b Γ1 env1 ss st2 Γ2 env2) =>
    AtPoint.trans (ksub_head stm ss) (ksub_tail stm ss) h1 h2
  obtain ⟨q, s'⟩ := p
  cases q with
  | ok u => obtain ⟨st', Γ', h1', h2', hf, ha⟩ := h; exact ⟨st', Γ', h1', h2', hf, tr ha⟩
  | error e =>
      cases e with
      | next => obtain ⟨st', hm, Γ', hf, ha⟩ := h; exact ⟨st', List.mem_append_right _ hm, Γ', hf, tr ha⟩
      | exit => obtain ⟨st', hm, Γ', hf, ha⟩ := h; exact ⟨st', List.mem_append_right _ hm, Γ', hf, tr ha⟩
      | ret v =>
          obtain ⟨st', Γ', envr, pre, a, a', t, ha, he, hle, hk, rest'⟩ := h
          exact ⟨st', Γ', envr, pre, a, a', t, tr ha, he, Nat.le_trans h1.2.2.2.2.2.2.1 hle,
            kept_names_trans h1.2.2.2.2.2.2.1 hle h1.2.2.2.2.2.2.2 hk, rest'⟩
      | panic _ =>
          obtain ⟨hn', Γ', hr, hnd, hext, hle, hk⟩ := h
          exact ⟨hn', Γ', hr, hnd, (Ext.mono (ksub_head stm ss) h1.2.2.1).toPan.trans (Ext.monoP (ksub_tail stm ss) hext),
            Nat.le_trans h1.2.2.2.2.2.2.1 hle, kept_names_trans h1.2.2.2.2.2.2.1 hle h1.2.2.2.2.2.2.2 hk⟩
      | fatal | stuck _ | fuel => trivial

/-! ## Leaving a scope, at any point -/

theorem Hoare.self {α : Type} (x : M α) (s : St) :
    Hoare (· = s) x (fun a s' => (ExceptT.run x).run s = (.ok a, s'))
      (fun e s' => (ExceptT.run x).run s = (.error e, s')) := by
  intro s0 h0; subst h0
  generalize hp : (ExceptT.run x).run s0 = p
  obtain ⟨r, s'⟩ := p
  cases r <;> rfl

/-- `withScope` runs its body and drops what the body pushed. -/
theorem withScope_run {α : Type} (x : M α) (s : St) :
    (ExceptT.run (withScope x)).run s =
      match (ExceptT.run x).run s with
      | (r, s1) => (r, { s1 with env := kept s.env s1.env }) := by
  have H : Hoare (· = s) (withScope x)
      (fun a s' => ∃ s1, (ExceptT.run x).run s = (.ok a, s1) ∧
        s' = { s1 with env := s1.env.drop (s1.env.length - s.env.length) })
      (fun e s' => ∃ s1, (ExceptT.run x).run s = (.error e, s1) ∧
        s' = { s1 with env := s1.env.drop (s1.env.length - s.env.length) }) := by
    unfold withScope
    refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s0 ⟨h0, e0⟩ => ?_
    subst h0; subst e0
    refine Hoare.bind' (Hoare.attempt' (Q := fun r s' => (ExceptT.run x).run st = (r, s'))
      (Hoare.self x st)) fun r => ?_
    refine Hoare.bind' (R := fun _ s' => ∃ s1, (ExceptT.run x).run st = (r, s1) ∧
      s' = { s1 with env := s1.env.drop (s1.env.length - st.env.length) })
      (Hoare.post Hoare.modify' fun _ _ ⟨s1, h1, he⟩ => ⟨s1, h1, he⟩) fun _ => ?_
    cases r with
    | ok a => exact Hoare.pure' fun _ ⟨s1, h1, he⟩ => ⟨s1, h1, he⟩
    | error e => exact Hoare.throw' fun _ ⟨s1, h1, he⟩ => ⟨s1, h1, he⟩
  have := H s rfl
  revert this
  generalize (ExceptT.run (withScope x)).run s = q
  generalize hp : (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  obtain ⟨q1, q2⟩ := q
  cases q1 <;> rintro ⟨s1', h1, rfl⟩ <;> cases h1 <;> rfl


section stmts
variable {cx : Ctx} {n : Nat}

theorem stmt_decl {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {x : String} {t : Ty} {e : Expr}
    {fl : Flow} {r : Option Env} (ihE : ExprOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.decl x t e) = .ok fl)
    (hc : checkStmt fcC Γ (.decl x t e) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.decl x t e] fl r ((ExceptT.run (execStmt cx (n + 1) (.decl x t e))).run s) := by
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨_, hfr, role, hdr, rfl⟩ := hc
  obtain ⟨hpt, hdc⟩ := declRole_cases hdr
  obtain ⟨ap, hce⟩ : ∃ ap, check fcC Γ ap e t = .ok () := by
    rcases hdc with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> exact ⟨_, h⟩
  obtain ⟨hok, hpl⟩ := checkPositionTy_ok hpt
  have hxΓ := fresh_ok hfr
  unfold astmt at ha
  simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨a, hae, a', hb, rfl⟩ := ha
  have : execStmt cx (n + 1) (.decl x t e) = (do
      let v ← conform t (← evalExpr cx n e)
      checkPos t v
      declare x (some t) v) := by rw [execStmt]
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s e a t ap hP hC hs.einv hfh hae (.inr hce)
  have quiet : ∀ {e' s'}, NoLogic e' → s'.env = s.env →
      SPost cx.prog fcP st Γ s.env [.decl x t e] { fall := some ({ b := (x, t, a') :: st.b, f := bindFacts fcP x t e a st.f }) } (some ((x, ⟨t, role, false⟩) :: Γ))
        (.error e', s') := fun hn he => spost_quiet hn he hs.r hnd
  refine run_bind_cases (fun v0 s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  · have hrun1 := h1
    rw [h1] at hE
    obtain ⟨e1, hc0, hf0, _, hcl0⟩ := hE
    have hca0 := hc0
    have hc0 := RelDom.relMeetC_conc (fc := fcP) hfh hs.covers hrun1 hc0 hP
    have hcf := Hoare.and (conform_t7 (what := "declaration of " ++ x) s1 hok hc0 hf0 hb) (conform_shape s1 hok)
    refine run_bind_cases (fun v s2 h2 => ?_) (fun e2 s2 h2 => ?_)
    · have hconf := h2
      have := hcf s1 rfl
      rw [h2] at this
      obtain ⟨⟨rfl, hbp, hfv⟩, hsh⟩ := this
      have hcp := checkPos_t7 t v s2 hok hsh (e1 ▸ hs.r.fits) s2 rfl
      refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
      · rw [h3] at hcp
        obtain ⟨rfl, hpb, hvt⟩ := hcp
        obtain ⟨hca, hht⟩ := hbp hpb
        have hd := declare_post (x := x) (ty := some t) (v := v) s3 s3 rfl
        revert hd
        generalize (ExceptT.run (declare x (some t) v)).run s3 = p
        obtain ⟨q, s4⟩ := p
        cases q with
        | ok u =>
            rintro ⟨hxe, he4⟩
            have hxe' : s.env.lookup x = none := e1 ▸ hxe
            refine ⟨{ b := (x, t, a') :: st.b, f := bindFacts fcP x t e a st.f }, (x, ⟨t, role, false⟩) :: Γ, rfl, rfl,
              (by
                rw [he4]
                exact bindFacts_sound (cx := cx) hs.covers (fun y hy => by rw [RelDom.lookup_cons_ne hy, e1])
                  (by simp) hrun1 hconf hca0 (fun m hm => RelDom.conform_num_in hconf hm) hfh hP),
              ?_, hnd.cons_fresh hxΓ,
              Ext.cons _ (Ext.refl _ Γ), ?_⟩
            · rw [he4, e1]
              exact hs.push hxΓ hxe' hok hca hfv (e1 ▸ hvt) hpl (checkPositionTy_own hpt)
                (fun _ h => by cases h; rfl) (fun _ => hht)
                (fun _ => rfl) (conform_cloTy hcl0 h2)
            · rw [he4, e1]; exact aligned_cons _ _ rfl
        | error e4 =>
            rintro ⟨rfl, m, rfl⟩
            exact quiet (e' := .stuck m) trivial e1
      · rw [h3] at hcp; exact quiet hcp.2 (hcp.1 ▸ e1)
    · have := hcf s1 rfl
      rw [h2] at this
      exact quiet this.1.2 (this.1.1 ▸ e1)
  · rw [h1] at hE; exact quiet hE.2 hE.1

theorem atPoint_refl {st : AState} {Γ : Env} {env : List (String × Binding)} (b : List Stmt) (hs : SInv pg st Γ env)
    (hnd : NDE Γ) : AtPoint pg st Γ env b st Γ env := ⟨hs, hnd, Ext.refl _ Γ, aligned_refl st env⟩

theorem stmt_exit {fcP : PCx} {st : AFState} {Γ : Env} {s : St} {fl : Flow} {r : Option Env}
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st .exit = .ok fl) :
    SPost cx.prog fcP st Γ s.env [.exit] fl r ((ExceptT.run (execStmt cx (n + 1) .exit)).run s) := by
  simp only [astmt, except_pure_eq_ok] at ha; subst ha
  exact ⟨st, .head _, Γ, hfh, atPoint_refl _ hs hnd⟩

theorem stmt_next {fcP : PCx} {st : AFState} {Γ : Env} {s : St} {fl : Flow} {r : Option Env}
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st .next = .ok fl) :
    SPost cx.prog fcP st Γ s.env [.next] fl r ((ExceptT.run (execStmt cx (n + 1) .next)).run s) := by
  simp only [astmt, except_pure_eq_ok] at ha; subst ha
  exact ⟨st, .head _, Γ, hfh, atPoint_refl _ hs hnd⟩

theorem stmt_panic {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {e : Expr}
    {pr : Option String} {site : Option PanicSite} {fl : Flow}
    {r : Option Env} (ihE : ExprOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.panic e pr site) = .ok fl)
    (hc : checkStmt fcC Γ (.panic e pr site) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.panic e pr site] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.panic e pr site))).run s) := by
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨T, hT, _⟩ := hc
  unfold astmt at ha
  simp only [except_bind_eq_ok] at ha
  obtain ⟨a, hae, _⟩ := ha
  have : execStmt cx (n + 1) (.panic e pr site) = (do throw (payloadAt pr site (← evalExpr cx n e))) := by
    rw [execStmt]
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s e a T false hP hC hs.einv hfh hae (.inl hT)
  refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  · rw [h1] at hE
    rcases payloadSig_cases pr v with hp | ⟨m, hp⟩ | ⟨_, hp⟩ <;> simp only [payloadAt, hp]
    · exact spost_quiet (by simp [NoLogic, Panic.cls]) hE.1 hs.r hnd
    · exact spost_quiet (by simp [NoLogic]) hE.1 hs.r hnd
    · exact spost_quiet (by simp [NoLogic, Panic.cls, Catalogue.cls]) hE.1 hs.r hnd
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd

/-- `raise g`: the proof accepts it only for a group that is not a logic group, so the panic it raises
is no logic panic, and the state is as it was. -/
theorem stmt_raise {fcP : PCx} {st : AFState} {Γ : Env} {s : St} {g : Catalogue} {fl : Flow}
    {r : Option Env} (hs : SInv cx.prog st.b Γ s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.raise g) = .ok fl) :
    SPost cx.prog fcP st Γ s.env [.raise g] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.raise g))).run s) := by
  have hg : g.cls ≠ .logic := by
    intro h
    simp [astmt, h, unproven, throw, throwThe, MonadExceptOf.throw] at ha
  have : execStmt cx (n + 1) (.raise g) = raise g := by rw [execStmt]
  rw [this]
  exact spost_quiet (e := .panic (.runtime g)) (by simp [NoLogic, Panic.cls, hg]) rfl hs.r hnd

theorem stmt_move {fcC : FnCx} {Γ : Env} {dst src : String} {r : Option Env}
    (hc : checkStmt fcC Γ (.move dst src) = .ok r) : False := by
  simp [checkStmt, fail, throw, throwThe, MonadExceptOf.throw] at hc

theorem keepsLength_inv {x : String} {e : Expr} (h : keepsLength x e = true) :
    ∃ i w, e = .prim .update [.var x, i, w] := by
  unfold keepsLength at h
  split at h
  · rename_i y i w; have : y = x := by simpa using h
    subst this; exact ⟨i, w, rfl⟩
  · cases h

theorem aligned_same {st st' : AState} {env env' : List (String × Binding)} (hl : st'.length = st.length)
    (hs : AState.shape st' = AState.shape st) (he : env'.map Prod.fst = env.map Prod.fst) :
    Aligned st env st' env' := by
  have hel : env'.length = env.length := by simpa using congrArg List.length he
  refine ⟨by omega, by simp [kept, hl, hs], ?_, by omega, by simp [kept, hel, he]⟩
  intro y hy; simp [pushed, hl] at hy

theorem setVal_post {x : String} {o : Option Val} (s0 : St) :
    Hoare (· = s0) (setVal x o) (fun _ s => s.env = updateEnv x (fun b => { b with val := o }) s0.env)
      (fun _ _ => False) := by
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ ⟨s1, h1, he⟩ => by subst h1; subst he; rfl

theorem stmt_assign {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St} {x : String} {e : Expr}
    {fl : Flow} {r : Option Env} (ihE : ExprOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.assign x e) = .ok fl)
    (hc : checkStmt fcC Γ (.assign x e) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.assign x e] fl r ((ExceptT.run (execStmt cx (n + 1) (.assign x e))).run s) := by
  obtain ⟨vi, hl, -, hce0, rfl⟩ := check_assign_inv hc
  have hpl : vi.typedB = true := by
    rcases hce0 with ⟨hp, _⟩ | ⟨hb, _⟩
    · simp [VarInfo.typedB, Role.typedRole, hp]
    · obtain ⟨src, _, _, _, hr, ht, _⟩ := assignBorrow_true hb
      simp [VarInfo.typedB, Role.typedRole, hr, ht, Ty.isIter]
  obtain ⟨ap, hce⟩ : ∃ ap, check fcC Γ ap e vi.ty = .ok () := by
    rcases hce0 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact ⟨_, h⟩
  obtain ⟨hext, hnd'⟩ := check_ext (K := Kof [.assign x e]) (KSub.self _) hnd hc
  generalize hΓ' : (if keepsLength x e = true then Γ.modify x (fun vi => { vi with dead := false })
    else killPositions (Γ.modify x (fun vi => { vi with dead := false })) [x]) = Γ' at hext hnd' ⊢
  have hok := hs.r.posok x vi hl
  unfold astmt at ha
  split at ha
  rotate_left
  · simp at ha
  rename_i t' htx
  simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨a, hae, a', hb, rfl⟩ := ha
  have : execStmt cx (n + 1) (.assign x e) = (do
      let b ← lookup x
      let some t := b.ty | stuck s!"{x} is read-only"
      if let some (.handle _) := b.val then
        stuck s!"rebinding {x} would drop the handle it owns"
      let v ← conform t (← evalExpr cx n e)
      checkPos t v
      setVal x (some v)) := by rw [execStmt]; rfl
  rw [this]
  have quiet : ∀ {e' : Signal} {s' : St} {fl' : Flow} {r' : Option Env}, NoLogic e' → s'.env = s.env →
      SPost cx.prog fcP st Γ s.env [.assign x e] fl' r' (.error e', s') :=
    fun hn he => spost_quiet hn he hs.r hnd
  refine run_bind_cases (fun b s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · have hlk := lookup_post (x := x) s s rfl
    rw [h1] at hlk; obtain ⟨rfl, m, rfl⟩ := hlk; exact quiet trivial rfl
  have hlk := lookup_post (x := x) s s rfl
  rw [h1] at hlk
  obtain ⟨rfl, hb0⟩ := hlk
  have hbt : b.ty = some vi.ty := hs.r.plain x vi b hl hpl hb0
  obtain ⟨⟨t0, a0⟩, hsx, rfl⟩ := Option.map_eq_some_iff.mp htx
  have ht' : t0 = vi.ty := hs.tyEq x b vi.ty t0 a0 hb0 hbt hsx
  subst ht'
  simp only [hbt]
  split
  · exact quiet (e' := .stuck _) trivial rfl
  rename_i hnh
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s1 e a vi.ty ap hP hC hs.einv hfh hae (.inr hce)
  refine run_bind_cases (fun v0 s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · rw [h2] at hE; exact quiet hE.2 hE.1
  have hrun0 := h2
  rw [h2] at hE
  obtain ⟨e2, hc0, hf0, _, hcl0⟩ := hE
  have hca0 := hc0
  have hc0 := RelDom.relMeetC_conc (fc := fcP) hfh hs.covers hrun0 hc0 hP
  have hcf := Hoare.and (conform_t7 (what := "assignment to " ++ x) s2 hok hc0 hf0 hb) (conform_shape s2 hok)
  refine run_bind_cases (fun v s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · have := hcf s2 rfl; rw [h3] at this; exact quiet this.1.2 (this.1.1 ▸ e2)
  have hconf := h3
  have := hcf s2 rfl
  rw [h3] at this
  obtain ⟨⟨rfl, hbp, hfv⟩, hsh⟩ := this
  have hcp := checkPos_t7 vi.ty v s3 hok hsh (e2 ▸ hs.r.fits) s3 rfl
  refine run_bind_cases (fun u s4 h4 => ?_) (fun e4 s4 h4 => ?_)
  rotate_left
  · rw [h4] at hcp; exact quiet hcp.2 (hcp.1 ▸ e2)
  rw [h4] at hcp
  obtain ⟨rfl, hpb, hvt⟩ := hcp
  obtain ⟨hca, hht⟩ := hbp hpb
  -- the length is kept by an element update
  have keep : keepsLength x e = true → (∃ el, vi.ty = .list el) →
      ∃ vs vs', b.val = some (.list vs) ∧ v = .list vs' ∧ vs'.length = vs.length := by
    intro hk ⟨el, hel⟩
    obtain ⟨i, w, rfl⟩ := keepsLength_inv hk
    obtain ⟨b1, vs, ws, hb1, hv1, rfl, hlen⟩ := eval_update_length hrun0
    rw [hb0] at hb1; cases hb1
    rw [hel] at hconf
    obtain ⟨ws', rfl, hlen'⟩ := conform_list_length hconf
    exact ⟨vs, ws', hv1, rfl, hlen'.trans hlen⟩
  apply run_hoare (setVal_post (x := x) (o := some v) s4) _ (fun _ _ h => h.elim)
  intro _ s5 he5
  refine ⟨{ b := st.b.set x a', f := assignF fcP st.b x vi.ty e a st.f }, _, rfl, rfl,
    (by
      rw [he5]
      show RelDom.FHolds cx.prog (assignF fcP st.b x vi.ty e a st.f) _
      unfold assignF
      refine RelDom.fholds_append ?_ ?_
      rotate_left
      · -- the facts over the fields `x = T(from x, …)` copies unchanged (finding #1343)
        split
        · exact RelDom.fholds_partKeep hs.covers (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
            (copied_path hrun0 ⟨_, _, hconf⟩ (by rw [lookup_updateEnv, e2, hb0]; simp))
            (fun g hg => (Core.copied_field_views hrun0 ⟨_, _, hconf⟩
              (by rw [lookup_updateEnv, e2, hb0]; simp) g hg).2) hfh
        · exact RelDom.fholds_nil
      unfold assignF0
      by_cases hg : (fcP.rel && RelDom.growOf x e && vi.ty.isList) = true
      · -- `x = append(x, w)` of a list: the facts over `count(x)` shifted (finding #756)
        rw [if_pos hg]
        simp only [Bool.and_eq_true] at hg
        obtain ⟨⟨_, hgo⟩, hlt⟩ := hg
        obtain ⟨w, rfl⟩ := growOf_inv hgo
        obtain ⟨el, hel⟩ : ∃ el, vi.ty = .list el := by
          revert hlt; cases vi.ty <;> simp [Ty.isList]
        obtain ⟨b1, vs, ws, hb1, hv1, rfl, hlen⟩ := eval_append_length hrun0
        rw [hb0] at hb1; cases hb1
        rw [hel] at hconf
        obtain ⟨ws', rfl, hlen'⟩ := conform_list_length hconf
        exact RelDom.fholds_grow (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
          (by rw [hb0]; simp [hv1]) (by rw [lookup_updateEnv, e2, hb0]; simp) (hlen'.trans hlen) hfh
      · rw [if_neg hg]
        by_cases hk : (fcP.rel && keepsLength x e && vi.ty.isList) = true
        · -- `x = update(x, i, w)` of a list: the facts over `count(x)` kept
          rw [if_pos hk]
          simp only [Bool.and_eq_true] at hk
          obtain ⟨⟨_, hko⟩, hlt⟩ := hk
          obtain ⟨el, hel⟩ : ∃ el, vi.ty = .list el := by
            revert hlt; cases vi.ty <;> simp [Ty.isList]
          obtain ⟨vs, vs', hv1, rfl, hlen⟩ := keep hko ⟨el, hel⟩
          exact RelDom.fholds_sameLen (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
            (by rw [hb0]; simp [hv1]) (by rw [lookup_updateEnv, e2, hb0]; simp) hlen hfh
        rw [if_neg hk]
        split
        · -- `x = x ± c` of a number: the facts over `x` shifted (finding #777)
          rename_i c hsh
          split
          · rename_i hn
            simp only [Bool.and_eq_true] at hn
            exact RelDom.fholds_shift hs.covers (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
              (by rw [lookup_updateEnv, e2, hb0]; simp) hrun0 hca0 hn.2
              (fun m hm => RelDom.conform_num_in hconf hm) hsh hfh
          · exact bindFacts_sound (cx := cx) hs.covers (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
              (by rw [lookup_updateEnv, e2, hb0]; simp) hrun0 hconf hca0 (fun m hm => RelDom.conform_num_in hconf hm) hfh hP
        · split
          · -- `x = x ± e'` of a bounded increment: the facts over `x` shifted by its interval (#1332)
            rename_i e' neg hinc
            split
            · rename_i hcond
              simp only [Bool.and_eq_true] at hcond
              exact RelDom.fholds_shiftI hP hs.covers (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
                (by rw [lookup_updateEnv, e2, hb0]; simp) hrun0 hca0 hcond.1.2
                (fun m hm => RelDom.conform_num_in hconf hm) hinc hcond.2 hfh
            · exact bindFacts_sound (cx := cx) hs.covers (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
                (by rw [lookup_updateEnv, e2, hb0]; simp) hrun0 hconf hca0 (fun m hm => RelDom.conform_num_in hconf hm) hfh hP
          · exact bindFacts_sound (cx := cx) hs.covers (fun y hy => by rw [lookup_updateEnv, e2]; simp [hy])
              (by rw [lookup_updateEnv, e2, hb0]; simp) hrun0 hconf hca0 (fun m hm => RelDom.conform_num_in hconf hm) hfh hP),
    ⟨?_, hnd', hext, ?_⟩⟩
  · rw [he5, e2]
    refine hs.set hl hpl hb0 hca hfv hht (e2 ▸ hvt) ?_ ?_ (conform_cloTy hcl0 hconf)
    · intro y vi0 hy
      subst hΓ'
      split
      · rw [lookup_modify]
        by_cases hyx : y = x
        · subst hyx; rw [if_pos rfl, hy]; exact ⟨_, rfl, rfl⟩
        · rw [if_neg hyx, hy]; exact ⟨_, rfl, rfl⟩
      · unfold killPositions; rw [lookup_markDead, lookup_modify]
        by_cases hyx : y = x
        · subst hyx; rw [if_pos rfl, hy]; simp only [Option.map_some]; split <;> exact ⟨_, rfl, rfl⟩
        · rw [if_neg hyx, hy]; simp only [Option.map_some]; split <;> exact ⟨_, rfl, rfl⟩
    · intro y vi' hy
      subst hΓ'
      have hM : ∀ {vi1}, (Γ.modify x fun vi => { vi with dead := false }).lookup y = some vi1 →
          ∃ vi0, Γ.lookup y = some vi0 ∧ vi1.ty = vi0.ty ∧ vi1.role = vi0.role ∧
            (y ≠ x → vi1 = vi0) := by
        intro vi1 h1
        rw [lookup_modify] at h1
        by_cases hyx : y = x
        · rw [if_pos hyx] at h1
          obtain ⟨vi0, h0, rfl⟩ := Option.map_eq_some_iff.mp h1
          exact ⟨vi0, h0, rfl, rfl, fun h => absurd hyx h⟩
        · rw [if_neg hyx] at h1; exact ⟨vi1, h1, rfl, rfl, fun _ => rfl⟩
      split at hy
      · rename_i hk
        obtain ⟨vi0, h0, hvi.ty, hr0, he0⟩ := hM hy
        refine ⟨vi0, h0, hvi.ty, hr0, fun hd hyx => by rw [← he0 hyx]; exact hd, fun _ _ hpx => ?_⟩
        obtain ⟨vl, el, hxl, hel⟩ := hs.r.posList y vi0 x h0 hpx
        rw [hl] at hxl; cases hxl
        exact keep hk ⟨el, hel⟩
      · rename_i hk
        unfold killPositions at hy
        rw [lookup_markDead] at hy
        obtain ⟨vi1, h1, rfl⟩ := Option.map_eq_some_iff.mp hy
        obtain ⟨vi0, h0, hvi.ty, hr0, he0⟩ := hM h1
        refine ⟨vi0, h0, by split <;> exact hvi.ty, by split <;> exact hr0, fun hd hyx => ?_, fun hd hyx hpx => ?_⟩
        · split at hd
          · cases hd
          · rw [← he0 hyx]; exact hd
        · exfalso
          obtain ⟨vk, hk', hdk⟩ := killPositions_dead (xs := [x]) h1 (by rw [he0 hyx]; exact hpx) (.head _)
          unfold killPositions at hk'
          rw [lookup_markDead, h1] at hk'
          cases hk'
          split at hd
          · cases hd
          · rename_i hc; simp_all
  · rw [he5]
    exact aligned_same (by simp [AState.set]) (AState.shape_set st.b x a') (by
      rw [updateEnv_fst, e2])

/-- A point reached inside a scope, seen after the scope ends. -/
theorem atPoint_pop {st stb st' : AState} {Γ Γb Γ' : Env} {env0 envb env' : List (String × Binding)}
    {b b' : List Stmt} (h0 : SInv pg st Γ env0) (hbase : Aligned st env0 stb envb) (hΓb : Ext (Kof b') Γ Γb)
    (hK : KSub b (Kof b')) (ha : AtPoint pg stb Γb envb b st' Γ' env') :
    AtPoint pg st Γ env0 b' (kept st st') (restrict Γ Γ') (kept env0 env') := by
  obtain ⟨hs', hnd', hext, hal⟩ := ha
  have hal' := hbase.trans hal
  have hext' : Ext (Kof b') Γ Γ' := hΓb.trans (Ext.mono hK hext)
  have hle := hal'.2.2.2.1
  have hnames := hal'.2.2.2.2
  refine ⟨SInv.pop h0 hs' hal' hext' hnd', ?_, ⟨[], _, rfl, ext_restrict hext'⟩, ?_⟩
  · exact hnd'.drop _
  · refine aligned_same ?_ ?_ ?_
    · exact kept_length hal'.1
    · exact hal'.2.1
    · exact hnames

/-- **Leaving a scope keeps the runtime invariant.** -/
theorem RInv.pop {Γ Γ' : Env} {env env' : List (String × Binding)} {K : Kills}
    (h0 : RInv pg Γ env) (h : RInv pg Γ' env') (hnames : (kept env env').map Prod.fst = env.map Prod.fst)
    (hext : Ext K Γ Γ') (hnd' : NDE Γ') : RInv pg (restrict Γ Γ') (kept env env') := by
  have hnd : ND env' := h.nd
  have hm : All2 (RV K) Γ (restrict Γ Γ') := ext_restrict hext
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := hm.rv_names
  have L1 : ∀ {x b}, (kept env env').lookup x = some b → env'.lookup x = some b := fun hb => by
    have := lookup_of_suffix (pre := pushed env env') (by rw [pushed_kept]; exact hnd) hb
    rwa [pushed_kept] at this
  have L5 : ∀ {x vi}, (restrict Γ Γ').lookup x = some vi → Γ'.lookup x = some vi := fun hb => by
    have := lookup_of_suffix (pre := pushed Γ Γ') (by
      unfold NDE at hnd'; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd') hb
    rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this
  have LΓ : ∀ {x}, ((restrict Γ Γ').lookup x).isSome → (Γ.lookup x).isSome := fun hx =>
    isSome_iff_mem.mpr (hmn ▸ isSome_iff_mem.mp hx)
  refine ⟨?fits, ?nd, ?hasTy, ?plain, ?valty, ?posok, ?posList, ?posOwn, ?inEnv, ?clo⟩
  · intro p hp v hv; exact h.fits p (List.mem_of_mem_drop hp) v hv
  · exact hnd.drop _
  · intro x b t v hb ht hv hok; exact h.hasTy x b t v (L1 hb) ht hv hok
  · intro x vi b hl hr hb; exact h.plain x vi b (L5 hl) hr (L1 hb)
  · intro x vi b w hl hd hb hw
    refine ValTy.move (h.posok x vi (L5 hl)) (fun xs hxs c hc => ?_) (h.valty x vi b w (L5 hl) hd (L1 hb) hw)
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl, el, hxl, _⟩ := h0.posList x vi0 xs hl0 (by rw [← ht1]; exact hxs)
    have hxs0 : (Γ.lookup xs).isSome := by rw [hxl]; rfl
    have hxe : xs ∈ (kept env env').map Prod.fst := hnames ▸ isSome_iff_mem.mp (h0.inEnv xs hxs0)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxe)
    rw [L1 hc'] at hc; cases hc; exact hc'
  · intro x vi hl; exact h.posok x vi (L5 hl)
  · intro x vi xs hl hxs
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl, el, hxl, hel⟩ := h0.posList x vi0 xs hl0 (by rw [← ht1]; exact hxs)
    obtain ⟨vl', hl', _, ht', _⟩ := hm.rv_lookup hxl
    exact ⟨vl', el, hl', by rw [ht', hel]⟩
  · exact h0.posOwn.back fun y vi' hl => by
      obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
      obtain ⟨vi1, hl1, _, ht1, hr1, _⟩ := hm.rv_lookup hl0
      rw [hl] at hl1; cases hl1
      exact ⟨vi0, hl0, ht1, hr1⟩
  · intro x hx
    exact isSome_iff_mem.mpr (hnames ▸ isSome_iff_mem.mp (h0.inEnv x (LΓ hx)))
  · intro x vi b w hl hb hw; exact h.clo x vi b w (L5 hl) (L1 hb) hw

/-- A point reached in a block started at `(stb, Γb, envb)`, which itself
extends `(st, Γ, env0)`, is a point of the enclosing statement. -/
theorem AtPoint.rebase {st stb st' : AState} {Γ Γb Γ' : Env} {env0 envb env' : List (String × Binding)}
    {b b' : List Stmt} (hbase : Aligned st env0 stb envb) (hΓb : Ext (Kof b') Γ Γb) (hK : KSub b (Kof b'))
    (ha : AtPoint pg stb Γb envb b st' Γ' env') : AtPoint pg st Γ env0 b' st' Γ' env' :=
  ⟨ha.1, ha.2.1, hΓb.trans (Ext.mono hK ha.2.2.1), hbase.trans ha.2.2.2⟩

/-- The facts of a state a block left through its scope's pop hold of the frame once the scope is
left (finding #1332): the frame binds the enclosing state's variables as it did inside. -/
theorem fholds_scope_pop {st stb : AFState} {Γ Γb : Env} {env0 envb : List (String × Binding)} {b : List Stmt}
    {s1 : St} {st' : AFState} {Γ' : Env}
    (h0 : SInv pg st.b Γ env0) (hbase : Aligned st.b env0 stb.b envb)
    (ha : AtPoint pg stb.b Γb envb b st'.b Γ' s1.env) (hfx : RelDom.FHolds pg st'.f s1.env) :
    RelDom.FHolds pg (RelDom.popFacts st'.f st'.b st.b) (kept env0 s1.env) := by
  have e0 := hbase.2.2.2.1
  have n0 := hbase.2.2.2.2
  refine RelDom.fholds_popFacts (fun z hz => ?_) hfx
  have hzs : z ∈ env0.map Prod.fst := by
    obtain ⟨⟨z', t⟩, hm, rfl⟩ := List.mem_map.mp hz
    have h1 : (st.b.lookup z').isSome := List.lookup_isSome_of_mem' hm
    exact isSome_iff_mem.mp (h0.r.inEnv z' (h0.stΓ z' h1))
  have hk := kept_names_trans e0 ha.2.2.2.2.2.2.1 n0 ha.2.2.2.2.2.2.2
  have hk' : z ∈ (kept env0 s1.env).map Prod.fst := by rw [hk]; exact hzs
  exact RelDom.lookup_drop_nd _ _ ha.1.r.nd z hk'

/-- **Completions through a scope.** What a block run in a scope guarantees,
seen by the statement around it once the scope's bindings are dropped; the
statement's own flows and `Check` environment are given by `hfall`, `hn`,
`hx`. -/
theorem spost_scopeK {fc : PCx} {st stb : AFState} {Γ Γb : Env} {env0 envb : List (String × Binding)}
    {b b' : List Stmt} {fl fl' : Flow} {r r' : Option Env} {q : Except Signal Unit} {s1 : St}
    (h0 : SInv pg st.b Γ env0) (hbase : Aligned st.b env0 stb.b envb) (hΓb : Ext (Kof b') Γ Γb)
    (hK : KSub b (Kof b'))
    (hfall : ∀ (st' : AFState) Γ', fl.fall = some st' → r = some Γ' → RelDom.FHolds pg st'.f s1.env →
      RelDom.FHolds pg (RelDom.popFacts st'.f st'.b st.b) (kept env0 s1.env) →
      AtPoint pg stb.b Γb envb b st'.b Γ' s1.env →
      AtPoint pg st.b Γ env0 b' (kept st.b st'.b) (restrict Γ Γ') (kept env0 s1.env) →
      ∃ st'' Γ'', fl'.fall = some st'' ∧ r' = some Γ'' ∧ RelDom.FHolds pg st''.f (kept env0 s1.env) ∧
        AtPoint pg st.b Γ env0 b' st''.b Γ'' (kept env0 s1.env))
    (hn : ∀ st' ∈ fl.next, ∃ st'' ∈ fl'.next, st''.b = kept st.b st'.b ∧
      ∀ g ∈ st''.f, g ∈ RelDom.popFacts st'.f st'.b st.b)
    (hx : ∀ st' ∈ fl.exits, ∃ st'' ∈ fl'.exits, st''.b = kept st.b st'.b ∧
      ∀ g ∈ st''.f, g ∈ RelDom.popFacts st'.f st'.b st.b)
    (h : SPost pg fc stb Γb envb b fl r (q, s1)) :
    SPost pg fc st Γ env0 b' fl' r' (q, { s1 with env := kept env0 s1.env }) := by
  have pop := fun {st' Γ'} (ha : AtPoint pg stb.b Γb envb b st' Γ' s1.env) =>
    atPoint_pop h0 hbase hΓb hK ha
  have e0 := hbase.2.2.2.1
  have n0 := hbase.2.2.2.2
  have hpopF : ∀ {st' : AFState} {Γ'}, AtPoint pg stb.b Γb envb b st'.b Γ' s1.env →
      RelDom.FHolds pg st'.f s1.env → RelDom.FHolds pg (RelDom.popFacts st'.f st'.b st.b) (kept env0 s1.env) :=
    fun ha hfx => fholds_scope_pop h0 hbase ha hfx
  cases q with
  | ok u =>
      obtain ⟨st', Γ', hf, hr, hfx, ha⟩ := h
      exact hfall st' Γ' hf hr hfx (hpopF ha hfx) ha (pop ha)
  | error e =>
      cases e with
      | next =>
          obtain ⟨st', hm, Γ', hfx, ha⟩ := h
          obtain ⟨st'', hm'', hb, hsub⟩ := hn _ hm
          exact ⟨st'', hm'', _, fun ρ hρ g hg => hpopF ha hfx ρ hρ g (hsub g hg), hb ▸ pop ha⟩
      | exit =>
          obtain ⟨st', hm, Γ', hfx, ha⟩ := h
          obtain ⟨st'', hm'', hb, hsub⟩ := hx _ hm
          exact ⟨st'', hm'', _, fun ρ hρ g hg => hpopF ha hfx ρ hρ g (hsub g hg), hb ▸ pop ha⟩
      | ret v =>
          obtain ⟨st', Γ', envr, pre, a, a', t, ha, he, hle, hk, rest⟩ := h
          have hle' := Nat.le_trans e0 hle
          refine ⟨st', Γ', envr, pre ++ pushed env0 s1.env, a, a', t, ha.rebase hbase hΓb hK, ?_, ?_, ?_, rest⟩
          · show envr = (pre ++ pushed env0 s1.env) ++ kept env0 s1.env
            rw [List.append_assoc, pushed_kept]; exact he
          · show env0.length ≤ (kept env0 s1.env).length
            rw [kept_length hle']; exact Nat.le_refl _
          · show (kept env0 (kept env0 s1.env)).map Prod.fst = _
            unfold kept; rw [List.length_drop]
            simp only [show s1.env.length - (s1.env.length - env0.length) - env0.length = 0 by omega,
              List.drop_zero]
            exact kept_names_trans e0 hle n0 hk
      | fatal | stuck _ | fuel => trivial
      | panic _ =>
          obtain ⟨hn', Γ', hr, hnd', hext, hle, hk⟩ := h
          have hle' := Nat.le_trans e0 hle
          have hk' := kept_names_trans e0 hle n0 hk
          have hext' : Ext (Kof b').pan Γ Γ' := hΓb.toPan.trans (Ext.monoP hK hext)
          refine ⟨hn', restrict Γ Γ', RInv.pop h0.r hr hk' hext' hnd', hnd'.drop _,
            ⟨[], _, rfl, ext_restrict hext'⟩, ?_, ?_⟩
          · show env0.length ≤ (kept env0 s1.env).length
            rw [kept_length hle']; exact Nat.le_refl _
          · show (kept env0 (kept env0 s1.env)).map Prod.fst = _
            unfold kept; rw [List.length_drop]
            simp only [show s1.env.length - (s1.env.length - env0.length) - env0.length = 0 by omega,
              List.drop_zero]
            exact hk'

/-- `spost_scopeK` for a flow whose `next` and `exit` states are the inner ones with their facts
dropped (`with`, `try`, `take`, `release`: `Flow.outer`). -/
theorem spost_scope {fc : PCx} {st stb : AFState} {Γ Γb : Env} {env0 envb : List (String × Binding)}
    {b b' : List Stmt} {fl fl' : Flow} {r r' : Option Env} {q : Except Signal Unit} {s1 : St}
    (h0 : SInv pg st.b Γ env0) (hbase : Aligned st.b env0 stb.b envb) (hΓb : Ext (Kof b') Γ Γb)
    (hK : KSub b (Kof b'))
    (hfall : ∀ (st' : AFState) Γ', fl.fall = some st' → r = some Γ' →
      AtPoint pg st.b Γ env0 b' (kept st.b st'.b) (restrict Γ Γ') (kept env0 s1.env) →
      ∃ st'' Γ'', fl'.fall = some st'' ∧ r' = some Γ'' ∧ RelDom.FHolds pg st''.f (kept env0 s1.env) ∧
        AtPoint pg st.b Γ env0 b' st''.b Γ'' (kept env0 s1.env))
    (hn : ∀ st' ∈ fl.next, AFState.ofB (kept st.b st'.b) ∈ fl'.next)
    (hx : ∀ st' ∈ fl.exits, AFState.ofB (kept st.b st'.b) ∈ fl'.exits)
    (h : SPost pg fc stb Γb envb b fl r (q, s1)) :
    SPost pg fc st Γ env0 b' fl' r' (q, { s1 with env := kept env0 s1.env }) :=
  spost_scopeK h0 hbase hΓb hK (fun st' Γ' hf hr _ _ _ hpt => hfall st' Γ' hf hr hpt)
    (fun st' hm => ⟨_, hn st' hm, rfl, fun g hg => nomatch hg⟩)
    (fun st' hm => ⟨_, hx st' hm, rfl, fun g hg => nomatch hg⟩) h

/-! ## Joins of states and environments -/

/-- Another abstract state of the same names and types, covering the frame. -/
theorem SInv.reshape' {st st' : AState} {Γ : Env} {env : List (String × Binding)} (h : SInv pg st Γ env)
    (hs : AState.shape st' = AState.shape st) (hc : Covers st' env) : SInv pg st' Γ env := by
  have L : ∀ {x t a}, st'.lookup x = some (t, a) → ∃ a0, st.lookup x = some (t, a0) :=
    fun ha => AState.lookup_shape hs ha
  refine ⟨h.r, hc, fun x vi t a hl hd ha => ?_, fun x t a ha => ?_, fun x b t t' a hb ht ha => ?_,
    fun x hx => ?_⟩
  · obtain ⟨a0, h0⟩ := L ha; exact h.agree x vi t a0 hl hd h0
  · obtain ⟨a0, h0⟩ := L ha; exact h.stPos x t a0 h0
  · obtain ⟨a0, h0⟩ := L ha; exact h.tyEq x b t t' a0 hb ht h0
  · obtain ⟨⟨t, a⟩, ha⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨a0, h0⟩ := L ha
    exact h.stΓ x (by rw [h0]; rfl)

theorem SInv.join_left {a b : AState} {Γ : Env} {env : List (String × Binding)} (h : SInv pg a Γ env)
    (hs : AState.shape a = AState.shape b) : SInv pg (a.join b) Γ env :=
  h.reshape' (AState.shape_join hs) (h.covers.join_left hs)

theorem SInv.join_right {a b : AState} {Γ : Env} {env : List (String × Binding)} (h : SInv pg b Γ env)
    (hs : AState.shape a = AState.shape b) : SInv pg (a.join b) Γ env :=
  h.reshape' ((AState.shape_join hs).trans hs) (h.covers.join_right hs)

/-- A `Check` environment with the same bindings, at least as dead. -/
def Weaker (Γ Γ' : Env) : Prop :=
  (∀ y vi', Γ'.lookup y = some vi' → ∃ vi, Γ.lookup y = some vi ∧ vi'.ty = vi.ty ∧ vi'.role = vi.role ∧
    (vi'.dead = false → vi.dead = false)) ∧
  (∀ y vi, Γ.lookup y = some vi → ∃ vi', Γ'.lookup y = some vi' ∧ vi'.ty = vi.ty)

theorem SInv.weaken {st : AState} {Γ Γ' : Env} {env : List (String × Binding)} (h : SInv pg st Γ env)
    (hw : Weaker Γ Γ') : SInv pg st Γ' env := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨⟨h.r.fits, h.r.nd, h.r.hasTy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h.covers, ?_, h.stPos, h.tyEq, ?_⟩
  · intro x vi' b hl hr hb
    obtain ⟨vi, hl0, ht, hro, _⟩ := h1 x vi' hl
    rw [ht]; exact h.r.plain x vi b hl0 (by first | exact (VarInfo.typedB_congr hro ht).trans hr | exact (VarInfo.typedB_congr hro ht).symm.trans hr) hb
  · intro x vi' b w hl hd hb hw
    obtain ⟨vi, hl0, ht, _, hdd⟩ := h1 x vi' hl
    rw [ht]; exact h.r.valty x vi b w hl0 (hdd hd) hb hw
  · intro x vi' hl
    obtain ⟨vi, hl0, ht, _⟩ := h1 x vi' hl
    rw [ht]; exact h.r.posok x vi hl0
  · intro x vi' xs hl hxs
    obtain ⟨vi, hl0, ht, _⟩ := h1 x vi' hl
    obtain ⟨vl, el, hxl, hel⟩ := h.r.posList x vi xs hl0 (ht ▸ hxs)
    obtain ⟨vl', hl', ht'⟩ := h2 xs vl hxl
    exact ⟨vl', el, hl', by rw [ht', hel]⟩
  · exact h.r.posOwn.back fun y vi' hl => by
      obtain ⟨vi, hl0, ht, hro, _⟩ := h1 y vi' hl; exact ⟨vi, hl0, ht, hro⟩
  · intro x hx
    obtain ⟨vi', hl⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨vi, hl0, _⟩ := h1 x vi' hl
    exact h.r.inEnv x (by rw [hl0]; rfl)
  · intro x vi' b w hl hb hw
    obtain ⟨vi, hl0, ht, _⟩ := h1 x vi' hl
    rw [ht]; exact h.r.clo x vi b w hl0 hb hw
  · intro x vi' t a hl hd ha
    obtain ⟨vi, hl0, ht, _, hdd⟩ := h1 x vi' hl
    rw [ht]; exact h.agree x vi t a hl0 (hdd hd) ha
  · intro x hx
    obtain ⟨vi, hl⟩ := Option.isSome_iff_exists.mp (h.stΓ x hx)
    obtain ⟨vi', hl', _⟩ := h2 x vi hl
    rw [hl']; rfl

/-- The positional relation `join` gives between one side and the result. -/
def JRel (p q : String × VarInfo) : Prop :=
  q.1 = p.1 ∧ q.2.ty = p.2.ty ∧ q.2.role = p.2.role ∧ (q.2.dead = false → p.2.dead = false)

theorem weaker_of_jrel : ∀ {Γ Γ' : Env}, All2 JRel Γ Γ' → Weaker Γ Γ'
  | _, _, .nil => ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | (y, a) :: Γ, (y', a') :: Γ', .cons ⟨hn, ht, hr, hd⟩ rs => by
      have hn : y' = y := hn
      subst y'
      obtain ⟨w1, w2⟩ := weaker_of_jrel rs
      refine ⟨fun x vi' hl => ?_, fun x vi hl => ?_⟩
      · by_cases hxy : x = y
        · subst hxy; simp at hl; subst hl; exact ⟨a, by simp, ht, hr, hd⟩
        · rw [lookup_cons_ne hxy] at hl ⊢; exact w1 x vi' hl
      · by_cases hxy : x = y
        · subst hxy; simp at hl; subst hl; exact ⟨a', by simp, ht⟩
        · rw [lookup_cons_ne hxy] at hl ⊢; exact w2 x vi hl

/-- `join` keeps each side's bindings, at least as dead. -/
theorem join_zip_jrel {K : Kills} : ∀ {Γ a b j : Env}, All2 (RV K) Γ a → All2 (RV K) Γ b →
    (a.zip b).mapM (fun ((x, va), (_, vb)) => match va.role with
      | .withOwner | .moveOwner =>
          if va.dead == vb.dead then pure (x, va)
          else fail s!"{x} is released or moved on one path only"
      | _ => pure (x, { va with dead := va.dead || vb.dead })) = .ok j →
    All2 JRel a j ∧ All2 JRel b j
  | _, _, _, j, .nil, .nil, h => by
      simp only [List.zip_nil_left, List.mapM_nil, except_pure_eq_ok] at h; subst h; exact ⟨.nil, .nil⟩
  | _, _, _, j, .cons (a := g) (b := pa) ra rsa, .cons (b := pb) rb rsb, h => by
      obtain ⟨x, va⟩ := pa
      obtain ⟨y, vb⟩ := pb
      simp only [List.zip_cons_cons, List.mapM_cons, except_bind_eq_ok, except_pure_eq_ok] at h
      obtain ⟨q, hq, js, hjs, rfl⟩ := h
      obtain ⟨r1, r2⟩ := join_zip_jrel rsa rsb hjs
      obtain ⟨na, ta, roa, _⟩ := ra
      obtain ⟨nb, tb, rob, _⟩ := rb
      simp only at na ta roa nb tb rob
      have hxy : y = x := nb.trans na.symm
      subst hxy
      split at hq
      rotate_left 2
      · simp only [except_pure_eq_ok] at hq
        subst hq
        refine ⟨.cons ⟨rfl, rfl, rfl, fun h => ?_⟩ r1, .cons ⟨rfl, ta.trans tb.symm, roa.trans rob.symm, fun h => ?_⟩ r2⟩
        · simp only [Bool.or_eq_false_iff] at h; exact h.1
        · simp only [Bool.or_eq_false_iff] at h; exact h.2
      all_goals
        split at hq
        · rename_i hd
          simp only [except_pure_eq_ok] at hq
          subst hq
          refine ⟨.cons ⟨rfl, rfl, rfl, fun h => h⟩ r1,
            .cons ⟨rfl, ta.trans tb.symm, roa.trans rob.symm, fun h => ?_⟩ r2⟩
          have := beq_iff_eq.mp hd; rw [← this]; exact h
        · simp at hq

end stmts

end Core
