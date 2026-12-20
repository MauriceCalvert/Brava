/-
Featherweight Brava — every value fits `MAX_LENGTH` (R-07-COLL-6), on every
run (towards T7).

`Eval` raises `AllocationFailure` at every insertion site past `MAX_LENGTH`
and at a literal that does not fit. So, if the gateways return values that
fit (`OracleFits`), every value a run computes, binds or carries in a signal
fits. This discharges `RunFits`, which the analysis relies on wherever it
bounds a length by `MAX_LENGTH` (R-00-VERIFY-5).
-/
import Featherweight.ExprSound
import Featherweight.Hoare

namespace Core

open Core.Proof

/-! ## Primitive operations -/

theorem insertSorted_mem {v : Val} : ∀ {xs ys : List Val}, insertSorted v xs = some ys →
    ∀ w ∈ ys, w = v ∨ w ∈ xs
  | [], ys, h, w, hw => by
      simp only [insertSorted, Option.some.injEq] at h
      subst h; simp at hw; exact .inl hw
  | x :: xs, ys, h, w, hw => by
      simp only [insertSorted] at h
      split at h
      · cases h
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact .inl rfl
        · exact .inr (List.mem_cons.mpr hw)
      · cases h; exact .inr hw
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨zs, hz, rfl⟩ := h
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact .inr (List.mem_cons_self ..)
        · rcases insertSorted_mem hz w hw with h | h
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
      · cases h

theorem insertEntry_mem {k v : Val} : ∀ {es fs : List (Val × Val)}, insertEntry k v es = some fs →
    ∀ e ∈ fs, e = (k, v) ∨ e ∈ es
  | [], fs, h, e, he => by
      simp only [insertEntry, Option.some.injEq] at h
      subst h; simp at he; exact .inl he
  | (k', v') :: es, fs, h, e, he => by
      simp only [insertEntry] at h
      split at h
      · cases h
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact .inl rfl
        · exact .inr (List.mem_cons.mpr he)
      · cases h
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem _ he)
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨gs, hg, rfl⟩ := h
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact .inr (List.mem_cons_self ..)
        · rcases insertEntry_mem hg e he with h | h
          · exact .inl h
          · exact .inr (List.mem_cons_of_mem _ h)
      · cases h

theorem fits_maxLength_of_grown {n : Nat} {v w : Val} {s s' : St}
    (h : (ExceptT.run (grown n v)).run s = (.ok w, s')) : n ≤ MAX_LENGTH ∧ w = v := by
  unfold grown at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem Fits.list_inv {xs : List Val} (h : Fits (.list xs)) : xs.length ≤ MAX_LENGTH ∧ ∀ w ∈ xs, Fits w := by
  cases h; exact ⟨‹_›, ‹_›⟩
theorem Fits.set_inv {xs : List Val} (h : Fits (.set xs)) : xs.length ≤ MAX_LENGTH ∧ ∀ w ∈ xs, Fits w := by
  cases h; exact ⟨‹_›, ‹_›⟩
theorem Fits.map_inv {es : List (Val × Val)} (h : Fits (.map es)) :
    es.length ≤ MAX_LENGTH ∧ (∀ kv ∈ es, Fits kv.1) ∧ ∀ kv ∈ es, Fits kv.2 := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

/-- The map release/move step (`removeEntry`): the removed value is one of the entries' values,
and the remaining entries are one fewer, each an entry of the map. -/
theorem removeEntry_spec {k w : Val} : ∀ {es rest : List (Val × Val)}, removeEntry k es = some (w, rest) →
    (∃ kv ∈ es, kv.2 = w) ∧ rest.length + 1 = es.length ∧ ∀ kv ∈ rest, kv ∈ es
  | [], _, h => by simp [removeEntry] at h
  | (k', v') :: es, rest, h => by
      unfold removeEntry at h
      split at h
      · cases h; exact ⟨⟨_, List.mem_cons_self .., rfl⟩, rfl, fun kv hkv => List.mem_cons_of_mem _ hkv⟩
      · cases hr : removeEntry k es with
        | none => rw [hr] at h; cases h
        | some p =>
            obtain ⟨w', r'⟩ := p
            rw [hr] at h; cases h
            obtain ⟨⟨kv, hkv, e⟩, hl, hm⟩ := removeEntry_spec hr
            refine ⟨⟨kv, List.mem_cons_of_mem _ hkv, e⟩, by simp [hl], fun kv' hkv' => ?_⟩
            rcases List.mem_cons.mp hkv' with rfl | h'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (hm _ h')
      · cases h

theorem removeEntry_fits {k w : Val} {es rest : List (Val × Val)} (hm : Fits (.map es))
    (h : removeEntry k es = some (w, rest)) : Fits w ∧ Fits (.map rest) := by
  obtain ⟨hl, hk, hv⟩ := hm.map_inv
  obtain ⟨⟨kv, hkv, e⟩, hl', hsub⟩ := removeEntry_spec h
  exact ⟨e ▸ hv kv hkv, .map _ (by omega) (fun kv h => hk kv (hsub kv h)) (fun kv h => hv kv (hsub kv h))⟩

/-- The put over a present key (`replaceEntry`): as many entries, each an entry of the map or the
new entry. -/
theorem replaceEntry_spec {k v : Val} : ∀ {es : List (Val × Val)},
    (replaceEntry k v es).length = es.length ∧ ∀ e ∈ replaceEntry k v es, e ∈ es ∨ e = (k, v)
  | [] => by simp [replaceEntry]
  | (k', v') :: es => by
      unfold replaceEntry
      split
      · refine ⟨rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact .inr rfl
        · exact .inl (List.mem_cons_of_mem _ he)
      · obtain ⟨hl, hm⟩ := replaceEntry_spec (k := k) (v := v) (es := es)
        refine ⟨by simp [hl], fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact .inl (List.mem_cons_self ..)
        · rcases hm e he with h | rfl
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr rfl
      · exact ⟨rfl, fun e he => .inl he⟩

theorem replaceEntry_fits {k v : Val} {es : List (Val × Val)} (hm : Fits (.map es)) (hk : Fits k) (hv : Fits v) :
    Fits (.map (replaceEntry k v es)) := by
  obtain ⟨hl, hks, hvs⟩ := hm.map_inv
  obtain ⟨hl', hmem⟩ := replaceEntry_spec (k := k) (v := v) (es := es)
  refine .map _ (by omega) (fun e he => ?_) (fun e he => ?_)
  · rcases hmem e he with h | rfl
    · exact hks e h
    · exact hk
  · rcases hmem e he with h | rfl
    · exact hvs e h
    · exact hv

/-- Every primitive yields a value that fits, from arguments that fit. -/
theorem evalPrim_fits {op : Prim} {vs : List Val} {v : Val} {s s' : St} (hv : ∀ w ∈ vs, Fits w)
    (h : (ExceptT.run (evalPrim op vs)).run s = (.ok v, s')) : Fits v := by
  unfold evalPrim at h
  split at h
  all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult] at h)
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
  all_goals (try (cases h; (try split) <;> first
    | exact Fits.int _ | exact Fits.dec _ _ | exact Fits.flt _ _ | exact Fits.bool _
    | exact Fits.lit _ _ | exact Fits.none | exact Fits.some _ (.int _)
    | exact Fits.some _ (hv _ (List.mem_singleton_self _)) | done))
  all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
  -- a slice's bounds: `true`, or `IndexOutOfRange`
  all_goals (try (split at h <;> simp only [run_pure, run_throw, raise] at h <;> cases h <;> exact Fits.bool _))
  -- a float quotient: two formats (stuck), a zero divisor, or a float
  all_goals (try (split at h <;> simp only [run_pure, run_throw] at h <;> cases h <;> exact Fits.flt _ _))
  · -- rounded decimal quotient: a zero divisor, or a decimal
    split at h
    · simp only [run_throw] at h; cases h
    · simp only [run_pure] at h; cases h; exact Fits.dec _ _
  · -- concat of lists
    rename_i a b
    obtain ⟨hn, rfl⟩ := fits_maxLength_of_grown h
    have ha := (hv (.list a) (by simp)).list_inv
    have hb := (hv (.list b) (by simp)).list_inv
    exact .list _ hn fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact ha.2 w hw
      · exact hb.2 w hw
  · -- index
    cases h
    rename_i xs _ _ heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at heq
    obtain ⟨k, -, hk⟩ := heq
    exact (hv (.list xs) (by simp)).list_inv.2 _ (List.mem_of_getElem? hk)
  · -- element update
    cases h
    rename_i xs i v0 _ k _
    have hx := (hv (.list xs) (by simp)).list_inv
    have hv0 := hv v0 (by simp)
    exact .list _ (by simpa using hx.1) fun w hw =>
      (List.mem_or_eq_of_mem_set hw).elim (hx.2 w) (fun e => e ▸ hv0)
  · -- append
    rename_i xs v0
    obtain ⟨hn, rfl⟩ := fits_maxLength_of_grown h
    have hx := (hv (.list xs) (by simp)).list_inv
    have hv0 := hv v0 (by simp)
    exact .list _ (by simpa using hn) fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hx.2 w hw
      · simp at hw; exact hw ▸ hv0
  · cases h; rename_i xs _ heq
    exact (hv (.list xs) (by simp)).list_inv.2 _ (List.mem_of_mem_head? (Option.mem_def.mpr heq))
  · cases h; rename_i xs _ heq
    exact (hv (.list xs) (by simp)).list_inv.2 _ (List.mem_of_getLast? heq)
  · -- insert into a set
    rename_i xs v0 _ ys heq
    obtain ⟨hn, rfl⟩ := fits_maxLength_of_grown h
    have hx := (hv (.set xs) (by simp)).set_inv
    have hv0 := hv v0 (by simp)
    exact .set _ hn fun w hw => (insertSorted_mem heq w hw).elim (fun e => e ▸ hv0) (hx.2 w)
  · -- insert into a map
    rename_i es k0 v0 _ fs heq
    obtain ⟨hn, rfl⟩ := fits_maxLength_of_grown h
    have hx := (hv (.map es) (by simp)).map_inv
    have hk0 := hv k0 (by simp)
    have hv0 := hv v0 (by simp)
    refine .map _ hn (fun e he => ?_) (fun e he => ?_)
    · rcases insertEntry_mem heq e he with rfl | he
      · exact hk0
      · exact hx.2.1 e he
    · rcases insertEntry_mem heq e he with rfl | he
      · exact hv0
      · exact hx.2.2 e he
  · -- get
    cases h
    rename_i es _ _ _ heq
    obtain ⟨kv, hkv, rfl⟩ := lookup_mem_snd heq
    exact .some _ ((hv (.map es) (by simp)).map_inv.2.2 kv hkv)
  · -- a map subscript: the value at the key
    cases h
    rename_i es _ _ heq
    obtain ⟨kv, hkv, rfl⟩ := lookup_mem_snd heq
    exact (hv (.map es) (by simp)).map_inv.2.2 kv hkv
  · -- remove
    cases h
    rename_i xs i _ k _
    have hx := (hv (.list xs) (by simp)).list_inv
    refine .list _ ?_ fun w hw => hx.2 w (List.mem_of_mem_eraseIdx hw)
    have := List.length_eraseIdx_le xs k
    omega
  -- iterators: of a collection, the element it is at, one on
  · cases h; exact .iter _ _ (hv _ (by simp))
  · cases h; rename_i xs
    have hx := (hv (.set xs) (by simp)).set_inv
    exact .iter _ _ (.list _ hx.1 hx.2)
  · cases h; rename_i es
    have hx := (hv (.map es) (by simp)).map_inv
    refine .iter _ _ (.list _ (by simpa using hx.1) fun w hw => ?_)
    simp only [List.mem_map] at hw
    obtain ⟨kv, hkv, rfl⟩ := hw
    refine .record _ _ fun q hq => ?_
    simp only [entryVal, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hx.2.1 _ hkv
    · exact hx.2.2 _ hkv
  · cases h; rename_i xs k _ w heq
    have hx := hv _ (List.mem_singleton_self _)
    cases hx with | iter _ _ hs => exact .some _ (hs.list_inv.2 _ (List.mem_of_getElem? heq))
  · cases h
    have hx := hv _ (List.mem_singleton_self _)
    cases hx with | iter _ _ hs => exact .iter _ _ hs
  -- the text of a decimal, a float, a code point: a string of at most `MAX_LENGTH` characters;
  -- `value_or` (finding #910): one of its operands, or what the first holds
  all_goals first
    | (obtain ⟨hn, rfl⟩ := fits_maxLength_of_grown h; exact .str _ hn)
    | (cases h; exact hv _ List.mem_cons_self)
    | (cases h; have hw := hv _ List.mem_cons_self; cases hw; assumption)
    | (cases h; exact hv _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## Binding checks -/

/-- A panic's user payload fits (a suppressed panic is not a payload anyone reads). -/
def Panic.PFits : Panic → Prop
  | .user v => Fits v
  | .runtime _ => True
  | .located p _ _ | .suppressing p _ => p.PFits

@[simp] theorem Panic.pfits_atSite {p : Panic} {site : Option PanicSite} {present : Bool} :
    (p.atSite site present).PFits = p.PFits := by
  unfold Panic.atSite
  split <;> rfl

theorem Panic.pfits_suppress {p q : Panic} (h : p.PFits) : (p.suppress q).PFits := by
  cases p <;> exact h

/-- A signal carries only values that fit: a returned value and a user
payload (a catalogue panic's payload is an empty record). -/
def SigFits : Signal → Prop
  | .ret v => Fits v
  | .panic p => p.PFits
  | _ => True

/-- A leaf of a run: a value, a panic or a stuck state, the state untouched. -/
macro "hleaf" : tactic => `(tactic| first
  | exact Hoare.pure' fun _ h => ⟨h, by assumption⟩
  | exact Hoare.pure' fun _ h => ⟨h, Fits.flt _ _⟩
  | exact Hoare.pure' fun _ h => ⟨h, Fits.dec _ _⟩
  | exact Hoare.pure' fun _ h => ⟨h, Fits.int _⟩
  | exact Hoare.pure' fun _ h => ⟨h, Fits.bool _⟩
  | exact Hoare.pure' fun _ h => ⟨h, Fits.lit _ _⟩
  | exact Hoare.pure' fun _ h => ⟨h, Fits.none⟩
  | exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | exact Hoare.raise' fun _ h => ⟨h, trivial⟩
  | exact Hoare.throw' fun _ h => ⟨h, trivial⟩)

mutual
/-- `conform` leaves the state alone and keeps a value that fits fitting. -/
theorem conform_fits : ∀ (t : Ty) (v : Val) (s0 : St), Fits v →
    Hoare (· = s0) (conform t v) (fun v' s => s = s0 ∧ Fits v') (fun e s => s = s0 ∧ SigFits e)
  | t, v, s0, hf => by
    unfold conform
    split
    all_goals (try (split <;> hleaf))
    all_goals (try hleaf)
    all_goals (try (split <;> (try hleaf) <;> split <;> hleaf))
    all_goals (try (split <;> (try hleaf) <;> split <;> (try hleaf) <;> split <;> hleaf))
    · -- record
      split
      · refine Hoare.map' (Hoare.post (conformFields_fits _ _ s0 (by cases hf; assumption)) ?_)
        exact fun _ _ h => ⟨h.1, .record _ _ h.2⟩
      · hleaf
    · -- union
      refine Hoare.map' (Hoare.post (conformMember_fits _ _ _ s0 (by cases hf; assumption)) ?_)
      exact fun _ _ h => ⟨h.1, .tagged _ _ h.2⟩
    · -- a member of a recursive group (#897), a record
      split
      · split
        · refine Hoare.map' (Hoare.post (conformFields_fits _ _ s0 (by cases hf; assumption)) ?_)
          exact fun _ _ h => ⟨h.1, .record _ _ h.2⟩
        · hleaf
      · hleaf
    · -- a member of a recursive group (#897), a union
      split
      · refine Hoare.map' (Hoare.post (conformMember_fits _ _ _ s0 (by cases hf; assumption)) ?_)
        exact fun _ _ h => ⟨h.1, .tagged _ _ h.2⟩
      · hleaf
    · -- present
      refine Hoare.map' (Hoare.post (conform_fits _ _ s0 (by cases hf; assumption)) ?_)
      exact fun _ _ h => ⟨h.1, .some _ h.2⟩
    · -- list
      have hx := hf.list_inv
      refine Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) fun w hw =>
        conform_fits _ w s0 (hx.2 w hw)) ?_)
      exact fun _ _ h => ⟨h.1, .list _ (h.2.1 ▸ hx.1) h.2.2⟩
    · -- set
      have hx := hf.set_inv
      refine Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) fun w hw =>
        conform_fits _ w s0 (hx.2 w hw)) ?_)
      exact fun _ _ h => ⟨h.1, .set _ (h.2.1 ▸ hx.1) h.2.2⟩
    · -- map
      have hx := hf.map_inv
      refine Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) (R := fun kv => Fits kv.1 ∧ Fits kv.2)
        fun kv hkv => ?_) ?_)
      · refine Hoare.bind' (conform_fits _ _ s0 (hx.2.1 kv hkv)) fun k' => ?_
        refine Hoare.bind' (Hoare.conseq (Hoare.frame (R := Fits k') (conform_fits _ _ s0 (hx.2.2 kv hkv)))
          (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.1)) fun v' => ?_
        exact Hoare.pure' fun _ h => ⟨h.1.1, h.2, h.1.2⟩
      · exact fun _ _ h => ⟨h.1, .map _ (h.2.1 ▸ hx.1) (fun kv hkv => (h.2.2 kv hkv).1)
          (fun kv hkv => (h.2.2 kv hkv).2)⟩
    · -- an iterator: the elements it goes through
      cases hf with
      | iter _ _ hs =>
          have hx := hs.list_inv
          refine Hoare.map' (Hoare.post (Hoare.mapM' (I := (· = s0)) fun w hw =>
            conform_fits _ w s0 (hx.2 w hw)) ?_)
          exact fun _ _ h => ⟨h.1, .iter _ _ (.list _ (h.2.1 ▸ hx.1) h.2.2)⟩
    all_goals skip
termination_by t v => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)
theorem conformFields_fits : ∀ (fts : List (String × Ty)) (fvs : List (String × Val)) (s0 : St),
    (∀ p ∈ fvs, Fits p.2) →
    Hoare (· = s0) (conformFields fts fvs) (fun fvs' s => s = s0 ∧ ∀ p ∈ fvs', Fits p.2) (fun e s => s = s0 ∧ SigFits e)
  | fts, fvs, s0, hf => by
    unfold conformFields
    split
    · exact Hoare.pure' fun _ h => ⟨h, fun _ hp => by cases hp⟩
    · split
      · rename_i f t fts g v fvs _
        refine Hoare.bind' (conform_fits t v s0 (hf (g, v) (List.mem_cons_self ..))) fun v' => ?_
        refine Hoare.bind' (Hoare.conseq (Hoare.frame (R := Fits v')
          (conformFields_fits fts fvs s0 fun p hp => hf p (List.mem_cons_of_mem _ hp)))
          (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.1)) fun fvs' => ?_
        exact Hoare.pure' fun _ h => ⟨h.1.1, fun p hp => by
          cases hp with
          | head => exact h.2
          | tail _ hp => exact h.1.2 p hp⟩
      · hleaf
    · hleaf
termination_by fts fvs => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)
theorem conformMember_fits : ∀ (tag : String) (p : Val) (ms : List (String × Ty)) (s0 : St), Fits p →
    Hoare (· = s0) (conformMember tag p ms) (fun v' s => s = s0 ∧ Fits v') (fun e s => s = s0 ∧ SigFits e)
  | tag, p, ms, s0, hf => by
    unfold conformMember
    split
    · hleaf
    · split
      · exact conform_fits _ _ s0 hf
      · exact conformMember_fits _ _ _ s0 hf
termination_by tag p ms => (sizeOf p, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end

end Core
