/-
Featherweight Brava — what a function type says of a run-time value (T7, finding #450).

`CloTy p t v`: every closure inside `v` at a function type `function(ps) return r` of `t`
is one a proven program created at that type: its function is `p`'s, takes the captured
record first and then parameters of the types `ps`, returns `r`, and the obligations of
creating it were discharged (`proveClosure`: the record binds to the environment
parameter, and the function's `require` holds for every argument of its parameter types).
A type with no function type in it says nothing here (`free`).

`Check` types every function value (`closureFits` at a closure literal, `fits` is equality
on function types), so every live binding and every expression value keeps this; a call
through a function value relies on it, as an ordinary call relies on `Check` and the
proof layer having seen the callee.
-/
import Featherweight.Typing
import Featherweight.BindSound

namespace Core

open Core.Proof

/-- What creating `closure f env` at the type `function(ps) return r` established. -/
structure CloFn (p : Program) (ps : List Ty) (r : Ty) (f : String) (env : Val) (fn : Fn) (envP : Param)
    (rest : List Param) : Prop where
  find : p.fns.find? (·.name == f) = some fn
  params : fn.params = envP :: rest
  tys : rest.map (·.ty) = ps
  result : fn.result = some r
  noMut : fn.params.any (·.isMutable) = false
  noPos : fn.params.any (·.ty.hasPosition) = false
  resPos : r.hasPosition = false
  envFits : valFits envP.ty env = true
  envBind : ∃ a', bindTo fnValueParam envP.ty (avalOf env) = .ok a'
  req : ∀ c ∈ fn.require, proven (stInit fn) c = true

/-- Every closure inside the value is one the program created at its type. -/
inductive CloTy (p : Program) : Ty → Val → Prop
  | free {t : Ty} {v : Val} : t.hasFn = false → CloTy p t v
  | fn {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {f : String} {env : Val} (fn : Fn) (envP : Param)
      (rest : List Param) : CloFn p ps r f env fn envP rest → CloTy p (.fn ps r i c) (.closure f env)
  | none (t : Ty) : CloTy p (.opt t) .none
  | some {t : Ty} {w : Val} : CloTy p t w → CloTy p (.opt t) (.some w)
  | list {t : Ty} {ws : List Val} : (∀ w ∈ ws, CloTy p t w) → CloTy p (.list t) (.list ws)
  | set {t : Ty} {ws : List Val} : (∀ w ∈ ws, CloTy p t w) → CloTy p (.set t) (.set ws)
  | map {k vt : Ty} {es : List (Val × Val)} :
      (∀ kv ∈ es, CloTy p k kv.1) → (∀ kv ∈ es, CloTy p vt kv.2) → CloTy p (.map k vt) (.map es)
  | record {n m : String} {fts : List (String × Ty)} {fvs : List (String × Val)} :
      (∀ f t w, fts.lookup f = some t → fvs.lookup f = some w → CloTy p t w) →
      CloTy p (.record n fts) (.record m fvs)
  | union {n : String} {ms : List (String × Ty)} {tag : String} {w : Val} :
      (∀ t, ms.lookup tag = some t → CloTy p t w) → CloTy p (.union n ms) (.tagged tag w)
  /-- A member of a recursive group (#897): as its definition, closed with the group. -/
  | named {n : String} {g : List (String × Ty)} {u : Ty} {v : Val} :
      (Ty.named n g).unfold = some u → CloTy p u v → CloTy p (.named n g) v
  | iter {t : Ty} {src : Val} {k : Nat} :
      (∀ w ∈ iterElems src, CloTy p t w) → CloTy p (.iter t) (.iter src k)

namespace CloTy

variable {p : Program}

theorem fieldsHaveFn_lookup {f : String} {t : Ty} :
    ∀ {fts : List (String × Ty)}, fieldsHaveFn fts = false → fts.lookup f = Option.some t → t.hasFn = false
  | [], _, h => by simp at h
  | (g, t') :: fts, hp, h => by
      simp only [fieldsHaveFn, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHaveFn_lookup hp.2 h

theorem opt_inv {t : Ty} {w : Val} (h : CloTy p (.opt t) (.some w)) : CloTy p t w := by
  cases h with
  | free h => exact .free (by simpa [Ty.hasFn] using h)
  | some h => exact h

theorem list_inv {t : Ty} {v : Val} (h : CloTy p (.list t) v) :
    t.hasFn = false ∨ ∃ ws, v = .list ws ∧ ∀ w ∈ ws, CloTy p t w := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasFn] using h)
  | list h => exact .inr ⟨_, rfl, h⟩

theorem set_inv {t : Ty} {v : Val} (h : CloTy p (.set t) v) :
    t.hasFn = false ∨ ∃ ws, v = .set ws ∧ ∀ w ∈ ws, CloTy p t w := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasFn] using h)
  | set h => exact .inr ⟨_, rfl, h⟩

theorem map_inv {k vt : Ty} {v : Val} (h : CloTy p (.map k vt) v) :
    (k.hasFn = false ∧ vt.hasFn = false) ∨
    ∃ es, v = .map es ∧ (∀ kv ∈ es, CloTy p k kv.1) ∧ ∀ kv ∈ es, CloTy p vt kv.2 := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasFn] using h)
  | map h1 h2 => exact .inr ⟨_, rfl, h1, h2⟩

theorem record_inv {n m : String} {fts : List (String × Ty)} {fvs : List (String × Val)}
    (h : CloTy p (.record n fts) (.record m fvs)) :
    ∀ f t w, fts.lookup f = Option.some t → fvs.lookup f = Option.some w → CloTy p t w := by
  cases h with
  | free h =>
      intro f t w ht _
      exact .free (fieldsHaveFn_lookup (by simpa [Ty.hasFn] using h) ht)
  | record h => exact h

theorem union_inv {n : String} {ms : List (String × Ty)} {tag : String} {w : Val}
    (h : CloTy p (.union n ms) (.tagged tag w)) : ∀ t, ms.lookup tag = Option.some t → CloTy p t w := by
  cases h with
  | free h =>
      intro t ht
      exact .free (fieldsHaveFn_lookup (by simpa [Ty.hasFn] using h) ht)
  | union h => exact h

theorem iter_inv {t : Ty} {v : Val} (h : CloTy p (.iter t) v) :
    t.hasFn = false ∨ ∃ src k, v = .iter src k ∧ ∀ w ∈ iterElems src, CloTy p t w := by
  cases h with
  | free h => exact .inl (by simpa [Ty.hasFn] using h)
  | iter h => exact .inr ⟨_, _, rfl, h⟩

theorem fn_inv {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {v : Val} (h : CloTy p (.fn ps r i c) v) :
    ∃ f env fn envP rest, v = .closure f env ∧ CloFn p ps r f env fn envP rest := by
  cases h with
  | free h => simp [Ty.hasFn] at h
  | fn fn envP rest h => exact ⟨_, _, fn, envP, rest, rfl, h⟩

/-- A value of a recursive group's member, as its definition (#897). -/
theorem named_inv {n : String} {g : List (String × Ty)} {u : Ty} {v : Val}
    (hu : (Ty.named n g).unfold = Option.some u) (h : CloTy p (.named n g) v) : CloTy p u v := by
  cases h with
  | free h => exact .free (Ty.unfold_hasFn hu h)
  | named hu' hw => rw [hu] at hu'; cases hu'; exact hw

end CloTy

/-! ## `fits` keeps what a type says -/

mutual
theorem fits_noFn : ∀ {a b : Ty}, fits a b = true → a.hasFn = false → b.hasFn = false
  | a, b, h, ha => by
    unfold fits at h
    split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;> (try simp [Ty.hasFn] at ha ⊢)
    all_goals first
      | rfl
      | (cases h; simp_all [Ty.hasFn])
      | (obtain ⟨rfl, h⟩ := h; exact fieldsFit_noFn h ha)
      | exact fits_noFn h ha
      | (obtain ⟨h1, h2⟩ := h; exact ⟨fits_noFn h1 ha.1, fits_noFn h2 ha.2⟩)
      | (subst h; simp_all [Ty.hasFn])
      | simp_all [Ty.hasFn]

theorem fieldsFit_noFn : ∀ {fa fb : List (String × Ty)}, fieldsFit fa fb = true →
    fieldsHaveFn fa = false → fieldsHaveFn fb = false
  | [], [], _, _ => rfl
  | (f, a) :: fa, (g, b) :: fb, h, ha => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      simp only [fieldsHaveFn, Bool.or_eq_false_iff] at ha ⊢
      exact ⟨fits_noFn h.1.2 ha.1, fieldsFit_noFn h.2 ha.2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [fieldsFit] at h
end

mutual
theorem fits_cloTy {p : Program} : ∀ {a b : Ty} {v : Val}, fits a b = true → CloTy p a v → CloTy p b v
  | a, b, v, h, hv => by
    by_cases hb : b.hasFn = false
    · exact .free hb
    cases hv with
    | free ha => exact absurd (fits_noFn h ha) hb
    | fn fn envP rest hc =>
        cases b <;> simp only [fits, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, Bool.false_eq_true] at h
        all_goals first | (obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := h; exact .fn fn envP rest hc) | (simp [Ty.hasFn] at hb)
    | none t => cases b <;> simp [fits] at h; exact .none _
    | some hw => cases b <;> simp [fits] at h; exact .some (fits_cloTy h hw)
    | list hw => cases b <;> simp [fits] at h; exact .list fun w hm => fits_cloTy h (hw w hm)
    | set hw => cases b <;> simp [fits] at h; exact .set fun w hm => fits_cloTy h (hw w hm)
    | map hk hw =>
        cases b <;> simp [fits] at h
        exact .map (fun kv hm => fits_cloTy h.1 (hk kv hm)) (fun kv hm => fits_cloTy h.2 (hw kv hm))
    | record hf =>
        cases b <;> simp [fits] at h
        exact .record fun f t w ht hw => fieldsFit_cloTy h.2 f t w ht fun ta hta => hf f ta w hta hw
    | union hf =>
        cases b <;> simp [fits] at h
        exact .union fun t ht => fieldsFit_cloTy h.2 _ t _ ht fun ta hta => hf ta hta
    | iter hw =>
        cases b <;> simp [fits] at h
        all_goals first | (subst h; exact .iter hw) | (simp [Ty.hasFn] at hb)
    | named hu hw =>
        cases b <;> simp [fits] at h
        obtain ⟨rfl, rfl⟩ := h; exact .named hu hw

theorem fieldsFit_cloTy {p : Program} : ∀ {fa fb : List (String × Ty)},
    fieldsFit fa fb = true → ∀ (f : String) (tb : Ty) (w : Val), fb.lookup f = some tb →
    (∀ ta, fa.lookup f = some ta → CloTy p ta w) → CloTy p tb w
  | [], [], _, f, tb, w, ht, _ => by simp at ht
  | (g, a) :: fa, (g', b) :: fb, h, f, tb, w, ht, hf => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := h
      simp only [List.lookup_cons] at ht hf
      split at ht
      · cases ht; rename_i hfg; simp only [hfg] at hf
        exact fits_cloTy hab (hf a rfl)
      · rename_i hfg; simp only [hfg] at hf
        exact fieldsFit_cloTy hrest f tb w ht hf
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by simp [fieldsFit] at h
end

/-! ## Literals -/

mutual
/-- A literal that has a type holds no closure at a function type (`valFits` admits none). -/
theorem valFitsS_cloTy {p : Program} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → CloTy p t v) :
    ∀ {t : Ty} {v : Val}, valFitsS rec t v = true → CloTy p t v
  | t, v, h => by
    by_cases hn : ∃ n g, t = .named n g
    · obtain ⟨n, g, rfl⟩ := hn
      rcases valFitsS_named h with ⟨m, fts, hu, hr⟩ | ⟨m, ms, hu, hr⟩
      · exact .named hu (hrec hr)
      · exact .named hu (hrec hr)
    unfold valFitsS at h
    split at h
    all_goals first
      | (cases h; done)
      | exact .none _
      | exact .some (valFitsS_cloTy hrec h)
      | exact .list fun w hw => valFitsS_cloTy hrec (List.all_eq_true.mp h w hw)
      | (simp only [Bool.and_eq_true] at h
         exact .set fun w hw => valFitsS_cloTy hrec (List.all_eq_true.mp h.1.2 w hw))
      | (simp only [Bool.and_eq_true] at h
         exact .map (fun kv hkv => valFitsS_cloTy hrec (by
             have := List.all_eq_true.mp h.1.2 kv hkv
             simp only [Bool.and_eq_true] at this; exact this.1))
           (fun kv hkv => valFitsS_cloTy hrec (by
             have := List.all_eq_true.mp h.1.2 kv hkv
             simp only [Bool.and_eq_true] at this; exact this.2)))
      | (simp only [Bool.and_eq_true] at h
         exact .record fun f t w ht hw => fieldValsFitS_cloTy hrec h.2 f t w ht hw)
      | exact .union fun t ht => memberFitsS_cloTy hrec h ht
      | (apply CloTy.free; simp [Ty.hasFn]; done)
      | (exfalso; exact hn ⟨_, _, rfl⟩)
      | skip

theorem fieldValsFitS_cloTy {p : Program} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → CloTy p t v) : ∀ {fts : List (String × Ty)}
    {fvs : List (String × Val)}, fieldValsFitS rec fts fvs = true →
    ∀ f t w, fts.lookup f = some t → fvs.lookup f = some w → CloTy p t w
  | [], [], _, _, _, _, ht, _ => by simp at ht
  | (f, t) :: fts, (g, v) :: fvs, h, f', t', w, ht, hw => by
      simp only [fieldValsFitS, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hv⟩, hrest⟩ := h
      simp only [List.lookup_cons] at ht hw
      split at ht
      · cases ht; rename_i hfg; simp only [hfg] at hw; cases hw; exact valFitsS_cloTy hrec hv
      · rename_i hfg; simp only [hfg] at hw; exact fieldValsFitS_cloTy hrec hrest f' t' w ht hw
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by simp [fieldValsFitS] at h

theorem memberFitsS_cloTy {p : Program} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → CloTy p t v) {tag : String} {w : Val} :
    ∀ {ms : List (String × Ty)} {t : Ty}, memberFitsS rec tag w ms = true → ms.lookup tag = some t → CloTy p t w
  | [], _, h, _ => by simp [memberFitsS] at h
  | (m, t') :: ms, t, h, ht => by
      simp only [memberFitsS] at h
      simp only [List.lookup_cons] at ht
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ht
        subst ht; exact valFitsS_cloTy hrec h
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases hh : tag == m
          · rfl
          · exact absurd (by simp at hh; exact hh.symm) hm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h ht
        exact memberFitsS_cloTy hrec h ht
end

theorem valFitsN_cloTy {p : Program} : ∀ (n : Nat) {t : Ty} {v : Val}, valFitsN n t v = true → CloTy p t v
  | 0, _, _, h => by simp [valFitsN] at h
  | n + 1, _, _, h => valFitsS_cloTy (fun h' => valFitsN_cloTy n h') h

/-- A literal that has a type holds no closure at a function type (`valFits` admits none). -/
theorem valFits_cloTy {p : Program} {t : Ty} {v : Val} (h : valFits t v = true) : CloTy p t v :=
  valFitsN_cloTy _ h

theorem unless_proven {st : AState} {msg : Expr → String} : ∀ {l : List Expr} {u : PUnit},
    (forIn l PUnit.unit (fun r (_ : PUnit) =>
        if proven st r = true then pure (ForInStep.yield PUnit.unit)
        else do
          unproven (msg r)
          pure (ForInStep.yield PUnit.unit)) : P PUnit) = .ok u →
      ∀ r ∈ l, proven st r = true
  | [], _, _, r, hr => by cases hr
  | c :: l, u, h, r, hr => by
      rw [List.forIn_cons] at h
      by_cases hc : proven st c = true
      · simp only [hc, if_true] at h
        simp only [bind, Except.bind, pure, Except.pure] at h
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hc
        · exact unless_proven h r hr
      · simp [hc, unproven, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

/-- What `proveClosure` establishes. -/
theorem proveClosure_ok {p : Program} {f : String} {env : Val} {u : Unit} (h : proveClosure p f env = .ok u) :
    ∃ fn envP rest, p.fns.find? (·.name == f) = some fn ∧ fn.params = envP :: rest ∧
      (∃ a', bindTo fnValueParam envP.ty (avalOf env) = .ok a') ∧ ∀ c ∈ fn.require, proven (stInit fn) c = true := by
  unfold proveClosure at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨fn, hfn, h⟩ := h
  unfold findFnP at hfn
  split at hfn
  · rename_i fn' hf
    simp only [except_pure_eq_ok] at hfn
    subst hfn
    split at h
    · rename_i envP rest hps
      simp only [except_bind_eq_ok] at h
      obtain ⟨a', hb, h⟩ := h
      refine ⟨fn', envP, rest, hf, hps, ⟨a', hb⟩, ?_⟩
      obtain ⟨_, h, _⟩ := h
      exact unless_proven h
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hfn

/-- A closure literal `Check` accepted at a function type, whose creation the proof layer proved. -/
theorem closure_cloTy {p : Program} {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {f : String}
    {env : Val} (hc : closureFits p ps r i c f env = true) (hp : proveClosure p f env = .ok ()) :
    CloTy p (.fn ps r i c) (.closure f env) := by
  obtain ⟨fn, envP, rest, hf, hps, hb, hreq⟩ := proveClosure_ok hp
  unfold closureFits at hc
  rw [hf] at hc
  simp only [hps] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hmap, hres⟩, hmut⟩, _⟩, hpos⟩, hrpos⟩, hval⟩, _⟩ := hc
  refine .fn fn envP rest ⟨hf, hps, hmap, hres, by rw [hps]; exact hmut, by rw [hps]; exact hpos, ?_, hval, hb, hreq⟩
  rw [hres] at hrpos; simpa using hrpos

/-- A literal checked against a type, whose creation (for a closure) the proof layer proved. -/
theorem literalFits_cloTy {p : Program} {t : Ty} {v : Val} (h : literalFits p t v = true)
    (hp : ∀ f env, v = .closure f env → proveClosure p f env = .ok ()) : CloTy p t v := by
  unfold literalFits at h
  split at h
  · exact closure_cloTy h (hp _ _ rfl)
  · exact valFits_cloTy h

/-! ## Binding keeps it -/

/-- Any computation meets a postcondition every result and signal satisfies. -/
theorem Hoare.anyRun {α : Type} {P : St → Prop} {x : M α} {Q : α → St → Prop} {E : Signal → St → Prop}
    (hq : ∀ a s, Q a s) (he : ∀ e s, E e s) : Hoare P x Q E := by
  intro s _
  generalize (ExceptT.run x).run s = r
  obtain ⟨r, s'⟩ := r
  cases r
  · exact he _ _
  · exact hq _ _

macro "cleafC" : tactic => `(tactic| first
  | exact Hoare.stuck' fun _ _ => trivial
  | exact Hoare.raise' fun _ _ => trivial
  | exact Hoare.pure' fun _ _ h => h
  | exact Hoare.pure' fun _ _ _ => CloTy.free rfl
  | exact Hoare.pure' fun _ _ _ => CloTy.none _)

mutual
theorem conform_clo {p : Program} : ∀ (t : Ty) (v : Val),
    Hoare (fun _ => True) (conform t v) (fun v' _ => CloTy p t v → CloTy p t v') (fun _ _ => True)
  | t, v => by
    unfold conform
    split
    all_goals first
      | cleafC
      | (split <;> first | cleafC | (split <;> first | cleafC | (split <;> cleafC)))
      | skip
    · -- record
      split
      · rename_i name fts m fvs hnm
        refine Hoare.map' (Hoare.post (conformFields_clo (p := p) fts fvs) fun fvs' _ h hv => ?_)
        exact .record fun f t w' ht hw' => by
          obtain ⟨w, hw, hr⟩ := h f t w' ht hw'
          exact hr (hv.record_inv f t w ht hw)
      · exact Hoare.stuck' fun _ _ => trivial
    · -- union
      rename_i nm mems tag w
      refine Hoare.map' (Hoare.post (conformMember_clo (p := p) tag w mems) fun w' _ h hv => ?_)
      exact .union (h hv.union_inv)
    · -- a member of a recursive group (#897) whose definition is a record: as the record
      rename_i n g m fvs
      split
      · rename_i name fts hl
        have hu : (Ty.named n g).unfold = some (.record name (Ty.closeFields g fts)) := by
          simp [Ty.unfold, hl, Ty.closeRefs]
        split
        · refine Hoare.map' (Hoare.post (conformFields_clo (p := p) (Ty.closeFields g fts) fvs)
            fun fvs' _ h hv => ?_)
          exact .named hu (.record fun f t w' ht hw' => by
            obtain ⟨w, hw, hr⟩ := h f t w' ht hw'
            exact hr ((hv.named_inv hu).record_inv f t w ht hw))
        · exact Hoare.stuck' fun _ _ => trivial
      · exact Hoare.stuck' fun _ _ => trivial
    · -- whose definition is a union: as the union
      rename_i n g tag w
      split
      · rename_i nm mems hl
        have hu : (Ty.named n g).unfold = some (.union nm (Ty.closeFields g mems)) := by
          simp [Ty.unfold, hl, Ty.closeRefs]
        refine Hoare.map' (Hoare.post (conformMember_clo (p := p) tag w (Ty.closeFields g mems))
          fun w' _ h hv => ?_)
        exact .named hu (.union (h (hv.named_inv hu).union_inv))
      · exact Hoare.stuck' fun _ _ => trivial
    · -- present
      rename_i t w
      refine Hoare.map' (Hoare.post (conform_clo (p := p) t w) fun w' _ h hv => ?_)
      exact .some (h hv.opt_inv)
    · -- list
      rename_i t vs
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := fun _ => True) (R := fun w w' => CloTy p t w → CloTy p t w')
          fun w _ => Hoare.post (conform_clo (p := p) t w) fun _ _ h => ⟨trivial, h⟩) fun vs' _ ⟨_, h⟩ hv => ?_)
      rcases hv.list_inv with hf | ⟨ws, he, hws⟩
      · exact .free (by simpa [Ty.hasFn] using hf)
      · cases he
        exact .list fun w' hw' => by
          obtain ⟨w, hw, hr⟩ := h.mem_right w' hw'
          exact hr (hws w hw)
    · -- set
      rename_i t vs
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := fun _ => True) (R := fun w w' => CloTy p t w → CloTy p t w')
          fun w _ => Hoare.post (conform_clo (p := p) t w) fun _ _ h => ⟨trivial, h⟩) fun vs' _ ⟨_, h⟩ hv => ?_)
      rcases hv.set_inv with hf | ⟨ws, he, hws⟩
      · exact .free (by simpa [Ty.hasFn] using hf)
      · cases he
        exact .set fun w' hw' => by
          obtain ⟨w, hw, hr⟩ := h.mem_right w' hw'
          exact hr (hws w hw)
    · -- map
      rename_i k vt es
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := fun _ => True)
          (R := fun kv kv' => (CloTy p k kv.1 → CloTy p k kv'.1) ∧ (CloTy p vt kv.2 → CloTy p vt kv'.2))
          fun kv _ => ?_) fun es' _ ⟨_, h⟩ hv => ?_)
      · refine Hoare.bind' (conform_clo (p := p) k kv.1) fun k' => ?_
        refine Hoare.bind' (Hoare.pre (Hoare.keep (R := CloTy p k kv.1 → CloTy p k k') (conform_clo (p := p) vt kv.2))
          fun _ h => ⟨trivial, h⟩) fun v' => ?_
        exact Hoare.pure' fun _ ⟨hv', hk'⟩ => ⟨trivial, hk', hv'⟩
      · rcases hv.map_inv with ⟨hk, hvt⟩ | ⟨es0, he, hks, hvs⟩
        · exact .free (by simp [Ty.hasFn, hk, hvt])
        · cases he
          exact .map (fun kv' hkv => by
              obtain ⟨kv, hm, hr⟩ := h.mem_right kv' hkv
              exact hr.1 (hks kv hm))
            (fun kv' hkv => by
              obtain ⟨kv, hm, hr⟩ := h.mem_right kv' hkv
              exact hr.2 (hvs kv hm))
    · -- an iterator: the elements it goes through
      rename_i t xs k
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := fun _ => True) (R := fun w w' => CloTy p t w → CloTy p t w')
          fun w _ => Hoare.post (conform_clo (p := p) t w) fun _ _ h => ⟨trivial, h⟩) fun vs' _ ⟨_, h⟩ hv => ?_)
      rcases hv.iter_inv with hf | ⟨src, k', he, hws⟩
      · exact .free (by simpa [Ty.hasFn] using hf)
      · cases he
        exact .iter fun w' hw' => by
          obtain ⟨w, hw, hr⟩ := h.mem_right w' hw'
          exact hr (hws w hw)
termination_by t v => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformFields_clo {p : Program} : ∀ (fts : List (String × Ty)) (fvs : List (String × Val)),
    Hoare (fun _ => True) (conformFields fts fvs)
      (fun fvs' _ => ∀ f t w', fts.lookup f = some t → fvs'.lookup f = some w' →
        ∃ w, fvs.lookup f = some w ∧ (CloTy p t w → CloTy p t w'))
      (fun _ _ => True)
  | fts, fvs => by
    unfold conformFields
    split
    · exact Hoare.pure' fun _ _ _ _ _ h => by simp at h
    · split
      · rename_i f t fts g v fvs hfg
        have : f = g := by simpa using hfg
        subst this
        refine Hoare.bind' (conform_clo (p := p) t v) fun v' => ?_
        refine Hoare.bind' (Hoare.pre (Hoare.keep (R := CloTy p t v → CloTy p t v') (conformFields_clo (p := p) fts fvs))
          fun _ h => ⟨trivial, h⟩) fun fvs' => ?_
        refine Hoare.pure' fun _ ⟨h1, h2⟩ f' t' w' ht hw => ?_
        simp only [List.lookup_cons] at ht hw ⊢
        split at ht
        · rename_i hff
          simp only [hff] at hw ⊢
          cases ht; cases hw
          exact ⟨v, rfl, h2⟩
        · rename_i hff
          simp only [hff] at hw ⊢
          exact h1 f' t' w' ht hw
      · exact Hoare.stuck' fun _ _ => trivial
    · exact Hoare.stuck' fun _ _ => trivial
termination_by fts fvs => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformMember_clo {p : Program} : ∀ (tag : String) (w : Val) (ms : List (String × Ty)),
    Hoare (fun _ => True) (conformMember tag w ms)
      (fun w' _ => (∀ t, ms.lookup tag = some t → CloTy p t w) → ∀ t, ms.lookup tag = some t → CloTy p t w')
      (fun _ _ => True)
  | tag, w, ms => by
    unfold conformMember
    split
    · exact Hoare.stuck' fun _ _ => trivial
    · rename_i m t ms
      split
      · rename_i hm
        have hmt : m = tag := by simpa using hm
        subst hmt
        refine Hoare.post (conform_clo (p := p) t w) fun w' _ h hall t' ht => ?_
        simp only [List.lookup_cons, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        exact h (hall t (by simp [List.lookup_cons]))
      · rename_i hm
        have hb : (tag == m) = false := by
          cases h : tag == m
          · rfl
          · exact absurd (by simp at h; subst h; simp) hm
        refine Hoare.post (conformMember_clo (p := p) tag w ms) fun w' _ h hall t' ht => ?_
        simp only [List.lookup_cons, hb] at ht
        exact h (fun t'' ht'' => hall t'' (by simp only [List.lookup_cons, hb]; exact ht'')) t' ht
termination_by tag w ms => (sizeOf w, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end

/-- `conform` keeps the closures of a value valid for the type. -/
theorem conform_cloTy {p : Program} {t : Ty} {v v' : Val} {s s' : St} (hv : CloTy p t v)
    (h : (ExceptT.run (conform t v)).run s = (.ok v', s')) : CloTy p t v' := by
  have := conform_clo (p := p) t v s trivial
  rw [h] at this
  exact this hv

end Core
