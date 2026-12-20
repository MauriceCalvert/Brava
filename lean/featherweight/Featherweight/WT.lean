/-
Featherweight Brava — what T1 means by "a value of the right type".

`WT p t v`: `v` has the shape of type `t` in program `p`. It is what `conform t` accepts
without getting stuck, and what the primitives, field reads, `case` and calls rely on:

* integers for range, `Integral` and position types; decimals with the type's places; floats;
* literals of the enumeration, within its literal list;
* records field by field (the type's field names, in order), union members by `lookup`;
* `@T`, lists, sets and maps elementwise;
* closures of a function of `p` with the signature of the function type (`closureFits`);
* iterators and handles.

Unlike `HasTy` (T7) it checks no range bounds: an out-of-range integer is a value of a range
type here, because binding it raises `RangeOverflow`, a defined outcome. And it is relative to
the program, because calling a closure needs its function to exist.

`OracleTyped` is the trust premise (R-16-TRUST-1) in the form T1 needs.
-/
import Featherweight.T7

namespace Core

open Core.Proof

/-! ## Effects fit along `fits` -/

theorem FnPanics.fitsIn_refl (c : FnPanics) : c.fitsIn c = true := by
  unfold FnPanics.fitsIn
  cases c with
  | mk a gs ns =>
    cases a <;> simp [List.all_eq_true] <;> exact fun x hx => .inr hx

/-- Inferred effects that fit a function type fit every type it fits (R-11-FNTYPE-2). -/
theorem PanicSet.fitsFx_trans {a : PanicSet} {i j : Bool} {c d : FnPanics}
    (h1 : a.fitsFx i c = true) (h2 : (!i || j) = true) (h3 : c.fitsIn d = true) : a.fitsFx j d = true := by
  unfold PanicSet.fitsFx at h1 ⊢
  unfold FnPanics.fitsIn at h3
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at h1 h2 h3 ⊢
  refine ⟨?_, ?_⟩
  · rcases h1.1 with h | h
    · exact .inl h
    · rcases h2 with h' | h'
      · subst h; cases h'
      · exact .inr h'
  · rcases h3 with h3 | ⟨⟨hna, hg⟩, hn⟩
    · exact .inl h3
    · rcases h1.2 with h | ⟨⟨ho, hga⟩, hna'⟩
      · rw [h] at hna; cases hna
      · refine .inr ⟨⟨ho, fun g hm => ?_⟩, fun n hm => hn n (hna' n hm)⟩
        rcases hga g hm with h | h
        · exact .inl h
        · exact hg g h

/-! ## Shape typing -/

mutual
/-- `v` has the shape of `t` in program `p`. -/
inductive WT (p : Program) : Ty → Val → Prop
  | range {nm : String} {lo hi n : Int} {sup : List String} {ex : List (Int × Int)} : WT p (.range nm lo hi sup ex) (.int n)
  | integral (n : Int) : WT p .integral (.int n)
  | position {xs : String} {n : Int} : WT p (.position xs) (.int n)
  | decimal {nm : String} {q : Nat} {lo hi u : Int} {sup : List String} : WT p (.decimal nm q lo hi sup) (.dec u q)
  | float {nm : String} {d : Nat} {lo hi b : UInt64} {sup : List String} : WT p (.float nm d lo hi sup) (.flt (Fmt.ofDigits d) b)
  | boolean (b : Bool) : WT p .boolean (.bool b)
  | enum {nm : String} {lits : List String} {o : Nat} : o < lits.length → WT p (.enum nm lits) (.lit nm o)
  | record {nm : String} {fts : List (String × Ty)} {fvs : List (String × Val)} :
      WTFields p fts fvs → WT p (.record nm fts) (.record nm fvs)
  | union {nm : String} {mems : List (String × Ty)} {tag : String} {t : Ty} {v : Val} :
      mems.lookup tag = some t → WT p t v → WT p (.union nm mems) (.tagged tag v)
  | none (t : Ty) : WT p (.opt t) .none
  | some {t : Ty} {v : Val} : WT p t v → WT p (.opt t) (.some v)
  | list {t : Ty} {vs : List Val} : (∀ w ∈ vs, WT p t w) → WT p (.list t) (.list vs)
  | set {t : Ty} {vs : List Val} : (∀ w ∈ vs, WT p t w) → WT p (.set t) (.set vs)
  | map {k v : Ty} {es : List (Val × Val)} :
      (∀ kv ∈ es, WT p k kv.1) → (∀ kv ∈ es, WT p v kv.2) → WT p (.map k v) (.map es)
  /-- A closure of a function of `p` whose first parameter takes the captured record, whose
  other parameters and result are the function type's, and whose inferred effects fit the type's
  (`closureFits`, R-11-FNTYPE-2). -/
  | fn {ps : List Ty} {r : Ty} {i : Bool} {c : FnPanics} {f : String} {env : Val} (fn : Fn) (envP : Param)
      (rest : List Param) :
      p.fns.find? (·.name == f) = some fn → fn.params = envP :: rest → rest.map (·.ty) = ps →
      fn.result = some r → fn.params.any (·.isMutable) = false →
      fn.params.any (·.ty.hasPosition) = false → envP.ty.hasHandle = false → r.hasPosition = false →
      WT p envP.ty env → (p.fxTable.get f).fitsFx i c = true → WT p (.fn ps r i c) (.closure f env)
  /-- An iterator through a list of its element type (§6.4.1; a set's elements, a map's entries,
  R-17-MAP-9, a string's code points): it holds a handle only if its element type does, T4. -/
  | iterList {t : Ty} {src : Val} {k : Nat} : WT p (.list t) src → WT p (.iter t) (.iter src k)
  | handle {nm : String} {h : HandleId} : WT p (.handle nm) (.handle h)
  /-- A member of a recursive group (#897) whose definition is a record: a record of the
  definition's fields, closed with the group (`conform` binds it so). -/
  | namedRecord {n nm : String} {g fts : List (String × Ty)} {fvs : List (String × Val)} :
      g.lookup n = some (.record nm fts) → WTFields p (Ty.closeFields g fts) fvs →
      WT p (.named n g) (.record nm fvs)
  /-- A member of a recursive group whose definition is a union: a member's payload, of the
  member's type closed with the group. -/
  | namedUnion {n nm tag : String} {g mems : List (String × Ty)} {t : Ty} {v : Val} :
      g.lookup n = some (.union nm mems) → (Ty.closeFields g mems).lookup tag = some t → WT p t v →
      WT p (.named n g) (.tagged tag v)

/-- Fields, in order, each of its declared shape. -/
inductive WTFields (p : Program) : List (String × Ty) → List (String × Val) → Prop
  | nil : WTFields p [] []
  | cons {f : String} {t : Ty} {v : Val} {fts : List (String × Ty)} {fvs : List (String × Val)} :
      WT p t v → WTFields p fts fvs → WTFields p ((f, t) :: fts) ((f, v) :: fvs)
end

/-- A string literal is a `List(CodePoint)` value (R-03-STRING-1, finding #1283). -/
theorem WT.string {p : Program} (s : String) : WT p stringTy (Val.str s) :=
  .list fun w hw => by
    simp only [strElems, List.mem_map] at hw
    obtain ⟨c, _, rfl⟩ := hw
    exact .range

/-- The trust premise for T1 (R-16-TRUST-1): a gateway answers a value only when its result
carries no handle, and then a value of the result type; a fresh handle only for a handle
result; or a foreign fault. -/
def OracleTyped (cx : Ctx) : Prop :=
  ∀ g vs k gw, cx.prog.gateways.find? (·.name == g) = some gw →
    match cx.oracle g vs k with
    | .value v => gw.result.hasHandle = false ∧ WT cx.prog gw.result v
    | .newHandle => ∃ nm, gw.result = .handle nm
    | .foreignFault => True
    | .raise _ => False

/-! ## Inversions -/

namespace WT
variable {p : Program}

theorem fields_lookup : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)}, WTFields p fts fvs →
    ∀ {f : String} {t : Ty}, fts.lookup f = Option.some t → ∃ v, fvs.lookup f = Option.some v ∧ WT p t v
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons (f := g) hv rest, f, t, h => by
      by_cases hfg : f = g
      · subst hfg; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h ⊢
        subst h; exact ⟨_, rfl, hv⟩
      · have e : (f == g) = false := by simpa using hfg
        simp only [List.lookup_cons, e] at h ⊢
        exact fields_lookup rest h

/-! ### A recursive group's member, as its definition (#897) -/

theorem unfold_record_def {n nm : String} {g fts : List (String × Ty)}
    (hu : (Ty.named n g).unfold = Option.some (.record nm fts)) :
    ∃ dfs, g.lookup n = Option.some (.record nm dfs) ∧ fts = Ty.closeFields g dfs := by
  obtain ⟨d, hd, hdu⟩ := Ty.unfold_named hu
  cases d with
  | record m dfs =>
      simp only [Ty.closeRefs, Ty.record.injEq] at hdu
      obtain ⟨rfl, rfl⟩ := hdu; exact ⟨dfs, hd, rfl⟩
  | named m h => cases h <;> simp [Ty.closeRefs] at hdu
  | _ => simp [Ty.closeRefs] at hdu

theorem unfold_union_def {n nm : String} {g mems : List (String × Ty)}
    (hu : (Ty.named n g).unfold = Option.some (.union nm mems)) :
    ∃ dms, g.lookup n = Option.some (.union nm dms) ∧ mems = Ty.closeFields g dms := by
  obtain ⟨d, hd, hdu⟩ := Ty.unfold_named hu
  cases d with
  | union m dms =>
      simp only [Ty.closeRefs, Ty.union.injEq] at hdu
      obtain ⟨rfl, rfl⟩ := hdu; exact ⟨dms, hd, rfl⟩
  | named m h => cases h <;> simp [Ty.closeRefs] at hdu
  | _ => simp [Ty.closeRefs] at hdu

theorem named_of_record {n nm : String} {g fts : List (String × Ty)} {v : Val}
    (hu : (Ty.named n g).unfold = Option.some (.record nm fts)) (h : WT p (.record nm fts) v) : WT p (.named n g) v := by
  obtain ⟨dfs, hd, rfl⟩ := unfold_record_def hu
  cases h with
  | record hf => exact .namedRecord hd hf

theorem named_of_union {n nm : String} {g mems : List (String × Ty)} {v : Val}
    (hu : (Ty.named n g).unfold = Option.some (.union nm mems)) (h : WT p (.union nm mems) v) : WT p (.named n g) v := by
  obtain ⟨dms, hd, rfl⟩ := unfold_union_def hu
  cases h with
  | union hl hw => exact .namedUnion hd hl hw

theorem named_to_record {n nm : String} {g fts : List (String × Ty)} {v : Val}
    (hu : (Ty.named n g).unfold = Option.some (.record nm fts)) (h : WT p (.named n g) v) : WT p (.record nm fts) v := by
  obtain ⟨dfs, hd, rfl⟩ := unfold_record_def hu
  cases h with
  | namedRecord hl hf => rw [hd] at hl; cases hl; exact .record hf
  | namedUnion hl _ _ => rw [hd] at hl; cases hl

theorem named_to_union {n nm : String} {g mems : List (String × Ty)} {v : Val}
    (hu : (Ty.named n g).unfold = Option.some (.union nm mems)) (h : WT p (.named n g) v) : WT p (.union nm mems) v := by
  obtain ⟨dms, hd, rfl⟩ := unfold_union_def hu
  cases h with
  | namedRecord hl _ => rw [hd] at hl; cases hl
  | namedUnion hl hm hw => rw [hd] at hl; cases hl; exact .union hm hw

theorem list_inv {t : Ty} {v : Val} (h : WT p (.list t) v) : ∃ vs, v = .list vs ∧ ∀ w ∈ vs, WT p t w := by
  cases h with | list h => exact ⟨_, rfl, h⟩

theorem set_inv {t : Ty} {v : Val} (h : WT p (.set t) v) : ∃ vs, v = .set vs ∧ ∀ w ∈ vs, WT p t w := by
  cases h with | set h => exact ⟨_, rfl, h⟩

theorem map_inv {k vt : Ty} {v : Val} (h : WT p (.map k vt) v) :
    ∃ es, v = .map es ∧ (∀ kv ∈ es, WT p k kv.1) ∧ ∀ kv ∈ es, WT p vt kv.2 := by
  cases h with | map h1 h2 => exact ⟨_, rfl, h1, h2⟩

theorem opt_inv {t : Ty} {v : Val} (h : WT p (.opt t) v) : v = .none ∨ ∃ w, v = .some w ∧ WT p t w := by
  cases h with
  | none => exact .inl rfl
  | some h => exact .inr ⟨_, rfl, h⟩

theorem bool_inv {v : Val} (h : WT p .boolean v) : ∃ b, v = .bool b := by
  cases h; exact ⟨_, rfl⟩

theorem handle_inv {nm : String} {v : Val} (h : WT p (.handle nm) v) : ∃ i, v = .handle i := by
  cases h; exact ⟨_, rfl⟩

/-- A value of a type whose number kind is that of integers is an integer. -/
theorem int_inv {t : Ty} {v : Val} (ht : t.numKind = Option.some NumKind.int) (h : WT p t v) : ∃ n, v = .int n := by
  cases h <;> simp_all [Ty.numKind]

theorem dec_inv {t : Ty} {q : Nat} {v : Val} (ht : t.numKind = Option.some (NumKind.dec q)) (h : WT p t v) :
    ∃ u, v = .dec u q := by
  cases h <;> simp_all [Ty.numKind]

theorem flt_inv {t : Ty} {f : Fmt} {v : Val} (ht : t.numKind = Option.some (NumKind.flt f)) (h : WT p t v) :
    ∃ b, v = .flt f b := by
  cases h <;> simp_all [Ty.numKind]

/-- A value of a type with no handle is no handle. -/
theorem not_handle {t : Ty} {v : Val} (ht : t.hasHandle = false) (h : WT p t v) : ∀ i, v ≠ .handle i := by
  intro i e; subst e; cases h; simp [Ty.hasHandle] at ht

end WT

theorem NumKind.ty_numKind (k : NumKind) : k.ty.numKind = some k := by
  cases k <;> simp [NumKind.ty, Ty.numKind]

theorem WT.numKind_ty {p : Program} {k : NumKind} {v : Val} :
    (∃ n, k = .int ∧ v = .int n) ∨ (∃ q u, k = .dec q ∧ v = .dec u q) ∨ (∃ f b, k = .flt f ∧ v = .flt f b) →
    WT p k.ty v := by
  rintro (⟨n, rfl, rfl⟩ | ⟨q, u, rfl, rfl⟩ | ⟨f, b, rfl, rfl⟩)
  · exact .integral n
  · exact .decimal
  · have := WT.float (p := p) (nm := "") (d := f.digits) (lo := 0) (hi := 0) (sup := []) (b := b)
    rwa [Fmt.ofDigits_digits] at this

/-! ## The handles inside a value -/

theorem mem_handlesList {i : HandleId} : ∀ {vs : List Val}, i ∈ Val.handlesList vs ↔ ∃ w ∈ vs, i ∈ w.handles
  | [] => by simp [Val.handlesList]
  | v :: vs => by
      simp only [Val.handlesList, List.mem_append, List.mem_cons, mem_handlesList]
      constructor
      · rintro (h | ⟨w, hw, hi⟩)
        · exact ⟨v, .inl rfl, h⟩
        · exact ⟨w, .inr hw, hi⟩
      · rintro ⟨w, rfl | hw, hi⟩
        · exact .inl hi
        · exact .inr ⟨w, hw, hi⟩

theorem mem_handlesFields {i : HandleId} : ∀ {fvs : List (String × Val)},
    i ∈ Val.handlesFields fvs ↔ ∃ p ∈ fvs, i ∈ p.2.handles
  | [] => by simp [Val.handlesFields]
  | (f, v) :: fvs => by
      simp only [Val.handlesFields, List.mem_append, List.mem_cons, mem_handlesFields]
      constructor
      · rintro (h | ⟨q, hq, hi⟩)
        · exact ⟨(f, v), .inl rfl, h⟩
        · exact ⟨q, .inr hq, hi⟩
      · rintro ⟨q, rfl | hq, hi⟩
        · exact .inl hi
        · exact .inr ⟨q, hq, hi⟩

theorem handlesList_append (as bs : List Val) :
    Val.handlesList (as ++ bs) = Val.handlesList as ++ Val.handlesList bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Val.handlesList, ih]

theorem handlesList_map (fvs : List (String × Val)) :
    Val.handlesFields fvs = Val.handlesList (fvs.map Prod.snd) := by
  induction fvs with
  | nil => rfl
  | cons p fvs ih => obtain ⟨f, v⟩ := p; simp [Val.handlesFields, Val.handlesList, ih]

theorem fieldsHaveHandle_lookup {f : String} {t : Ty} : ∀ {fts : List (String × Ty)},
    fieldsHaveHandle fts = false → fts.lookup f = some t → t.hasHandle = false
  | [], _, h => by simp at h
  | (g, t') :: fts, hp, h => by
      simp only [fieldsHaveHandle, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHaveHandle_lookup hp.2 h

theorem handlesList_nil : ∀ {vs : List Val}, (∀ w ∈ vs, w.handles = []) → Val.handlesList vs = []
  | [], _ => rfl
  | v :: vs, h => by
      rw [Val.handlesList, h v (List.mem_cons_self ..),
        handlesList_nil fun w hw => h w (List.mem_cons_of_mem _ hw)]; rfl

theorem handlesPairs_nil : ∀ {es : List (Val × Val)}, (∀ kv ∈ es, kv.1.handles = []) →
    (∀ kv ∈ es, kv.2.handles = []) → Val.handlesPairs es = []
  | [], _, _ => rfl
  | (k, v) :: es, hk, hv => by
      rw [Val.handlesPairs, hk (k, v) (List.mem_cons_self ..), hv (k, v) (List.mem_cons_self ..),
        handlesPairs_nil (fun kv h => hk kv (List.mem_cons_of_mem _ h))
          (fun kv h => hv kv (List.mem_cons_of_mem _ h))]; rfl

/-! ## A handle-free type holds no handle (T4, `Core.t4`) -/

mutual
/-- A value of a type that mentions no handle contains no handle (theorem T4, `Core.t4`). -/
theorem WT.handles_nil {p : Program} : ∀ {t : Ty} {v : Val}, WT p t v → t.hasHandle = false → v.handles = []
  | _, _, .range, _ | _, _, .integral _, _ | _, _, .position, _ | _, _, .decimal, _
  | _, _, .float, _ | _, _, .boolean _, _ | _, _, .enum _, _
  | _, _, .none _, _ => rfl
  | _, _, .record hf, h => by
      rw [Val.handles]; exact WTFields.handles_nil hf (by simpa [Ty.hasHandle] using h)
  | _, _, .union hl hw, h => by
      rw [Val.handles]; exact WT.handles_nil hw (fieldsHaveHandle_lookup (by simpa [Ty.hasHandle] using h) hl)
  | _, _, .some hw, h => by rw [Val.handles]; exact WT.handles_nil hw (by simpa [Ty.hasHandle] using h)
  | _, _, .list hw, h => by
      rw [Val.handles]; exact handlesList_nil fun w hm => WT.handles_nil (hw w hm) (by simpa [Ty.hasHandle] using h)
  | _, _, .set hw, h => by
      rw [Val.handles]; exact handlesList_nil fun w hm => WT.handles_nil (hw w hm) (by simpa [Ty.hasHandle] using h)
  | _, _, .map hk hv, h => by
      simp only [Ty.hasHandle, Bool.or_eq_false_iff] at h
      rw [Val.handles]
      exact handlesPairs_nil (fun kv hm => WT.handles_nil (hk kv hm) h.1) (fun kv hm => WT.handles_nil (hv kv hm) h.2)
  | _, _, .fn _ _ _ _ _ _ _ _ _ h7 _ hw _, _ => by rw [Val.handles]; exact WT.handles_nil hw h7
  | _, _, .iterList hw, h => by rw [Val.handles]; exact WT.handles_nil hw (by simpa [Ty.hasHandle] using h)
  | _, _, .handle, h => by simp [Ty.hasHandle] at h
  | _, _, .namedRecord hl hf, h => by
      simp only [Ty.hasHandle] at h
      have hd := fieldsHaveHandle_lookup_false h hl
      simp only [Ty.hasHandle] at hd
      rw [Val.handles]; exact WTFields.handles_nil hf (by rw [fieldsHaveHandle_closeFields h]; exact hd)
  | _, _, .namedUnion hl ht hw, h => by
      simp only [Ty.hasHandle] at h
      have hd := fieldsHaveHandle_lookup_false h hl
      simp only [Ty.hasHandle] at hd
      rw [Val.handles]
      exact WT.handles_nil hw (fieldsHaveHandle_lookup (by rw [fieldsHaveHandle_closeFields h]; exact hd) ht)

theorem WTFields.handles_nil {p : Program} : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    WTFields p fts fvs → fieldsHaveHandle fts = false → Val.handlesFields fvs = []
  | _, _, .nil, _ => rfl
  | _, _, .cons hw rest, h => by
      simp only [fieldsHaveHandle, Bool.or_eq_false_iff] at h
      rw [Val.handlesFields, WT.handles_nil hw h.1, WTFields.handles_nil rest h.2]; rfl
end


/-! ## `fits` keeps the shape -/

theorem fieldsFit_lookup : ∀ {fa fb : List (String × Ty)}, fieldsFit fa fb = true →
    ∀ {f : String} {tb : Ty}, fb.lookup f = some tb → ∃ ta, fa.lookup f = some ta ∧ fits ta tb = true
  | [], [], _, _, _, h => by simp at h
  | (g, a) :: fa, (g', b) :: fb, h, f, tb, ht => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := h
      by_cases hfg : f = g
      · subst hfg; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at ht ⊢
        subst ht; exact ⟨a, rfl, hab⟩
      · have e : (f == g) = false := by simpa using hfg
        simp only [List.lookup_cons, e] at ht ⊢
        exact fieldsFit_lookup hrest ht
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [fieldsFit] at h

theorem fieldsFit_lookup' : ∀ {fa fb : List (String × Ty)}, fieldsFit fa fb = true →
    ∀ {f : String} {ta : Ty}, fa.lookup f = some ta → ∃ tb, fb.lookup f = some tb ∧ fits ta tb = true
  | [], [], _, _, _, h => by simp at h
  | (g, a) :: fa, (g', b) :: fb, h, f, ta, ht => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := h
      by_cases hfg : f = g
      · subst hfg; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at ht ⊢
        subst ht; exact ⟨b, rfl, hab⟩
      · have e : (f == g) = false := by simpa using hfg
        simp only [List.lookup_cons, e] at ht ⊢
        exact fieldsFit_lookup' hrest ht
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [fieldsFit] at h

mutual
theorem fits_wt {p : Program} : ∀ {a b : Ty} {v : Val}, WT p a v → fits a b = true → WT p b v
  | _, b, _, .range, h => by cases b <;> simp [fits] at h <;> first | exact .range | exact .integral _
  | _, b, _, .integral _, h => by cases b <;> simp [fits] at h <;> first | exact .range | exact .integral _
  | _, b, _, .position, h => by
      cases b <;> simp [fits] at h
      all_goals first | exact .range | exact .integral _ | (subst h; exact .position)
  | _, b, _, .decimal, h => by cases b <;> simp [fits] at h; obtain ⟨rfl, -⟩ := h; exact .decimal
  | _, b, _, .float, h => by cases b <;> simp [fits] at h; rw [h.1]; exact .float
  | _, b, _, .boolean _, h => by cases b <;> simp [fits] at h; exact .boolean _
  | _, b, _, .enum ho, h => by cases b <;> simp [fits] at h; obtain ⟨rfl, rfl⟩ := h; exact .enum ho
  | _, b, _, .record hf, h => by
      cases b <;> simp [fits] at h
      obtain ⟨rfl, h⟩ := h
      exact .record (fieldsFit_wt hf h)
  | _, b, _, .union hl hw, h => by
      cases b <;> simp [fits] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨tb, hlb, hfb⟩ := fieldsFit_lookup' h hl
      exact .union hlb (fits_wt hw hfb)
  | _, b, _, .none _, h => by cases b <;> simp [fits] at h; exact .none _
  | _, b, _, .some hw, h => by cases b <;> simp [fits] at h; exact .some (fits_wt hw h)
  | _, b, _, .list hw, h => by cases b <;> simp [fits] at h; exact .list fun w hm => fits_wt (hw w hm) h
  | _, b, _, .set hw, h => by cases b <;> simp [fits] at h; exact .set fun w hm => fits_wt (hw w hm) h
  | _, b, _, .map hk hw, h => by
      cases b <;> simp [fits] at h
      exact .map (fun kv hm => fits_wt (hk kv hm) h.1) (fun kv hm => fits_wt (hw kv hm) h.2)
  | _, b, _, .fn fn envP rest h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, h => by
      cases b <;> simp only [fits, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, Bool.false_eq_true] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hi⟩, hc⟩ := h
      exact .fn fn envP rest h1 h2 h3 h4 h5 h6 h7 h8 h9 (PanicSet.fitsFx_trans h10 hi hc)
  | _, b, _, .iterList hs, h => by cases b <;> simp [fits] at h; subst h; exact .iterList hs
  | _, b, _, .handle, h => by cases b <;> simp [fits] at h; subst h; exact .handle
  | _, b, _, .namedRecord hl hf, h => by
      cases b <;> simp [fits] at h; obtain ⟨rfl, rfl⟩ := h; exact .namedRecord hl hf
  | _, b, _, .namedUnion hl ht hw, h => by
      cases b <;> simp [fits] at h; obtain ⟨rfl, rfl⟩ := h; exact .namedUnion hl ht hw

theorem fieldsFit_wt {p : Program} : ∀ {fa fb : List (String × Ty)} {fvs : List (String × Val)},
    WTFields p fa fvs → fieldsFit fa fb = true → WTFields p fb fvs
  | [], [], _, .nil, _ => .nil
  | _, [], _, .cons _ _, h => by simp [fieldsFit] at h
  | [], _ :: _, _, .nil, h => by simp [fieldsFit] at h
  | (f, a) :: fa, (g, b) :: fb, _, .cons hv rest, h => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := h
      exact .cons (fits_wt hv hab) (fieldsFit_wt rest hrest)
end

/-! ## `conform` on a value of the type's shape -/

/-- A list keeps its length. -/
def SameLen (v w : Val) : Prop := ∀ vs, v = .list vs → ∃ ws, w = .list ws ∧ ws.length = vs.length

/-- What `conform t` does to a value of `t`'s shape: a value of that shape, a list of the same
length, and the same position (an integer is returned unchanged). -/
def ConfPost (p : Program) (t : Ty) (v w : Val) : Prop :=
  WT p t w ∧ SameLen v w ∧ (t.positionList?.isSome → w = v)

theorem SameLen.refl (v : Val) : SameLen v v := fun _ h => ⟨_, h, rfl⟩

theorem all2_wt_mem {p : Program} {t : Ty} {l bs : List Val} (h : All2 (fun _ b => WT p t b) l bs) :
    ∀ b ∈ bs, WT p t b := fun b hb => by
  obtain ⟨a, _, hr⟩ := h.mem_right b hb; exact hr

mutual
/-- **`conform` is never stuck on a value of the type's shape**: it returns a value of that
shape or raises `RangeOverflow`, and leaves the state alone. -/
theorem conform_ok {p : Program} : ∀ {t : Ty} {v : Val} (s0 : St), WT p t v →
    Hoare (· = s0) (conform t v) (fun w s => s = s0 ∧ ConfPost p t v w)
      (fun e s => s = s0 ∧ e = .panic (.runtime .rangeOverflow))
  | _, _, s0, .range => by
      rw [conform]
      refine Hoare.ite' (fun _ => ?_) (fun _ => ?_)
      · exact Hoare.pure' fun _ h => ⟨h, .range, SameLen.refl _, fun _ => rfl⟩
      · exact Hoare.raise' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .integral _ => by
      rw [conform]; exact Hoare.pure' fun _ h => ⟨h, .integral _, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .position => by
      rw [conform]; exact Hoare.pure' fun _ h => ⟨h, .position, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .decimal => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine Hoare.ite' (fun _ => ?_) (fun _ => ?_)
      · exact Hoare.pure' fun _ h => ⟨h, .decimal, SameLen.refl _, fun _ => rfl⟩
      · exact Hoare.raise' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .float => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split
      · refine Hoare.ite' (fun _ => ?_) (fun _ => Hoare.raise' fun _ h => ⟨h, rfl⟩)
        exact Hoare.pure' fun _ h => ⟨h, .float, (fun _ h => by cases h), fun h => by simp [Ty.positionList?] at h⟩
      · exact Hoare.raise' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .boolean _ => by
      rw [conform]; exact Hoare.pure' fun _ h => ⟨h, .boolean _, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .enum ho => by
      rw [conform]; rw [if_pos ⟨by simp, ho⟩]
      exact Hoare.pure' fun _ h => ⟨h, .enum ho, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .record hf => by
      rw [conform]; simp only [beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_ok s0 hf) fun _ _ ⟨e, h⟩ =>
        ⟨e, .record h, (fun _ h => by cases h), fun h => by simp [Ty.positionList?] at h⟩)
  | _, _, s0, .union ht hp => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conformMember_ok s0 ht hp) fun _ _ ⟨e, h⟩ =>
        ⟨e, .union ht h, (fun _ h => by cases h), fun h => by simp [Ty.positionList?] at h⟩)
  | _, _, s0, .none _ => by
      rw [conform]; exact Hoare.pure' fun _ h => ⟨h, .none _, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .some (t := t) hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (conform_ok s0 hw) fun _ _ ⟨e, h1, _, h3⟩ =>
        ⟨e, .some h1, (fun _ h => by cases h), fun hp => ?_⟩)
      have : t.positionList?.isSome = true := by cases t <;> simp_all [Ty.positionList?]
      rw [h3 this]
  | _, _, s0, .list hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => WT p _ b) fun w hm =>
        Hoare.post (conform_ok s0 (hw w hm)) fun _ _ ⟨e, h, _⟩ => ⟨e, h⟩) fun _ _ ⟨e, h⟩ => ?_)
      exact ⟨e, .list (all2_wt_mem h), (fun _ hv => by cases hv; exact ⟨_, rfl, h.length'.symm⟩),
        fun h => by simp [Ty.positionList?] at h⟩
  | _, _, s0, .set hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => WT p _ b) fun w hm =>
        Hoare.post (conform_ok s0 (hw w hm)) fun _ _ ⟨e, h, _⟩ => ⟨e, h⟩) fun _ _ ⟨e, h⟩ => ?_)
      exact ⟨e, .set (all2_wt_mem h), (fun _ hv => by cases hv), fun h => by simp [Ty.positionList?] at h⟩
  | _, _, s0, .map (k := kt) (v := vt) hk hv => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => WT p kt b.1 ∧ WT p vt b.2) fun kv hm => ?_)
        fun _ _ ⟨e, h⟩ => ?_)
      · refine Hoare.bind' (conform_ok s0 (hk kv hm)) fun k' => ?_
        refine Hoare.bind' (Hoare.keep (R := ConfPost p kt kv.1 k') (conform_ok s0 (hv kv hm))) fun v' => ?_
        exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, h1.1, h2.1⟩
      · refine ⟨e, .map (fun kv hkv => ?_) (fun kv hkv => ?_), (fun _ hv => by cases hv),
          fun h => by simp [Ty.positionList?] at h⟩
        · obtain ⟨a, _, hr⟩ := h.mem_right kv hkv; exact hr.1
        · obtain ⟨a, _, hr⟩ := h.mem_right kv hkv; exact hr.2
  | _, _, s0, .fn fn envP rest h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      rw [conform, if_pos (by simp [WT.handles_nil h9 h7])]
      exact Hoare.pure' fun _ h => ⟨h, .fn fn envP rest h1 h2 h3 h4 h5 h6 h7 h8 h9 h10, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .iterList hs => by
      obtain ⟨xs, rfl, hw⟩ := hs.list_inv
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => WT p _ b) fun w hm =>
        Hoare.post (conform_ok s0 (hw w hm)) fun _ _ ⟨e, h, _⟩ => ⟨e, h⟩) fun _ _ ⟨e, h⟩ => ?_)
      exact ⟨e, .iterList (.list (all2_wt_mem h)), (fun _ hv => by cases hv),
        fun h => by simp [Ty.positionList?] at h⟩
  | _, _, s0, .handle => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, .handle, SameLen.refl _, fun _ => rfl⟩
  | _, _, s0, .namedRecord hl hf => by
      rw [conform]; simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_ok s0 hf) fun _ _ ⟨e, h⟩ =>
        ⟨e, .namedRecord hl h, (fun _ h => by cases h), fun h => by simp [Ty.positionList?] at h⟩)
  | _, _, s0, .namedUnion hl ht hp => by
      rw [conform]; simp only [hl]
      exact Hoare.map' (Hoare.post (conformMember_ok s0 ht hp) fun _ _ ⟨e, h⟩ =>
        ⟨e, .namedUnion hl ht h, (fun _ h => by cases h), fun h => by simp [Ty.positionList?] at h⟩)
termination_by t v s0 h => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformFields_ok {p : Program} : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)} (s0 : St),
    WTFields p fts fvs →
    Hoare (· = s0) (conformFields fts fvs) (fun fvs' s => s = s0 ∧ WTFields p fts fvs')
      (fun e s => s = s0 ∧ e = .panic (.runtime .rangeOverflow))
  | _, _, s0, .nil => by rw [conformFields]; exact Hoare.pure' fun _ h => ⟨h, .nil⟩
  | _, _, s0, .cons h hs => by
      rw [conformFields]; simp only [beq_self_eq_true, ↓reduceIte]
      refine Hoare.bind' (conform_ok s0 h) fun v' => ?_
      refine Hoare.bind' (Hoare.keep (R := ConfPost p _ _ v') (conformFields_ok s0 hs)) fun fvs' => ?_
      exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, .cons h1.1 h2⟩

termination_by fts fvs s0 h => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformMember_ok {p : Program} : ∀ {tag : String} {v : Val} {ms : List (String × Ty)} {t : Ty} (s0 : St),
    ms.lookup tag = some t → WT p t v →
    Hoare (· = s0) (conformMember tag v ms) (fun w s => s = s0 ∧ WT p t w)
      (fun e s => s = s0 ∧ e = .panic (.runtime .rangeOverflow))
  | _, _, [], _, _, ht, _ => by simp at ht
  | tag, v, (m, t') :: ms, t, s0, ht, hp => by
      rw [conformMember]
      simp only [List.lookup_cons] at ht
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht ⊢
        subst ht
        exact Hoare.post (conform_ok s0 hp) fun _ _ ⟨e, h, _⟩ => ⟨e, h⟩
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases h : tag == m
          · rfl
          · exact absurd (by simp at h; exact h.symm) hm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        exact conformMember_ok s0 ht hp
termination_by tag v ms t s0 ht hp => (sizeOf v, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end


theorem handlesList_of_all2 : ∀ {l bs : List Val}, All2 (fun a b => b.handles = a.handles) l bs →
    Val.handlesList bs = Val.handlesList l
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [Val.handlesList, h, handlesList_of_all2 hs]

theorem handlesPairs_of_all2 : ∀ {l bs : List (Val × Val)},
    All2 (fun a b => b.1.handles = a.1.handles ∧ b.2.handles = a.2.handles) l bs →
    Val.handlesPairs bs = Val.handlesPairs l
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [Val.handlesPairs, h.1, h.2, handlesPairs_of_all2 hs]

mutual
/-- **`conform` keeps the handles**: binding a value to its type changes numbers (a range
check, a float's zero), never which handles it holds, nor their order. -/
theorem conform_handles {p : Program} : ∀ {t : Ty} {v : Val} (s0 : St), WT p t v →
    Hoare (· = s0) (conform t v) (fun w s => s = s0 ∧ w.handles = v.handles) (fun _ s => s = s0)
  | _, _, s0, .range => by
      rw [conform]
      refine Hoare.ite' (fun _ => ?_) (fun _ => ?_)
      · exact Hoare.pure' fun _ h => ⟨h, rfl⟩
      · exact Hoare.raise' fun _ h => h
  | _, _, s0, .integral _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .position => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .decimal => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine Hoare.ite' (fun _ => ?_) (fun _ => ?_)
      · exact Hoare.pure' fun _ h => ⟨h, rfl⟩
      · exact Hoare.raise' fun _ h => h
  | _, _, s0, .float => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split
      · refine Hoare.ite' (fun _ => ?_) (fun _ => ?_)
        · exact Hoare.pure' fun _ h => ⟨h, rfl⟩
        · exact Hoare.raise' fun _ h => h
      · exact Hoare.raise' fun _ h => h
  | _, _, s0, .boolean _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .enum ho => by
      rw [conform]; rw [if_pos ⟨by simp, ho⟩]
      exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .record hf => by
      rw [conform]; simp only [beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_handles s0 hf) fun _ _ ⟨e, h⟩ =>
        ⟨e, by simp only [Val.handles]; exact h⟩)
  | _, _, s0, .union ht hp => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conformMember_handles s0 ht hp) fun _ _ ⟨e, h⟩ =>
        ⟨e, by simp only [Val.handles]; exact h⟩)
  | _, _, s0, .none _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .some hw => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conform_handles s0 hw) fun _ _ ⟨e, h⟩ =>
        ⟨e, by simp only [Val.handles]; exact h⟩)
  | _, _, s0, .list hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun a b => b.handles = a.handles) fun w hm =>
        conform_handles s0 (hw w hm)) fun _ _ ⟨e, h⟩ => ?_)
      exact ⟨e, by simp only [Val.handles]; exact handlesList_of_all2 h⟩
  | _, _, s0, .set hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun a b => b.handles = a.handles) fun w hm =>
        conform_handles s0 (hw w hm)) fun _ _ ⟨e, h⟩ => ?_)
      exact ⟨e, by simp only [Val.handles]; exact handlesList_of_all2 h⟩
  | _, _, s0, .map (k := kt) (v := vt) hk hv => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2
        (R := fun a b => b.1.handles = a.1.handles ∧ b.2.handles = a.2.handles) fun kv hm => ?_)
        fun _ _ ⟨e, h⟩ => ⟨e, by simp only [Val.handles]; exact handlesPairs_of_all2 h⟩)
      refine Hoare.bind' (conform_handles s0 (hk kv hm)) fun k' => ?_
      refine Hoare.bind' (Hoare.keep (R := k'.handles = kv.1.handles) (conform_handles s0 (hv kv hm)))
        fun v' => ?_
      · exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, h1, h2⟩
  | _, _, s0, .fn _ _ _ _ _ _ _ _ _ h7 _ h9 _ => by
      rw [conform, if_pos (by simp [WT.handles_nil h9 h7])]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .iterList hs => by
      obtain ⟨xs, rfl, hw⟩ := hs.list_inv
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun a b => b.handles = a.handles) fun w hm =>
        conform_handles s0 (hw w hm)) fun _ _ ⟨e, h⟩ => ?_)
      exact ⟨e, by simp only [Val.handles]; exact handlesList_of_all2 h⟩
  | _, _, s0, .handle => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .namedRecord hl hf => by
      rw [conform]; simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_handles s0 hf) fun _ _ ⟨e, h⟩ =>
        ⟨e, by simp only [Val.handles]; exact h⟩)
  | _, _, s0, .namedUnion hl ht hp => by
      rw [conform]; simp only [hl]
      exact Hoare.map' (Hoare.post (conformMember_handles s0 ht hp) fun _ _ ⟨e, h⟩ =>
        ⟨e, by simp only [Val.handles]; exact h⟩)
termination_by t v s0 h => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformFields_handles {p : Program} : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)} (s0 : St),
    WTFields p fts fvs →
    Hoare (· = s0) (conformFields fts fvs) (fun fvs' s => s = s0 ∧ Val.handlesFields fvs' = Val.handlesFields fvs)
      (fun _ s => s = s0)
  | _, _, s0, .nil => by rw [conformFields]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .cons h hs => by
      rw [conformFields]; simp only [beq_self_eq_true, ↓reduceIte]
      refine Hoare.bind' (conform_handles s0 h) fun v' => ?_
      refine Hoare.bind' (Hoare.keep (R := v'.handles = _) (conformFields_handles s0 hs)) fun fvs' => ?_
      exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, by simp only [Val.handlesFields, h1, h2]⟩

termination_by fts fvs s0 h => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformMember_handles {p : Program} : ∀ {tag : String} {v : Val} {ms : List (String × Ty)} {t : Ty}
    (s0 : St), ms.lookup tag = some t → WT p t v →
    Hoare (· = s0) (conformMember tag v ms) (fun w s => s = s0 ∧ w.handles = v.handles) (fun _ s => s = s0)
  | _, _, [], _, _, ht, _ => by simp at ht
  | tag, v, (m, t') :: ms, t, s0, ht, hp => by
      rw [conformMember]
      simp only [List.lookup_cons] at ht
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht ⊢
        subst ht
        exact conform_handles s0 hp
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases h : tag == m
          · rfl
          · exact absurd (by simp at h; exact h.symm) hm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        exact conformMember_handles s0 ht hp
termination_by tag v ms t s0 ht hp => (sizeOf v, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end


/-- A value `conform` returns unchanged: already bound to the type (a call's result is, `callFn`
conforms it). -/
def Conformed (t : Ty) (v : Val) : Prop := ∀ s, (ExceptT.run (conform t v)).run s = (.ok v, s)

def ConformedFields (fts : List (String × Ty)) (fvs : List (String × Val)) : Prop :=
  ∀ s, (ExceptT.run (conformFields fts fvs)).run s = (.ok fvs, s)

theorem run_bind_eq' {α β : Type} (x : M α) (f : α → M β) (s : St) :
    (ExceptT.run (x >>= f)).run s = (match (ExceptT.run x).run s with
      | (.ok a, s1) => (ExceptT.run (f a)).run s1
      | (.error e, s1) => (.error e, s1)) := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases h : (ExceptT.run x).run s with ⟨r, s1⟩
  cases r <;> rfl

theorem run_map_eq' {α β : Type} (f : α → β) (x : M α) (s : St) :
    (ExceptT.run (f <$> x)).run s = (match (ExceptT.run x).run s with
      | (.ok a, s1) => (.ok (f a), s1)
      | (.error e, s1) => (.error e, s1)) := by
  rw [← bind_pure_comp, run_bind_eq']
  rcases h : (ExceptT.run x).run s with ⟨r, s1⟩
  cases r <;> rfl

theorem mapM_conformed {γ : Type} {f : γ → M γ} : ∀ {bs : List γ}, (∀ b ∈ bs, ∀ s, (ExceptT.run (f b)).run s = (.ok b, s)) →
    ∀ s, (ExceptT.run (bs.mapM f)).run s = (.ok bs, s)
  | [], _, s => rfl
  | b :: bs, h, s => by
      rw [List.mapM_cons, run_bind_eq', h b (.head _) s]
      dsimp only
      rw [run_bind_eq', mapM_conformed (fun c hc => h c (.tail _ hc)) s]
      rfl

theorem all2_mem_right' {R : α → β → Prop} {l : List α} {bs : List β} (h : All2 R l bs) :
    ∀ b ∈ bs, ∃ a, R a b := fun b hb => by obtain ⟨a, _, hr⟩ := h.mem_right b hb; exact ⟨a, hr⟩

mutual
/-- **`conform` is idempotent**: what it returns, it returns unchanged. -/
theorem conform_idem {p : Program} : ∀ {t : Ty} {v : Val} (s0 : St), WT p t v →
    Hoare (· = s0) (conform t v) (fun w s => s = s0 ∧ Conformed t w) (fun _ s => s = s0)
  | _, _, s0, .range (lo := lo) (hi := hi) (n := n) => by
      rw [conform]
      refine Hoare.ite' (fun hr => ?_) (fun _ => ?_)
      · exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform, if_pos hr]; rfl⟩
      · exact Hoare.raise' fun _ h => h
  | _, _, s0, .integral _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform]; rfl⟩
  | _, _, s0, .position => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform]; rfl⟩
  | _, _, s0, .decimal => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine Hoare.ite' (fun hr => ?_) (fun _ => ?_)
      · exact Hoare.pure' fun _ h => ⟨h, fun s => by
          rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rw [if_pos hr]; rfl⟩
      · exact Hoare.raise' fun _ h => h
  | _, _, s0, .float => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i b' hb
        refine Hoare.ite' (fun hr => ?_) (fun _ => ?_)
        · exact Hoare.pure' fun _ h => ⟨h, fun s => by
            rw [conform, normFloat_idem hb]; dsimp only; rw [if_pos hr]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl⟩
        · exact Hoare.raise' fun _ h => h
      · exact Hoare.raise' fun _ h => h
  | _, _, s0, .boolean _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform]; rfl⟩
  | _, _, s0, .enum ho => by
      rw [conform]; rw [if_pos ⟨by simp, ho⟩]
      exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform, if_pos ⟨by simp, ho⟩]; rfl⟩
  | _, _, s0, .record (nm := nm) hf => by
      rw [conform]; simp only [beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_idem s0 hf) fun fvs' _ ⟨e, h⟩ =>
        ⟨e, fun s => by
          rw [conform]; simp only [beq_self_eq_true, ↓reduceIte]
          show (ExceptT.run (Val.record nm <$> conformFields _ fvs')).run s = _
          rw [run_map_eq', h s]⟩)
  | _, _, s0, .union (tag := tag) ht hp => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conformMember_idem s0 ht hp) fun w _ ⟨e, h⟩ =>
        ⟨e, fun s => by
          rw [conform]
          show (ExceptT.run (Val.tagged tag <$> conformMember tag w _)).run s = _
          rw [run_map_eq', h s]⟩)
  | _, _, s0, .none _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform]; rfl⟩
  | _, _, s0, .some hw => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conform_idem s0 hw) fun w _ ⟨e, h⟩ =>
        ⟨e, fun s => by
          rw [conform]
          show (ExceptT.run (Val.some <$> conform _ w)).run s = _
          rw [run_map_eq', h s]⟩)
  | _, _, s0, .list (t := t) hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => Conformed t b) fun w hm =>
        conform_idem s0 (hw w hm)) fun bs _ ⟨e, h⟩ => ⟨e, fun s => ?_⟩)
      rw [conform]
      show (ExceptT.run (Val.list <$> bs.mapM (conform t))).run s = _
      rw [run_map_eq', mapM_conformed (fun b hb => by obtain ⟨_, hr⟩ := all2_mem_right' h b hb; exact hr) s]
  | _, _, s0, .set (t := t) hw => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => Conformed t b) fun w hm =>
        conform_idem s0 (hw w hm)) fun bs _ ⟨e, h⟩ => ⟨e, fun s => ?_⟩)
      rw [conform]
      show (ExceptT.run (Val.set <$> bs.mapM (conform t))).run s = _
      rw [run_map_eq', mapM_conformed (fun b hb => by obtain ⟨_, hr⟩ := all2_mem_right' h b hb; exact hr) s]
  | _, _, s0, .map (k := kt) (v := vt) hk hv => by
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2
        (R := fun _ b => Conformed kt b.1 ∧ Conformed vt b.2) fun kv hm => ?_)
        fun bs _ ⟨e, h⟩ => ⟨e, fun s => ?_⟩)
      · refine Hoare.bind' (conform_idem s0 (hk kv hm)) fun k' => ?_
        refine Hoare.bind' (Hoare.keep (R := Conformed kt k') (conform_idem s0 (hv kv hm))) fun v' => ?_
        exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, h1, h2⟩
      · rw [conform]
        rw [run_map_eq', mapM_conformed (fun b hb s => ?_) s]
        obtain ⟨_, h1, h2⟩ := all2_mem_right' h b hb
        try dsimp only
        rw [run_bind_eq', h1 s]; dsimp only; rw [run_bind_eq', h2 s]; rfl
  | _, _, s0, .fn _ _ _ _ _ _ _ _ _ h7 _ h9 _ => by
      have he := WT.handles_nil h9 h7
      rw [conform, if_pos (by simp [he])]
      exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform, if_pos (by simp [he])]; rfl⟩
  | _, _, s0, .iterList (t := t) (k := k) hs => by
      obtain ⟨xs, rfl, hw⟩ := hs.list_inv
      rw [conform]
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (R := fun _ b => Conformed t b) fun w hm =>
        conform_idem s0 (hw w hm)) fun bs _ ⟨e, h⟩ => ⟨e, fun s => ?_⟩)
      rw [conform]
      show (ExceptT.run ((fun ys => Val.iter (.list ys) k) <$> bs.mapM (conform t))).run s = _
      rw [run_map_eq', mapM_conformed (fun b hb => by obtain ⟨_, hr⟩ := all2_mem_right' h b hb; exact hr) s]
  | _, _, s0, .handle => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conform]; rfl⟩
  | _, _, s0, .namedRecord (nm := nm) hl hf => by
      rw [conform]; simp only [hl, beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_idem s0 hf) fun fvs' _ ⟨e, h⟩ =>
        ⟨e, fun s => by
          rw [conform]; simp only [hl, beq_self_eq_true, ↓reduceIte]
          show (ExceptT.run (Val.record nm <$> conformFields _ fvs')).run s = _
          rw [run_map_eq', h s]⟩)
  | _, _, s0, .namedUnion (tag := tag) hl ht hp => by
      rw [conform]; simp only [hl]
      exact Hoare.map' (Hoare.post (conformMember_idem s0 ht hp) fun w _ ⟨e, h⟩ =>
        ⟨e, fun s => by
          rw [conform]; simp only [hl]
          show (ExceptT.run (Val.tagged tag <$> conformMember tag w _)).run s = _
          rw [run_map_eq', h s]⟩)
termination_by t v s0 h => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformFields_idem {p : Program} : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)} (s0 : St),
    WTFields p fts fvs →
    Hoare (· = s0) (conformFields fts fvs) (fun fvs' s => s = s0 ∧ ConformedFields fts fvs') (fun _ s => s = s0)
  | _, _, s0, .nil => by
      rw [conformFields]; exact Hoare.pure' fun _ h => ⟨h, fun s => by rw [conformFields]; rfl⟩
  | _, _, s0, .cons (f := f) h hs => by
      rw [conformFields]; simp only [beq_self_eq_true, ↓reduceIte]
      refine Hoare.bind' (conform_idem s0 h) fun v' => ?_
      refine Hoare.bind' (Hoare.keep (R := Conformed _ v') (conformFields_idem s0 hs)) fun fvs' => ?_
      exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, fun s => by
        rw [conformFields]; simp only [beq_self_eq_true, ↓reduceIte]
        rw [run_bind_eq', h1 s]; dsimp only; rw [run_bind_eq', h2 s]; rfl⟩

termination_by fts fvs s0 h => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformMember_idem {p : Program} : ∀ {tag : String} {v : Val} {ms : List (String × Ty)} {t : Ty}
    (s0 : St), ms.lookup tag = some t → WT p t v →
    Hoare (· = s0) (conformMember tag v ms) (fun w s => s = s0 ∧ ∀ s1,
      (ExceptT.run (conformMember tag w ms)).run s1 = (.ok w, s1)) (fun _ s => s = s0)
  | _, _, [], _, _, ht, _ => by simp at ht
  | tag, v, (m, t') :: ms, t, s0, ht, hp => by
      simp only [List.lookup_cons] at ht
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        rw [conformMember]; simp only [beq_self_eq_true, ↓reduceIte]
        exact Hoare.post (conform_idem s0 hp) fun w _ ⟨e, h⟩ => ⟨e, fun s1 => by
          rw [conformMember]; simp only [beq_self_eq_true, ↓reduceIte]; exact h s1⟩
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases h : tag == m
          · rfl
          · exact absurd (by simp at h; exact h.symm) hm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ht
        rw [conformMember]; simp only [h1, Bool.false_eq_true, ↓reduceIte]
        exact Hoare.post (conformMember_idem s0 ht hp) fun w _ ⟨e, h⟩ => ⟨e, fun s1 => by
          rw [conformMember]; simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact h s1⟩
termination_by tag v ms t s0 ht hp => (sizeOf v, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end

/-! ## Literals -/

mutual
theorem valFitsS_wt {p : Program} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → WT p t v) :
    ∀ {t : Ty} {v : Val}, valFitsS rec t v = true → WT p t v
  | t, v, h => by
    by_cases hn : ∃ n g, t = .named n g
    · obtain ⟨n, g, rfl⟩ := hn
      rcases valFitsS_named h with ⟨m, fts, hu, hr⟩ | ⟨m, ms, hu, hr⟩
      · exact WT.named_of_record hu (hrec hr)
      · exact WT.named_of_union hu (hrec hr)
    unfold valFitsS at h
    split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h)
    all_goals first
      | exact .range
      | exact .integral _
      | (subst h; exact .decimal)
      | (obtain ⟨rfl, -⟩ := h; exact .float)
      | exact .boolean _
      | (obtain ⟨rfl, ho⟩ := h; exact .enum ho)
      | (obtain ⟨rfl, hf⟩ := h; exact .record (fieldValsFitS_wt hrec hf))
      | (obtain ⟨t, hl, hw⟩ := memberFitsS_wt hrec h; exact .union hl hw)
      | exact .none _
      | exact .some (valFitsS_wt hrec h)
      | exact .list fun w hw => valFitsS_wt hrec (List.all_eq_true.mp h w hw)
      | exact .set fun w hw => valFitsS_wt hrec (List.all_eq_true.mp h.1.2 w hw)
      | exact .map (fun kv hkv => valFitsS_wt hrec ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.1.2 kv hkv)).1)
          (fun kv hkv => valFitsS_wt hrec ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.1.2 kv hkv)).2)
      | (exfalso; exact hn ⟨_, _, rfl⟩)
      | simp at h

theorem fieldValsFitS_wt {p : Program} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → WT p t v) : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    fieldValsFitS rec fts fvs = true → WTFields p fts fvs
  | [], [], _ => .nil
  | (f, t) :: fts, (g, v) :: fvs, h => by
      simp only [fieldValsFitS, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .cons (valFitsS_wt hrec h1) (fieldValsFitS_wt hrec h2)
  | [], _ :: _, h | _ :: _, [], h => by simp [fieldValsFitS] at h

theorem memberFitsS_wt {p : Program} {rec : Ty → Val → Bool}
    (hrec : ∀ {t : Ty} {v : Val}, rec t v = true → WT p t v) {tag : String} {v : Val} : ∀ {ms : List (String × Ty)},
    memberFitsS rec tag v ms = true → ∃ t, ms.lookup tag = some t ∧ WT p t v
  | [], h => by simp [memberFitsS] at h
  | (m, t) :: ms, h => by
      unfold memberFitsS at h
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte] at h
        exact ⟨t, by simp [List.lookup_cons], valFitsS_wt hrec h⟩
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases h : tag == m
          · rfl
          · exact absurd (by simp at h; exact h.symm) hm
        simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨t', hl, hw⟩ := memberFitsS_wt hrec h
        exact ⟨t', by simp only [List.lookup_cons, h2]; exact hl, hw⟩
end

/-- A literal that fits within `n` unfoldings has the shape of its type. -/
theorem valFitsN_wt {p : Program} : ∀ (n : Nat) {t : Ty} {v : Val}, valFitsN n t v = true → WT p t v
  | 0, _, _, h => by simp [valFitsN] at h
  | n + 1, _, _, h => valFitsS_wt (fun h' => valFitsN_wt n h') h

theorem valFits_wt {p : Program} {t : Ty} {v : Val} (h : valFits t v = true) : WT p t v :=
  valFitsN_wt _ h

/-- A literal `check` accepts has the shape of its type. -/
theorem literalFits_wt {p : Program} {t : Ty} {v : Val} (h : literalFits p t v = true) : WT p t v := by
  unfold literalFits at h
  split at h
  · rename_i ps r i c f env
    unfold closureFits at h
    split at h
    · rename_i fn hfind
      split at h
      · rename_i envP rest hps
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
        refine .fn fn envP rest hfind hps h1 h2 h3 h5 h4 ?_ (valFits_wt h7) h8
        cases hr : r.hasPosition
        · rfl
        · rw [h2] at h6; simp [hr] at h6
      · simp at h
    · simp at h
  · exact valFits_wt h

/-! ## Ordered values compare -/

mutual
theorem cmpVal_isSome {p : Program} {t : Ty} {a b : Val} (ht : t.ordered = true) (ha : WT p t a)
    (hb : WT p t b) : (cmpVal a b).isSome = true := by
  cases ha with
  | record hfa =>
      cases hb with
      | record hfb =>
          simp only [Ty.ordered] at ht
          simp only [cmpVal, beq_self_eq_true, if_true]
          exact cmpFields_isSome ht hfa hfb
  | list hwa =>
      cases hb with
      | list hwb =>
          simp only [Ty.ordered] at ht
          simp only [cmpVal]
          exact cmpList_isSome ht _ _ hwa hwb
  | _ => cases hb <;> simp_all [Ty.ordered, cmpVal] <;> split <;> rfl
termination_by sizeOf a

theorem cmpList_isSome {p : Program} {t : Ty} (ht : t.ordered = true) :
    ∀ (as bs : List Val), (∀ w ∈ as, WT p t w) → (∀ w ∈ bs, WT p t w) →
      (cmpList as bs).isSome = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: as, b :: bs, ha, hb => by
      have h1 := cmpVal_isSome ht (ha a (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..))
      simp only [cmpList]
      split
      · exact cmpList_isSome ht as bs (fun w hw => ha w (List.mem_cons_of_mem _ hw))
          (fun w hw => hb w (List.mem_cons_of_mem _ hw))
      · rename_i o ho; simpa using h1
termination_by as bs _ _ => sizeOf as

theorem cmpFields_isSome {p : Program} {fts : List (String × Ty)} {fs gs : List (String × Val)}
    (ht : fieldsOrdered fts = true) (hf : WTFields p fts fs) (hg : WTFields p fts gs) :
    (cmpFields fs gs).isSome = true := by
  cases hf with
  | nil => cases hg; rfl
  | cons hv hr =>
      cases hg with
      | cons hw hr' =>
          simp only [fieldsOrdered, Bool.and_eq_true] at ht
          have h1 := cmpVal_isSome ht.1 hv hw
          simp only [cmpFields, beq_self_eq_true, if_true]
          split
          · exact cmpFields_isSome ht.2 hr hr'
          · rename_i o ho; simpa using h1
termination_by sizeOf fs
end

theorem insertSorted_ok {p : Program} {t : Ty} {v : Val} (ht : t.ordered = true) (hv : WT p t v) :
    ∀ {xs : List Val}, (∀ w ∈ xs, WT p t w) → ∃ ys, insertSorted v xs = some ys ∧ ∀ w ∈ ys, WT p t w
  | [], _ => ⟨[v], rfl, fun w hw => by simp at hw; subst hw; exact hv⟩
  | x :: xs, hxs => by
      have hc := cmpVal_isSome ht hv (hxs x (List.mem_cons_self ..))
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hc
      unfold insertSorted
      rw [ho]
      cases o with
      | lt => exact ⟨_, rfl, fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hv
          · exact hxs w hw⟩
      | eq => exact ⟨_, rfl, hxs⟩
      | gt =>
          obtain ⟨ys, hys, hw⟩ := insertSorted_ok ht hv (xs := xs) fun w hw => hxs w (List.mem_cons_of_mem _ hw)
          refine ⟨x :: ys, by rw [hys]; rfl, fun w hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hxs _ (List.mem_cons_self ..)
          · exact hw w hm

theorem insertEntry_ok {p : Program} {kt vt : Ty} {k v : Val} (ht : kt.ordered = true) (hk : WT p kt k)
    (hv : WT p vt v) :
    ∀ {es : List (Val × Val)}, (∀ e ∈ es, WT p kt e.1 ∧ WT p vt e.2) →
      ∃ es', insertEntry k v es = some es' ∧ ∀ e ∈ es', WT p kt e.1 ∧ WT p vt e.2
  | [], _ => ⟨[(k, v)], rfl, fun e he => by simp at he; subst he; exact ⟨hk, hv⟩⟩
  | (k', v') :: es, hes => by
      have hc := cmpVal_isSome ht hk (hes _ (List.mem_cons_self ..)).1
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hc
      unfold insertEntry
      rw [ho]
      cases o with
      | lt => exact ⟨_, rfl, fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨hk, hv⟩
          · exact hes e he⟩
      | eq => exact ⟨_, rfl, fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨hk, hv⟩
          · exact hes e (List.mem_cons_of_mem _ he)⟩
      | gt =>
          obtain ⟨es', hes', hw⟩ := insertEntry_ok ht hk hv (es := es) fun e he => hes e (List.mem_cons_of_mem _ he)
          refine ⟨(k', v') :: es', by rw [hes']; rfl, fun e hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hes _ (List.mem_cons_self ..)
          · exact hw e hm

/-- Two values of one type are numbers of one kind. -/
theorem numKindsDiffer_wt {p : Program} {t : Ty} {a b : Val} (ha : WT p t a) (hb : WT p t b) :
    numKindsDiffer a b = false := by
  cases ha <;> cases hb <;> simp [numKindsDiffer]

/-! ## The owner table -/

/-- Every handle ever created is live or released, and not both: `live ++ released` is a
permutation of the handles `0 .. nextHandle - 1`. -/
def OwnInv (s : St) : Prop := (s.live ++ s.released).Perm (List.range s.nextHandle)

theorem OwnInv.nodup {s : St} (h : OwnInv s) : s.live.Nodup :=
  (List.nodup_append.mp (h.nodup_iff.mpr List.nodup_range)).1

theorem OwnInv.lt {s : St} (h : OwnInv s) {i : HandleId} (hi : i ∈ s.live) : i < s.nextHandle :=
  List.mem_range.mp (h.mem_iff.mp (List.mem_append_left _ hi))

/-- `x` keeps the owner-table invariant on every completion. -/
def OwnP (x : M α) : Prop := Hoare OwnInv x (fun _ => OwnInv) (fun _ => OwnInv)

namespace OwnP

theorem ofStPres {x : M α} (h : StPres x) : OwnP x := by
  intro s hs
  have he := h s
  revert he
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  intro he
  cases r <;> (show OwnInv s'; have e : s' = s := he; rw [e]; exact hs)

theorem pure' (a : α) : OwnP (pure a : M α) := fun _ h => h
theorem throw' (e : Signal) : OwnP (throw e : M α) := fun _ h => h
theorem stuck' (m : String) : OwnP (stuck m : M α) := throw' _
theorem raise' (g : Catalogue) : OwnP (raise g : M α) := throw' _
theorem bind' {x : M α} {f : α → M β} (hx : OwnP x) (hf : ∀ a, OwnP (f a)) : OwnP (x >>= f) :=
  Hoare.bind' hx hf
theorem get' : OwnP (get : M St) := Hoare.post Hoare.get' fun _ _ h => h.1
theorem attempt' {x : M α} (h : OwnP x) : OwnP (attempt x) := Hoare.attempt' (Q := fun _ => OwnInv) h
theorem liftExcept' {r : Except Signal α} : OwnP (liftExcept r) := by
  cases r
  · exact throw' _
  · exact pure' _
theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a ∈ l, OwnP (f a ⟨⟩)) :
    OwnP (forIn l ⟨⟩ f) := Hoare.forIn' hf
theorem mapM' {l : List α} {f : α → M β} (hf : ∀ a ∈ l, OwnP (f a)) : OwnP (l.mapM f) :=
  Hoare.post (Hoare.mapM' (R := fun _ => True) fun a ha =>
    Hoare.post (hf a ha) fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1
theorem map' {x : M α} {f : α → β} (h : OwnP x) : OwnP (f <$> x) := Hoare.map' h

theorem modifyEnv {f : St → List (String × Binding)} : OwnP (modify fun s => { s with env := f s } : M PUnit) :=
  Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, he⟩ => by subst he; exact h0

theorem setVal' {x : String} {o : Option Val} : OwnP (setVal x o) := by unfold setVal; exact modifyEnv

theorem declare' {x : String} {ty : Option Ty} {v : Val} : OwnP (declare x ty v) := by
  unfold declare
  refine bind' get' fun st => ?_
  dsimp only
  split
  · exact bind' (stuck' _) fun _ => modifyEnv
  · exact modifyEnv

theorem withScope' {x : M α} (h : OwnP x) : OwnP (withScope x) := by
  unfold withScope
  exact bind' get' fun _ => bind' (attempt' h) fun _ => bind' modifyEnv fun _ => liftExcept'

theorem newHandle' : OwnP newHandle := by
  unfold newHandle
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s0 ⟨h0, e⟩ => ?_
  subst e
  refine Hoare.bind' Hoare.set' fun _ => Hoare.pure' fun s hs => ?_
  subst hs
  unfold OwnInv at *
  simp only [List.cons_append]
  rw [List.range_succ]
  exact ((List.Perm.cons _ h0).trans (List.perm_append_singleton _ _).symm)

theorem ownInv_releasing {s : St} {h : HandleId} (hc : s.live.contains h = true) (h0 : OwnInv s) :
    OwnInv (s.releasing h) := by
  have hm : h ∈ s.live := by simpa using hc
  unfold OwnInv at *
  refine List.Perm.trans ?_ h0
  simp only [St.releasing]
  refine (List.perm_middle).trans ?_
  exact (List.Perm.append_right _ (List.perm_cons_erase hm)).symm

theorem releaseId' {cx : Ctx} {h : HandleId} : OwnP (releaseId cx h) :=
  Hoare.releaseId' (fun _ h0 hc _ _ => ownInv_releasing hc h0) (fun _ h0 hc => ownInv_releasing hc h0)
    (fun _ _ h0 _ => h0)

theorem releaseUnwind' {cx : Ctx} : ∀ {p : Panic} {hs : List HandleId}, OwnP (releaseUnwind (releaseId cx) p hs)
  | _, [] => by rw [releaseUnwind]; exact pure' _
  | _, _ :: _ => by
      rw [releaseUnwind]
      exact bind' releaseId' fun q => by cases q <;> exact releaseUnwind'

theorem releaseAll' {cx : Ctx} : ∀ {hs : List HandleId}, OwnP (releaseAll (releaseId cx) hs)
  | [] => by rw [releaseAll]; exact pure' _
  | _ :: _ => by
      rw [releaseAll]
      exact bind' releaseId' fun q => by
        cases q
        · exact releaseAll'
        · exact map' releaseUnwind'

theorem releaseUnwindG {step : α → M (Option Panic)} (hst : ∀ u, OwnP (step u)) :
    ∀ {p : Panic} {us : List α}, OwnP (releaseUnwind step p us)
  | _, [] => by rw [releaseUnwind]; exact pure' _
  | _, _ :: _ => by
      rw [releaseUnwind]
      exact bind' (hst _) fun q => by cases q <;> exact releaseUnwindG hst

theorem releaseAllG {step : α → M (Option Panic)} (hst : ∀ u, OwnP (step u)) :
    ∀ {us : List α}, OwnP (releaseAll step us)
  | [] => by rw [releaseAll]; exact pure' _
  | _ :: _ => by
      rw [releaseAll]
      exact bind' (hst _) fun q => by
        cases q
        · exact releaseAllG hst
        · exact map' (releaseUnwindG hst)

theorem withExitG {step : α → M (Option Panic)} (hst : ∀ u, OwnP (step u)) {units : Val → List α}
    {h : String} {r : Except Signal Unit} : OwnP (withExit step units h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact liftExcept'
    | exact throw' _
    | exact ofStPres (lookup_st _)
    | exact releaseAllG hst
    | exact releaseUnwindG hst
    | refine bind' ?_ (fun _ => ?_)
    | split)

theorem mergeAllG {a b : String} {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} (hst : ∀ u, OwnP (step u)) (hr : ∀ k va vb, OwnP (resolve k va vb)) :
    ∀ es, OwnP (mergeAll a b resolve step units es)
  | [] => by rw [mergeAll]; exact pure' _
  | (k, vb) :: es => by
      rw [mergeAll]
      refine bind' ?_ fun _ => mergeAllG hst hr es
      unfold mergeOne
      repeat' (first
        | exact pure' _
        | exact throw' _
        | exact stuck' _
        | exact setVal'
        | exact ofStPres (lookup_st _)
        | exact ofStPres (evalPrim_st _ _)
        | exact releaseAllG hst
        | exact hr _ _ _
        | refine bind' ?_ (fun _ => ?_)
        | split)

theorem relStep {cx : Ctx} {c : Fn → List Val → M (Option Panic)} (hc : ∀ fn vs, OwnP (c fn vs)) :
    ∀ u, OwnP (relStepOf cx c u)
  | .handle _ => releaseId'
  | .call fn vs => hc fn vs

theorem withExit' {cx : Ctx} {h : String} {r : Except Signal Unit} : OwnP (withExit (releaseId cx) Val.handles h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact liftExcept'
    | exact throw' _
    | exact ofStPres (lookup_st _)
    | exact releaseAll'
    | exact releaseUnwind'
    | refine bind' ?_ (fun _ => ?_)
    | split)

theorem moveAll' : ∀ {xs : List String}, OwnP (moveAll xs)
  | [] => by rw [moveAll]; exact pure' _
  | _ :: _ => by
      rw [moveAll]
      refine bind' ?_ fun _ => moveAll'
      unfold moveOne
      refine bind' (ofStPres (lookup_st _)) fun _ => ?_
      split
      · exact setVal'
      · exact pure' _

end OwnP

namespace OwnP

theorem getSetBind {g : St → St} {k : St → M β} (hg : ∀ s, OwnInv s → OwnInv (g s)) (hk : ∀ s, OwnP (k s)) :
    OwnP (get >>= fun s => set (g s) >>= fun _ => k s) := by
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s0 ⟨h0, e⟩ => ?_
  subst e
  exact Hoare.bind' (Hoare.post Hoare.set' fun _ s hs => by subst hs; exact hg _ h0) fun _ => hk _

theorem ofEq {x : M α} (h : ∀ s0, Hoare (· = s0) x (fun _ s => s = s0) (fun _ s => s = s0)) : OwnP x := by
  intro s hs
  have := h s s rfl
  revert this
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  cases r <;> (intro e; show OwnInv s'; have e : s' = s := e; rw [e]; exact hs)

theorem checkPos' (t : Ty) (v : Val) : OwnP (checkPos t v) :=
  ofEq fun s0 => Hoare.post (Hoare.conseq (checkPos_sig t v s0) (fun _ h => h) (fun _ _ h => h)
    (fun _ _ h => h.1)) fun _ _ h => h

end OwnP

/-- Close an `OwnP` goal built from the closure rules. -/
macro "owp" : tactic => `(tactic| repeat' (first
  | exact OwnP.pure' _
  | exact OwnP.throw' _
  | exact OwnP.stuck' _
  | exact OwnP.raise' _
  | exact OwnP.get'
  | exact OwnP.declare'
  | exact OwnP.setVal'
  | exact OwnP.releaseId'
  | exact OwnP.releaseAll'
  | exact OwnP.releaseUnwind'
  | exact OwnP.withExit'
  | exact OwnP.moveAll'
  | exact OwnP.newHandle'
  | exact OwnP.liftExcept'
  | exact OwnP.modifyEnv
  | exact OwnP.checkPos' _ _
  | exact OwnP.ofStPres (lookup_st _)
  | exact OwnP.ofStPres (readVar_st _)
  | exact OwnP.ofStPres (conform_st _ _)
  | exact OwnP.ofStPres (findFn_st _ _)
  | exact OwnP.ofStPres (evalPrim_st _ _)
  | exact OwnP.ofStPres (checkLive_st _)
  | apply OwnP.attempt'
  | apply OwnP.withScope'
  | (apply OwnP.forIn'; intro _ _)
  | (apply OwnP.mapM'; intro _ _)
  | apply OwnP.map'
  | refine OwnP.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

section irr
attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  checkPos evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  stuck raise findFn newHandle evalPrim checkLive

namespace OwnP

theorem checkModes' {fn : Fn} {args : List Arg} : OwnP (checkModes fn args) := by
  unfold checkModes; owp

theorem gateway' {cx : Ctx} {g : String} {vs : List Val} : OwnP (gatewayStep cx g vs) := by
  unfold gatewayStep
  try dsimp only
  split
  case h_2 => exact OwnP.stuck' _
  case h_1 gw _ =>
    have rest : OwnP (do
        forIn vs PUnit.unit fun v _ => do
          checkLive v
          pure (ForInStep.yield PUnit.unit)
        let s ← get
        set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
        match cx.oracle g vs s.gwCalls with
          | GwResult.foreignFault => throw Signal.fatal
          | GwResult.newHandle => newHandle
          | GwResult.value v => conform (gw : Gateway).result v
          | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)" : M Val) := by
      refine OwnP.bind' (OwnP.forIn' fun v _ => OwnP.bind' (OwnP.ofStPres (checkLive_st v))
        fun _ => OwnP.pure' _) fun _ => ?_
      refine OwnP.getSetBind (fun _ h => h) fun s => ?_
      split
      · exact OwnP.throw' _
      · exact OwnP.newHandle'
      · exact OwnP.ofStPres (conform_st _ _)
      · exact OwnP.stuck' _
    split
    · exact OwnP.bind' (OwnP.stuck' _) fun _ => rest
    · exact rest

theorem bindParams' {fn : Fn} {vs : List Val} : OwnP (bindParams fn vs) := by
  unfold bindParams; owp

end OwnP
end irr

/-! ### Every computation keeps the owner table consistent -/

structure OwnAt (cx : Ctx) (n : Nat) : Prop where
  expr : ∀ e, OwnP (evalExpr cx n e)
  args : ∀ as, OwnP (evalArgs cx n as)
  fields : ∀ fs, OwnP (evalFields cx n fs)
  callArgs : ∀ as, OwnP (evalCallArgs cx n as)
  call : ∀ fn vs, OwnP (callFn cx n fn vs)
  block : ∀ b, OwnP (execBlock cx n b)
  loop : ∀ c invs body, OwnP (execWhile cx n c invs body)
  stmt : ∀ st, OwnP (execStmt cx n st)
  rel : ∀ fn vs, OwnP (callRelease cx n fn vs)

theorem ownAt_zero (cx : Ctx) : OwnAt cx 0 where
  expr _ := by unfold evalExpr; exact OwnP.throw' _
  args _ := by unfold evalArgs; exact OwnP.throw' _
  fields _ := by unfold evalFields; exact OwnP.throw' _
  callArgs _ := by unfold evalCallArgs; exact OwnP.throw' _
  call _ _ := by unfold callFn; exact OwnP.throw' _
  block _ := by unfold execBlock; exact OwnP.throw' _
  loop _ _ _ := by unfold execWhile; exact OwnP.throw' _
  stmt _ := by unfold execStmt; exact OwnP.throw' _
  rel _ _ := by unfold callRelease; exact OwnP.throw' _

section succ
variable {cx : Ctx} {n : Nat} (ih : OwnAt cx n)
include ih

attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  checkPos checkModes evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  gatewayStep stuck raise findFn bindParams newHandle evalPrim checkLive releaseAll releaseUnwind withExit
  moveAll callRelease bindRelease liveOwnedUnits frameCall

macro "owih" : tactic => `(tactic| first
  | exact OwnP.withExitG (OwnP.relStep ih.rel) | exact OwnP.releaseAllG (OwnP.relStep ih.rel)
  | exact OwnP.releaseUnwindG (OwnP.relStep ih.rel) | exact OwnP.ofStPres (liveOwnedUnits_st _ _)
  | exact ih.expr _ | exact ih.args _ | exact ih.fields _ | exact ih.callArgs _ | exact ih.call _ _
  | exact ih.block _ | exact ih.loop _ _ _ | exact ih.stmt _ | exact OwnP.gateway' | exact OwnP.bindParams'
  | exact OwnP.checkModes'
  | exact OwnP.mergeAllG (OwnP.relStep ih.rel) (fun _ _ _ => OwnP.bind' (ih.call _ _) fun _ => by owp) _)

theorem own_inner (fn : Fn) (vs : List Val) : OwnP (callInner cx n fn vs) := by
  have htail : ∀ (res : Option Val), OwnP (do
      for c in fn.ensure do
        match ← evalExpr cx n c with
        | .bool true => pure ()
        | .bool false => raise .assertError
        | _ => stuck "ensure is not Boolean"
      let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
      pure (res, finals) : M (Option Val × List Val)) := fun res => by
    refine OwnP.bind' (OwnP.forIn' fun c _ => OwnP.bind' (ih.expr c) fun v => ?_) fun _ => ?_
    · split <;> owp
    exact OwnP.bind' (OwnP.mapM' fun _ _ => OwnP.ofStPres (readVar_st _)) fun _ => OwnP.pure' _
  have hend : ∀ res, OwnP (endPhase cx n fn res) := fun res => by
    unfold endPhase
    split
    · exact OwnP.bind' OwnP.declare' fun _ => htail _
    · exact htail _
  unfold callInner
  refine OwnP.bind' OwnP.bindParams' fun _ => ?_
  refine OwnP.bind' (OwnP.forIn' fun c _ => OwnP.bind' (ih.expr c) fun v => ?_) fun _ => ?_
  · split <;> owp
  refine OwnP.bind' (OwnP.attempt' (ih.block _)) fun r => ?_
  dsimp only
  split
  · split
    · rw [pure_bind]; exact hend none
    · exact OwnP.bind' (OwnP.stuck' _) fun _ => hend _
  · split
    · refine OwnP.bind' (OwnP.ofStPres (conform_st _ _)) fun _ => OwnP.bind' (OwnP.checkPos' _ _) fun _ => ?_
      rw [pure_bind]; exact hend (some _)
    · exact OwnP.bind' (OwnP.stuck' _) fun _ => hend _
  · exact OwnP.bind' (OwnP.stuck' _) fun _ => hend _
  · exact OwnP.bind' (OwnP.stuck' _) fun _ => hend _
  · exact OwnP.bind' (OwnP.throw' _) fun _ => hend _

omit ih in
/-- A call's frame changes no owner table: `StackExhausted` changes nothing, and
the frame and headroom it restores are not part of it. -/
theorem OwnP.frameCall' {x : M α} (h : OwnP x) : OwnP (frameCall x) :=
  Hoare.frameCall' (fun _ hs _ => Hoare.conseq h (fun _ e => by subst e; exact hs)
    (fun _ _ q => q) (fun _ _ q => q)) (fun _ hs _ => hs)

theorem own_call_succ (fn : Fn) (vs : List Val) : OwnP (callFn cx (n + 1) fn vs) := by
  rw [callFn_eq]
  -- the unwind of the `mutable` parameters on a panic (#811)
  have hi : OwnP (unwindMut cx (callRelease cx n) fn vs (callInner cx n fn vs)) :=
    Hoare.unwindMut' (own_inner ih fn vs) fun _ =>
      OwnP.bind' (OwnP.ofStPres (lentUnits_st _ _)) fun _ =>
        OwnP.bind' (OwnP.releaseUnwindG (OwnP.relStep ih.rel)) fun _ => OwnP.throw' _
  -- `StackExhausted` releases the lent argument units (#811)
  have hsm : OwnP (stackMut cx (callRelease cx n) fn vs) := by
    unfold stackMut
    split
    · refine OwnP.bind' OwnP.get' fun _ => ?_
      split
      · exact OwnP.bind' (OwnP.releaseUnwindG (OwnP.relStep ih.rel)) fun _ => OwnP.throw' _
      · exact OwnP.pure' _
    · exact OwnP.pure' _
  split
  · exact OwnP.bind' (OwnP.stuck' _) fun _ => OwnP.bind' hsm fun _ => OwnP.frameCall' hi
  · exact OwnP.bind' hsm fun _ => OwnP.frameCall' hi

theorem own_rel_succ (fn : Fn) (vs : List Val) : OwnP (callRelease cx (n + 1) fn vs) := by
  have hb : OwnP (bindRelease fn vs) := by
    unfold bindRelease; owp
  rw [callRelease]
  owp
  all_goals first
    | owih
    | exact hb
    | (apply OwnP.frameCall'; owp; all_goals first | owih | exact hb)

theorem own_loop_succ (c : Expr) (invs : List Expr) (body : List Stmt) :
    OwnP (execWhile cx (n + 1) c invs body) := by
  rw [execWhile]; owp; all_goals owih

set_option maxHeartbeats 1000000 in
theorem own_stmt_succ (st : Stmt) : OwnP (execStmt cx (n + 1) st) := by
  cases st <;> rw [execStmt] <;> owp <;> owih

theorem ownAt_succ : OwnAt cx (n + 1) where
  expr e := by
    cases e with
    | val v =>
        rw [evalExpr]
        split
        · exact OwnP.pure' _
        · exact OwnP.raise' _
    | var x => rw [evalExpr]; exact OwnP.ofStPres (readVar_st _)
    | prim op args =>
        unfold evalExpr
        try dsimp only
        split
        all_goals try (cases ‹Expr.prim op args = _›)
        · exact OwnP.bind' (ih.expr _) fun v => by
            split
            · exact OwnP.pure' _
            · exact ih.expr _
            · exact OwnP.stuck' _
        · exact OwnP.bind' (ih.expr _) fun v => by
            split
            · exact OwnP.pure' _
            · exact ih.expr _
            · exact OwnP.stuck' _
        · exact OwnP.bind' (ih.args _) fun _ => OwnP.ofStPres (evalPrim_st _ _)
    | record name fs => rw [evalExpr]; exact OwnP.bind' (ih.fields fs) fun _ => OwnP.pure' _
    | field r f =>
        rw [evalExpr]
        refine OwnP.bind' (ih.expr r) fun v => ?_
        try dsimp only
        split
        · split
          · exact OwnP.pure' _
          · exact OwnP.stuck' _
        · exact OwnP.stuck' _
    | inject t p => rw [evalExpr]; exact OwnP.bind' (ih.expr p) fun _ => OwnP.pure' _
    | call f args =>
        rw [evalExpr]
        refine OwnP.bind' (OwnP.ofStPres (findFn_st _ _)) fun fn => ?_
        try dsimp only
        have k : OwnP (do
            let (r, _) ← callFn cx n fn (← evalArgs cx n args)
            match r with
            | some v => pure v
            | none => stuck s!"{f} returns no value" : M Val) := by
          refine OwnP.bind' (ih.args args) fun vs => OwnP.bind' (ih.call _ _) fun rp => ?_
          try dsimp only
          split
          · exact OwnP.pure' _
          · exact OwnP.stuck' _
        split
        · exact OwnP.bind' (OwnP.stuck' _) fun _ => k
        · exact k
    | callValue fe args i c =>
        rw [evalExpr]
        refine OwnP.bind' (ih.expr fe) fun v => ?_
        try dsimp only
        split
        · refine OwnP.bind' (OwnP.ofStPres (checkFx_st _ _ _ _)) fun _ => ?_
          refine OwnP.bind' (OwnP.ofStPres (findFn_st _ _)) fun fn => ?_
          refine OwnP.bind' (ih.args args) fun vs => OwnP.bind' (ih.call _ _) fun rp => ?_
          try dsimp only
          split
          · exact OwnP.pure' _
          · exact OwnP.stuck' _
        · exact OwnP.stuck' _
    | gateway g args => rw [evalExpr]; exact OwnP.bind' (ih.args args) fun _ => OwnP.gateway'
    | «opaque» ty args w t o c sc i cv => rw [evalExpr_opaque]; exact OwnP.stuck' _
  args as := by
    cases as with
    | nil => rw [evalArgs]; exact OwnP.pure' _; exact Nat.succ_ne_zero _
    | cons a as => rw [evalArgs]; exact OwnP.bind' (ih.expr a) fun _ => OwnP.bind' (ih.args as) fun _ => OwnP.pure' _
  fields fs := by
    cases fs with
    | nil => rw [evalFields]; exact OwnP.pure' _; exact Nat.succ_ne_zero _
    | cons p fs => rw [evalFields]; exact OwnP.bind' (ih.expr _) fun _ => OwnP.bind' (ih.fields fs) fun _ => OwnP.pure' _
  callArgs as := by
    cases as with
    | nil => rw [evalCallArgs]; exact OwnP.pure' _; exact Nat.succ_ne_zero _
    | cons a as =>
        unfold evalCallArgs
        try dsimp only
        split
        · exact OwnP.bind' (ih.expr _) fun _ => OwnP.bind' (ih.callArgs as) fun _ => OwnP.pure' _
        · exact OwnP.bind' (OwnP.ofStPres (readVar_st _)) fun _ => OwnP.bind' (ih.callArgs as) fun _ => OwnP.pure' _
  call fn vs := own_call_succ ih fn vs
  block b := by
    cases b with
    | nil => rw [execBlock]; exact OwnP.pure' _; exact Nat.succ_ne_zero _
    | cons s ss => rw [execBlock]; exact OwnP.bind' (ih.stmt s) fun _ => ih.block ss
  loop c invs body := own_loop_succ ih c invs body
  stmt st := own_stmt_succ ih st
  rel fn vs := own_rel_succ ih fn vs

end succ

/-- **Every computation keeps the owner table consistent**, at every fuel and on every
completion: `live ++ released` stays a permutation of the handles created. -/
theorem ownAt (cx : Ctx) : ∀ n, OwnAt cx n
  | 0 => ownAt_zero cx
  | n + 1 => ownAt_succ (ownAt cx n)

end Core
