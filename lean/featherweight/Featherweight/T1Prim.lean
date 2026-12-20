/-
Featherweight Brava — T1 for primitives: a primitive `Check` types, applied to values of the
shapes `Check` gives its operands, is never stuck. It returns a value of its static type's
shape, or begins a catalogue panic.
-/
import Featherweight.WT

namespace Core

open Core.Proof

/-! ## Number kinds -/

/-- A value of a number kind. -/
inductive KV : NumKind → Val → Prop
  | int (n : Int) : KV .int (.int n)
  | dec (u : Int) (q : Nat) : KV (.dec q) (.dec u q)
  | flt (f : Fmt) (b : UInt64) : KV (.flt f) (.flt f b)

/-- A float of format `f` has the type of a float intermediate of that format. -/
theorem WT.flt_ty {p : Program} {nm : String} {f : Fmt} {lo hi b : UInt64} {sup : List String} :
    WT p (.float nm f.digits lo hi sup) (.flt f b) := by
  have := WT.float (p := p) (nm := nm) (d := f.digits) (lo := lo) (hi := hi) (sup := sup) (b := b)
  rwa [Fmt.ofDigits_digits] at this

theorem WT.kv {p : Program} {t : Ty} {v : Val} {k : NumKind} (h : WT p t v) (hk : t.numKind = Option.some k) :
    KV k v := by
  cases h <;> simp [Ty.numKind] at hk <;> subst hk <;> constructor

theorem KV.wt {p : Program} {k : NumKind} {v : Val} (h : KV k v) : WT p k.ty v := by
  cases h
  · exact .integral _
  · exact .decimal
  · exact WT.flt_ty

theorem numOf_ok {t : Ty} {k : NumKind} (h : numOf t = .ok k) : t.numKind = some k := by
  unfold numOf at h
  split at h
  · rename_i k' hk; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hk
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

theorem sameKind_ok {a b : Ty} {k : NumKind} (h : sameKind a b = .ok k) :
    a.numKind = some k ∧ b.numKind = some k := by
  unfold sameKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, kb, hb, h⟩ := h
  split at h
  · rename_i he; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have he : ka = kb := by simpa using he
    subst he
    exact ⟨numOf_ok ha, numOf_ok hb⟩
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

theorem mulKind_ok {a b : Ty} {k : NumKind} (h : mulKind a b = .ok k) :
    ∃ ka kb, a.numKind = some ka ∧ b.numKind = some kb ∧
      ((ka = .int ∧ kb = .int ∧ k = .int) ∨ (∃ q r, ka = .dec q ∧ kb = .dec r ∧ k = .dec (q + r)) ∨
        (∃ f, ka = .flt f ∧ kb = .flt f ∧ k = .flt f)) := by
  unfold mulKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, kb, hb, h⟩ := h
  refine ⟨ka, kb, numOf_ok ha, numOf_ok hb, ?_⟩
  split at h <;> simp_all [pure, Except.pure, fail, throw, throwThe, MonadExceptOf.throw]
  split at h <;> simp_all

theorem ipowKind_ok {a b : Ty} {k : NumKind} (h : ipowKind a b = .ok k) :
    a.numKind = some .int ∧ b.numKind = some .int ∧ k = .int := by
  unfold ipowKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, kb, hb, h⟩ := h
  have h1 := numOf_ok ha
  have h2 := numOf_ok hb
  split at h <;> simp_all [pure, Except.pure, fail, throw, throwThe, MonadExceptOf.throw]

theorem powIKind_ok {a b : Ty} {k : NumKind} (h : powIKind a b = .ok k) :
    ∃ f, a.numKind = some (.flt f) ∧ b.numKind = some .int ∧ k = .flt f := by
  unfold powIKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, kb, hb, h⟩ := h
  have h1 := numOf_ok ha
  have h2 := numOf_ok hb
  split at h <;> simp_all [pure, Except.pure, fail, throw, throwThe, MonadExceptOf.throw]
  all_goals (try exact ⟨_, h.symm⟩)

theorem fconvKind_ok {g : Fmt} {a : Ty} {k : NumKind} (h : fconvKind g a = .ok k) :
    ∃ f, a.numKind = some (.flt f) ∧ k = .flt g := by
  unfold fconvKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, h⟩ := h
  have h1 := numOf_ok ha
  split at h <;> simp_all [pure, Except.pure, fail, throw, throwThe, MonadExceptOf.throw]
  all_goals (try exact ⟨_, h.symm⟩)

theorem decIntKind_ok {pl : Nat} {a : Ty} {k : NumKind} (h : decIntKind pl a = .ok k) :
    a.numKind = some (.dec pl) ∧ k = .int := by
  unfold decIntKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, h⟩ := h
  have h1 := numOf_ok ha
  split at h <;> simp_all [pure, Except.pure, fail, throw, throwThe, MonadExceptOf.throw]
  all_goals (split at h <;> simp_all)

theorem powRKind_ok {a b : Ty} {k : NumKind} (h : powRKind a b = .ok k) :
    ∃ f, a.numKind = some (.flt f) ∧ b.numKind = some (.flt f) ∧ k = .flt f := by
  unfold powRKind at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨ka, ha, kb, hb, h⟩ := h
  have h1 := numOf_ok ha
  have h2 := numOf_ok hb
  split at h <;> simp_all [pure, Except.pure, fail, throw, throwThe, MonadExceptOf.throw]
  split at h <;> simp_all
  all_goals (try exact ⟨_, rfl, h.symm⟩)

/-! ## The primitives, one by one -/

/-- What a primitive may do: return a value of shape `T`, or begin a catalogue panic. -/
def PrimPost (p : Program) (T : Ty) (s0 : St) : Except Signal Val × St → Prop
  | (.ok v, s) => s = s0 ∧ WT p T v
  | (.error e, s) => s = s0 ∧ ∃ g, e = .panic (.runtime g)

theorem run_pure' {α : Type} (a : α) (s : St) : (ExceptT.run (pure a : M α)).run s = (.ok a, s) := rfl
theorem run_raise' {α : Type} (g : Catalogue) (s : St) :
    (ExceptT.run (raise g : M α)).run s = (.error (.panic (.runtime g)), s) := rfl

theorem grown_post {p : Program} {T : Ty} {n : Nat} {v : Val} (s : St) (h : WT p T v) :
    PrimPost p T s ((ExceptT.run (grown n v)).run s) := by
  unfold grown
  split
  · exact ⟨rfl, h⟩
  · exact ⟨rfl, _, rfl⟩

theorem list_elem_wt {p : Program} {t : Ty} {xs : List Val} (h : WT p (.list t) (.list xs)) :
    ∀ w ∈ xs, WT p t w := by cases h with | list h => exact h

theorem set_elem_wt {p : Program} {t : Ty} {xs : List Val} (h : WT p (.set t) (.set xs)) :
    ∀ w ∈ xs, WT p t w := by cases h with | set h => exact h

theorem map_elem_wt {p : Program} {k vt : Ty} {es : List (Val × Val)} (h : WT p (.map k vt) (.map es)) :
    ∀ e ∈ es, WT p k e.1 ∧ WT p vt e.2 := by cases h with | map h1 h2 => exact fun e he => ⟨h1 e he, h2 e he⟩

/-- A primitive on these operands returns a value of shape `T` or begins a catalogue panic. -/
def PrimOK (p : Program) (T : Ty) (op : Prim) (vs : List Val) : Prop :=
  ∀ s0, Hoare (· = s0) (evalPrim op vs) (fun v s => s = s0 ∧ WT p T v)
    (fun e s => s = s0 ∧ ∃ g, e = .panic (.runtime g))

theorem PrimOK.of_grown {p : Program} {T : Ty} {op : Prim} {vs : List Val} {n : Nat} {v : Val}
    (he : evalPrim op vs = grown n v) (hw : WT p T v) : PrimOK p T op vs := fun s0 => by
  rw [he]; unfold grown
  split
  · exact Hoare.pure' fun _ h => ⟨h, hw⟩
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

theorem PrimOK.of_pure {p : Program} {T : Ty} {op : Prim} {vs : List Val} {v : Val}
    (he : evalPrim op vs = pure v) (hw : WT p T v) : PrimOK p T op vs := fun s0 => by
  rw [he]; exact Hoare.pure' fun _ h => ⟨h, hw⟩

/-- A lookup finds the value of an entry. -/
theorem lookup_mem_snd1 {k v : Val} : ∀ {es : List (Val × Val)}, es.lookup k = some v → ∃ e ∈ es, e.2 = v
  | [], h => by simp at h
  | (k', v') :: es, h => by
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact ⟨_, List.mem_cons_self .., rfl⟩
      · obtain ⟨e, he, h⟩ := lookup_mem_snd1 h; exact ⟨e, List.mem_cons_of_mem _ he, h⟩

section prims
variable {p : Program}

theorem prim_addsub {op : Prim} (hop : op = .add ∨ op = .sub) {k : NumKind} {va vb : Val}
    (ha : KV k va) (hb : KV k vb) : PrimOK p k.ty op [va, vb] := by
  intro s0
  rcases hop with rfl | rfl <;> cases ha <;> cases hb <;> rw [evalPrim] <;>
    (try simp only [beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]) <;>
    first
      | exact Hoare.pure' fun _ h => ⟨h, .integral _⟩
      | exact Hoare.pure' fun _ h => ⟨h, .decimal⟩
      | exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

theorem prim_mul {ka kb k : NumKind} {va vb : Val}
    (hk : (ka = .int ∧ kb = .int ∧ k = .int) ∨ (∃ q r, ka = .dec q ∧ kb = .dec r ∧ k = .dec (q + r)) ∨
      (∃ f, ka = .flt f ∧ kb = .flt f ∧ k = .flt f)) (ha : KV ka va) (hb : KV kb vb) : PrimOK p k.ty .mul [va, vb] := by
  intro s0
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨q, r, rfl, rfl, rfl⟩ | ⟨f, rfl, rfl, rfl⟩ <;> cases ha <;> cases hb <;>
    rw [evalPrim] <;> (try simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]) <;>
    first
      | exact Hoare.pure' fun _ h => ⟨h, .integral _⟩
      | exact Hoare.pure' fun _ h => ⟨h, .decimal⟩
      | exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

theorem prim_neg {k : NumKind} {va : Val} (ha : KV k va) : PrimOK p k.ty .neg [va] := by
  intro s0
  cases ha <;> rw [evalPrim] <;>
    first
      | exact Hoare.pure' fun _ h => ⟨h, .integral _⟩
      | exact Hoare.pure' fun _ h => ⟨h, .decimal⟩
      | exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

/-- `a ** n` (R-00-REALPOW-1) has the kind `powKind n` of its operand's. -/
theorem prim_pow {k : NumKind} {n : Nat} {va : Val} (ha : KV k va) : PrimOK p (powKind n k).ty (.pow n) [va] := by
  intro s0
  cases ha <;> rw [evalPrim] <;>
    first
      | exact Hoare.pure' fun _ h => ⟨h, .integral _⟩
      | exact Hoare.pure' fun _ h => ⟨h, .decimal⟩
      | exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

/-- `x ** k` with a run-time exponent (R-00-REALPOW-1) is a float of the base's format. -/
theorem prim_powI {f : Fmt} {va vb : Val} (ha : KV (.flt f) va) (hb : KV .int vb) :
    PrimOK p (NumKind.flt f).ty .powI [va, vb] := by
  intro s0
  cases ha; cases hb; rw [evalPrim]
  exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

/-- A float converted to the format `g` is a float of format `g` (R-02-FLOAT-1). -/
theorem prim_fconv {g f : Fmt} {va : Val} (ha : KV (.flt f) va) :
    PrimOK p (NumKind.flt g).ty (.fconv g) [va] := by
  intro s0
  cases ha; rw [evalPrim]
  exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

/-- A decimal of the primitive's places rounded to an integer is an integer (R-17-MATH-8). -/
theorem prim_decInt {pl : Nat} {md : RoundMode} {va : Val} (ha : KV (.dec pl) va) :
    PrimOK p NumKind.int.ty (.decInt pl md) [va] := by
  intro s0
  cases ha; rw [evalPrim]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact Hoare.pure' fun _ h => ⟨h, .integral _⟩

/-- `a ** k` on integers with a run-time exponent (R-00-SEM_ARITH-1) is an integer, or a
`RangeOverflow` for a negative exponent. -/
theorem prim_ipow {va vb : Val} (ha : KV .int va) (hb : KV .int vb) :
    PrimOK p NumKind.int.ty .ipow [va, vb] := by
  intro s0
  cases ha; cases hb; rw [evalPrim]
  exact Hoare.ite' (fun _ => Hoare.pure' fun _ h => ⟨h, .integral _⟩) (fun _ => Hoare.raise' fun _ h => ⟨h, _, rfl⟩)

/-- `x ** y` with an exponent of the base's type (R-00-REALPOW-1) is a float of the base's
format. -/
theorem prim_powR {f : Fmt} {va vb : Val} (ha : KV (.flt f) va) (hb : KV (.flt f) vb) :
    PrimOK p (NumKind.flt f).ty .powR [va, vb] := by
  intro s0
  cases ha; cases hb; rw [evalPrim]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩

theorem prim_quot {k : NumKind} (hk : ∀ q, k ≠ .dec q) {va vb : Val} (ha : KV k va) (hb : KV k vb) :
    PrimOK p k.ty .quot [va, vb] := by
  intro s0
  cases ha <;> cases hb
  · rw [evalPrim]
    refine Hoare.ite' (fun _ => Hoare.raise' fun _ h => ⟨h, _, rfl⟩) (fun _ => Hoare.pure' fun _ h => ⟨h, .integral _⟩)
  · exact absurd rfl (hk _)
  · rw [evalPrim]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine Hoare.ite' (fun _ => Hoare.raise' fun _ h => ⟨h, _, rfl⟩) (fun _ => Hoare.pure' fun _ h => ⟨h, WT.flt_ty⟩)

theorem prim_rem {va vb : Val} (ha : KV .int va) (hb : KV .int vb) : PrimOK p .integral .rem [va, vb] := by
  intro s0
  cases ha; cases hb
  rw [evalPrim]
  exact Hoare.ite' (fun _ => Hoare.raise' fun _ h => ⟨h, _, rfl⟩) (fun _ => Hoare.pure' fun _ h => ⟨h, .integral _⟩)

/-- `round(a / b, to = T, mode = m)` on two decimals of the places it names: a decimal of `T`'s
places, or `DivisionByZero`. -/
theorem prim_roundDiv {pa pb r pp qq : Nat} {md : RoundMode} {va vb : Val}
    (hpq : (pp == pa && qq == pb) = true) (ha : KV (.dec pp) va) (hb : KV (.dec qq) vb) :
    PrimOK p (.decimal "" r 0 0 []) (.roundDiv pa pb r md) [va, vb] := by
  intro s0
  simp only [Bool.and_eq_true, beq_iff_eq] at hpq
  obtain ⟨rfl, rfl⟩ := hpq
  cases ha; cases hb
  rw [evalPrim]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact Hoare.ite' (fun _ => Hoare.raise' fun _ h => ⟨h, _, rfl⟩) (fun _ => Hoare.pure' fun _ h => ⟨h, .decimal⟩)

theorem prim_eqne {op : Prim} (hop : op = .eq ∨ op = .ne) {t : Ty} {va vb : Val} (ha : WT p t va)
    (hb : WT p t vb) : PrimOK p .boolean op [va, vb] := by
  intro s0
  rcases hop with rfl | rfl <;> rw [evalPrim, numKindsDiffer_wt ha hb] <;>
    exact Hoare.pure' fun _ h => ⟨h, .boolean _⟩

/-- `orderedPair` admits only operands `cmpVal` orders. -/
theorem orderedPair_cmp {a b : Ty} {va vb : Val} {u : Unit} (h : orderedPair a b = .ok u) (ha : WT p a va)
    (hb : WT p b vb) : (cmpVal va vb).isSome = true := by
  unfold orderedPair at h
  cases hab : (a.ordered && b.ordered)
  · simp [hab, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · have hord : a.ordered = true ∧ b.ordered = true := by simpa using hab
    cases hka : a.numKind <;> cases hkb : b.numKind
    all_goals simp [hka, hkb, hord.1, hord.2, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
      Except.pure] at h
    all_goals first
      | exact cmpVal_isSome hord.2 (fits_wt ha h) hb
      | (subst h; cases ha.kv hka <;> cases hb.kv hkb <;> simp [cmpVal] <;> split <;> rfl)

theorem prim_ltle {op : Prim} (hop : op = .lt ∨ op = .le) {va vb : Val} (hc : (cmpVal va vb).isSome = true) :
    PrimOK p .boolean op [va, vb] := by
  intro s0
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hc
  rcases hop with rfl | rfl <;> rw [evalPrim] <;> unfold orderResult <;> rw [ho] <;>
    exact Hoare.pure' fun _ h => ⟨h, .boolean _⟩

theorem prim_bool2 {op : Prim} (hop : op = .and ∨ op = .or) {va vb : Val} (ha : WT p .boolean va)
    (hb : WT p .boolean vb) : PrimOK p .boolean op [va, vb] := by
  intro s0
  obtain ⟨a, rfl⟩ := ha.bool_inv
  obtain ⟨b, rfl⟩ := hb.bool_inv
  rcases hop with rfl | rfl <;> rw [evalPrim] <;> exact Hoare.pure' fun _ h => ⟨h, .boolean _⟩

theorem prim_not {va : Val} (ha : WT p .boolean va) : PrimOK p .boolean .not [va] := by
  intro s0
  obtain ⟨a, rfl⟩ := ha.bool_inv
  rw [evalPrim]; exact Hoare.pure' fun _ h => ⟨h, .boolean _⟩

theorem prim_text_dec {nm : String} {q : Nat} {lo hi : Int} {sup : List String} {va : Val}
    (ha : WT p (.decimal nm q lo hi sup) va) : PrimOK p stringTy .text [va] := by
  cases ha
  exact PrimOK.of_grown (by rw [evalPrim]) (WT.string _)

theorem prim_text_flt {nm : String} {d : Nat} {lo hi : UInt64} {sup : List String} {va : Val}
    (ha : WT p (.float nm d lo hi sup) va) : PrimOK p stringTy .text [va] := by
  cases ha
  exact PrimOK.of_grown (by rw [evalPrim]) (WT.string _)

theorem prim_textCp {va : Val} (ha : WT p codePointTy va) : PrimOK p stringTy .textCp [va] := by
  unfold codePointTy at ha
  cases ha
  exact PrimOK.of_grown (by rw [evalPrim]) (WT.string _)

theorem prim_concat_list {et : Ty} {va vb : Val} (ha : WT p (.list et) va) (hb : WT p (.list et) vb) :
    PrimOK p (.list et) .concat [va, vb] := by
  obtain ⟨a, rfl, hxs⟩ := ha.list_inv
  obtain ⟨b, rfl, hys⟩ := hb.list_inv
  refine PrimOK.of_grown (by rw [evalPrim]) (.list fun w hw => ?_)
  rcases List.mem_append.mp hw with hw | hw
  · exact hxs w hw
  · exact hys w hw

theorem prim_count {t : Ty} {va : Val} (ht : (∃ e, t = .list e) ∨ (∃ e, t = .set e) ∨ (∃ k v, t = .map k v))
    (ha : WT p t va) : PrimOK p .integral .count [va] := by
  rcases ht with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨k, v, rfl⟩
  · obtain ⟨xs, rfl, _⟩ := ha.list_inv; exact PrimOK.of_pure (by rw [evalPrim]) (.integral _)
  · obtain ⟨xs, rfl, _⟩ := ha.set_inv; exact PrimOK.of_pure (by rw [evalPrim]) (.integral _)
  · obtain ⟨es, rfl, _⟩ := ha.map_inv; exact PrimOK.of_pure (by rw [evalPrim]) (.integral _)

theorem prim_index {t : Ty} {va vi : Val} (ha : WT p (.list t) va) (hi : WT p .integral vi) :
    PrimOK p t .index [va, vi] := by
  intro s0
  obtain ⟨xs, rfl, hxs⟩ := ha.list_inv
  obtain ⟨i, rfl⟩ := hi.int_inv rfl
  rw [evalPrim]
  split
  · rename_i v hv
    refine Hoare.pure' fun _ h => ⟨h, hxs v ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨k, _, hk⟩ := hv
    exact List.mem_of_getElem? hk
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

theorem prim_update {et : Ty} {va vi vw : Val} (ha : WT p (.list et) va) (hi : WT p .integral vi)
    (hw : WT p et vw) : PrimOK p (.list et) .update [va, vi, vw] := by
  intro s0
  obtain ⟨xs, rfl, hxs⟩ := ha.list_inv
  obtain ⟨i, rfl⟩ := hi.int_inv rfl
  rw [evalPrim]
  split
  · refine Hoare.pure' fun _ h => ⟨h, .list fun w hm => ?_⟩
    rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact hxs w hm
    · exact hw
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

theorem prim_append {et : Ty} {va vw : Val} (ha : WT p (.list et) va) (hw : WT p et vw) :
    PrimOK p (.list et) .append [va, vw] := by
  obtain ⟨xs, rfl, hxs⟩ := ha.list_inv
  refine PrimOK.of_grown (by rw [evalPrim]) (.list fun w hm => ?_)
  rcases List.mem_append.mp hm with hm | hm
  · exact hxs w hm
  · simp at hm; subst hm; exact hw

theorem prim_firstlast {op : Prim} (hop : op = .first ∨ op = .last) {t : Ty} {va : Val}
    (ha : WT p (.list t) va) : PrimOK p t op [va] := by
  intro s0
  obtain ⟨xs, rfl, hxs⟩ := ha.list_inv
  rcases hop with rfl | rfl <;> rw [evalPrim] <;> split
  · exact Hoare.pure' fun _ h => ⟨h, hxs _ (List.mem_of_mem_head? ‹_›)⟩
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩
  · exact Hoare.pure' fun _ h => ⟨h, hxs _ (List.mem_of_getLast? ‹_›)⟩
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

theorem prim_insert_set {et : Ty} (hord : et.ordered = true) {va vw : Val} (ha : WT p (.set et) va)
    (hw : WT p et vw) : PrimOK p (.set et) .insert [va, vw] := by
  intro s0
  obtain ⟨xs, rfl, hxs⟩ := ha.set_inv
  obtain ⟨ys, hys, hw'⟩ := insertSorted_ok hord hw hxs
  exact PrimOK.of_grown (op := .insert) (vs := [.set xs, vw]) (by rw [evalPrim, hys]) (.set hw') s0

theorem prim_insert_map {kt vt : Ty} (hord : kt.ordered = true) {va vk vw : Val} (ha : WT p (.map kt vt) va)
    (hk : WT p kt vk) (hw : WT p vt vw) : PrimOK p (.map kt vt) .insert [va, vk, vw] := by
  intro s0
  obtain ⟨es, rfl, h1, h2⟩ := ha.map_inv
  obtain ⟨es', hes, hw'⟩ := insertEntry_ok hord hk hw (es := es) fun e he => ⟨h1 e he, h2 e he⟩
  exact PrimOK.of_grown (op := .insert) (vs := [.map es, vk, vw]) (by rw [evalPrim, hes])
    (.map (fun e he => (hw' e he).1) (fun e he => (hw' e he).2)) s0

theorem prim_contains {va vw : Val} (ha : (∃ e, WT p (.set e) va) ∨ (∃ k v, WT p (.map k v) va)) :
    PrimOK p .boolean .contains [va, vw] := by
  rcases ha with ⟨e, ha⟩ | ⟨k, v, ha⟩
  · obtain ⟨xs, rfl, _⟩ := ha.set_inv; exact PrimOK.of_pure (by rw [evalPrim]) (.boolean _)
  · obtain ⟨es, rfl, _⟩ := ha.map_inv; exact PrimOK.of_pure (by rw [evalPrim]) (.boolean _)

/-- A slice's bounds: `true`, or `IndexOutOfRange` (R-17-LIST-13). -/
theorem prim_sliceCheck {va vi vj : Val} (ha : ∃ e, WT p (.list e) va)
    (hi : WT p .integral vi) (hj : WT p .integral vj) : PrimOK p .boolean .sliceCheck [va, vi, vj] := by
  intro s0
  obtain ⟨i, rfl⟩ := hi.int_inv rfl
  obtain ⟨j, rfl⟩ := hj.int_inv rfl
  obtain ⟨e, ha⟩ := ha
  obtain ⟨xs, rfl, _⟩ := ha.list_inv
  rw [evalPrim]; simp only [sliceBounds]
  split
  · exact Hoare.pure' fun _ h => ⟨h, .boolean _⟩
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

theorem prim_get {kt vt : Ty} {va vk : Val} (ha : WT p (.map kt vt) va) : PrimOK p (.opt vt) .get [va, vk] := by
  obtain ⟨es, rfl, _, h2⟩ := ha.map_inv
  refine PrimOK.of_pure (by rw [evalPrim]) ?_
  split
  · rename_i v hv
    obtain ⟨e, he, rfl⟩ := lookup_mem_snd1 hv
    exact .some (h2 e he)
  · exact .none _

theorem prim_mapAt {kt vt : Ty} {va vk : Val} (ha : WT p (.map kt vt) va) : PrimOK p vt .mapAt [va, vk] := by
  intro s0
  obtain ⟨es, rfl, _, h2⟩ := ha.map_inv
  rw [evalPrim]
  split
  · rename_i v hv
    obtain ⟨e, he, rfl⟩ := lookup_mem_snd1 hv
    exact Hoare.pure' fun _ h => ⟨h, h2 e he⟩
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

theorem prim_remove {et : Ty} {va vi : Val} (ha : WT p (.list et) va) (hi : WT p .integral vi) :
    PrimOK p (.list et) .remove [va, vi] := by
  intro s0
  obtain ⟨xs, rfl, hxs⟩ := ha.list_inv
  obtain ⟨i, rfl⟩ := hi.int_inv rfl
  rw [evalPrim]
  split
  · exact Hoare.pure' fun _ h => ⟨h, .list fun w hm => hxs w (List.mem_of_mem_eraseIdx hm)⟩
  · exact Hoare.raise' fun _ h => ⟨h, _, rfl⟩

/-! ### Iterators (R-10-LOOP-4) -/

theorem prim_iterOf_list {t : Ty} {va : Val} (ha : WT p (.list t) va) : PrimOK p (.iter t) .iterOf [va] := by
  obtain ⟨xs, rfl, _⟩ := ha.list_inv
  exact PrimOK.of_pure (by rw [evalPrim]) (.iterList ha)

theorem prim_iterOf_set {t : Ty} {va : Val} (ha : WT p (.set t) va) : PrimOK p (.iter t) .iterOf [va] := by
  obtain ⟨xs, rfl, hxs⟩ := ha.set_inv
  exact PrimOK.of_pure (by rw [evalPrim]) (.iterList (.list hxs))

theorem prim_iterOf_map {kt vt : Ty} {va : Val} (ha : WT p (.map kt vt) va) :
    PrimOK p (.iter (entryTy kt vt)) .iterOf [va] := by
  obtain ⟨es, rfl, hk, hv⟩ := ha.map_inv
  refine PrimOK.of_pure (by rw [evalPrim]) (.iterList (.list fun w hw => ?_))
  simp only [List.mem_map] at hw
  obtain ⟨kv, hm, rfl⟩ := hw
  exact .record (.cons (hk kv hm) (.cons (hv kv hm) .nil))

theorem prim_iterNext {t : Ty} {va : Val} (ha : WT p (.iter t) va) : PrimOK p (.opt t) .iterNext [va] := by
  cases ha with
  | iterList hs =>
      obtain ⟨xs, rfl, hxs⟩ := hs.list_inv
      refine PrimOK.of_pure (by rw [evalPrim]) ?_
      split
      · rename_i w hw; exact .some (hxs w (List.mem_of_getElem? hw))
      · exact .none _

theorem prim_iterAdvance {t : Ty} {va : Val} (ha : WT p (.iter t) va) : PrimOK p (.iter t) .iterAdvance [va] := by
  cases ha with
  | iterList hs => exact PrimOK.of_pure (by rw [evalPrim]) (.iterList hs)

theorem optPos_wt {xs : String} {c : Prop} [Decidable c] {n : Int} :
    WT p (.opt (.position xs)) (if c then .none else .some (.int n)) := by
  split
  · exact .none _
  · exact .some .position

theorem optPos_wt' {xs : String} {c : Prop} [Decidable c] {n : Int} :
    WT p (.opt (.position xs)) (if c then .some (.int n) else .none) := by
  split
  · exact .some .position
  · exact .none _

theorem prim_firstPos {op : Prim} (hop : op = .firstPos ∨ op = .lastPos) {t : Ty} {xs : String} {va : Val}
    (ha : WT p (.list t) va) : PrimOK p (.opt (.position xs)) op [va] := by
  obtain ⟨ls, rfl, _⟩ := ha.list_inv
  rcases hop with rfl | rfl <;> exact PrimOK.of_pure (by rw [evalPrim]) optPos_wt

theorem prim_tryPos {t : Ty} {xs : String} {va vk : Val} (ha : WT p (.list t) va) (hk : WT p .integral vk) :
    PrimOK p (.opt (.position xs)) .tryPos [va, vk] := by
  obtain ⟨ls, rfl, _⟩ := ha.list_inv
  obtain ⟨k, rfl⟩ := hk.int_inv rfl
  exact PrimOK.of_pure (by rw [evalPrim]) optPos_wt'

theorem prim_nextPos {t : Ty} {xs : String} {va vq : Val} (ha : WT p (.list t) va) (hq : WT p (.position xs) vq) :
    PrimOK p (.opt (.position xs)) .nextPos [va, vq] := by
  obtain ⟨ls, rfl, _⟩ := ha.list_inv
  obtain ⟨q, rfl⟩ := hq.int_inv rfl
  exact PrimOK.of_pure (by rw [evalPrim]) optPos_wt'

theorem prim_prevPos {xs : String} {vq : Val} (hq : WT p (.position xs) vq) :
    PrimOK p (.opt (.position xs)) .prevPos [vq] := by
  obtain ⟨q, rfl⟩ := hq.int_inv rfl
  exact PrimOK.of_pure (by rw [evalPrim]) optPos_wt'

theorem prim_midpoint {xs : String} {va vb : Val} (ha : WT p (.position xs) va) (hb : WT p (.position xs) vb) :
    PrimOK p (.position xs) .midpoint [va, vb] := by
  obtain ⟨a, rfl⟩ := ha.int_inv rfl
  obtain ⟨b, rfl⟩ := hb.int_inv rfl
  exact PrimOK.of_pure (by rw [evalPrim]) .position

theorem prim_some {t : Ty} {va : Val} (ha : WT p t va) : PrimOK p (.opt t) .some [va] :=
  PrimOK.of_pure (by rw [evalPrim]) (.some ha)

end prims

theorem listVarC_wt {fc : FnCx} {Γ : Env} {xs : String} {u : PUnit} (h : listVarC Γ xs = .ok u) :
    ∃ et, infer fc Γ true (.var xs) = .ok (.list et) := by
  unfold listVarC at h
  simp only [except_bind_eq_ok] at h
  obtain ⟨vi, hv, h⟩ := h
  split at h
  · rename_i et het
    refine ⟨et, ?_⟩
    simp [infer, hv, bind, Except.bind, het, pure, Except.pure]
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h

set_option hygiene false in
macro "wtA" : tactic => `(tactic| first
  | exact hA _ _ (.inl ‹_›) | exact hA _ _ (.inr ‹_›))

set_option maxHeartbeats 4000000 in
/-- **A typed primitive is never stuck** on operands of the shapes `Check` gives them. -/
theorem prim_ok {p : Program} {fc : FnCx} {Γ : Env} {ap : Bool} {op : Prim} {args : List Expr} {T : Ty}
    {vs : List Val} (hinf : infer fc Γ ap (.prim op args) = .ok T)
    (hargs : All2 (fun a w => ∀ ap' Ta, TypedAt fc Γ ap' a Ta → WT p Ta w) args vs) : PrimOK p T op vs := by
  unfold infer at hinf
  split at hinf
  all_goals (try dsimp only at hinf)
  all_goals (try simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false,
    exists_false] at hinf)
  all_goals decomp
  all_goals (try subst hinf)
  all_goals (rcases hargs with _ | ⟨hA, _ | ⟨hB, _ | ⟨hC, _ | _⟩⟩⟩)
  all_goals first
    | exact prim_addsub (.inl rfl) ((hA _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).1)
        ((hB _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).2)
    | exact prim_addsub (.inr rfl) ((hA _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).1)
        ((hB _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).2)
    | (obtain ⟨ka, kb, h1, h2, hk⟩ := mulKind_ok ‹_›
       exact prim_mul hk ((hA _ _ (.inl ‹_›)).kv h1) ((hB _ _ (.inl ‹_›)).kv h2))
    | exact prim_neg ((hA _ _ (.inl ‹_›)).kv (numOf_ok ‹_›))
    | exact prim_pow ((hA _ _ (.inl ‹_›)).kv (numOf_ok ‹_›))
    | (obtain ⟨f, h1, h2, rfl⟩ := powIKind_ok ‹_›
       exact prim_powI ((hA _ _ (.inl ‹_›)).kv h1) ((hB _ _ (.inl ‹_›)).kv h2))
    | (obtain ⟨f, h1, rfl⟩ := fconvKind_ok ‹_›
       exact prim_fconv ((hA _ _ (.inl ‹_›)).kv h1))
    | (obtain ⟨h1, rfl⟩ := decIntKind_ok ‹_›
       exact prim_decInt ((hA _ _ (.inl ‹_›)).kv h1))
    | (obtain ⟨h1, h2, rfl⟩ := ipowKind_ok ‹_›
       exact prim_ipow ((hA _ _ (.inl ‹_›)).kv h1) ((hB _ _ (.inl ‹_›)).kv h2))
    | (obtain ⟨f, h1, h2, rfl⟩ := powRKind_ok ‹_›
       exact prim_powR ((hA _ _ (.inl ‹_›)).kv h1) ((hB _ _ (.inl ‹_›)).kv h2))
    | exact prim_quot (fun q h => ‹∀ places, _ = NumKind.dec places → False› q h)
        ((hA _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).1) ((hB _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).2)
    | exact prim_rem ((hA _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).1) ((hB _ _ (.inl ‹_›)).kv (sameKind_ok ‹_›).2)
    | exact prim_roundDiv ‹_› ((hA _ _ (.inl ‹_›)).kv (numOf_ok ‹_›)) ((hB _ _ (.inl ‹_›)).kv (numOf_ok ‹_›))
    | exact prim_eqne (.inl rfl) (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_eqne (.inl rfl) (hA _ _ (.inr ‹_›)) (hB _ _ (.inl ‹_›))
    | exact prim_eqne (.inr rfl) (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_eqne (.inr rfl) (hA _ _ (.inr ‹_›)) (hB _ _ (.inl ‹_›))
    | exact prim_ltle (.inl rfl) (orderedPair_cmp ‹_› (hA _ _ (.inl ‹_›)) (hB _ _ (.inl ‹_›)))
    | exact prim_ltle (.inr rfl) (orderedPair_cmp ‹_› (hA _ _ (.inl ‹_›)) (hB _ _ (.inl ‹_›)))
    | exact prim_bool2 (.inl rfl) (hA _ _ (.inr ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_bool2 (.inr rfl) (hA _ _ (.inr ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_not (hA _ _ (.inr ‹_›))
    | exact prim_concat_list (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_count (.inl ⟨_, rfl⟩) (hA _ _ (.inl ‹_›))
    | exact prim_count (.inr (.inl ⟨_, rfl⟩)) (hA _ _ (.inl ‹_›))
    | exact prim_count (.inr (.inr ⟨_, _, rfl⟩)) (hA _ _ (.inl ‹_›))
    | exact prim_index (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_update (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›)) (hC _ _ (.inr ‹_›))
    | exact prim_append (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_firstlast (.inl rfl) (hA _ _ (.inl ‹_›))
    | exact prim_firstlast (.inr rfl) (hA _ _ (.inl ‹_›))
    | exact prim_insert_set (Ty.isKey_ordered ‹_›) (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_insert_map (Ty.isKey_ordered ‹_›) (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›)) (hC _ _ (.inr ‹_›))
    | exact prim_contains (.inl ⟨_, hA _ _ (.inl ‹_›)⟩)
    | exact prim_contains (.inr ⟨_, _, hA _ _ (.inl ‹_›)⟩)
    | exact prim_get (hA _ _ (.inl ‹_›))
    | exact prim_mapAt (hA _ _ (.inl ‹_›))
    | exact prim_remove (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | (obtain ⟨et, het⟩ := listVarC_wt (fc := fc) ‹listVarC _ _ = .ok _›
       first
         | exact prim_firstPos (.inl rfl) (hA _ _ (.inl het))
         | exact prim_firstPos (.inr rfl) (hA _ _ (.inl het))
         | exact prim_tryPos (hA _ _ (.inl het)) (hB _ _ (.inr ‹_›))
         | exact prim_nextPos (hA _ _ (.inl het)) (hB _ _ (.inr ‹_›)))
    | exact prim_prevPos (hA _ _ (.inl ‹_›))
    | exact prim_midpoint (hA _ _ (.inl ‹_›)) (hB _ _ (.inr ‹_›))
    | exact prim_iterNext (hA _ _ (.inl ‹_›))
    | exact prim_iterAdvance (hA _ _ (.inl ‹_›))
    | exact prim_some (hA _ _ (.inl ‹_›))
    | exact prim_text_dec (hA _ _ (.inl ‹_›))
    | exact prim_text_flt (hA _ _ (.inl ‹_›))
    | exact prim_textCp (hA _ _ (.inr ‹_›))
    | exact prim_sliceCheck ⟨_, hA _ _ (.inl ‹_›)⟩ (hB _ _ (.inr ‹_›)) (hC _ _ (.inr ‹_›))
    | (subst_vars
       first
         | exact prim_iterOf_list (hA _ _ (.inl ‹_›))
         | exact prim_iterOf_set (hA _ _ (.inl ‹_›))
         | exact prim_iterOf_map (hA _ _ (.inl ‹_›)))

end Core
