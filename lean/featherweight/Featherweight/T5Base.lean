/-
Featherweight Brava — T5: the relations and the state operations.

The original program runs from a state `s0`, the rewritten one from `s`. They hold
the same owner table and gateway log, and frames with the same names and declared
types (`EnvRev`) whose values are equal — except that a variable the original
lost to a panicked loan (dead, R-00-MUTABLE-20) may still hold its old value in the
rewritten run, which rebinds nothing on a panic. A read of such a variable is stuck
in the original, so on every good run of the original the two agree.

The rewritten frame also satisfies `Inv`: distinct names, every value of a
position-free declared type is a value of that type (so `conform` returns it
unchanged), no name of the rewrite's own, lent variables of `LoanTy` types, and
parameters with their declared types.
-/
import Featherweight.Deloan

namespace Core
namespace Deloan

open Core.Proof

/-! ## Kept loans (#811) -/

theorem mem_keepNames {p : Program} {f : String} :
    f ∈ keepNames p ↔ (p.fns.find? (·.name == f)).any keeps = true := by
  unfold keepNames
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨fn, ⟨_, h⟩, rfl⟩; exact h
  · intro h
    cases hf : p.fns.find? (·.name == f) with
    | none => rw [hf] at h; cases h
    | some g =>
        have hg := List.mem_of_find?_eq_some hf
        have hn : g.name = f := by simpa using List.find?_some hf
        refine ⟨g, ⟨hg, ?_⟩, hn⟩
        rw [hn]; exact h

theorem keepNames_of_find {p : Program} {f : String} {fn : Fn} (hf : p.fns.find? (·.name == f) = some fn) :
    f ∈ keepNames p ↔ keeps fn = true := by
  rw [mem_keepNames, hf]; rfl

theorem mem_muts {fn : Fn} {q : Param} (h : q ∈ muts fn) :
    q ∈ fn.params ∧ q.isMutable = true ∧ keeps fn = false := by
  unfold muts at h
  cases hk : keeps fn
  · rw [hk] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter] at h; exact ⟨h.1, h.2, rfl⟩
  · rw [hk] at h; simp at h

theorem muts_of {fn : Fn} (hk : keeps fn = false) : muts fn = fn.params.filter (·.isMutable) := by
  simp [muts, hk]

theorem muts_length_le (fn : Fn) : (muts fn).length ≤ fn.params.length := by
  unfold muts; split
  · exact Nat.zero_le _
  · exact List.length_filter_le _ _

/-! ## Good completions -/

/-- What T5 speaks about: every completion but a stuck state and fuel exhaustion. -/
def Good5 : Signal → Prop
  | .stuck _ | .fuel => False
  | _ => True

/-- Not a `return`, `exit` or `next` (what an expression or a call can end with). -/
def NoCtl : Signal → Prop
  | .ret _ | .exit | .next => False
  | _ => True

/-! ## Frames -/

abbrev BEnv := List (String × Binding)

/-- One binding of each frame: same name and type; the same value, or the original's
is dead and the name is lent somewhere. -/
def BRel (LN : List String) (p q : String × Binding) : Prop :=
  q.1 = p.1 ∧ q.2.ty = p.2.ty ∧ (q.2.val = p.2.val ∨ (p.2.val = none ∧ p.1 ∈ LN))

def EnvRev (LN : List String) (e0 e : BEnv) : Prop := All2 (BRel LN) e0 e

theorem EnvRev.refl (LN : List String) : ∀ e : BEnv, EnvRev LN e e
  | [] => .nil
  | _ :: e => .cons ⟨rfl, rfl, .inl rfl⟩ (EnvRev.refl LN e)

theorem EnvRev.names {LN : List String} : ∀ {e0 e : BEnv}, EnvRev LN e0 e → e.map Prod.fst = e0.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons h r => by simp [h.1, EnvRev.names r]

theorem EnvRev.length {LN : List String} {e0 e : BEnv} (h : EnvRev LN e0 e) : e.length = e0.length := by
  have := congrArg List.length (EnvRev.names h); simpa using this

theorem EnvRev.lookup {LN : List String} : ∀ {e0 e : BEnv}, EnvRev LN e0 e → ∀ x,
    (e0.lookup x = none ∧ e.lookup x = none) ∨
      ∃ b0 b, e0.lookup x = some b0 ∧ e.lookup x = some b ∧ BRel LN (x, b0) (x, b)
  | _, _, .nil, _ => .inl ⟨rfl, rfl⟩
  | (y0, b0) :: e0, (y, b) :: e, .cons ⟨h1, h2, h3⟩ r, x => by
      simp only at h1; subst y
      simp only [List.lookup_cons]
      by_cases hx : x = y0
      · subst hx; simp only [beq_self_eq_true]; exact .inr ⟨b0, b, rfl, rfl, rfl, h2, h3⟩
      · have : (x == y0) = false := by simpa using hx
        simp only [this]; exact EnvRev.lookup r x

/-- Reading a binding: the original reads a value only if the rewritten run reads the same. -/
theorem EnvRev.val {LN : List String} {e0 e : BEnv} (h : EnvRev LN e0 e) {x : String} {b0 : Binding} {v : Val}
    (h0 : e0.lookup x = some b0) (hv : b0.val = some v) : ∃ b, e.lookup x = some b ∧ b.val = some v ∧ b.ty = b0.ty := by
  rcases EnvRev.lookup h x with ⟨h1, _⟩ | ⟨c0, c, h1, h2, _, ht, hr⟩
  · rw [h1] at h0; cases h0
  · rw [h1] at h0; cases h0
    rcases hr with hr | ⟨hn, _⟩
    · exact ⟨c, h2, by rw [hr, hv], ht⟩
    · rw [hv] at hn; cases hn

theorem EnvRev.update {LN : List String} (x : String) (o : Option Val) :
    ∀ {e0 e : BEnv}, EnvRev LN e0 e →
      EnvRev LN (updateEnv x (fun b => { b with val := o }) e0) (updateEnv x (fun b => { b with val := o }) e)
  | _, _, .nil => .nil
  | (y0, b0) :: e0, (y, b) :: e, .cons ⟨h1, h2, h3⟩ r => by
      simp only at h1; subst y
      unfold updateEnv
      by_cases hx : y0 = x
      · simp only [hx, beq_self_eq_true, ↓reduceIte]
        exact .cons ⟨rfl, h2, .inl rfl⟩ r
      · have : (y0 == x) = false := by simpa using hx
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact .cons ⟨rfl, h2, h3⟩ (EnvRev.update x o r)

theorem EnvRev.drop {LN : List String} : ∀ (k : Nat) {e0 e : BEnv}, EnvRev LN e0 e → EnvRev LN (e0.drop k) (e.drop k)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | k + 1, _, _, .cons _ r => EnvRev.drop k r

/-! ## The invariant of the rewritten frame -/

/-- The names of the frame have no `#` and are not `result`. -/
def FreshName (x : String) : Prop := '#' ∉ x.toList ∧ x ≠ "result"

/-- A binding whose value `Inv` types: a lent variable, or a `mutable` parameter of a function `F`
whose loans the rewrite turns into copy-backs (their finals and copy-backs are read at their types;
a kept function's lent parameters return by the kept loan, #811). Other bindings need not be typed (a release
function's parameters are bound to a record's fields with no `conform`, plan D3). -/
def TypedName (p : Program) (F : Fn) (x : String) : Prop :=
  x ∈ loanedNames p ∨ ∃ q ∈ F.params, q.isMutable = true ∧ keeps F = false ∧ x = q.name

structure Inv (p : Program) (F : Fn) (e : BEnv) : Prop where
  nd : (e.map Prod.fst).Nodup
  typed : ∀ x b, (x, b) ∈ e → TypedName p F x → ∀ t v, b.ty = some t → t.hasPosition = false → b.val = some v → HasTy t v
  fresh : ∀ x ∈ e.map Prod.fst, FreshName x
  lent : ∀ x b, (x, b) ∈ e → x ∈ loanedNames p → ∀ t, b.ty = some t → LoanTy t
  params : ∀ x b, (x, b) ∈ e → ∀ q ∈ F.params, x = q.name → b.ty = some q.ty

theorem Inv.nil (p : Program) (F : Fn) : Inv p F [] :=
  ⟨List.nodup_nil, fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h)⟩

theorem fieldsInert_lookup : ∀ {fts : List (String × Ty)}, fieldsInert fts = true →
    ∀ {f : String} {t : Ty}, fts.lookup f = some t → t.inert = true
  | [], _, _, _, h => by simp at h
  | (g, t') :: fts, hp, f, t, h => by
      simp only [fieldsInert, Bool.and_eq_true] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsInert_lookup hp.2 h

mutual
/-- A value of an inert type holds no handle (`Ty.inert`, finding #481). -/
theorem HasTy.handles_inert : ∀ {t : Ty} {v : Val}, HasTy t v → t.inert = true → v.handles = []
  | _, _, .range _ _ _, _ | _, _, .integral _, _ | _, _, .position _ _, _ | _, _, .decimal _ _, _
  | _, _, .float _ _ _, _ | _, _, .boolean _, _ | _, _, .enum _, _
  | _, _, .none _, _ => rfl
  | _, _, .record hf, h => by
      rw [Val.handles]; exact HasTyFields.handles_inert hf (by simpa [Ty.inert] using h)
  | _, _, .union hl hw, h => by
      rw [Val.handles]; exact HasTy.handles_inert hw (fieldsInert_lookup (by simpa [Ty.inert] using h) hl)
  | _, _, .some hw, h => by rw [Val.handles]; exact HasTy.handles_inert hw (by simpa [Ty.inert] using h)
  | _, _, .list hw, h => by
      rw [Val.handles]
      exact handlesList_nil fun w hm => HasTy.handles_inert (hw w hm) (by simpa [Ty.inert] using h)
  | _, _, .set hw, h => by
      rw [Val.handles]
      exact handlesList_nil fun w hm => HasTy.handles_inert (hw w hm) (by simpa [Ty.inert] using h)
  | _, _, .map hk hv, h => by
      simp only [Ty.inert, Bool.and_eq_true] at h
      rw [Val.handles]
      exact handlesPairs_nil (fun kv hm => HasTy.handles_inert (hk kv hm) h.1)
        (fun kv hm => HasTy.handles_inert (hv kv hm) h.2)
  | _, _, .fn he, _ => by rw [Val.handles]; exact he
  | _, _, .iter hw, h => by
      rw [Val.handles, Val.handles]
      exact handlesList_nil fun w hm => HasTy.handles_inert (hw w hm) (by simpa [Ty.inert] using h)
  | _, _, .handle, h => by simp [Ty.inert] at h
  | _, _, .namedRecord hl hf, h => by
      simp only [Ty.inert] at h
      have hd := fieldsInert_lookup_true h hl
      simp only [Ty.inert] at hd
      rw [Val.handles]
      exact HasTyFields.handles_inert hf (by rw [fieldsInert_closeFields h]; exact hd)
  | _, _, .namedUnion hl ht hw, h => by
      simp only [Ty.inert] at h
      have hd := fieldsInert_lookup_true h hl
      simp only [Ty.inert] at hd
      rw [Val.handles]
      exact HasTy.handles_inert hw (fieldsInert_lookup (by rw [fieldsInert_closeFields h]; exact hd) ht)

theorem HasTyFields.handles_inert : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    HasTyFields fts fvs → fieldsInert fts = true → Val.handlesFields fvs = []
  | _, _, .nil, _ => rfl
  | _, _, .cons hw rest, h => by
      simp only [fieldsInert, Bool.and_eq_true] at h
      rw [Val.handlesFields, HasTy.handles_inert hw h.1, HasTyFields.handles_inert rest h.2]; rfl
end

theorem chainV_handles : ∀ {fins : List Val}, (∀ w ∈ fins, w.handles = []) → (chainV fins).handles = []
  | [], _ => by simp [chainV, Val.handles, Val.handlesFields]
  | w :: ws, h => by
      have h1 := h w (List.mem_cons_self ..)
      have h2 := chainV_handles (fins := ws) fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [chainV, Val.handles, Val.handlesFields] at h2 ⊢
      rw [h1, h2]; rfl

/-- The record of a loan copy's `return` holds the handles of the original result only, when
the finals hold none. -/
theorem recV_handles {v : Val} {fins : List Val} (h : ∀ w ∈ fins, w.handles = []) :
    (recV v fins).handles = v.handles := by
  simp only [recV, Val.handles, Val.handlesFields, chainV_handles h, List.append_nil]

/-- A value of a `LoanTy` type is not a handle. -/
theorem not_handle_of_loanTy {t : Ty} {v : Val} (ht : LoanTy t) (hv : HasTy t v) : ∀ i, v ≠ .handle i := by
  intro i he
  subst he
  cases hv
  have := ht.2; simp [Ty.hasHandle] at this

/-! ## The relations -/

/-- States: the same owner table and log; frames related by `ER`. -/
def SameBut (ER : BEnv → BEnv → Prop) (s0 s : St) : Prop := s = { s0 with env := s.env } ∧ ER s0.env s.env

/-- The frame during an `ensure` of a loan copy: `result` is the record, whose
`#v` is the original's `result` (if the original has one). -/
def EnvW (LN : List String) (e0 e : BEnv) : Prop :=
  ∃ e0' e' rv, e = ("result", ⟨none, some rv⟩) :: e' ∧ EnvRev LN e0' e' ∧ "result" ∉ e0'.map Prod.fst ∧
    ((e0 = e0' ∧ ∃ rest, rv = .record "#L" (("#v", .bool true) :: rest)) ∨
     ∃ v', e0 = ("result", ⟨none, some v'⟩) :: e0' ∧ ∃ rest, rv = .record "#L" (("#v", v') :: rest))

def EnvX (LN : List String) : Bool → BEnv → BEnv → Prop
  | false => EnvRev LN
  | true => EnvW LN

/-- Expressions: related by `EnvX`; signals equal. -/
def KX (LN : List String) (w : Bool) : RelK :=
  ⟨Good5, SameBut (EnvX LN w), fun e e' _ _ => e = e'⟩

/-- Finals: the values of `ps` in a frame. -/
def readAll (ps : List Param) (e : BEnv) : Option (List Val) :=
  ps.mapM fun q => (e.lookup q.name).bind (·.val)

/-- Signals of a frame. In a plain frame equal; in the loan copy of `F` a `return`
of the original's `v` is the rewritten `return` of `recV v fins`, where `fins` are
what the frame held at the `return` — a frame of which the current one is a
suffix (only scopes have closed since). -/
def ESig (p : Program) (F : Fn) : Option (List Param) → Signal → Signal → St → St → Prop
  | none, e, e', _, _ => e = e'
  | some ps, e, e', _, t => (e = e' ∧ ∀ v, e ≠ .ret v) ∨
      ∃ v fins eret, e = .ret v ∧ e' = .ret (recV v fins) ∧ Inv p F eret ∧ t.env <:+ eret ∧
        readAll ps eret = some fins

/-- In a loan copy, its parameters stay bound and live (they are read at every `return`). -/
def LiveP (ps : List Param) (e : BEnv) : Prop := ∀ q ∈ ps, ∃ b v, e.lookup q.name = some b ∧ b.val = some v

/-- Statements of `F`'s frame. -/
def KS (p : Program) (F : Fn) (L : Option (List Param)) : RelK :=
  ⟨Good5, fun s0 s => SameBut (EnvRev (loanedNames p)) s0 s ∧ Inv p F s.env ∧ (∀ ps, L = some ps → LiveP ps s.env),
    ESig p F L⟩

end Deloan
end Core
