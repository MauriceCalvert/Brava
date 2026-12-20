/-
Featherweight Brava — statements of a proven program raise no logic panic
(towards T7): the statement invariant and what each completion guarantees.

Three views of one frame run side by side: the proof layer's abstract state
`st`, `Check`'s environment `Γ`, and `Eval`'s bindings `env`. `RInv Γ env`
is what holds of the runtime frame alone (with `Check`'s types and roles);
`SInv st Γ env` adds the abstract state. Liveness matters only for
positions (R51): a live position is valid for its list. `Reach Γ Γ' b` says
how `Check`'s environment may evolve inside a block `b`: the same types and
roles, and a position dies only when its list's length may change in `b`.
-/
import Featherweight.ExprProof
import Featherweight.Frame

namespace Core

open Core.Proof

/-! ## Invariants -/

/-- A position's list is not an owner (`checkPositionTy`). -/
def PosOwn (Γ : Env) : Prop :=
  ∀ x vi xs vl, Γ.lookup x = some vi → vi.ty.positionList? = some xs → Γ.lookup xs = some vl →
    vl.role ≠ .withOwner

/-- `PosOwn` carries over to a view whose bindings each come from one of the same type and role. -/
theorem PosOwn.back {Γ Γ' : Env} (h : PosOwn Γ)
    (hb : ∀ y vi', Γ'.lookup y = some vi' → ∃ vi0, Γ.lookup y = some vi0 ∧ vi'.ty = vi0.ty ∧ vi'.role = vi0.role) :
    PosOwn Γ' := by
  intro x vi xs vl hl hxs hxl
  obtain ⟨vi0, hl0, ht, _⟩ := hb x vi hl
  obtain ⟨vl0, hl0', _, hr0⟩ := hb xs vl hxl
  rw [hr0]; exact h x vi0 xs vl0 hl0 (ht ▸ hxs) hl0'

/-- The runtime frame, with `Check`'s view of it. -/
structure RInv (pg : Program) (Γ : Env) (env : List (String × Binding)) : Prop where
  fits : EnvFits env
  nd : ND env
  /-- A typed binding holds a value of its type (bound by `conform`). -/
  hasTy : ∀ x b t v, env.lookup x = some b → b.ty = some t → b.val = some v → t.positionOk = true →
    HasTy t v
  /-- A binding that is not read-only (assignable, a borrowed handle, an
  owner) is typed, with `Check`'s type. -/
  plain : ∀ x vi b, Γ.lookup x = some vi → vi.typedB = true → env.lookup x = some b → b.ty = some vi.ty
  /-- Every live binding is valid for its type (positions, R51). -/
  valty : ∀ x vi b w, Γ.lookup x = some vi → vi.dead = false → env.lookup x = some b →
    b.val = some w → ValTy env vi.ty w
  posok : ∀ x vi, Γ.lookup x = some vi → vi.ty.positionOk = true
  /-- A position's list is a binding (`checkPositionTy`). -/
  posList : ∀ x vi xs, Γ.lookup x = some vi → vi.ty.positionList? = some xs →
    ∃ vl el, Γ.lookup xs = some vl ∧ vl.ty = .list el
  /-- A position's list is not an owner (`checkPositionTy`), so moving or releasing an owner kills
  no position's list. -/
  posOwn : PosOwn Γ
  /-- `Check`'s bindings are all in the runtime frame. -/
  inEnv : ∀ x, (Γ.lookup x).isSome → (env.lookup x).isSome
  /-- Every binding's closures are the program's, created at its type (#450); a closure,
  unlike a position, never goes stale, so this holds of dead bindings too. -/
  clo : ∀ x vi b w, Γ.lookup x = some vi → env.lookup x = some b → b.val = some w → CloTy pg vi.ty w

/-- The statement invariant. -/
structure SInv (pg : Program) (st : AState) (Γ : Env) (env : List (String × Binding)) : Prop where
  r : RInv pg Γ env
  covers : Covers st env
  agree : ∀ x vi t a, Γ.lookup x = some vi → vi.dead = false → st.lookup x = some (t, a) → t = vi.ty
  stPos : ∀ x t a, st.lookup x = some (t, a) → t.positionOk = true
  /-- Where both are typed, the abstract and runtime types agree. -/
  tyEq : ∀ x b t t' a, env.lookup x = some b → b.ty = some t → st.lookup x = some (t', a) → t' = t
  /-- The abstract state names only bindings `Check` knows. -/
  stΓ : ∀ x, (st.lookup x).isSome → (Γ.lookup x).isSome

theorem SInv.einv {st : AState} {Γ : Env} {env : List (String × Binding)} (h : SInv pg st Γ env) :
    EInv pg st Γ env where
  covers := h.covers
  fits := h.r.fits
  agree := h.agree
  valty := h.r.valty
  posok := h.r.posok
  clo := h.r.clo

/-- How `Check`'s environment evolves inside a block `b`: the bindings of `Γ`
keep their types and roles, and a position dies only when the length of its
list may change in `b`. -/
def Reach (Γ Γ' : Env) (b : List Stmt) : Prop :=
  ∀ x vi vi', Γ.lookup x = some vi → Γ'.lookup x = some vi' →
    vi'.ty = vi.ty ∧ vi'.role = vi.role ∧
    (vi'.dead = true → vi.dead = false → ∃ xs, vi.ty.positionList? = some xs ∧ xs ∈ lengthChangedIn b)

/-! ## Havoc -/

/-- `havoc` keeps the shape of the state. -/
theorem AState.shape_havoc (st : AState) (xs : List String) :
    AState.shape (st.havoc xs) = AState.shape st := by
  unfold AState.shape AState.havoc
  rw [List.map_map]
  congr 1
  funext p
  obtain ⟨y, t, v⟩ := p
  simp only [Function.comp]
  split <;> rfl

theorem AState.lookup_havoc (st : AState) (xs : List String) (x : String) :
    (st.havoc xs).lookup x = (st.lookup x).map fun (t, v) => if xs.contains x then (t, topOf t) else (t, v) := by
  induction st with
  | nil => rfl
  | cons p st ih =>
      obtain ⟨y, t, v⟩ := p
      unfold AState.havoc at *
      simp only [List.map_cons, List.lookup_cons]
      by_cases h : x = y
      · subst h; split <;> simp_all
      · have hne : (x == y) = false := by simpa using h
        simp only [hne]
        split <;> (simp only [List.lookup_cons, hne]; exact ih)

/-- **Havoc is sound.** After a block that may assign `A`, the frame (related
to the entry frame by `Frame`) is covered by the entry state with `A`
havocked: a name of `A` holds a value of its type, any other name kept its
value or died. Assigned names are `plain`, so typed. -/
theorem covers_havoc {st : AState} {Γ : Env} {A : List String} {env0 env : List (String × Binding)}
    (hs : SInv pg st Γ env0) (hfr : All2 (VRel A) env0 env) (hf : EnvFits env)
    (hty : ∀ x b t v, env.lookup x = some b → b.ty = some t → b.val = some v → t.positionOk = true →
      HasTy t v)
    (hplain : ∀ x ∈ A, ∀ vi, Γ.lookup x = some vi → vi.typedB = true) :
    Covers (st.havoc A) env := by
  intro x b w hb hw
  obtain ⟨b0, hb0, _, hbt, hbv⟩ := All2.lookup_vrel hfr hb
  simp only at hbt hbv
  unfold AState.get
  rw [AState.lookup_havoc]
  cases hx : st.lookup x with
  | none => exact .top _
  | some ta =>
      obtain ⟨t, a⟩ := ta
      simp only [Option.map_some]
      split
      · rename_i hA
        have hA : x ∈ A := by simpa using hA
        obtain ⟨vi, hvi⟩ := Option.isSome_iff_exists.mp (hs.stΓ x (by simp [hx]))
        have hpl := hs.r.plain x vi b0 hvi (hplain x hA vi hvi) hb0
        have ht := hs.tyEq x b0 vi.ty t a hb0 hpl hx
        subst ht
        have hpos := hs.stPos x vi.ty a hx
        exact topOf_conc' hpos (hty x b vi.ty w hb (hbt.trans hpl) hw hpos) (hf.lookup hb hw)
      · rename_i hA
        have hA : x ∉ A := by simpa using hA
        rcases hbv with hbv | hbv | hbv
        · have := hs.covers x b0 w hb0 (hbv ▸ hw)
          unfold AState.get at this
          rw [hx] at this
          exact this
        · rw [hbv] at hw; cases hw
        · exact absurd hbv hA

end Core
