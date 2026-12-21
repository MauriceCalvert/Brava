/-
Featherweight Brava — the checking rules (rationale 27 §6).

A core program is accepted only if it passes three checks: typing, loans
and ownership. They are checked together, statement by statement, over
an environment that records each binding's type, its role, and whether
it is dead (moved, released, or possibly loaned across a panic).

The checker is deliberately conservative: where the precise rule would
need path-sensitive reasoning the core does not yet have, it rejects.
Each such place says so. What it must guarantee is the link to `Eval`:

* T1 — an accepted program never reaches `Signal.stuck`;
* T2 — on every run of an accepted program that ends, every handle is
  released exactly once.

Random testing (§8 plan stage 2) checks both against `Eval` on generated
programs; the proofs come after.

The proof layer for logic panics (T7) is a separate static check and is
not here: this file accepts programs that may raise `RangeOverflow`.
-/
import Featherweight.Eval

namespace Core

/-! ## Environments -/

/-- How a binding may be used. -/
inductive Role where
  /-- A local or a `mutable` parameter: readable, assignable, loanable. -/
  | plain
  /-- An ordinary parameter, `p'old`, `result`, or a `case`/`when` binder. -/
  | readOnly
  /-- An ordinary parameter of handle type: may be lent to calls; never
  released, moved or stored (§6 rule 3, "borrowed"). -/
  | borrowed
  /-- A `with` binding: owns its handle until the block ends, or until it
  is released or moved. -/
  | withOwner
  /-- The destination of a `move`, returned at once. -/
  | moveOwner
  /-- A binding that borrows the elements of the `Releasable` collection held
  by `src` while it is iterated (#520; R-10-LOOP-4, R-15-WITH-10,
  R-15-WITH-17: the lender keeps ownership): the hidden iterator, its item
  and a handle-typed `case` binder of either. A borrower is never released,
  moved or lent as `mutable` (its role is neither `plain` nor an owner) and is
  assigned only by advancing it (`assignBorrow`), and `src` is neither released nor moved while a borrower of it is
  in scope (`Env.lentFrom`). `Check` declares it for `decl it := iterOf(src)` over such a
  collection (`declBorrow`) and keeps it through `it = iterAdvance(it)` (`assignBorrow`). -/
  | borrower (src : String)
  deriving Repr, DecidableEq, Inhabited

structure VarInfo where
  ty : Ty
  role : Role
  dead : Bool := false
  deriving Repr, Inhabited

/-- The roles whose runtime binding carries `Check`'s type: every role except a read-only binding
and a borrower (a handle-typed `case` binder of an iterator's item is a borrower that `Eval` declares
read-only, `declare x none`; R-15-WITH-17). -/
def Role.typedRole : Role → Bool
  | .readOnly => false
  | .borrower _ => false
  | _ => true

def Ty.isIter : Ty → Bool
  | .iter _ => true
  | _ => false

/-- The bindings whose runtime binding carries `Check`'s type: a typed role (`Role.typedRole`), or a
borrower of iterator type — the hidden iterator `decl` declares with its type (`declBorrow`), which
`it = iterAdvance(it)` rebinds (`assignBorrow`). -/
def VarInfo.typedB (vi : VarInfo) : Bool := vi.role.typedRole || (match vi.role with
  | .borrower _ => vi.ty.isIter
  | _ => false)

theorem VarInfo.typedB_of_role {vi : VarInfo} (h : vi.role.typedRole = true) : vi.typedB = true := by
  simp [VarInfo.typedB, h]

theorem VarInfo.typedB_congr {a b : VarInfo} (hr : a.role = b.role) (ht : a.ty = b.ty) : a.typedB = b.typedB := by
  simp [VarInfo.typedB, hr, ht]

/-- Is `vi` a borrower of the elements held by `src`? -/
def VarInfo.borrows (vi : VarInfo) (src : String) : Bool :=
  !vi.dead && vi.role == .borrower src

/-- Bindings, innermost first, as in `Eval` (a block's declarations are a
prefix that is dropped when the block ends). -/
abbrev Env := List (String × VarInfo)

/-- Is a live binding of `Γ` a borrower of `src`'s elements? While one is,
`src` may not be released, moved or passed in transit (R-15-WITH-17). -/
def Env.lentFrom (Γ : Env) (src : String) : Bool :=
  Γ.any fun (_, vi) => vi.borrows src

theorem Env.lentFrom_nil (src : String) : Env.lentFrom [] src = false := rfl

/-- An environment without borrowers lends from no source. -/
theorem Env.lentFrom_false {Γ : Env} (h : ∀ x vi, (x, vi) ∈ Γ → ∀ src, vi.role ≠ .borrower src)
    (src : String) : Env.lentFrom Γ src = false := by
  unfold Env.lentFrom
  apply List.any_eq_false.mpr
  intro ⟨x, vi⟩ hm
  have := h x vi hm src
  simp [VarInfo.borrows, this]

/-- Finding #811: `Check` admits a `mutable` parameter carrying a handle (a loan of a
`with mutable` owner, R-00-MUTABLE-20) while this flag is on, as it is. The typed proofs state
such a frame over `ParamsΓL` (`callInner_okLent`, `stmt1_loanCall`); with the flag off a lent
handle is rejected by `paramRole`. -/
def lendHandles : Bool := true

/-- A `mutable` parameter whose type carries a handle: a loan of an owner's value
(R-00-MUTABLE-9, R-15-WITH-16). -/
def Param.lent (q : Param) : Bool := q.isMutable && q.ty.hasHandle

/-- What a function body is checked against. -/
structure FnCx where
  prog : Program
  fn : Fn
  loopDepth : Nat := 0
  /-- The names lent inside a `try` in the innermost loop's body that its head takes live: each
  must be live at every loop-back, a `next` or the body's end (R-00-MUTABLE-20, `loopBack`). -/
  back : List String := []
  /-- Those its end takes live: each must be live at every `exit` (`loopExitBack`). -/
  exitBack : List String := []

abbrev C := Except String

def fail (msg : String) : C α := throw msg

def Env.has (Γ : Env) (x : String) : Bool := (Γ.lookup x).isSome

def Env.modify (Γ : Env) (x : String) (f : VarInfo → VarInfo) : Env :=
  Γ.map fun (y, vi) => if y == x then (y, f vi) else (y, vi)

/-- The outer environment's bindings, with their states after a block. -/
def restrict (outer inner : Env) : Env := inner.drop (inner.length - outer.length)

def fresh (Γ : Env) (x : String) : C Unit :=
  if Γ.has x then fail s!"{x} is already declared (no shadowing, R-11-SHADOW-1)"
  -- `result` names the return value in `ensure` (finding #411)
  else if x == "result" then fail "`result` is reserved for the return value"
  else pure ()

/-! ## Types -/

mutual
/-- Does a type mention a position type anywhere (R51)? -/
def Ty.hasPosition : Ty → Bool
  | .position _ => true
  | .record _ fts | .union _ fts => fieldsHavePosition fts
  | .opt t | .list t | .set t | .iter t => t.hasPosition
  | .map k v => k.hasPosition || v.hasPosition
  | .fn ps r _ _ => tysHavePosition ps || r.hasPosition
  -- a member of a recursive group (#897): read over the group's definitions (an open reference
  -- `named m []` adds nothing: its definitions are the group's own)
  | .named _ g => fieldsHavePosition g
  | _ => false

def fieldsHavePosition : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => t.hasPosition || fieldsHavePosition fs

def tysHavePosition : List Ty → Bool
  | [] => false
  | t :: ts => t.hasPosition || tysHavePosition ts
end

mutual
/-- Is a type approximate, or does it contain an approximate type (an IEEE float,
R-02-FLOAT-3)? Its values are not `Equatable`: `==` and `<>` on them are rejected
(R-02-FLOAT-2, `E_FLOAT_EQUALITY`). -/
def Ty.hasFloat : Ty → Bool
  | .float .. => true
  | .record _ fts | .union _ fts => fieldsHaveFloat fts
  | .named _ g => fieldsHaveFloat g
  | .opt t | .list t | .set t | .iter t => t.hasFloat
  | .map k v => k.hasFloat || v.hasFloat
  | _ => false

def fieldsHaveFloat : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => t.hasFloat || fieldsHaveFloat fs
end

mutual
/-- Does a type mention a function type anywhere? Its values may hold closures, whose
function a call through them runs (rationale 27 §8, finding #450). -/
def Ty.hasFn : Ty → Bool
  | .fn .. => true
  | .record _ fts | .union _ fts => fieldsHaveFn fts
  | .named _ g => fieldsHaveFn g
  | .opt t | .list t | .set t | .iter t => t.hasFn
  | .map k v => k.hasFn || v.hasFn
  | _ => false

def fieldsHaveFn : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => t.hasFn || fieldsHaveFn fs
end

/-! ### The type predicates of a recursive group's closed definitions (#897)

A predicate of a reference `named n g` is read over the group's definitions, in which an open
reference `named m []` adds nothing (`fieldsP [] = false`); so closing a definition with a group the
predicate is false of keeps its value (`P (closeRefs g t) = P t`), and a member's definition, closed,
has it false. -/

mutual
theorem Ty.hasPosition_closeRefs {g : List (String × Ty)} (hg : fieldsHavePosition g = false) :
    ∀ t : Ty, (t.closeRefs g).hasPosition = t.hasPosition
  | .named _ [] => by simp [Ty.closeRefs, Ty.hasPosition, fieldsHavePosition, hg]
  | .record _ fs | .union _ fs => by
      simp only [Ty.closeRefs, Ty.hasPosition]; exact fieldsHavePosition_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, Ty.hasPosition]; exact Ty.hasPosition_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, Ty.hasPosition, Ty.hasPosition_closeRefs hg k, Ty.hasPosition_closeRefs hg v]
  | .fn ps r _ _ => by
      simp only [Ty.closeRefs, Ty.hasPosition, Ty.hasPosition_closeRefs hg r, tysHavePosition_closeTys hg ps]
  | .named _ (_ :: _) | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs]
theorem tysHavePosition_closeTys {g : List (String × Ty)} (hg : fieldsHavePosition g = false) :
    ∀ ts : List Ty, tysHavePosition (Ty.closeTys g ts) = tysHavePosition ts
  | [] => by simp [Ty.closeTys]
  | t :: ts => by
      simp only [Ty.closeTys, tysHavePosition, Ty.hasPosition_closeRefs hg t, tysHavePosition_closeTys hg ts]
theorem fieldsHavePosition_closeFields {g : List (String × Ty)} (hg : fieldsHavePosition g = false) :
    ∀ fs : List (String × Ty), fieldsHavePosition (Ty.closeFields g fs) = fieldsHavePosition fs
  | [] => by simp [Ty.closeFields]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, fieldsHavePosition, Ty.hasPosition_closeRefs hg t,
        fieldsHavePosition_closeFields hg fs]
end

mutual
theorem Ty.hasFloat_closeRefs {g : List (String × Ty)} (hg : fieldsHaveFloat g = false) :
    ∀ t : Ty, (t.closeRefs g).hasFloat = t.hasFloat
  | .named _ [] => by simp [Ty.closeRefs, Ty.hasFloat, fieldsHaveFloat, hg]
  | .record _ fs | .union _ fs => by
      simp only [Ty.closeRefs, Ty.hasFloat]; exact fieldsHaveFloat_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, Ty.hasFloat]; exact Ty.hasFloat_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, Ty.hasFloat, Ty.hasFloat_closeRefs hg k, Ty.hasFloat_closeRefs hg v]
  | .fn .. => by simp [Ty.closeRefs, Ty.hasFloat]
  | .named _ (_ :: _) | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs]
theorem fieldsHaveFloat_closeFields {g : List (String × Ty)} (hg : fieldsHaveFloat g = false) :
    ∀ fs : List (String × Ty), fieldsHaveFloat (Ty.closeFields g fs) = fieldsHaveFloat fs
  | [] => by simp [Ty.closeFields]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, fieldsHaveFloat, Ty.hasFloat_closeRefs hg t,
        fieldsHaveFloat_closeFields hg fs]
end

mutual
theorem Ty.hasFn_closeRefs {g : List (String × Ty)} (hg : fieldsHaveFn g = false) :
    ∀ t : Ty, (t.closeRefs g).hasFn = t.hasFn
  | .named _ [] => by simp [Ty.closeRefs, Ty.hasFn, fieldsHaveFn, hg]
  | .record _ fs | .union _ fs => by
      simp only [Ty.closeRefs, Ty.hasFn]; exact fieldsHaveFn_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, Ty.hasFn]; exact Ty.hasFn_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, Ty.hasFn, Ty.hasFn_closeRefs hg k, Ty.hasFn_closeRefs hg v]
  | .fn .. => by simp [Ty.closeRefs, Ty.hasFn]
  | .named _ (_ :: _) | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs]
theorem fieldsHaveFn_closeFields {g : List (String × Ty)} (hg : fieldsHaveFn g = false) :
    ∀ fs : List (String × Ty), fieldsHaveFn (Ty.closeFields g fs) = fieldsHaveFn fs
  | [] => by simp [Ty.closeFields]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, fieldsHaveFn, Ty.hasFn_closeRefs hg t, fieldsHaveFn_closeFields hg fs]
end

mutual
theorem Ty.hasHandle_closeRefs {g : List (String × Ty)} (hg : fieldsHaveHandle g = false) :
    ∀ t : Ty, (t.closeRefs g).hasHandle = t.hasHandle
  | .named _ [] => by simp [Ty.closeRefs, Ty.hasHandle, fieldsHaveHandle, hg]
  | .record _ fs | .union _ fs => by
      simp only [Ty.closeRefs, Ty.hasHandle]; exact fieldsHaveHandle_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, Ty.hasHandle]; exact Ty.hasHandle_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, Ty.hasHandle, Ty.hasHandle_closeRefs hg k, Ty.hasHandle_closeRefs hg v]
  | .fn .. => by simp [Ty.closeRefs, Ty.hasHandle]
  | .named _ (_ :: _) | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs]
theorem fieldsHaveHandle_closeFields {g : List (String × Ty)} (hg : fieldsHaveHandle g = false) :
    ∀ fs : List (String × Ty), fieldsHaveHandle (Ty.closeFields g fs) = fieldsHaveHandle fs
  | [] => by simp [Ty.closeFields]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, fieldsHaveHandle, Ty.hasHandle_closeRefs hg t,
        fieldsHaveHandle_closeFields hg fs]
end

/-- A definition in a list of fields none of which a predicate holds of: the predicate is false of
it (for each predicate read over a group). -/
theorem fieldsHavePosition_lookup_false {n : String} {d : Ty} : ∀ {g : List (String × Ty)},
    fieldsHavePosition g = false → g.lookup n = some d → d.hasPosition = false
  | [], _, h => by simp at h
  | (m, t) :: g, hp, h => by
      simp only [fieldsHavePosition, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHavePosition_lookup_false hp.2 h
theorem fieldsHaveFloat_lookup_false {n : String} {d : Ty} : ∀ {g : List (String × Ty)},
    fieldsHaveFloat g = false → g.lookup n = some d → d.hasFloat = false
  | [], _, h => by simp at h
  | (m, t) :: g, hp, h => by
      simp only [fieldsHaveFloat, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHaveFloat_lookup_false hp.2 h
theorem fieldsHaveFn_lookup_false {n : String} {d : Ty} : ∀ {g : List (String × Ty)},
    fieldsHaveFn g = false → g.lookup n = some d → d.hasFn = false
  | [], _, h => by simp at h
  | (m, t) :: g, hp, h => by
      simp only [fieldsHaveFn, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHaveFn_lookup_false hp.2 h
theorem fieldsHaveHandle_lookup_false {n : String} {d : Ty} : ∀ {g : List (String × Ty)},
    fieldsHaveHandle g = false → g.lookup n = some d → d.hasHandle = false
  | [], _, h => by simp at h
  | (m, t) :: g, hp, h => by
      simp only [fieldsHaveHandle, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHaveHandle_lookup_false hp.2 h

/-- The fields of a record member (the members of a union member) of a group none of whose
definitions mentions a position, closed with the group, mention none. -/
theorem named_fields_noPosition {n nm : String} {g fts : List (String × Ty)}
    (hg : fieldsHavePosition g = false) (hl : g.lookup n = some (.record nm fts)) :
    fieldsHavePosition (Ty.closeFields g fts) = false := by
  have := fieldsHavePosition_lookup_false hg hl
  simp only [Ty.hasPosition] at this
  rw [fieldsHavePosition_closeFields hg]; exact this
theorem named_members_noPosition {n nm : String} {g ms : List (String × Ty)}
    (hg : fieldsHavePosition g = false) (hl : g.lookup n = some (.union nm ms)) :
    fieldsHavePosition (Ty.closeFields g ms) = false := by
  have := fieldsHavePosition_lookup_false hg hl
  simp only [Ty.hasPosition] at this
  rw [fieldsHavePosition_closeFields hg]; exact this

/-- What unfolding a reference gives: a member's definition, closed with the group. -/
theorem Ty.unfold_named {n : String} {g : List (String × Ty)} {u : Ty} (h : (Ty.named n g).unfold = some u) :
    ∃ d, g.lookup n = some d ∧ u = d.closeRefs g := by
  simp only [Ty.unfold, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h; exact ⟨d, hd, rfl⟩

/-- The closed definition of a group member whose definition is a union (#993). -/
theorem Ty.unfold_union_of {n nm : String} {g dms : List (String × Ty)}
    (hl : g.lookup n = some (.union nm dms)) :
    (Ty.named n g).unfold = some (.union nm (Ty.closeFields g dms)) := by
  simp [Ty.unfold, hl, Ty.closeRefs]

/-- A predicate false of a reference is false of its unfolding. -/
theorem Ty.unfold_hasPosition {n : String} {g : List (String × Ty)} {u : Ty}
    (h : (Ty.named n g).unfold = some u) (hp : (Ty.named n g).hasPosition = false) : u.hasPosition = false := by
  obtain ⟨d, hd, rfl⟩ := Ty.unfold_named h
  simp only [Ty.hasPosition] at hp
  rw [Ty.hasPosition_closeRefs hp]; exact fieldsHavePosition_lookup_false hp hd
theorem Ty.unfold_hasFloat {n : String} {g : List (String × Ty)} {u : Ty}
    (h : (Ty.named n g).unfold = some u) (hp : (Ty.named n g).hasFloat = false) : u.hasFloat = false := by
  obtain ⟨d, hd, rfl⟩ := Ty.unfold_named h
  simp only [Ty.hasFloat] at hp
  rw [Ty.hasFloat_closeRefs hp]; exact fieldsHaveFloat_lookup_false hp hd
theorem Ty.unfold_hasFn {n : String} {g : List (String × Ty)} {u : Ty}
    (h : (Ty.named n g).unfold = some u) (hp : (Ty.named n g).hasFn = false) : u.hasFn = false := by
  obtain ⟨d, hd, rfl⟩ := Ty.unfold_named h
  simp only [Ty.hasFn] at hp
  rw [Ty.hasFn_closeRefs hp]; exact fieldsHaveFn_lookup_false hp hd
theorem Ty.unfold_hasHandle {n : String} {g : List (String × Ty)} {u : Ty}
    (h : (Ty.named n g).unfold = some u) (hp : (Ty.named n g).hasHandle = false) : u.hasHandle = false := by
  obtain ⟨d, hd, rfl⟩ := Ty.unfold_named h
  simp only [Ty.hasHandle] at hp
  rw [Ty.hasHandle_closeRefs hp]; exact fieldsHaveHandle_lookup_false hp hd

/-- May a type key a `Set` or `Map`? Ordered and not approximate (R-02-FLOAT-3). -/
def Ty.isKey (t : Ty) : Bool := t.ordered && !t.hasFloat

theorem Ty.isKey_ordered {t : Ty} (h : t.isKey = true) : t.ordered = true := by
  simp only [Ty.isKey, Bool.and_eq_true] at h
  exact h.1

mutual
/-- May a value of type `a` be bound to type `b`? Named ranges are nominal
(R-02-COUNT-8): a range fits itself and its declared ancestors, narrower to
wider within one subtype chain (R-02-SUBTYPE_ASSIGN-1; wider to narrower and
between siblings is an explicit conversion, R-02-SUBTYPE_ASSIGN-2, R-02-SUBTYPE_ASSIGN-3).
`Integral` is the courier (R-02-COUNT-16, R-02-SUBTYPE_ASSIGN-4): every
integer type fits it and it fits every integer type, as does an anonymous
range (the empty name, the type of a range value). The range is a check at
binding (R-02-ARITH-4), a defined outcome rather than a stuck state. `delta`
and `digits` types are nominal the same way, along their own declared chains
(R-02-SUBTYPE_ASSIGN-5), with the empty name for an intermediate; a decimal
also agrees on its places and a float on its format: formats are not mixed
(R-02-FLOAT-1; conversion is `T(x)` / `round`, R-02-FLOAT-CONV-2). A function
type fits another with the same parameter and result types and effects that fit
(R-11-FNTYPE-2). Everything else matches by name and shape. -/
def fits : Ty → Ty → Bool
  | .range n _ _ s _, .range m _ _ _ _ => n == m || n == "" || m == "" || s.contains m
  | .range .., .integral | .integral, .range .. | .integral, .integral => true
  | .decimal n p _ _ s, .decimal m q _ _ _ => p == q && (n == m || n == "" || m == "" || s.contains m)
  | .float n d _ _ s, .float m e _ _ _ =>
      Fmt.ofDigits d == Fmt.ofDigits e && (n == m || n == "" || m == "" || s.contains m)
  | .boolean, .boolean => true
  -- an enumeration name has one literal list (finding #409)
  | .enum a la, .enum b lb => a == b && la == lb
  | .record a fa, .record b fb => a == b && fieldsFit fa fb
  | .union a ma, .union b mb => a == b && fieldsFit ma mb
  | .opt a, .opt b | .list a, .list b | .set a, .set b => fits a b
  | .map ka va, .map kb vb => fits ka kb && fits va vb
  -- R-11-FNTYPE-2: the same parameter and result types, and effects that fit
  | .fn ps r i c, .fn qs s j d => ps == qs && r == s && (!i || j) && c.fitsIn d
  | a@(.iter _), b@(.iter _) => a == b
  | .handle a, .handle b => a == b
  -- R51: a position widens to an integer, never the other way round
  | .position a, .position b => a == b
  | .position _, .range .. | .position _, .integral => true
  -- a member of a recursive group (#897) is nominal: it fits itself (the same member of the
  -- same group) only
  | a@(.named ..), b@(.named ..) => a == b
  | _, _ => false

def fieldsFit : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (f, a) :: fa, (g, b) :: fb => f == g && fits a b && fieldsFit fa fb
  | _, _ => false
end

/-- Numeric kinds, for arithmetic. -/
inductive NumKind where
  | int
  | dec (places : Nat)
  /-- An IEEE float of one format: arithmetic does not mix formats. -/
  | flt (fmt : Fmt)
  deriving Repr, DecidableEq

def Ty.numKind : Ty → Option NumKind
  | .range .. | .integral | .position _ => some .int
  | .decimal _ p _ _ _ => some (.dec p)
  | .float _ d .. => some (.flt (Fmt.ofDigits d))
  | _ => none

/-- The type of an arithmetic intermediate: unbounded until bound (its
bounds are placeholders; `fits` ignores them and nothing binds to it). -/
def NumKind.ty : NumKind → Ty
  | .int => .integral
  | .dec p => .decimal "" p 0 0 []
  | .flt f => .float "" f.digits 0 0 []

/-- A closure literal `closure f env` has type `function(ps) return r` with effects `impure`,
`c` when `f`'s first parameter takes the environment record and the rest are `ps` (closure
conversion, rationale 27 §4), and `f`'s effects fit the type's (R-11-FNTYPE-2,
`E_FUNCTION_EFFECTS`; `Program.fxTable`). Captures are values, never handles or loans (§6 rule 2:
a `mutable` binding is never captured). -/
def closureFits (p : Program) (ps : List Ty) (r : Ty) (impure : Bool) (c : FnPanics) (f : String)
    (env : Val) : Bool :=
  match p.fns.find? (·.name == f) with
  | some fn => match fn.params with
    | envP :: rest =>
        rest.map (·.ty) == ps && fn.result == some r
          && !(fn.params.any (·.isMutable)) && !envP.ty.hasHandle
          && !(fn.params.any (·.ty.hasPosition)) && !(fn.result.any (·.hasPosition))
          && valFits envP.ty env && (p.fxTable.get f).fitsFx impure c
    | [] => false
  | none => false

/-- A literal of a `Releasable` type holds no handle (`valFits` admits none): an empty list or
`NONE`, the start of a collection or optional that owners are later moved into. -/
def literalFits (p : Program) (t : Ty) (v : Val) : Bool :=
  match t, v with
  | .fn ps r i c, .closure f env => closureFits p ps r i c f env
  | t, v => valFits t v

/-! ## Expressions

`infer` computes a type; `check` checks against an expected one. Literals
of compound types, injections and record constructions in check mode take
their type from context.

A value of handle type may appear in an expression only as a borrowed
argument: a variable passed to a call or gateway (`argPos`). A call or
gateway producing a handle may appear only as the initialiser of a `with`
(§6 rule 3: every handle has exactly one owner). -/

def lookupVar (Γ : Env) (x : String) : C VarInfo :=
  match Γ.lookup x with
  | some vi => if vi.dead then
      if (match vi.ty with | .position _ | .opt (.position _) => true | _ => false) then
        fail s!"E_POSITION_STALE: {x} is a position of a list that may have changed length (R51)"
      else
        fail s!"{x} is dead here (moved, released, or loaned across a panic, R-00-MUTABLE-20)"
      else pure vi
  | none => fail s!"{x} is not declared"

def findFnC (p : Program) (f : String) : C Fn :=
  match p.fns.find? (·.name == f) with
  | some fn => pure fn
  | none => fail s!"no function {f}"

def findGw (p : Program) (g : String) : C Gateway :=
  match p.gateways.find? (·.name == g) with
  | some gw => pure gw
  | none => fail s!"no gateway {g}"

def numOf (t : Ty) : C NumKind :=
  match t.numKind with
  | some k => pure k
  | none => fail s!"arithmetic on {repr t}"

def sameKind (a b : Ty) : C NumKind := do
  let ka ← numOf a
  let kb ← numOf b
  if ka == kb then pure ka else fail "arithmetic on operands of different kinds"

def mulKind (a b : Ty) : C NumKind := do
  match ← numOf a, ← numOf b with
  | .int, .int => pure .int
  | .dec p, .dec q => pure (.dec (p + q))
  | .flt f, .flt g => if f == g then pure (.flt f) else fail "multiplication of floats of two formats"
  | _, _ => fail "multiplication of operands of different kinds"

/-- The kind of `a ** n` (R-00-REALPOW-1): an integer power is an integer, a power of
a decimal of `p` places is exact at `p·n` places (`n = 0` gives `1` at 0 places), a float
power stays in its operand's format. -/
def powKind (n : Nat) : NumKind → NumKind
  | .int => .int
  | .dec p => .dec (p * n)
  | .flt f => .flt f

/-- The kind of `x ** k` with an exponent known at run time (`Prim.powI`,
R-00-REALPOW-1): a float base of format `f` and an `Integral` exponent give a float of
format `f`. A decimal power has a literal exponent (R-00-REALPOW-2) and an integer power
a compile-time one in the core (`Prim.pow`). -/
def powIKind (a b : Ty) : C NumKind := do
  match ← numOf a, ← numOf b with
  | .flt f, .int => pure (.flt f)
  | _, _ => fail "a run-time exponent needs a float base and an integer exponent (R-00-REALPOW-1)"

/-- The kind of a float converted to the format `g` (`Prim.fconv`, R-02-FLOAT-1). -/
def fconvKind (g : Fmt) (a : Ty) : C NumKind := do
  match ← numOf a with
  | .flt _ => pure (.flt g)
  | _ => fail "a format conversion needs a float (R-02-FLOAT-1)"

/-- The kind of a decimal of `pl` places rounded to an integer (`Prim.decInt`, R-17-MATH-8). -/
def decIntKind (pl : Nat) (a : Ty) : C NumKind := do
  match ← numOf a with
  | .dec p => if p == pl then pure .int else fail "round of a decimal: its places differ from the primitive's"
  | _ => fail "round to an integer needs a decimal (R-17-MATH-8)"

/-- The kind of `a ** k` on integers with an exponent known at run time (`Prim.ipow`,
R-00-SEM_ARITH-1): two integers give an integer. -/
def ipowKind (a b : Ty) : C NumKind := do
  match ← numOf a, ← numOf b with
  | .int, .int => pure .int
  | _, _ => fail "an integer power with a run-time exponent needs two integers (R-00-REALPOW-1)"

/-- The kind of `x ** y` with an exponent of the base's type (`Prim.powR`,
R-00-REALPOW-1): two floats of one format `f` give a float of format `f`. -/
def powRKind (a b : Ty) : C NumKind := do
  match ← numOf a, ← numOf b with
  | .flt f, .flt g => if f == g then pure (.flt f) else fail "a power of floats of two formats"
  | _, _ => fail "a real exponent needs a float base and an exponent of the base's type (R-00-REALPOW-1)"

def orderedPair (a b : Ty) : C Unit := do
  unless a.ordered && b.ordered do fail "comparison of values with no order"
  match a.numKind, b.numKind with
  | some ka, some kb => unless ka == kb do fail "comparison of different numeric kinds"
  | _, _ => unless fits a b do fail "comparison of values of different types"


/-- R51 confinement: a position type is the whole type of a binding,
parameter or result (or `@` of one) — never a field, element, key, payload
or capture, where it could outlive its list's binding. -/
def Ty.positionOk : Ty → Bool
  | .position _ | .opt (.position _) => true
  | t => !t.hasPosition

/-- The list a binding's position type refers to. -/
def Ty.positionList? : Ty → Option String
  | .position xs | .opt (.position xs) => some xs
  | _ => none

/-- A position type is confined, and names a visible list binding. -/
def checkPositionTy (Γ : Env) (what : String) (t : Ty) : C Unit := do
  unless t.positionOk do
    fail s!"{what}: a position is only the whole type of a binding, parameter or result (R51)"
  if let some xs := t.positionList? then
    match Γ.lookup xs with
    | some vi => match vi.ty with
      | .list _ =>
          -- an owner's list dies when it is moved or released: a position is of a list that
          -- is not owned
          if vi.role == .withOwner then fail s!"{what}: {xs} is an owner (a position is of a list that is not owned)"
          else pure ()
      | _ => fail s!"{what}: {xs} is not a list"
    | none => fail s!"{what}: no list {xs} is visible"

/-- `xs` names a live list binding (the operand of a position operation). -/
def listVarC (Γ : Env) (xs : String) : C Unit := do
  let vi ← lookupVar Γ xs
  match vi.ty with
  | .list _ => pure ()
  | _ => fail s!"{xs} is not a list"

/-- A callee's position parameters and results refer to its list
parameters; at a call they refer to the variables passed for them (R51). -/
def instTy (sub : List (String × String)) : Ty → Option Ty
  | .position q => (sub.lookup q).map .position
  | .opt t => .opt <$> instTy sub t
  | t => some t

def argSubst (fn : Fn) (args : List Expr) : List (String × String) :=
  (fn.params.zip args).filterMap fun (p, a) => match p.ty, a with
    | .list _, .var y => some (p.name, y)
    | _, _ => none

def paramTys (fn : Fn) (sub : List (String × String)) : C (List Ty) :=
  fn.params.mapM fun p => match instTy sub p.ty with
    | some t => pure t
    | none => fail s!"{fn.name}: {p.name} is a position of a list argument that is not a variable"

/-- A position result of a list that is not passed as a variable widens to
an integer. -/
def resultTy (sub : List (String × String)) (t : Ty) : Ty :=
  match instTy sub t with
  | some t => t
  | none => match t with
    | .opt _ => .opt .integral
    | _ => .integral

def noHandle (t : Ty) (what : String) : C Unit :=
  if t.hasHandle then fail s!"{what}: a handle is only borrowed as an argument or owned by `with`"
  else pure ()

mutual
def infer (fc : FnCx) (Γ : Env) (argPos : Bool) : Expr → C Ty
  | .val v => match v with
    | .int _ => pure .integral
    | .dec _ p => pure (.decimal "" p 0 0 [])
    | .flt f b =>
        if onGrid f b then pure (.float "" f.digits 0 0 [])
        else fail "a binary32 literal that is not a binary32 value (R-02-NAMEDNUM-5)"
    | .bool _ => pure .boolean
    -- a string literal writes a `List(CodePoint)` value (R-03-STRING-4 item 2): a list of valid
    -- code points, the empty one included, is typed `List(CodePoint)`
    | .list vs =>
        if vs.all codePointLit then pure (.list codePointTy)
        else fail "this literal takes its type from context"
    | _ => fail "this literal takes its type from context"
  | .var x => do
      let vi ← lookupVar Γ x
      if vi.ty.hasHandle && !argPos then
        fail s!"{x}: a handle is only borrowed as an argument"
      pure vi.ty
  | .prim op args => match op, args with
    | .add, [a, b] | .sub, [a, b] => do
        pure (← sameKind (← infer fc Γ false a) (← infer fc Γ false b)).ty
    | .mul, [a, b] => do pure (← mulKind (← infer fc Γ false a) (← infer fc Γ false b)).ty
    | .neg, [a] => do pure (← numOf (← infer fc Γ false a)).ty
    -- `a ** n`, the exponent known at compile time (R-00-REALPOW-1)
    | .pow n, [a] => do pure (powKind n (← numOf (← infer fc Γ false a))).ty
    -- `x ** k`, `k` an `Integral` known at run time (R-00-REALPOW-1)
    | .powI, [a, b] => do pure (← powIKind (← infer fc Γ false a) (← infer fc Γ false b)).ty
    -- a float of another format (R-02-FLOAT-1)
    | .fconv g, [a] => do pure (← fconvKind g (← infer fc Γ false a)).ty
    -- a decimal rounded to an integer (R-17-MATH-8)
    | .decInt pl _, [a] => do pure (← decIntKind pl (← infer fc Γ false a)).ty
    -- `a ** k` on integers, `k` known at run time (R-00-SEM_ARITH-1)
    | .ipow, [a, b] => do pure (← ipowKind (← infer fc Γ false a) (← infer fc Γ false b)).ty
    -- `x ** y`, `y` of the base's type (R-00-REALPOW-1)
    | .powR, [a, b] => do pure (← powRKind (← infer fc Γ false a) (← infer fc Γ false b)).ty
    | .quot, [a, b] => do
        match ← sameKind (← infer fc Γ false a) (← infer fc Γ false b) with
        | .dec _ => fail "decimal division is a named rounding, `roundDiv` (R-09-DIV-6)"
        | k => pure k.ty
    | .rem, [a, b] => do
        match ← sameKind (← infer fc Γ false a) (← infer fc Γ false b) with
        | .int => pure .integral
        | _ => fail "remainder of a non-integer"
    -- `round(a / b, to = T, mode = m)` (R-09-DIV-6, R-02-DELTA-3): two decimals
    -- of the places the primitive names; the result has `T`'s places
    | .roundDiv pa pb r _, [a, b] => do
        match ← numOf (← infer fc Γ false a), ← numOf (← infer fc Γ false b) with
        | .dec p, .dec q =>
            if p == pa && q == pb then pure (.decimal "" r 0 0 [])
            else fail "round(a / b): operand places differ from the primitive's"
        | _, _ => fail "round(a / b) of non-decimal operands"
    | .eq, [a, b] | .ne, [a, b] => do
        match infer fc Γ false a with
        | .ok ta => do
            check fc Γ false b ta
            if ta.hasFloat then fail "`==` and `<>` on an approximate type (R-02-FLOAT-2)"
        | .error _ => do
            let tb ← infer fc Γ false b
            check fc Γ false a tb
            if tb.hasFloat then fail "`==` and `<>` on an approximate type (R-02-FLOAT-2)"
        pure .boolean
    | .lt, [a, b] | .le, [a, b] => do
        orderedPair (← infer fc Γ false a) (← infer fc Γ false b)
        pure .boolean
    | .and, [a, b] | .or, [a, b] => do
        check fc Γ false a .boolean
        check fc Γ false b .boolean
        pure .boolean
    | .not, [a] => do
        check fc Γ false a .boolean
        pure .boolean
    | .concat, [a, b] => do
        match ← infer fc Γ false a with
        | t@(.list _) => check fc Γ false b t; pure t
        | _ => fail "concatenation of non-lists"
    | .text, [a] => do
        match ← infer fc Γ false a with
        | .decimal .. | .float .. => pure stringTy
        | _ => fail "text of a value that is not a decimal or a float"
    | .textCp, [a] => do
        check fc Γ false a codePointTy
        pure stringTy
    | .count, [a] => do
        match ← infer fc Γ true a with
        | .list _ | .set _ | .map .. => pure .integral
        | _ => fail "count of a non-collection"
    -- an element of a borrowed or owned collection is read in place; one that carries a
    -- handle only as a borrow, in argument position
    | .index, [a, i] => do
        match ← infer fc Γ true a with
        | .list t =>
            check fc Γ false i .integral
            if t.hasHandle && !argPos then fail "an element that carries a handle is only borrowed as an argument"
            pure t
        | _ => fail "index into a non-list (a string is indexed after its translation to `List(CodePoint)`)"
    -- the bounds of a slice of a list or string (R-17-LIST-13)
    | .sliceCheck, [a, i, j] => do
        match ← infer fc Γ false a with
        | .list _ => check fc Γ false i .integral; check fc Γ false j .integral; pure .boolean
        | _ => fail "slice of a non-list"
    | .update, [a, i, v] => do
        match ← infer fc Γ false a with
        | t@(.list et) => check fc Γ false i .integral; check fc Γ false v et; pure t
        | _ => fail "update of a non-list"
    -- in argument position (and so in a `with` initialiser) a list of handles may be built
    | .append, [a, v] => do
        match ← infer fc Γ argPos a with
        | t@(.list et) => check fc Γ argPos v et; pure t
        | _ => fail "append to a non-list"
    | .first, [a] | .last, [a] => do
        match ← infer fc Γ false a with
        -- declared on `List` only (§17.1.1, §17.2)
        | .list t => pure t
        | _ => fail "first/last of a non-list"
    | .insert, [a, v] => do
        match ← infer fc Γ false a with
        | t@(.set et) =>
            unless et.isKey do fail "set of values with no order, or approximate (R-02-FLOAT-3)"
            check fc Γ false v et; pure t
        | _ => fail "insert into a non-set"
    | .insert, [a, k, v] => do
        match ← infer fc Γ false a with
        | t@(.map kt vt) =>
            unless kt.isKey do fail "map keys with no order, or approximate (R-02-FLOAT-3)"
            check fc Γ false k kt; check fc Γ false v vt; pure t
        | _ => fail "insert into a non-map"
    | .contains, [a, v] => do
        match ← infer fc Γ false a with
        | .set et => check fc Γ false v et; pure .boolean
        | .map kt _ => check fc Γ false v kt; pure .boolean
        | _ => fail "contains on a non-set"
    | .get, [a, k] => do
        match ← infer fc Γ false a with
        | .map kt vt => check fc Γ false k kt; pure (.opt vt)
        | _ => fail "get on a non-map"
    -- a value read out of a map is a copy: one that carries a handle is not a core form
    | .mapAt, [a, k] => do
        match ← infer fc Γ false a with
        | .map kt vt =>
            check fc Γ false k kt
            if vt.hasHandle then fail "a map value that carries a handle is read with `get`"
            pure vt
        | _ => fail "subscript of a non-map"
    | .remove, [a, i] => do
        match ← infer fc Γ false a with
        | t@(.list _) => check fc Γ false i .integral; pure t
        | _ => fail "remove from a non-list"
    -- positions (R51)
    | .firstPos, [.var xs] | .lastPos, [.var xs] => do
        listVarC Γ xs; pure (.opt (.position xs))
    | .tryPos, [.var xs, k] => do
        listVarC Γ xs; check fc Γ false k .integral; pure (.opt (.position xs))
    | .nextPos, [.var xs, q] => do
        listVarC Γ xs; check fc Γ false q (.position xs); pure (.opt (.position xs))
    | .prevPos, [q] => do
        match ← infer fc Γ false q with
        | .position xs => pure (.opt (.position xs))
        | _ => fail "previous of a non-position"
    | .midpoint, [a, b] => do
        match ← infer fc Γ false a with
        | .position xs => check fc Γ false b (.position xs); pure (.position xs)
        | _ => fail "midpoint of non-positions"
    | .firstPos, _ | .lastPos, _ | .tryPos, _ | .nextPos, _ =>
        fail "a position operation names its list variable"
    -- iterators (R-10-LOOP-4): over a collection of values that carry no position. In
    -- argument position the elements may carry handles: the iterator, its next element and
    -- its advance borrow them from the collection (R-15-WITH-17); elsewhere they carry none.
    | .iterOf, [a] => do
        let et ← match ← infer fc Γ argPos a with
          | .list t | .set t => pure t
          | .map k v => pure (entryTy k v)
          | _ => fail "iterator of a non-collection"
        if (et.hasHandle && !argPos) || et.hasPosition then
          fail "an iterator over elements that carry a handle (outside an argument) or a position is not a core form"
        pure (.iter et)
    | .iterNext, [a] => do
        match ← infer fc Γ argPos a with
        | .iter t => pure (.opt t)
        | _ => fail "next of a non-iterator"
    | .iterAdvance, [a] => do
        match ← infer fc Γ argPos a with
        | t@(.iter _) => pure t
        | _ => fail "advance of a non-iterator"
    -- the promotion of a `T` value to `@T` (R-08-PROMOTE-1); a position is promoted by the
    -- position operations themselves, so `some` takes a value that carries none
    | .some, [a] => do
        let t ← infer fc Γ false a
        if t.hasPosition then fail "some of a position (the position operations yield `@Position`)"
        pure (.opt t)
    | op, _ => fail s!"primitive {repr op} with the wrong number of operands"
  | .record name fs => do pure (.record name (← inferFields fc Γ fs))
  -- a field of a borrowed or owned record is read in place; one that carries a handle only as
  -- a borrow, in argument position
  | .field r f => do
      match ← infer fc Γ true r with
      | .record _ fts => match fts.lookup f with
        | some t =>
            if t.hasHandle && !argPos then fail s!"{f}: a field that carries a handle is only borrowed as an argument"
            pure t
        | none => fail s!"no field {f}"
      -- a member of a recursive group (#897): a field of its definition, closed with the group
      | t@(.named ..) => match t.unfold with
        | some (.record _ fts) => match fts.lookup f with
          | some t =>
              if t.hasHandle && !argPos then fail s!"{f}: a field that carries a handle is only borrowed as an argument"
              pure t
          | none => fail s!"no field {f}"
        | _ => fail "field read of a non-record"
      | _ => fail "field read of a non-record"
  | .inject tag _ => fail s!"injection {tag} takes its union type from context"
  | .call f args => do
      let fn ← findFnC fc.prog f
      if fn.params.any (·.isMutable) then fail s!"{f} takes a loan: call it as a statement"
      let sub := argSubst fn args
      checkArgs fc Γ args (← paramTys fn sub)
      match fn.result with
      | some t => noHandle t s!"result of {f}"; pure (resultTy sub t)
      | none => fail s!"{f} returns no value"
  | .callValue fe args i c => do
      match ← infer fc Γ false fe with
      | .fn ps r i' c' =>
          -- R-11-FNTYPE-3: the call names effects the value's type fits
          if (!i' || i) && c'.fitsIn c then do
            checkArgs fc Γ args ps; noHandle r "result of a function value"; pure r
          else fail "E_FUNCTION_EFFECTS: a call through a function value names effects its type does not fit"
      | _ => fail "call of a non-function"
  | .gateway g args => do
      let gw ← findGw fc.prog g
      checkArgs fc Γ args gw.params
      noHandle gw.result s!"result of gateway {g}"
      pure gw.result
  -- a proof-mode term (finding #910) is not a core program
  | .opaque .. => fail "a proof-mode opaque expression is not a core term"

def check (fc : FnCx) (Γ : Env) (argPos : Bool) : Expr → Ty → C Unit
  | .val v, t =>
      if literalFits fc.prog t v then pure ()
      else fail s!"literal {repr v} does not have type {repr t}"
  | .record name fs, .record m fts =>
      if name == m then checkFields fc Γ argPos fs fts else fail s!"record {name} where {m} was expected"
  | .inject tag p, .union _ mems => match mems.lookup tag with
    | some mt => check fc Γ argPos p mt
    | none => fail s!"union has no member {tag}"
  -- a member of a recursive group (#897) is built as its definition, closed with the group
  | .record name fs, t@(.named ..) => match t.unfold with
    | some (.record m fts) =>
        if name == m then checkFields fc Γ argPos fs fts else fail s!"record {name} where {m} was expected"
    | _ => fail s!"record {name} where a union was expected"
  | .inject tag p, t@(.named ..) => match t.unfold with
    | some (.union _ mems) => match mems.lookup tag with
      | some mt => check fc Γ argPos p mt
      | none => fail s!"union has no member {tag}"
    | _ => fail s!"injection {tag} where a record was expected"
  | e, t => do
      let te ← infer fc Γ argPos e
      unless fits te t do fail s!"{repr te} does not fit {repr t}"

/-- Arguments are borrowed positions. -/
def checkArgs (fc : FnCx) (Γ : Env) : List Expr → List Ty → C Unit
  | [], [] => pure ()
  | e :: es, t :: ts => do check fc Γ true e t; checkArgs fc Γ es ts
  | _, _ => fail "wrong number of arguments"

def checkFields (fc : FnCx) (Γ : Env) (argPos : Bool) :
    List (String × Expr) → List (String × Ty) → C Unit
  | [], [] => pure ()
  | (f, e) :: fs, (g, t) :: fts =>
      if f == g then do check fc Γ argPos e t; checkFields fc Γ argPos fs fts
      else fail s!"field {f} where {g} was expected"
  | _, _ => fail "record with the wrong fields"

def inferFields (fc : FnCx) (Γ : Env) : List (String × Expr) → C (List (String × Ty))
  | [] => pure []
  | (f, e) :: fs => do pure ((f, ← infer fc Γ false e) :: (← inferFields fc Γ fs))
end

/-! ## Statements -/

mutual
/-- Every statement, nested ones included, in order. -/
def Stmt.flatten : Stmt → List Stmt
  | s@(.cond _ t f) => s :: (flattenBlock t ++ flattenBlock f)
  | s@(.case _ arms) => s :: flattenArms arms
  | s@(.while _ _ body) => s :: flattenBlock body
  | s@(.try body hs) => s :: (flattenBlock body ++ flattenHandlers hs)
  | s@(.with _ _ _ body) => s :: flattenBlock body
  | s@(.withMatch _ _ t _ f) => s :: (flattenBlock t ++ flattenBlock f)
  | s@(.mapTake _ _ _ body) => s :: flattenBlock body
  | s@(.opaqueBlock body) => s :: flattenBlock body
  | s => [s]

def flattenBlock : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.flatten ++ flattenBlock ss

def flattenArms : List (Pat × List Stmt) → List Stmt
  | [] => []
  | (_, b) :: as => flattenBlock b ++ flattenArms as

def flattenHandlers : List (Catch × String × List Stmt) → List Stmt
  | [] => []
  | (_, _, b) :: hs => flattenBlock b ++ flattenHandlers hs
end

/-- Variables lent anywhere in a block. -/
def loanedIn (b : List Stmt) : List String :=
  (flattenBlock b).flatMap fun
    | .loanCall _ args => args.filterMap fun | .loan x => some x | _ => none
    | _ => []

/-- Variables lent inside the body of a `try` anywhere in a block: the ones a caught panic can
leave dead while control stays in the block (R-00-MUTABLE-20). A loan outside every `try` body
can leave its variable dead only on a panic that leaves the block. -/
def tryLoanedIn (b : List Stmt) : List String :=
  (flattenBlock b).flatMap fun
    | .try body _ => loanedIn body
    | _ => []

/-- Owners released or moved anywhere in a block. -/
def ownersTouched (b : List Stmt) : List String :=
  (flattenBlock b).flatMap fun
    | .release h => [h]
    | .mapRelease m _ => [m]
    | .mapClear m => [m]
    | .withMatch src _ _ _ _ => [src]
    | .mapTake _ m _ _ => [m]
    | .mapPut m _ x => [m, x]
    | .mapMerge a b _ => [a, b]
    | .move _ src => [src]
    -- a `with` initialiser moves the owners in transit position (R-15-WITH-4)
    | .with _ t e _ => withTransit t e
    -- a loan may change the state of a lent `with mutable` owner (its handles, #811): a lender is
    -- touched, so a loop or `try` body lends no owner of the outer environment
    | .loanCall _ args => args.filterMap fun | .loan x => some x | _ => none
    | _ => []

def markDead (Γ : Env) (xs : List String) : Env :=
  Γ.map fun (y, vi) => if xs.contains y then (y, { vi with dead := true }) else (y, vi)


/-- Owners of the outer environment must not change state inside a loop
body or a `try` body: their state at the next iteration, or in a handler,
would depend on where control left the body. (Conservative: the precise
rule tracks the state at each `exit`, `next` and panic point.) -/
def ownersUntouched (Γ : Env) (b : List Stmt) (what : String) : C Unit := do
  for x in ownersTouched b do
    if let some vi := Γ.lookup x then
      if vi.role == .withOwner then
        fail s!"{x} is released or moved inside a {what}; release it after"

/-- Join two control-flow paths (§6 rule 3): each owner is released or moved
on all paths or on none; a plain binding is dead if it is dead on either.
`none` is a path that does not reach the join. -/
def join : Option Env → Option Env → C (Option Env)
  | none, b => pure b
  | a, none => pure a
  | some a, some b => do
      let joined ← (a.zip b).mapM fun ((x, va), (_, vb)) =>
        match va.role with
        | .withOwner | .moveOwner =>
            if va.dead == vb.dead then pure (x, va)
            else fail s!"{x} is released or moved on one path only"
        | _ => pure (x, { va with dead := va.dead || vb.dead })
      pure (some joined)

def joinAll (rs : List (Option Env)) : C (Option Env) :=
  rs.foldlM join none

/-- Every binding whose type is a position of `xs` (R51). -/
def positionsOf (Γ : Env) (xs : String) : List String :=
  Γ.filterMap fun (y, vi) => if vi.ty.positionList? == some xs then some y else none

/-- Does assigning `e` to `xs` keep its length, and so its positions? Only
the element update `xs[p] = v` (R51). -/
def keepsLength (xs : String) : Expr → Bool
  | .prim .update [.var ys, _, _] => ys == xs
  | _ => false

/-- Lists whose length a block may change: assigned other than by an element
update, or lent. -/
def lengthChangedIn (b : List Stmt) : List String :=
  (flattenBlock b).flatMap fun
    | .assign x e => if keepsLength x e then [] else [x]
    | .loanCall _ args => args.filterMap fun | .loan x => some x | _ => none
    | _ => []

/-- Kill the positions of every list in `xs` (R51: a stale position is dead). -/
def killPositions (Γ : Env) (xs : List String) : Env :=
  markDead Γ (xs.flatMap (positionsOf Γ))

/-! ### The loop head (R-00-MUTABLE-20, finding #482)

A variable lent inside a `try` is dead after it when the call may have panicked, until it is
reassigned. At a loop's head it is dead exactly when it may be dead at a loop-back (the body's
end or a `next`), and after the loop exactly when it may be dead at the head or at an `exit`: a
fixpoint over the body, computed by `deadStmt` along `checkStmt`'s rules for a plain binding's
state, and checked against them (`liveIn` at every loop-back and `exit`). -/

/-- The union of two paths' dead sets; `none` is a path that does not reach the join. -/
def deadUnion : Option (List String) → Option (List String) → Option (List String)
  | none, b => b
  | a, none => a
  | some a, some b => some (a ++ b)

/-- What a statement may leave dead: on its fall-through (`none` when it cannot fall through), and
at the `next`s and `exit`s of the enclosing loop. -/
structure DeadOut where
  fall : Option (List String)
  nexts : List String := []
  exits : List String := []

def DeadOut.par (a b : DeadOut) : DeadOut :=
  ⟨deadUnion a.fall b.fall, a.nexts ++ b.nexts, a.exits ++ b.exits⟩

mutual
/-- From the names `d` dead before it, the names a statement may leave dead (a loan inside a `try`
body kills, an assignment revives). A nested loop's own head and exits are the same fixpoint as
`deadAtHead` and `deadAtExit`. -/
def deadStmt (d : List String) : Stmt → DeadOut
  | .assign x _ => ⟨some (d.filter (· != x)), [], []⟩
  | .cond _ t f => (deadBlock d t).par (deadBlock d f)
  | .case _ arms => deadArms d arms
  | .while _ _ body =>
      let vs := tryLoanedIn body
      let h := Nat.repeat (fun h =>
          let o := deadBlock (d ++ h) body
          h ++ ((o.fall.getD [] ++ o.nexts).filter fun x => vs.contains x && !(d ++ h).contains x))
        (vs.length + 1) []
      ⟨some (d ++ h ++ ((deadBlock (d ++ h) body).exits.filter vs.contains)), [], []⟩
  | .try body hs =>
      let lent := loanedIn body
      let o := (deadBlock d body).par (deadHandlers (d ++ lent) hs)
      ⟨o.fall.map (· ++ lent), o.nexts, o.exits⟩
  | .with _ _ _ body => deadBlock d body
  | .withMatch src _ t _ f => (deadBlock (src :: d) t).par (deadBlock (src :: d) f)
  | .mapTake _ _ _ body => deadBlock d body
  | .ret _ | .panic _ _ _ => ⟨none, [], []⟩
  | .next => ⟨none, d, []⟩
  | .exit => ⟨none, [], d⟩
  | _ => ⟨some d, [], []⟩

def deadBlock (d : List String) : List Stmt → DeadOut
  | [] => ⟨some d, [], []⟩
  | s :: ss =>
      let o := deadStmt d s
      match o.fall with
      | none => o
      | some d' =>
          let o' := deadBlock d' ss
          ⟨o'.fall, o.nexts ++ o'.nexts, o.exits ++ o'.exits⟩

def deadArms (d : List String) : List (Pat × List Stmt) → DeadOut
  | [] => ⟨none, [], []⟩
  | (_, b) :: as => (deadBlock d b).par (deadArms d as)

def deadHandlers (d : List String) : List (Catch × String × List Stmt) → DeadOut
  | [] => ⟨none, [], []⟩
  | (_, _, b) :: hs => (deadBlock d b).par (deadHandlers d hs)
end

/-- The names lent in a `try` in a loop's `body` that may be dead at a loop-back, from `d` dead at
its first head: the least fixpoint, reached in at most as many rounds as there are such names (the
`while` case of `deadStmt`). -/
def loopFix (d : List String) (body : List Stmt) : List String :=
  let vs := tryLoanedIn body
  Nat.repeat (fun h =>
      let o := deadBlock (d ++ h) body
      h ++ ((o.fall.getD [] ++ o.nexts).filter fun x => vs.contains x && !(d ++ h).contains x))
    (vs.length + 1) []

/-- The plain variables lent inside a `try` in a loop's body: the ones a loop-back may find dead. -/
def loopCand (Γ : Env) (body : List Stmt) : List String :=
  (tryLoanedIn body).filter fun x => match Γ.lookup x with | some vi => vi.role == .plain | none => false

/-- Those dead at the loop's head (R-00-MUTABLE-20): the ones that may be dead at a loop-back, and
(never lent in an accepted program: a position is never lent) any of a position type. -/
def deadAtHead (Γ : Env) (body : List Stmt) : List String :=
  let cand := loopCand Γ body
  let guess := loopFix (cand.filter fun x => (Γ.lookup x).any (·.dead)) body
  cand.filter fun x => (Γ.lookup x).any (·.ty.hasPosition) || (Γ.lookup x).any (·.dead) || guess.contains x

/-- Those dead after the loop besides: the ones that may be dead at an `exit`. -/
def deadAtExit (Γ : Env) (body : List Stmt) : List String :=
  let ex := (deadBlock (deadAtHead Γ body) body).exits
  (loopCand Γ body).filter fun x => ex.contains x

/-- `Check`'s environment at a loop's head: what a loop-back may leave dead is dead, and (R51) a
position of a list the body may lengthen or shorten is stale. -/
def loopHead (Γ : Env) (body : List Stmt) : Env :=
  killPositions (markDead Γ (deadAtHead Γ body)) (lengthChangedIn body)

/-- `Check`'s environment after a loop: its head's, with what an `exit` may leave dead dead. -/
def loopExit (Γ : Env) (body : List Stmt) : Env :=
  markDead (loopHead Γ body) (deadAtExit Γ body)

/-- The candidates the head takes live: each must be live at every loop-back. -/
def loopBack (Γ : Env) (body : List Stmt) : List String :=
  (loopCand Γ body).filter fun x => !(deadAtHead Γ body).contains x && (Γ.lookup x).any (!·.dead)

/-- Those the loop's end takes live: each must be live at every `exit`. -/
def loopExitBack (Γ : Env) (body : List Stmt) : List String :=
  (loopBack Γ body).filter fun x => !(deadAtExit Γ body).contains x

/-- The names `xs` are live in `Γ` (R-00-MUTABLE-20): a loop-back or an `exit` of a loop that
takes them live. -/
def liveIn (xs : List String) (Γ : Env) : C Unit :=
  match xs.find? fun x => (Γ.lookup x).any (·.dead) with
  | some x => fail s!"{x} is dead here (loaned across a panic, R-00-MUTABLE-20) but live at the loop's head or end"
  | none => pure ()

/-- The end of a loop's body, when control reaches it, is a loop-back. -/
def backAtEnd (xs : List String) : Option Env → C Unit
  | some Γb => liveIn xs Γb
  | none => pure ()

/-- A `next` or an `exit`, after which control does not continue: what the loop's head, or its
end, takes live is live here. -/
def atJump (xs : List String) (Γ : Env) : C (Option Env) := do
  liveIn xs Γ
  pure none

theorem atJump_none {xs : List String} {Γ : Env} {r : Option Env} (h : atJump xs Γ = .ok r) : r = none := by
  unfold atJump at h
  cases hl : liveIn xs Γ <;> simp_all [bind, Except.bind, pure, Except.pure]

/-- The context a loop's body is checked in. -/
def loopCx (fc : FnCx) (Γ : Env) (body : List Stmt) : FnCx :=
  { fc with loopDepth := fc.loopDepth + 1, back := loopBack Γ body, exitBack := loopExitBack Γ body }


/-- A `case` on the next element of an iterator variable reads its scrutinee in argument position
(R-10-LOOP-4): the element is borrowed in place. -/
def scrArg : Expr → Bool
  | .prim .iterNext [.var _] => true
  | _ => false

/-- The source a `case` on `iterNext(it)` borrows its binder from (#520; R-10-LOOP-4,
R-15-WITH-17): `it` is a live borrower iterator of `src`. The scrutinee is then read in argument
position (its element carries handles, borrowed in place) and the binder is a borrower of `src`.
Every other `case` binder is read-only. -/
def caseBorrow (Γ : Env) : Expr → Option String
  | .prim .iterNext [.var it] =>
      match Γ.lookup it with
      | some vi => match vi.role with
        | .borrower src => if vi.dead then none else some src
        | _ => none
      | none => none
  | _ => none

/-- The role of a `case` binder: a borrower of the iterator's source (`caseBorrow`), or read-only. -/
def caseRole : Option String → Role
  | some src => .borrower src
  | none => .readOnly

/-- A borrower `case` binder is not itself an iterator: `Eval` declares a `case` binder untyped
(`declare x none`), and a borrower iterator is the typed hidden iterator (`VarInfo.typedB`). -/
def binderRoleOk (br : Role) (t : Ty) : C Unit :=
  match br with
  | .borrower _ => if t.isIter then fail "a case binder that borrows an iterator is not a core form" else pure ()
  | _ => pure ()

theorem binderRoleOk_ok {br : Role} {t : Ty} {u : Unit} (h : binderRoleOk br t = .ok u) :
    ∀ src, br = .borrower src → t.isIter = false := by
  intro src hb; subst hb
  simp only [binderRoleOk] at h
  split at h
  · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hi; simpa using hi

theorem caseBorrow_some {Γ : Env} {scr : Expr} {src : String} (h : caseBorrow Γ scr = some src) :
    ∃ it vi, scr = .prim .iterNext [.var it] ∧ Γ.lookup it = some vi ∧ vi.role = .borrower src ∧
      vi.dead = false := by
  unfold caseBorrow at h
  split at h
  · rename_i it
    split at h
    · rename_i vi hvi
      split at h
      · rename_i src' hr
        split at h
        · cases h
        · rename_i hd
          cases h
          exact ⟨it, vi, rfl, hvi, hr, by simpa using hd⟩
      · cases h
    · cases h
  · cases h

/-- The binder a `case` pattern introduces, and its type. -/
def patBinder (scr : Ty) : Pat → C (Option (String × Ty))
  | .tag tag x => match scr with
    | .union _ mems => match mems.lookup tag with
      | some t => pure (some (x, t))
      | none => fail s!"union has no member {tag}"
    -- a recursive group's union member (#993): a member of its definition closed with the
    -- group, the payload type `conform` binds the value at
    | .named n g => match (Ty.named n g).unfold with
      | some (.union _ mems) => match mems.lookup tag with
        | some t => pure (some (x, t))
        | none => fail s!"union has no member {tag}"
      | _ => fail "member pattern on a non-union"
    | _ => fail "member pattern on a non-union"
  | .none => match scr with
    | .opt _ => pure none
    | _ => fail "NONE pattern on a non-optional"
  | .some x => match scr with
    | .opt t => pure (some (x, t))
    | _ => fail "present pattern on a non-optional"
  | .lit e o => match scr with
    | .enum name lits =>
        if e == name && o < lits.length then pure none
        else fail s!"literal of {e} in a case on {name}"
    | _ => fail "literal pattern on a non-enumeration"
  | .other => fail "a proof-mode arm is not a core pattern"

/-- A pattern over a recursive group's union member is a pattern over its definition (#993). -/
theorem patBinder_named {n nm : String} {g mems : List (String × Ty)}
    (hu : (Ty.named n g).unfold = some (.union nm mems)) (p : Pat) :
    patBinder (.named n g) p = patBinder (.union nm mems) p := by
  cases p <;> simp only [patBinder, hu]

/-- A pattern that `Check` admits over a recursive group's member: the member is a union. -/
theorem patBinder_named_ok {n : String} {g : List (String × Ty)} {p : Pat} {pb : Option (String × Ty)}
    (h : patBinder (.named n g) p = .ok pb) : ∃ nm mems, (Ty.named n g).unfold = some (.union nm mems) := by
  cases p with
  | tag tag x =>
      simp only [patBinder] at h
      split at h
      · rename_i nm mems hu; exact ⟨nm, mems, hu⟩
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
  | _ => simp [patBinder, fail, throw, throwThe, MonadExceptOf.throw] at h

/-- `case` covers every member of a union, both states of `@T`, every
literal of an enumeration (§6 rule 1). -/
def covers (scr : Ty) (pats : List Pat) : C Unit := do
  let ok := match scr with
    | .union _ mems => mems.all fun (m, _) =>
        pats.any fun | .tag t _ => t == m | _ => false
    -- a recursive group's union member (#993): every member of its definition
    | .named n g => match (Ty.named n g).unfold with
      | some (.union _ mems) => mems.all fun (m, _) =>
          pats.any fun | .tag t _ => t == m | _ => false
      | _ => false
    | .opt _ =>
        pats.any (fun | .none => true | _ => false)
          && pats.any (fun | .some _ => true | _ => false)
    | .enum _ lits => (List.range lits.length).all fun o =>
        pats.any fun | .lit _ o' => o == o' | _ => false
    | _ => false
  unless ok do fail "case is not exhaustive"

/-- `covers` over a recursive group's union member is `covers` over its definition (#993). -/
theorem covers_named {n nm : String} {g mems : List (String × Ty)}
    (hu : (Ty.named n g).unfold = some (.union nm mems)) (pats : List Pat) :
    covers (.named n g) pats = covers (.union nm mems) pats := by
  simp only [covers, hu]

theorem covers_named_ok {n : String} {g : List (String × Ty)} {pats : List Pat} {u : Unit}
    (h : covers (.named n g) pats = .ok u) : ∃ nm mems, (Ty.named n g).unfold = some (.union nm mems) := by
  cases hu : (Ty.named n g).unfold with
  | none => simp [covers, hu, fail, throw, throwThe, MonadExceptOf.throw] at h
  | some u =>
      cases u with
      | union nm mems => exact ⟨nm, mems, rfl⟩
      | _ => simp [covers, hu, fail, throw, throwThe, MonadExceptOf.throw] at h

/-- Handler views cannot contain position indices or own handles. -/
def catchBinderOk (c : Catch) : Bool :=
  !c.binderTy.hasPosition && !c.binderTy.hasHandle

def Catch.filterLegal (c : Catch) : Bool :=
  match c.filter with
  | .group g => g.cls == .resource
  | _ => true

/-- The type a `when` binder sees. Untyped user payloads have no readable value. -/
def catchBinderTy (c : Catch) : C Ty :=
  match c with
  | .group g =>
      if g.cls == .resource then pure c.binderTy
      else fail s!"{g.name} is a {repr g.cls} panic: no `when` catches it (R-15-TRY-3)"
  | .typedPayload .. | .observed _ =>
      if catchBinderOk c && c.filterLegal then pure c.binderTy else fail "invalid caught payload view"
  | _ => pure c.binderTy

/-- A live handler binder holds a catalogue record or a checked optional payload view. -/
def Catch.known : Catch → Bool
  | .group _ | .typedPayload .. | .observed _ => true
  | _ => false

/-- A `panic` names the record type `r` of its payload (`Stmt.panic`): the payload's static type
is a record of that name (R-15-TRY-3), so `when r` catches it. -/
def payloadTyOk (r : Option String) (t : Ty) : Bool :=
  if r == some endedNm then true else
  match r, t with
  | none, _ => true
  | some r, .record n _ => n == r
  | some _, _ => false

/-- R-15-TRY-3 (`E_CASE_NONEXHAUSTIVE`): the handlers of a `try` cover every
catchable panic its body can raise; `when others` covers them all
(R-15-TRY-4). -/
def tryCovers (fc : FnCx) (Γ : Env) (body : List Stmt) (hs : List (Catch × String × List Stmt)) :
    C Unit :=
  let rest := (blockPanics fc.prog.fxTable body).minus hs
  if rest.isEmpty then pure ()
  else fail s!"E_CASE_NONEXHAUSTIVE: the handlers of this try do not cover {repr rest} (R-15-TRY-3)"

/-- What a `try` checks before its body: exhaustive handlers, and owners the
body leaves alone. -/
def tryHead (fc : FnCx) (Γ : Env) (body : List Stmt) (hs : List (Catch × String × List Stmt)) :
    C Unit := do
  tryCovers fc Γ body hs
  ownersUntouched Γ body "try body"

theorem tryHead_owners {fc : FnCx} {Γ : Env} {body : List Stmt}
    {hs : List (Catch × String × List Stmt)} {u : Unit} (h : tryHead fc Γ body hs = .ok u) :
    ownersUntouched Γ body "try body" = .ok () := by
  unfold tryHead at h
  cases h1 : tryCovers fc Γ body hs with
  | error e => simp [h1, bind, Except.bind] at h
  | ok v => simpa [h1, bind, Except.bind] using h

/-- The binding a loan lends (#811, R-00-MUTABLE-20, R-15-WITH-16): an assignable handle-free one,
or, with `lendHandles` on, a live `with` owner of handles nobody borrows from. A call that lends
handles lends only handle carriers and takes handle-free value arguments: every `mutable`
parameter of the callee carries a handle and no other parameter does (strict reading, pending
operator review, rationale 27 §8). -/
def checkLoanRole (fn : Fn) (f : String) (Γ : Env) (x : String) (vi : VarInfo) : C Unit :=
  if lendHandles && vi.ty.hasHandle then do
    unless vi.role == .withOwner && !Γ.lentFrom x do
      fail s!"{x}: only a `with` owner nobody borrows from lends its handles"
    unless fn.params.all (fun q => q.isMutable == q.ty.hasHandle) do
      fail s!"{f}: a call lending handles lends only handle carriers and passes handle-free values"
  else do
    unless vi.role == .plain do fail s!"{x} cannot be lent (it is not assignable)"
    noHandle vi.ty s!"loan of {x}"

/-- Check a function-call statement: loans match `mutable` parameters one
for one and are distinct (§6 rule 2); a loaned variable is live, of no
position and of a type the parameter's type fits both ways (copy in, copy
back); a lender of handles has exactly its parameter's type. It is assignable and handle-free, or, with `lendHandles` on, a `with`
owner of handles nobody borrows from, lent to a callee whose `mutable`
parameters are exactly its handle-carrying ones (#811). -/
def checkLoanCall (fc : FnCx) (Γ : Env) (f : String) (args : List Arg) : C Unit := do
  let fn ← findFnC fc.prog f
  if fn.params.length != args.length then fail s!"{f}: wrong number of arguments"
  let asExprs := args.map fun | .value e => e | .loan x => .var x
  let ptys ← paramTys fn (argSubst fn asExprs)
  for ((p, pty), a) in (fn.params.zip ptys).zip args do
    match a with
    | .value e =>
        if p.isMutable then fail s!"{f}: {p.name} takes a loan (`mutable x`)"
        check fc Γ true e pty
    | .loan x =>
        unless p.isMutable do fail s!"{f}: {p.name} is not mutable; pass a value"
        let vi ← lookupVar Γ x
        checkLoanRole fn f Γ x vi
        if vi.ty.hasPosition then fail s!"{x}: a position is never lent"
        -- a lender of handles has exactly its parameter's type, so the copy-back's `conform`
        -- returns the final value and never panics with lent handles in flight (#811)
        unless fits vi.ty p.ty && fits p.ty vi.ty && (!vi.ty.hasHandle || vi.ty == p.ty) do
          fail s!"{x}: its type and {p.name}'s do not fit both ways (a lender of handles has its parameter's type)"
  let loans := args.filterMap fun | .loan x => some x | _ => none
  if loans.eraseDups.length != loans.length then fail s!"{f}: a variable is lent twice"
  -- a handle result needs an owner: a statement call would drop it (finding #414)
  -- a `release` function is invoked only by a release (R-15-WITH-18)
  if fn.result.any (·.hasHandle) || fn.releases.isSome then
    fail s!"{f} returns a handle (own it with `with`) or is a `release` function (only a release invokes it)"

mutual
/-- A type no value of which is released by any unit (`Val.relUnits`): no handle type, and no
record type that declares a `release` function in `p`. A value the rewrite adds to a returned value
inside a `with` (a final) must release nothing. A function type is release-free in a program that
declares no `release` function (a closure's environment then releases only its handles, and it
holds none; `Check`'s `relTyOk` admits function types on the same condition); an iterator type is
release-free when its element type is. -/
def Ty.relFree (p : Program) : Ty → Bool
  | .handle _ => false
  | .fn .. => p.fns.all (·.releases.isNone)
  | .iter t => t.relFree p
  | .record r fts => (p.releaseFn r).isNone && fieldsRelFree p fts
  | .union _ mems => fieldsRelFree p mems
  -- a member of a recursive group (#897): read over the group's definitions
  | .named _ g => fieldsRelFree p g
  | .opt t | .list t | .set t => t.relFree p
  | .map k v => k.relFree p && v.relFree p
  | _ => true

def fieldsRelFree (p : Program) : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => t.relFree p && fieldsRelFree p fs
end

mutual
theorem Ty.relFree_closeRefs {p : Program} {g : List (String × Ty)} (hg : fieldsRelFree p g = true) :
    ∀ t : Ty, (t.closeRefs g).relFree p = t.relFree p
  | .named _ [] => by simp [Ty.closeRefs, Ty.relFree, fieldsRelFree, hg]
  | .record _ fs => by
      simp only [Ty.closeRefs, Ty.relFree]; rw [fieldsRelFree_closeFields hg fs]
  | .union _ fs => by
      simp only [Ty.closeRefs, Ty.relFree]; exact fieldsRelFree_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, Ty.relFree]; exact Ty.relFree_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, Ty.relFree, Ty.relFree_closeRefs hg k, Ty.relFree_closeRefs hg v]
  | .fn .. => by simp [Ty.closeRefs, Ty.relFree]
  | .named _ (_ :: _) | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs]
theorem fieldsRelFree_closeFields {p : Program} {g : List (String × Ty)} (hg : fieldsRelFree p g = true) :
    ∀ fs : List (String × Ty), fieldsRelFree p (Ty.closeFields g fs) = fieldsRelFree p fs
  | [] => by simp [Ty.closeFields]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, fieldsRelFree, Ty.relFree_closeRefs hg t, fieldsRelFree_closeFields hg fs]
end

theorem fieldsRelFree_lookup_true {p : Program} {n : String} {d : Ty} : ∀ {g : List (String × Ty)},
    fieldsRelFree p g = true → g.lookup n = some d → d.relFree p = true
  | [], _, h => by simp at h
  | (m, t) :: g, hp, h => by
      simp only [fieldsRelFree, Bool.and_eq_true] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsRelFree_lookup_true hp.2 h

mutual
/-- Every record type inside `t` whose record declares a `release` function has that function's
parameter types as its field types, in field order, so that a release call binds the record's
fields to the parameters (`bindRelease`). A function type is admitted in a program that declares no
release function: the value a closure captures has a type `Check` does not see. -/
def relTyOk (p : Program) : Ty → Bool
  | .record r fts => match p.releaseFn r with
      | some fn => fn.params.map (·.ty) == fts.map (·.2)
      | none => relTyFields p fts
  | .union _ ms => relTyFields p ms
  -- a member of a recursive group (#897): every definition of the group, read open (`relTyG`)
  | .named _ g => relFieldsG p g g
  | .opt t | .list t | .set t | .iter t => relTyOk p t
  | .map k v => relTyOk p k && relTyOk p v
  | .fn .. => p.fns.all (·.releases.isNone)
  | _ => true

def relTyFields (p : Program) : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => relTyOk p t && relTyFields p fs

/-- `relTyOk` of a definition of the recursive group `g`, read open: an open reference
`named m []` stands for the group, whose definitions are read once, and a record that declares a
`release` function has that function's parameter types as its field types closed with the group
(a release call binds the record's fields, which have the closed types). -/
def relTyG (p : Program) (g : List (String × Ty)) : Ty → Bool
  | .record r fts => match p.releaseFn r with
      | some fn => fn.params.map (·.ty) == (Ty.closeFields g fts).map (·.2)
      | none => relFieldsG p g fts
  | .union _ ms => relFieldsG p g ms
  | .named _ [] => true
  | .named _ (m :: g') => relFieldsG p (m :: g') (m :: g')
  | .opt t | .list t | .set t | .iter t => relTyG p g t
  | .map k v => relTyG p g k && relTyG p g v
  | .fn .. => p.fns.all (·.releases.isNone)
  | _ => true

def relFieldsG (p : Program) (g : List (String × Ty)) : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => relTyG p g t && relFieldsG p g fs
end

mutual
/-- A group's definition, closed with the group, is `relTyOk` when the group is (read open). -/
theorem relTyOk_closeRefs {p : Program} {g : List (String × Ty)} (hg : relFieldsG p g g = true) :
    ∀ t : Ty, relTyOk p (t.closeRefs g) = relTyG p g t
  | .named _ [] => by simp [Ty.closeRefs, relTyOk, relTyG, hg]
  | .record r fts => by
      simp only [Ty.closeRefs, relTyOk, relTyG]
      cases p.releaseFn r with
      | some fn => rfl
      | none => exact relTyFields_closeFields hg fts
  | .union _ fs => by
      simp only [Ty.closeRefs, relTyOk, relTyG]; exact relTyFields_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, relTyOk, relTyG]; exact relTyOk_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, relTyOk, relTyG, relTyOk_closeRefs hg k, relTyOk_closeRefs hg v]
  | .named _ (m :: g') => by simp [Ty.closeRefs, relTyOk, relTyG]
  | .fn .. => by simp [Ty.closeRefs, relTyOk, relTyG]
  | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs, relTyOk, relTyG]
theorem relTyFields_closeFields {p : Program} {g : List (String × Ty)} (hg : relFieldsG p g g = true) :
    ∀ fs : List (String × Ty), relTyFields p (Ty.closeFields g fs) = relFieldsG p g fs
  | [] => by simp [Ty.closeFields, relTyFields, relFieldsG]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, relTyFields, relFieldsG, relTyOk_closeRefs hg t,
        relTyFields_closeFields hg fs]
end

theorem relFieldsG_lookup {p : Program} {g : List (String × Ty)} {n : String} {d : Ty} :
    ∀ {l : List (String × Ty)}, relFieldsG p g l = true → l.lookup n = some d → relTyG p g d = true
  | [], _, h => by simp at h
  | (m, t) :: l, hp, h => by
      simp only [relFieldsG, Bool.and_eq_true] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact relFieldsG_lookup hp.2 h

/-- The definition a recursive group's member stands for, closed with the group. -/
theorem unfold_of_record {n nm : String} {g fts : List (String × Ty)} (hl : g.lookup n = some (.record nm fts)) :
    (Ty.named n g).unfold = some (.record nm (Ty.closeFields g fts)) := by
  simp [Ty.unfold, hl, Ty.closeRefs]

theorem unfold_of_union {n nm : String} {g mems : List (String × Ty)} (hl : g.lookup n = some (.union nm mems)) :
    (Ty.named n g).unfold = some (.union nm (Ty.closeFields g mems)) := by
  simp [Ty.unfold, hl, Ty.closeRefs]

/-- A recursive group that is `relTyOk` has every definition, closed with the group, `relTyOk`. -/
theorem relTyOk_unfold {p : Program} {n : String} {g : List (String × Ty)} {u : Ty}
    (h : relTyOk p (.named n g) = true) (hu : (Ty.named n g).unfold = some u) : relTyOk p u = true := by
  simp only [Ty.unfold, Option.map_eq_some_iff] at hu
  obtain ⟨d, hd, rfl⟩ := hu
  simp only [relTyOk] at h
  rw [relTyOk_closeRefs h]
  exact relFieldsG_lookup h hd

/-- Every `mutable` parameter is live: `callFn` reads its final value for the copy-back
(finding #412). -/
def mutablesLive (fn : Fn) (Γ : Env) : C Unit := do
  for q in fn.params do
    if q.isMutable then
      let _ ← lookupVar Γ q.name

mutual
/-- A `with` initialiser that builds a composite (R-15-WITH-3): every component in transit
position (`Expr.transit`) is a variable — a live owner, moved in, or a plain binding of a
handle-free type, copied — a literal (it holds no handle), a record, a union injection, or `append` of
such components, or an expression typed outside an argument, which carries no handle. So every
handle in the new value comes from an owner moved in. (A read-only binding is not named in
transit position: `Eval` moves a transit variable by its declared type, which a read-only binding
need not carry.) -/
def transitOk (fc : FnCx) (Γ : Env) : Expr → Bool
  | .var x => match Γ.lookup x with
    -- an owner that lends its elements to an iteration in scope stays put (R-15-WITH-17)
    | some vi => !vi.dead && (vi.role == .withOwner || (vi.role == .plain && !vi.ty.hasHandle))
        && !Γ.lentFrom x
    | none => false
  | .record _ fs => transitFieldsOk fc Γ fs
  | .inject _ p => transitOk fc Γ p
  | .prim .append args => transitArgsOk fc Γ args
  | .val _ => true
  | e => match infer fc Γ false e with
    | .ok _ => true
    | .error _ => false

def transitArgsOk (fc : FnCx) (Γ : Env) : List Expr → Bool
  | [] => true
  | a :: as => transitOk fc Γ a && transitArgsOk fc Γ as

def transitFieldsOk (fc : FnCx) (Γ : Env) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: fs => transitOk fc Γ e && transitFieldsOk fc Γ fs
end

/-- The owners a `with` initialiser moves (R-15-WITH-4): the owners named in transit position. -/
def movedBy (Γ : Env) (t : Ty) (e : Expr) : List String :=
  (withTransit t e).filter fun x => (Γ.lookup x).any (·.role == .withOwner)

/-- The initialiser of a `with`: a call or gateway that produces a value of
the declared type (in transit until `with` owns it), or a construction that
moves owners in (R-15-WITH-3, R-15-WITH-4). -/
def checkOrdinaryWithInit (fc : FnCx) (Γ : Env) (t : Ty) : Expr → C Unit
  | .gateway g args => do
      let gw ← findGw fc.prog g
      checkArgs fc Γ args gw.params
      unless gw.result == t do fail s!"gateway {g} does not produce {repr t}"
  | .call f args => do
      let fn ← findFnC fc.prog f
      if fn.params.any (·.isMutable) then fail s!"{f} takes a loan: call it as a statement"
      checkArgs fc Γ args (← paramTys fn (argSubst fn args))
      unless fn.result == some t do fail s!"{f} does not return {repr t}"
  | e => do
      check fc Γ true e t
      unless transitOk fc Γ e do
        fail "a `with` takes its value from a call, a gateway, or a construction of owners moved in"
      let moved := movedBy Γ t e
      if moved.eraseDups.length != moved.length then fail "an owner is moved twice (R-15-WITH-4)"

def ownerSomeOk (Γ : Env) (x : String) (t : Ty) : Bool :=
  match Γ.lookup x with
  | some vi => vi.role == .withOwner && !vi.dead && vi.ty == t &&
      vi.ty.hasHandle && !vi.ty.hasPosition && !Γ.lentFrom x
  | none => false

def checkWithInit (fc : FnCx) (Γ : Env) (t : Ty) (e : Expr) : C Unit :=
  match withSomeOwner t e with
  | some (src, payload) =>
      unless ownerSomeOk Γ src payload do
        fail "present owning optional requires a live, unborrowed owner of its exact payload type"
  | none => checkOrdinaryWithInit fc Γ t e

/-- The source a declaration `decl x t e` borrows from (#520; R-10-LOOP-4, R-15-WITH-10,
R-15-WITH-17): `e` is the iterator over the collection held by `src`, a live `with` owner or a
borrowed parameter, whose elements carry a handle, and `t` is that iterator type. The declared
iterator borrows the elements; the lender keeps ownership. Every other declaration is a `plain`
binding of a handle-free type. -/
def declBorrow (Γ : Env) (t : Ty) (e : Expr) : Option String :=
  match e, t with
  | .prim .iterOf [.var src], .iter et =>
      if et.hasHandle then
        match Γ.lookup src with
        | some vs => if !vs.dead && (vs.role == .withOwner || vs.role == .borrowed) then some src else none
        | none => none
      else none
  | _, _ => none

theorem declBorrow_some {Γ : Env} {t : Ty} {e : Expr} {src : String} (h : declBorrow Γ t e = some src) :
    e = .prim .iterOf [.var src] ∧ (∃ et, t = .iter et ∧ et.hasHandle = true) ∧
      ∃ vs, Γ.lookup src = some vs ∧ vs.dead = false ∧ (vs.role = .withOwner ∨ vs.role = .borrowed) := by
  unfold declBorrow at h
  split at h
  · rename_i src' et
    split at h
    · rename_i het
      split at h
      · rename_i vs hvs
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hc
          exact ⟨rfl, ⟨et, rfl, het⟩, vs, hvs, hc.1, hc.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- `x = e` advances a live borrower iterator `x` (`vi`) of `src`: `e` is `iterAdvance(y)` of a live
borrower `y` of the same source (R-10-LOOP-4; typically `y` is `x`). The new iterator borrows the
same elements. Every other assignment is to a `plain` binding. -/
def assignBorrow (Γ : Env) (vi : VarInfo) (e : Expr) : Bool :=
  match vi.role, vi.ty, e with
  | .borrower src, .iter _, .prim .iterAdvance [.var y] =>
      !vi.dead && (Γ.lookup y).any fun vy => !vy.dead && vy.role == .borrower src
  | _, _, _ => false

theorem assignBorrow_true {Γ : Env} {vi : VarInfo} {e : Expr} (h : assignBorrow Γ vi e = true) :
    ∃ src et y vy, vi.role = .borrower src ∧ vi.ty = .iter et ∧ vi.dead = false ∧
      e = .prim .iterAdvance [.var y] ∧ Γ.lookup y = some vy ∧ vy.dead = false ∧ vy.role = .borrower src := by
  unfold assignBorrow at h
  split at h
  · rename_i src et y hr ht
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hd, ha⟩ := h
    cases hy : Γ.lookup y with
    | none => rw [hy] at ha; cases ha
    | some vy =>
        rw [hy] at ha
        simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
        exact ⟨src, et, y, vy, hr, ht, hd, rfl, hy, ha.1, ha.2⟩
  · cases h

/-- The role of the binding `decl x t e` declares: a borrower of `src` for the iterator over a
`Releasable` collection (`declBorrow`, #520), checked in argument position (its elements carry
handles, borrowed in place); otherwise a `plain` binding of a handle-free type. -/
def declRole (fc : FnCx) (Γ : Env) (x : String) (t : Ty) (e : Expr) : C Role :=
  match declBorrow Γ t e with
  | some src => do
      checkPositionTy Γ s!"declaration of {x}" t
      check fc Γ true e t
      pure (.borrower src)
  | none => do
      noHandle t s!"declaration of {x} (own a handle with `with`)"
      checkPositionTy Γ s!"declaration of {x}" t
      check fc Γ false e t
      pure .plain

/-- `x` is a `mutable` parameter carrying a handle (a lent owner, finding #811): the map steps
change it, but it is never released, moved or rebound as a whole, and its entry copy `x'old` is
dead (the callee may release lent entries). -/
def FnCx.lentParam (fc : FnCx) (x : String) : Bool :=
  lendHandles && fc.fn.params.any fun q => q.name == x && q.isMutable && q.ty.hasHandle

/-- What `x = e` asks of the target `vi` and the value: a borrower iterator advanced from a borrower
of the same source (`assignBorrow`, checked in argument position), or a `plain` binding. -/
def assignOk (fc : FnCx) (Γ : Env) (x : String) (vi : VarInfo) (e : Expr) : C Unit :=
  if assignBorrow Γ vi e then check fc Γ true e vi.ty
  else do
    unless vi.role == .plain do fail s!"{x} is not assignable"
    check fc Γ false e vi.ty

/-- The type of a `case` scrutinee. `case iterNext(it)` reads its scrutinee in argument position
(`scrArg`); its binder borrows the element only from a live borrower iterator (`caseBorrow`),
otherwise the scrutinee carries no handle. -/
def caseScrut (fc : FnCx) (Γ : Env) (scr : Expr) : C Ty := do
  let st ← infer fc Γ (scrArg scr) scr
  if (caseBorrow Γ scr).isNone && st.hasHandle then
    fail "case scrutinee: a handle is only borrowed as an argument or owned by `with`"
  pure st

theorem caseScrut_ok {fc : FnCx} {Γ : Env} {scr : Expr} {T : Ty} (h : caseScrut fc Γ scr = .ok T) :
    infer fc Γ (scrArg scr) scr = .ok T ∧ (caseBorrow Γ scr = none → T.hasHandle = false) := by
  unfold caseScrut at h
  cases hi : infer fc Γ (scrArg scr) scr with
  | error e => rw [hi] at h; cases h
  | ok t =>
      rw [hi] at h
      simp only [bind, Except.bind] at h
      split at h
      · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hc
        cases h
        refine ⟨rfl, fun hn => ?_⟩
        rw [hn] at hc
        simpa using hc

/-- `mapRelease m k` (HANDLE_CONTAINERS_PLAN D-B2, #713): `m` is a live map owned here
(R-15-WITH-3, R-15-WITH-10) that lends nothing to an iteration in scope (R-15-WITH-17), whose keys
carry no handle (a key is compared, never owned) and whose records release themselves (D6); the key
is checked at the key type. The environment is unchanged: `m` keeps the remaining entries. -/
def checkMapRelease (fc : FnCx) (Γ : Env) (m : String) (k : Expr) : C (Option Env) := do
  let vi ← lookupVar Γ m
  let .map kt _ := vi.ty | fail s!"{m} is not a map"
  unless !Γ.lentFrom m && vi.role == .withOwner && relTyOk fc.prog vi.ty && !kt.hasHandle do
    fail s!"{m} is not a map owned here, lends its elements to an iteration in scope, has keys that carry a handle, or a record in it does not release itself"
  check fc Γ false k kt
  pure (some Γ)

/-- `mapClear m` (R-15-WITH-28, #811): `m` is a live map owner as for `checkMapRelease`; the
environment is unchanged (`m` keeps the empty map). -/
def checkMapClear (fc : FnCx) (Γ : Env) (m : String) : C (Option Env) := do
  let vi ← lookupVar Γ m
  let .map kt _ := vi.ty | fail s!"{m} is not a map"
  unless !Γ.lentFrom m && vi.role == .withOwner && relTyOk fc.prog vi.ty && !kt.hasHandle do
    fail s!"{m} is not a map owned here, lends its elements to an iteration in scope, has keys that carry a handle, or a record in it does not release itself"
  pure (some Γ)

/-- `put(m, k, x)` of a `Releasable` value (R-15-WITH-4, R-15-WITH-10, R-17-MAP-2): `m` is as for
`checkMapRelease`, with an ordered key type; `x` is a live `with` owner of exactly the value type,
other than `m`, that lends nothing to an iteration in scope. The key is checked at the key type. `x`
is dead afterwards (it was moved into `m`). -/
def checkMapPut (fc : FnCx) (Γ : Env) (m : String) (k : Expr) (x : String) : C (Option Env) := do
  let vi ← lookupVar Γ m
  let .map kt vt := vi.ty | fail s!"{m} is not a map"
  unless !Γ.lentFrom m && vi.role == .withOwner && relTyOk fc.prog vi.ty && !kt.hasHandle && kt.ordered do
    fail s!"{m} is not a map owned here, lends its elements to an iteration in scope, has keys that carry a handle or have no order, or a record in it does not release itself"
  let vx ← lookupVar Γ x
  unless x != m && !Γ.lentFrom x && vx.role == .withOwner && vx.ty == vt && !fc.lentParam x do
    fail s!"put into {m}: {x} is not a with owner of the map's value type here, or lends its elements to an iteration in scope"
  check fc Γ false k kt
  pure (some (Γ.modify x fun vi => { vi with dead := true }))

/-- A function that can resolve a merge of maps of key type `kt` and value type `vt` (R-17-MAP-4): a
function of the program, not a `release`, of three parameters `(key: kt, a: vt, b: vt)`, none
`mutable` and none holding a position, returning a `vt`. The two values are borrowed for the call,
and the result is a freshly owned value: the checked body of a function never returns a handle it
borrowed (the call's owner table grows by exactly the returned handles, `CPost1`), so the result
holds handles only if the resolver constructs them. -/
def resolverOk (fn : Fn) (kt vt : Ty) : Bool :=
  fn.releases.isNone && fn.params.map (·.ty) == [kt, vt, vt] &&
    fn.params.all (fun q => !q.isMutable && q.ty.positionList?.isNone) && fn.result == some vt

/-- The resolver `f` of a merge of maps of key type `kt` and value type `vt` (`resolverOk`). -/
def checkResolver (fc : FnCx) (f : String) (kt vt : Ty) : C Unit := do
  match fc.prog.fns.find? (·.name == f) with
  | some fn =>
      unless resolverOk fn kt vt do
        fail s!"{f} cannot resolve the merge: it must take (key, value, value), none mutable, and return a value"
  | none => fail s!"no function {f}"

/-- `a = merge(a, b, resolve = f)` of maps of `Releasable` values (`Stmt.mapMerge`, R-17-MAP-4,
R-15-WITH-3): `a` is as for `checkMapPut`'s map owner; `b` is a live `with` owner of exactly `a`'s map
type, other than `a`, that lends nothing to an iteration in scope; `f` is a resolver
(`checkResolver`). `b` is dead afterwards (its entries were moved into `a` or released). -/
def checkMapMerge (fc : FnCx) (Γ : Env) (a b f : String) : C (Option Env) := do
  let vi ← lookupVar Γ a
  let .map kt vt := vi.ty | fail s!"{a} is not a map"
  unless !Γ.lentFrom a && vi.role == .withOwner && relTyOk fc.prog vi.ty && !kt.hasHandle && kt.ordered do
    fail s!"{a} is not a map owned here, lends its elements to an iteration in scope, has keys that carry a handle or have no order, or a record in it does not release itself"
  let vb ← lookupVar Γ b
  unless b != a && !Γ.lentFrom b && vb.role == .withOwner && vb.ty == vi.ty do
    fail s!"merge into {a}: {b} is not a with owner of the same map type here, or lends its elements to an iteration in scope"
  checkResolver fc f kt vt
  pure (some (Γ.modify b fun vi => { vi with dead := true }))

/-- The head of `mapTake x m k body` (`with x: @V = take(mutable m, k)`, R-15-WITH-30,
R-17-MAP-10): `x` is fresh; `m` is as for `checkMapRelease`; the value type `V` is a `Releasable`
type whose records release themselves and that holds no position, so `x : @V` is a `with` owner. The
key is checked at the key type. Returns `V`. -/
def checkMapTakeHead (fc : FnCx) (Γ : Env) (x m : String) (k : Expr) : C Ty := do
  fresh Γ x
  let vi ← lookupVar Γ m
  let .map kt vt := vi.ty | fail s!"{m} is not a map"
  unless !Γ.lentFrom m && vi.role == .withOwner && relTyOk fc.prog vi.ty && !kt.hasHandle do
    fail s!"{m} is not a map owned here, lends its elements to an iteration in scope, has keys that carry a handle, or a record in it does not release itself"
  unless vt.hasHandle && relTyOk fc.prog (.opt vt) && !(Ty.opt vt).hasPosition do
    fail s!"take from {m}: its values are not Releasable values whose records release themselves"
  check fc Γ false k kt
  pure vt

/-- A consuming match may only take apart its own live wrapper. Its success payload is
Releasable and the error, when supplied, is a plain value. -/
def checkWithMatchHead (fc : FnCx) (Γ : Env) (src x : String) (error : Option String) :
    C (Ty × Option Ty) := do
  fresh Γ x
  let vi ← lookupVar Γ src
  unless vi.role == .withOwner && !Γ.lentFrom src && !fc.lentParam src do
    fail s!"{src} is not a live owner available for a consuming match"
  let some (t, e) := fallibleOwner vi.ty | fail s!"{src} is not a fallible owner"
  unless t.hasHandle && relTyOk fc.prog t && !t.hasPosition do
    fail "success payload is not an ownable Releasable value"
  match error, e with
  | none, none => pure ()
  | some name, some et =>
      fresh Γ name
      noHandle et "fallible owner error"
      if et.hasPosition then fail "a fallible owner error cannot hold a position"
  | _, _ => fail "wrong failure binder for a fallible owner"
  pure (t, e)

/-- A failure binder has no ownership. The successful payload is bound by the caller. -/
def withMatchErrorEnv (Γ : Env) (error : Option String) (ty : Option Ty) : Env :=
  match error, ty with
  | some name, some t => (name, ⟨t, .readOnly, false⟩) :: Γ
  | _, _ => Γ

mutual
/-- A statement; `none` when control cannot continue after it. -/
def checkStmt (fc : FnCx) (Γ : Env) : Stmt → C (Option Env)
  | .decl x t e => do
      fresh Γ x
      let r ← declRole fc Γ x t e
      pure (some ((x, ⟨t, r, false⟩) :: Γ))
  | .assign x e => do
      let some vi := Γ.lookup x | fail s!"{x} is not declared"
      assignOk fc Γ x vi e
      -- reassignment revives a binding dead after a panicked loan (or a
      -- stale position given a fresh value)
      let Γ' := Γ.modify x fun vi => { vi with dead := false }
      -- R51: a new value of a list makes its positions stale, unless the
      -- assignment is an element update, which keeps the length
      pure (some (if keepsLength x e then Γ' else killPositions Γ' [x]))
  | .loanCall f args => do
      checkLoanCall fc Γ f args
      -- R51: a lent list may come back with another length
      let lent := args.filterMap fun | .loan x => some x | _ => none
      pure (some (killPositions Γ lent))
  | .cond c t f => do
      check fc Γ false c .boolean
      let rt ← checkBlock fc Γ t
      let rf ← checkBlock fc Γ f
      join (rt.map (restrict Γ)) (rf.map (restrict Γ))
  | .case scr arms => do
      let st ← caseScrut fc Γ scr
      covers st (arms.map (·.1))
      let rs ← checkArms fc Γ st (caseRole (caseBorrow Γ scr)) arms
      joinAll (rs.map (·.map (restrict Γ)))
  | .while c invs body => do
      ownersUntouched Γ body "loop"
      -- a variable lent inside a `try` in the body is dead at the head exactly
      -- when it may be dead at a loop-back, the body's end or a `next`
      -- (R-00-MUTABLE-20, `loopHead`); a loan outside every `try` leaves its
      -- variable live when the call returns, and a panic of the call leaves the
      -- loop (finding #482). R51 likewise: a position of a list the body may
      -- lengthen or shorten is stale from the start of the loop
      let Γd := loopHead Γ body
      -- the condition and the invariants are evaluated at every head, so in
      -- the head's environment (finding #407)
      check fc Γd false c .boolean
      for inv in invs do check fc Γd false inv .boolean
      let rb ← checkBlock (loopCx fc Γ body) Γd body
      -- the body's end is a loop-back: what the head takes live is live there
      backAtEnd (loopBack Γ body) rb
      -- after the loop, what an `exit` may leave dead is dead too
      pure (some (loopExit Γ body))
  -- an `exit` leaves the loop: what its end takes live is live here
  | .exit => if fc.loopDepth == 0 then fail "exit or next outside a loop" else atJump fc.exitBack Γ
  -- a `next` is a loop-back: what the head takes live is live here
  | .next => if fc.loopDepth == 0 then fail "exit or next outside a loop" else atJump fc.back Γ
  | .ret e => do
      match fc.fn.result with
      | none => fail s!"{fc.fn.name} declares no result"
      | some t =>
          noHandle t "return of a handle (move it first)"
          check fc Γ false e t
          mutablesLive fc.fn Γ
          pure none
  | .panic e r _ => do
      let t ← infer fc Γ false e
      noHandle t "panic payload"
      if t.hasPosition then fail "a position cannot be a panic payload (R51)"
      -- a named payload record is the payload's static type (R-15-TRY-3)
      if !payloadTyOk r t then fail "a panic names a record type its payload does not have"
      pure none
  -- a catalogue panic carries no payload and leaves the block, as a `panic` does
  | .raise _ => pure none
  | .try body handlers => do
      tryHead fc Γ body handlers
      let rb ← checkBlock fc Γ body
      -- R-00-MUTABLE-20: a variable lent in the body is dead in the handlers
      -- and after the try, until reassigned
      let lent := loanedIn body
      let Γh := killPositions (markDead Γ lent) (lengthChangedIn body)
      let rh ← checkHandlers fc Γh handlers
      let r ← joinAll ((rb.map (restrict Γ)) :: rh.map (·.map (restrict Γ)))
      pure (r.map (markDead · lent))
  | .with h t e body => do
      fresh Γ h
      -- its records release themselves by their declared `release` (`relTyOk`, plan D6)
      unless t.hasHandle && relTyOk fc.prog t do
        fail s!"{h}: `with` owns a Releasable value (a type that carries a handle) whose records release themselves"
      if t.hasPosition then fail s!"{h}: a position is never owned (R51)"
      checkWithInit fc Γ t e
      -- the owners the initialiser moved are dead from here (R-15-WITH-4)
      let Γm := markDead Γ (movedBy Γ t e)
      let rb ← checkBlock fc ((h, ⟨t, .withOwner, false⟩) :: Γm) body
      pure (rb.map (restrict Γm))
  | .move _ _ => fail "a move must be followed at once by returning its destination"
  | .release h => do
      let vi ← lookupVar Γ h
      -- the lender keeps ownership while an iteration borrows its elements (R-15-WITH-17)
      unless !Γ.lentFrom h && vi.role == .withOwner && relTyOk fc.prog vi.ty && !fc.lentParam h do
        fail s!"{h} is not owned here (only its owner releases it), lends its elements to an iteration in scope, or a record in it does not release itself"
      pure (some (Γ.modify h fun vi => { vi with dead := true }))
  | .mapRelease m k => checkMapRelease fc Γ m k
  | .mapClear m => checkMapClear fc Γ m
  -- `put(m, k, x)` moves the owner `x` into the map owner `m` (R-15-WITH-4, R-17-MAP-2)
  | .mapPut m k x => checkMapPut fc Γ m k x
  -- `a = merge(a, b, resolve = f)` moves `b`'s values into the map owner `a` (R-17-MAP-4)
  | .mapMerge a b f => checkMapMerge fc Γ a b f
  -- `with x: @V = take(mutable m, k)` (R-15-WITH-30, R-17-MAP-10): `x` owns what was taken (or
  -- is `NONE`) for the body, exactly as a `with` binding; `m` keeps the remaining entries
  | .withMatch src x success error failure => do
      let (t, et) ← checkWithMatchHead fc Γ src x error
      let Γm := markDead Γ [src]
      let rs ← checkBlock fc ((x, ⟨t, .withOwner, false⟩) :: Γm) success
      let rf ← checkBlock fc (withMatchErrorEnv Γm error et) failure
      join (rs.map (restrict Γm)) (rf.map (restrict Γm))
  | .mapTake x m k body => do
      let vt ← checkMapTakeHead fc Γ x m k
      let rb ← checkBlock fc ((x, ⟨.opt vt, .withOwner, false⟩) :: Γ) body
      pure (rb.map (restrict Γ))
  -- proof-mode statements (finding #910) are not core programs
  | .opaque .. => fail "a proof-mode opaque statement is not a core term"
  | .opaqueBlock _ => fail "a proof-mode opaque block is not a core term"

/-- A block: statements in order; a statement after one that cannot
continue is rejected as unreachable. -/
def checkBlock (fc : FnCx) (Γ : Env) : List Stmt → C (Option Env)
  | [] => pure (some Γ)
  -- returning a `with` binding moves it (R-15-WITH-4): `move r h; return r`
  | .move dst src :: .ret (.var r) :: rest => do
      unless rest.isEmpty do fail "unreachable statement after return"
      unless dst == r do fail "a move must be followed at once by returning its destination"
      fresh Γ dst
      let vi ← lookupVar Γ src
      unless vi.role == .withOwner && !Γ.lentFrom src && !fc.lentParam src do
        fail s!"{src} is not owned here, or lends its elements to an iteration in scope (R-15-WITH-17)"
      -- an owner's type mentions no position; checked again here so that the move
      -- kills no position (the proof of T7 relies on it)
      if vi.ty.hasPosition then fail s!"{src} is a position"
      unless fc.fn.result == some vi.ty do fail s!"{fc.fn.name} does not return {repr vi.ty}"
      mutablesLive fc.fn Γ
      pure none
  | s :: rest => do
      match ← checkStmt fc Γ s with
      | none => if rest.isEmpty then pure none else fail "unreachable statement"
      | some Γ' => checkBlock fc Γ' rest

def checkArms (fc : FnCx) (Γ : Env) (scr : Ty) (br : Role) :
    List (Pat × List Stmt) → C (List (Option Env))
  | [] => pure []
  | (p, body) :: arms => do
      -- a binder is a binding: its type is position-confined, naming a visible
      -- list (R51)
      let Γa ← match ← patBinder scr p with
        | some (x, t) => do
            fresh Γ x
            checkPositionTy Γ s!"case binder {x}" t
            binderRoleOk br t
            pure ((x, ⟨t, br, false⟩) :: Γ)
        | none => pure Γ
      let r ← checkBlock fc Γa body
      pure (r :: (← checkArms fc Γ scr br arms))

def checkHandlers (fc : FnCx) (Γ : Env) :
    List (Catch × String × List Stmt) → C (List (Option Env))
  | [] => pure []
  | (c, x, body) :: hs => do
      fresh Γ x
      let t ← catchBinderTy c
      let r ← checkBlock fc ((x, ⟨t, .readOnly, !c.known⟩) :: Γ) body
      pure (r :: (← checkHandlers fc Γ hs))
end

/-! ## Functions and programs -/

/-- A parameter's role: a `Releasable` value (a handle, or a record or collection holding one)
is borrowed by an ordinary parameter and never lent (R-15-WITH-17). -/
def paramRole (p : Param) : C Role :=
  if p.ty.hasHandle then
    if p.isMutable then
      if lendHandles then pure .withOwner else fail s!"{p.name}: a Releasable value is never lent"
    else pure .borrowed
  else pure (if p.isMutable then .plain else .readOnly)

/-- The rules on a function's signature alone. -/
def checkFnHead (fn : Fn) : C Unit := do
  -- every parameter and its entry value `p'old` is a distinct binding
  -- (`bindParams` is stuck on a clash)
  let names := fn.params.flatMap fun q => [q.name, q.name ++ "'old"]
  if names.eraseDups.length != names.length then fail s!"{fn.name}: duplicate parameter"
  -- `result` names the return value in `ensure` (finding #411)
  if fn.params.any (·.name == "result") then fail s!"{fn.name}: `result` is reserved"
  -- R-15-WITH-3: a returned handle is in transit, and nothing that can panic may intervene
  -- before its new owner takes it (finding #413)
  if fn.result.any (·.hasHandle) && !fn.ensure.isEmpty then
    fail s!"{fn.name} returns a handle, so it has no `ensure` (R-15-WITH-3)"
  -- a declared `release` (R-15-WITH-7) is checked by `checkReleaseFn` instead (`checkFnAny`)
  if fn.releases.isSome then
    fail s!"{fn.name}: a declared `release` function is checked by `checkReleaseFn`"

def checkFn (p : Program) (fn : Fn) : C Unit := do
  checkFnHead fn
  -- parameters, each followed by its entry value `p'old`, as `bindParams` does;
  -- a position parameter refers to an earlier list parameter (R51)
  let mut Γ : Env := []
  for q in fn.params do
    checkPositionTy Γ s!"parameter {q.name}" q.ty
    if q.isMutable && q.ty.hasPosition then fail s!"{q.name}: a position is never lent"
    Γ := (q.name, ⟨q.ty, ← paramRole q, false⟩) :: Γ
    Γ := (q.name ++ "'old", ⟨q.ty, .readOnly, lendHandles && q.isMutable && q.ty.hasHandle⟩) :: Γ
  if let some t := fn.result then checkPositionTy Γ s!"result of {fn.name}" t
  let fc : FnCx := { prog := p, fn := fn }
  for c in fn.require do check fc Γ false c .boolean
  -- R51: `ensure` sees the parameters' final values, so a position of a list
  -- the body may lengthen or shorten is stale there (finding #405); the result
  -- is checked against its list on return, so it stays live
  let Γp := killPositions Γ (lengthChangedIn fn.body)
  let Γe := match fn.result with
    | some t => ("result", ⟨t, .readOnly, false⟩) :: Γp
    | none => Γp
  for c in fn.ensure do check fc Γe false c .boolean
  match ← checkBlock fc Γ fn.body with
  | some Γ' =>
      if fn.result.isSome then fail s!"{fn.name} may end without return"
      else mutablesLive fn Γ'
  | none => pure ()

/-! ## Release functions (R-15-WITH-7, R-15-WITH-8; README, "Release functions" D6) -/


/-- The environment a release function's body starts in, the parameters pushed in front of `Γ` in
the order `bindRelease` declares them: a parameter whose type carries a handle is an owner (the
function consumes it, R-15-WITH-8), any other is read-only. -/
def releaseEnv (Γ : Env) : List Param → Env
  | [] => Γ
  | q :: qs => releaseEnv ((q.name, ⟨q.ty, if q.ty.hasHandle then .withOwner else .readOnly, false⟩) :: Γ) qs

/-- A declared `release` function (R-15-WITH-7, R-15-WITH-8; mirrors `check/rule_releasable.go`): no
result, `require`, `ensure` or loan; distinct parameter names, none `result`; parameter types
with no position and no function value (a release frame binds its arguments as they are, so a
position would name a list of another frame; a function type is already excluded by `relTyOk` in a
program with a release function, the test states it), whose records are released by their own
`release` (`relTyOk`); and a body that
releases (or moves into a release) every consumed parameter exactly once on every path — a second
release is a release of a dead owner (`E_RELEASABLE_MOVED`), and a consumed parameter live where the
body falls through is a leak (`E_RELEASABLE_LEAK`). -/
def checkReleaseFn (p : Program) (fn : Fn) : C Unit := do
  let names := fn.params.map (·.name)
  if names.eraseDups.length != names.length then fail s!"{fn.name}: duplicate parameter"
  if fn.params.any (·.name == "result") then fail s!"{fn.name}: `result` is reserved"
  unless fn.result.isNone && fn.require.isEmpty && fn.ensure.isEmpty do
    fail s!"{fn.name}: a `release` function has no result, `require` or `ensure`"
  unless fn.params.all (fun q => !q.isMutable && !q.ty.hasPosition && !q.ty.hasFn && relTyOk p q.ty) do
    fail s!"{fn.name}: a `release` parameter is not lent, holds no position or function value, and its records release themselves"
  match ← checkBlock { prog := p, fn := fn } (releaseEnv [] fn.params) fn.body with
  | some Γ' =>
      unless fn.params.all (fun q => !q.ty.hasHandle || (Γ'.lookup q.name).any (·.dead)) do
        fail s!"E_RELEASABLE_LEAK: {fn.name} ends owning a member (R-15-WITH-8)"
  | none => pure ()

def checkGateway (gw : Gateway) : C Unit := do
  if gw.result.hasPosition || gw.params.any (·.hasPosition) then
    fail s!"gateway {gw.name}: positions do not cross a gateway (R51)"
  -- a function value names a function of the program (closure conversion, rationale 27 §4;
  -- R-11-FNARG-2: no untyped code address), so a foreign answer cannot be one (#450)
  if gw.result.hasFn then
    fail s!"gateway {gw.name}: a function value does not cross a gateway"
  for t in gw.params do
    match t with
    | .handle _ => pure ()
    | t => noHandle t s!"parameter of gateway {gw.name}"
  match gw.result with
  | .handle _ => pure ()
  | t => noHandle t s!"result of gateway {gw.name}"

/-- A function: a declared `release` function by `checkReleaseFn`, any other by `checkFn`; either
way the records in its result type and in the types of its lent parameters release themselves
(`relTyOk`: a returned value that a release panic abandons, and a lent value a panicking callee
unwinds, are released by their units, R-15-WITH-20, R-15-WITH-14). -/
def checkFnAny (p : Program) (fn : Fn) : C Unit := do
  -- an external function (proof mode, finding #910) is a signature and contract, not core code
  unless !fn.external do
    fail s!"{fn.name}: an external function is a proof-mode term, not a core function"
  unless fn.result.all (relTyOk p) do
    fail s!"{fn.name}: a record in the result type does not release itself by its declared `release`"
  -- a lent handle-carrying `mutable` parameter is released by its units when the callee panics
  -- (`releaseUnwind`, R-15-WITH-14), so its records release themselves too (#811)
  unless fn.params.all (fun q => !(q.isMutable && q.ty.hasHandle) || relTyOk p q.ty) do
    fail s!"{fn.name}: a record in a lent parameter's type does not release itself by its declared `release`"
  if fn.releases.isSome then checkReleaseFn p fn else checkFn p fn

/-- A program is accepted when every function and gateway passes and `main`
exists, returns no handle (one would outlive every owner) and is not a `release` function (only a
release invokes one, R-15-WITH-18). -/
def checkProgram (p : Program) : C Unit := do
  let fnames := p.fns.map (·.name)
  if fnames.eraseDups.length != fnames.length then fail "duplicate function name"
  let gnames := p.gateways.map (·.name)
  if gnames.eraseDups.length != gnames.length then fail "duplicate gateway name"
  for gw in p.gateways do checkGateway gw
  let main ← findFnC p p.main
  if let some t := main.result then noHandle t "result of main"
  for fn in p.fns do
    match checkFnAny p fn with
    | .ok () => pure ()
    | .error m => fail s!"{fn.name}: {m}"
  if main.releases.isSome then fail "main is a `release` function"

/-- `checkProgram`, then the closure of the effect table (`summariesClosed`), with a reason. -/
def checkAll (p : Program) : C Unit := do
  checkProgram p
  unless summariesClosed p do
    fail "the effect table is not closed under the call graph (`summariesClosed`)"

def accepts (p : Program) : Bool :=
  match checkProgram p with
  | .ok () => summariesClosed p
  | .error _ => false

end Core
