/-
Featherweight Brava — the core: types, values, panic classes and syntax.

Source: docs/rationale/27_featherweight_brava.md §3 (values and types),
§4 (core constructs), §5 (panics and proof). The spec in docs/spec/ is
normative; comments cite the rule IDs each definition follows.

This file has no semantics yet: evaluation (§5) and the checking rules
(§6) come in later files and are written over these definitions.
After monomorphisation every core type is concrete (§2, §3), so the core
has no type parameters, contracts, overloading or packages.
-/
import Featherweight.Ieee

namespace Core

/-- The record name the translation of a `for` over a collection gives the `panic` of its unreachable
arm (the iterator ended before its count): that statement signals the resource panic
`AllocationFailure` (the collection could not supply the element), which every call may raise
(R-15-CAT-4), not a user payload, so the function carries no effect of its own for it
(rationale 27 §8, "Effects of the lowered `for`"). -/
def endedNm : String := "'ended"

/-! ## Panic classes (spec §15.6, R-15-CAT-6) -/

/-- What a program may do about a panic (R-15-CAT-6). -/
inductive PanicClass where
  /-- A defect in the program's reasoning. Proven absent in an accepted
  program (R-00-VERIFY-4); theorem T7 is that this proof is sound. -/
  | logic
  /-- The environment could not supply a resource; catchable by `try`. -/
  | resource
  /-- The program cannot go on (R-15-CAT-6): a failure inside foreign code (R-15-CAT-7) or a task
  that outlives its kill (R-15-CAT-9). Uncatchable; no unwind is performed. -/
  | fatal
  /-- A user payload raised by an explicit `panic` (§15.1): in no catalogue
  class, catchable like a resource panic. -/
  | user
  deriving Repr, DecidableEq, Inhabited

/-- The runtime-induced panic catalogue (R-15-CAT-1, R-15-CAT-2), restricted
to what one sequential task can raise; concurrency groups (`ChannelClosed`,
`TaskCancelled`) and panic-sink groups belong to later layers. -/
inductive Catalogue where
  | rangeOverflow
  | divisionByZero
  | indexOutOfRange
  | emptyCollection
  | stepZero
  | assertError
  | allocationFailure
  | stackExhausted
  | duplicateKey
  | foreignFault
  deriving Repr, DecidableEq, Inhabited

def Catalogue.cls : Catalogue → PanicClass
  | .rangeOverflow | .divisionByZero | .indexOutOfRange
  | .emptyCollection | .stepZero | .assertError => .logic
  | .allocationFailure | .stackExhausted | .duplicateKey => .resource
  | .foreignFault => .fatal

/-- The group's name as the spec spells it. -/
def Catalogue.name : Catalogue → String
  | .rangeOverflow => "RangeOverflow"
  | .divisionByZero => "DivisionByZero"
  | .indexOutOfRange => "IndexOutOfRange"
  | .emptyCollection => "EmptyCollection"
  | .stepZero => "StepZero"
  | .assertError => "AssertError"
  | .allocationFailure => "AllocationFailure"
  | .stackExhausted => "StackExhausted"
  | .duplicateKey => "DuplicateKey"
  | .foreignFault => "ForeignFault"

/-- The panic clause of a function type (R-11-FNTYPE-1): `panics any` (`any`), or the listed
members, catalogue groups and user payloads named by their record type (`panics A | B`); none
listed is `panics none`. The resource panics every call may raise, `StackExhausted` and
`AllocationFailure`, need not be listed (R-11-FNTYPE-2, R-15-CAT-4). -/
structure FnPanics where
  any : Bool := false
  groups : List Catalogue := []
  names : List String := []
  deriving Repr, Inhabited, DecidableEq

/-- The effects of a computation (R-15-TRY-1, R-00-PURITY-5): the resource groups and the user
payloads, by record name, it may raise, whether it may raise a user payload only `when others`
catches (`other`), and whether it may take an oracle step (`impure`: a gateway call or a release,
logged in the run's gateway log). Logic panics and fatal ones (`ForeignFault`) are never members: no `when`
catches them (R-15-CAT-6, R-15-CAT-7). -/
structure PanicSet where
  groups : List Catalogue := []
  names : List String := []
  other : Bool := false
  impure : Bool := false
  deriving Repr, Inhabited

/-- Each function's effects, by name (`Fx.lean`: `summaries`, `Program.fxTable`). -/
abbrev Summaries := List (String × PanicSet)

/-! ## Types (rationale 27 §3) -/

/-- Core types. Each admits exactly the values of `Val` described beside it. -/
inductive Ty where
  /-- A named integer range `type Name is lo..hi`; nominal: two ranges with
  equal bounds are different types (R-02-COUNT-8). `sup` lists its declared
  range ancestors, nearest first (`type Sub is Name a..b`, R-02-SUBTYPE-1): a
  value widens implicitly to each of them (R-02-SUBTYPE_ASSIGN-1). The empty
  name is an anonymous range (the type of a range value `1..n`), which carries
  no identity. Values are `Val.int`; the range is a check at binding
  (R-02-ARITH-4), not a kind of value. `except` lists the closed intervals
  excluded from `lo..hi` (R-02-EXCEPT-1: `CodePoint` excludes the surrogates,
  R-02-CODE-2; a `code` enumeration or a glyph subset with `except` likewise);
  a value in one fails the check like a value outside the bounds. -/
  | range (name : String) (lo hi : Int) (sup : List String) (except : List (Int × Int))
  /-- `Integral`, all integers: bound, never stored (ruling R2). -/
  | integral
  /-- A `delta` type: exact decimals with `places` decimal places; `lo`/`hi`
  are bounds in units of `10^-places`. Nominal like a range, with its declared
  ancestors `sup` (R-02-SUBTYPE_ASSIGN-5); the empty name is an exact
  intermediate. -/
  | decimal (name : String) (places : Nat) (lo hi : Int) (sup : List String)
  /-- A `digits N a..b` type (R-02-FLOAT-1, R-02-FLOAT-RANGE): IEEE binary32
  for `N` 1..6 and binary64 for 7..15 (`Fmt.ofDigits`); finite, not NaN, never
  `-0.0`, and between `lo` and `hi`. Values of both formats are stored as
  binary64 bits (`Val.flt`), so the bounds are binary64 bit patterns, compared
  in the IEEE order (`fltKey`, `Ieee`); a translation writes the declared
  bounds rounded inward to the type's format when they are not representable,
  so that the check is exactly the declared range. Like a range, the bounds
  are a check at binding (R-02-FLOAT-INF, R-02-ARITH-4), and the type is
  nominal, with its declared ancestors `sup` (R-02-SUBTYPE_ASSIGN-5); the
  empty name is an intermediate of the format. -/
  | float (name : String) (digits : Nat) (lo hi : UInt64) (sup : List String)
  | boolean
  /-- An enumeration: its literals in declaration order (`'ordinal`). -/
  | enum (name : String) (literals : List String)
  /-- A group or class: named fields. Classes differ only in visibility, which
  the core lacks. -/
  | record (name : String) (fields : List (String × Ty))
  /-- A union of disjoint members, each a tag with a payload type. -/
  | union (name : String) (members : List (String × Ty))
  /-- `@T`: `NONE` or present. -/
  | opt (elem : Ty)
  | list (elem : Ty)
  /-- `Set(T)`: iterates in ascending order (ruling R5). -/
  | set (elem : Ty)
  /-- `Map(K, V)`: iterates in ascending key order (ruling R5). -/
  | map (key value : Ty)
  /-- `function(T…) return R`, with its effects (R-11-FNTYPE-1): whether its values may be
  impure, and its panic clause. A value of it is a closure of a function of the program whose
  inferred purity and panic set fit the effects (checked where the closure is created,
  R-11-FNTYPE-2); a call through it raises only what the type declares (R-11-FNTYPE-3). -/
  | fn (params : List Ty) (result : Ty) (impure : Bool) (panics : FnPanics)
  | iter (elem : Ty)
  /-- A `Releasable` handle type: an opaque token with an owner. -/
  | handle (name : String)
  /-- `Position(xs)` (ruling R51): the valid positions `1..count(xs)` of the
  list bound to the local or parameter `xs` in the same frame. Values are
  `Val.int`. It is kept in the core, not erased, so that `Eval` checks every
  position against its list when it is bound — T1 then covers the
  staleness rule — and `Proof` discharges a subscript by its type. -/
  | position (list : String)
  /-- Proof mode only (finding #910): a type the core does not model — a class with identity, a
  channel, a function value's environment, a type parameter (`generic`), … — as bravac's proof
  translation writes it (`core/proof.go`). `checked`: binding one of its values involves a logic
  check somewhere inside (it holds a bounded scalar). No value has it: `Check` rejects it and the
  interpreter is stuck on it, so T1–T7 never meet it; the proof layer knows a value of it by its
  type only (`AVal.ofTy`). -/
  | opaque (name : String) (checked : Bool) (generic : Bool)
  /-- Proof mode only (finding #2780): a subset of an enumeration (`type Weekday is Monday..Friday`,
  R-02-SUBSET-2), as bravac's proof translation writes it: the parent enumeration's `literals` and
  the first and last position (`window`) its values may have. Binding a value to it is a range check
  (`Ty.checked`): a literal inside the window binds, one outside it is reported (`bindTo`). Like
  `opaque`, no value has it (`HasTy` has no case for it): `Check` rejects it and the interpreter is
  stuck on it, so T1–T7 never meet it. On the wire it is the enumeration with a `window`
  (`Program.ofJsonString`). -/
  | enumSub (name : String) (literals : List String) (window : Nat × Nat)
  /-- A nominal reference to the member `name` of a recursive group of records and unions
  (finding #897): `group` lists the group's members, each with its definition, in which a
  reference to a member of the same group is written `named m []` (an open reference) and a
  reference to another recursive group is closed (`named m g` with its own `g`). Unfolding
  (`Ty.unfold`) closes the definition's open references with the group, so the closed reference
  to a member is the same term wherever it is reached (equality stays structural). The core
  admits a group whose every member is a record or a union (guarded: a reference is beneath a
  field, so every value is a finite tree, and binding recurses on the value, `conform`). -/
  | named (name : String) (group : List (String × Ty))
  deriving Repr, Inhabited

/- Structural equality of types. Written out (rather than derived) so that
it is lawful (`LawfulBEq`): the proofs compare types with `==`. -/
mutual
def Ty.beq : Ty → Ty → Bool
  | .range n a b s x, .range m c d t y => n == m && a == c && b == d && s == t && x == y
  | .integral, .integral => true
  | .decimal n p a b s, .decimal m q c d t => n == m && p == q && a == c && b == d && s == t
  | .float n d a b s, .float m e c f t => n == m && d == e && a == c && b == f && s == t
  | .boolean, .boolean => true
  | .enum n ls, .enum m ks => n == m && ls == ks
  | .record n fs, .record m gs => n == m && Ty.beqFields fs gs
  | .union n fs, .union m gs => n == m && Ty.beqFields fs gs
  | .opt a, .opt b => Ty.beq a b
  | .list a, .list b => Ty.beq a b
  | .set a, .set b => Ty.beq a b
  | .map a b, .map c d => Ty.beq a c && Ty.beq b d
  | .fn ps r i c, .fn qs s j d => Ty.beqList ps qs && Ty.beq r s && i == j && c == d
  | .iter a, .iter b => Ty.beq a b
  | .handle n, .handle m => n == m
  | .position x, .position y => x == y
  | .opaque n c g, .opaque m d h => n == m && c == d && g == h
  | .enumSub n ls w, .enumSub m ks v => n == m && ls == ks && w == v
  | .named n g, .named m h => n == m && Ty.beqFields g h
  | _, _ => false
def Ty.beqFields : List (String × Ty) → List (String × Ty) → Bool
  | [], [] => true
  | (f, a) :: fs, (g, b) :: gs => f == g && Ty.beq a b && Ty.beqFields fs gs
  | _, _ => false
def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false
end

instance : BEq Ty := ⟨Ty.beq⟩

/-- `n` lies in one of the excluded intervals of a range (R-02-EXCEPT-1). -/
def inExcept (ex : List (Int × Int)) (n : Int) : Bool := ex.any fun p => decide (p.1 ≤ n ∧ n ≤ p.2)

mutual
theorem Ty.eq_of_beq : ∀ {a b : Ty}, Ty.beq a b = true → a = b
  | .record n fs, b, h | .union n fs, b, h | .named n fs, b, h => by
      cases b <;> simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      all_goals rw [h.1, Ty.eq_of_beqFields h.2]
  | .opt a, b, h | .list a, b, h | .set a, b, h | .iter a, b, h => by
      cases b <;> simp only [Ty.beq, Bool.false_eq_true] at h
      all_goals rw [Ty.eq_of_beq h]
  | .map a c, b, h => by
      cases b <;> simp only [Ty.beq, Bool.and_eq_true, Bool.false_eq_true] at h
      rw [Ty.eq_of_beq h.1, Ty.eq_of_beq h.2]
  | .fn ps r i c, b, h => by
      cases b <;> simp only [Ty.beq, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
      rw [Ty.eq_of_beqList h.1.1.1, Ty.eq_of_beq h.1.1.2, h.1.2, h.2]
  | .range .., b, h | .integral, b, h | .decimal .., b, h | .float .., b, h | .boolean, b, h
  | .enum .., b, h | .handle _, b, h | .position _, b, h | .opaque .., b, h | .enumSub .., b, h => by
      cases b <;> simp_all [Ty.beq, and_assoc]
theorem Ty.eq_of_beqFields : ∀ {fs gs : List (String × Ty)}, Ty.beqFields fs gs = true → fs = gs
  | [], [], _ => rfl
  | (f, a) :: fs, (g, b) :: gs, h => by
      simp only [Ty.beqFields, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Ty.eq_of_beq h.1.2, Ty.eq_of_beqFields h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqFields] at h
theorem Ty.eq_of_beqList : ∀ {ps qs : List Ty}, Ty.beqList ps qs = true → ps = qs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [Ty.beqList, Bool.and_eq_true] at h
      rw [Ty.eq_of_beq h.1, Ty.eq_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqList] at h
end

mutual
theorem Ty.beq_refl : ∀ a : Ty, Ty.beq a a = true
  | .record _ fs | .union _ fs | .named _ fs => by simp [Ty.beq, Ty.beqFields_refl fs]
  | .opt a | .list a | .set a | .iter a => by simp [Ty.beq, Ty.beq_refl a]
  | .map a c => by simp [Ty.beq, Ty.beq_refl a, Ty.beq_refl c]
  | .fn ps r _ _ => by simp [Ty.beq, Ty.beqList_refl ps, Ty.beq_refl r]
  | .range .. | .integral | .decimal .. | .float .. | .boolean
  | .enum .. | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.beq]
theorem Ty.beqFields_refl : ∀ fs : List (String × Ty), Ty.beqFields fs fs = true
  | [] => rfl
  | (_, a) :: fs => by simp [Ty.beqFields, Ty.beq_refl a, Ty.beqFields_refl fs]
theorem Ty.beqList_refl : ∀ ps : List Ty, Ty.beqList ps ps = true
  | [] => rfl
  | a :: ps => by simp [Ty.beqList, Ty.beq_refl a, Ty.beqList_refl ps]
end

instance : LawfulBEq Ty where
  eq_of_beq := Ty.eq_of_beq
  rfl := Ty.beq_refl _

mutual
/-- Close the open references `named m []` of a recursive group's definition with the group `g`
(#897); a closed reference, to this or another group, is left as it is. -/
def Ty.closeRefs (g : List (String × Ty)) : Ty → Ty
  | .named n [] => .named n g
  | .record n fs => .record n (Ty.closeFields g fs)
  | .union n fs => .union n (Ty.closeFields g fs)
  | .opt t => .opt (t.closeRefs g)
  | .list t => .list (t.closeRefs g)
  | .set t => .set (t.closeRefs g)
  | .iter t => .iter (t.closeRefs g)
  | .map k v => .map (k.closeRefs g) (v.closeRefs g)
  -- a function type's parameters and result mention the group too (a record field `thunk:
  -- function() return Parser(Match)` of the recursive `Parser(Match)`)
  | .fn ps r i c => .fn (Ty.closeTys g ps) (r.closeRefs g) i c
  | t => t
def Ty.closeTys (g : List (String × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => t.closeRefs g :: Ty.closeTys g ts
def Ty.closeFields (g : List (String × Ty)) : List (String × Ty) → List (String × Ty)
  | [] => []
  | (f, t) :: fs => (f, t.closeRefs g) :: Ty.closeFields g fs
end

/-- The definition a reference to a recursive group's member stands for, closed (#897). -/
def Ty.unfold : Ty → Option Ty
  | .named n g => (g.lookup n).map (Ty.closeRefs g)
  | _ => none

mutual
/-- Is a type `Releasable` in the core's sense: does a value of it contain a handle? A handle, or
a record (a translated `Releasable` class), union, optional or collection with a handle inside
(R-15-WITH-10: a collection of `Releasable` elements is `Releasable`). -/
def Ty.hasHandle : Ty → Bool
  | .handle _ => true
  | .record _ fts => fieldsHaveHandle fts
  | .union _ mems => fieldsHaveHandle mems
  -- a recursive group (#897): a handle in any member's definition (an open reference adds none)
  | .named _ g => fieldsHaveHandle g
  | .opt t | .list t | .set t | .iter t => t.hasHandle
  | .map k v => k.hasHandle || v.hasHandle
  | _ => false

def fieldsHaveHandle : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => t.hasHandle || fieldsHaveHandle fs
end


/-! ## Values (rationale 27 §3)

Every core value is immutable and contains no location that can change.
There is no pointer, address or mutable cell; `@T` is an optional value. -/

/-- Handle identities, allocated by gateway steps and tracked by the owner table. -/
abbrev HandleId := Nat

inductive Val where
  /-- An exact mathematical integer. -/
  | int (n : Int)
  /-- An exact decimal `units × 10^-places` (`delta` types). -/
  | dec (units : Int) (places : Nat)
  /-- An IEEE float of format `fmt`, stored as the bits of its binary64 value
  (a binary32 value is exactly a binary64 value) so equality is structural.
  The format selects the rounding of every operation on it (R-02-FLOAT-1,
  R-02-FLOAT-STRICT). Invariant (established at binding): finite, not NaN,
  not `-0.0`; a `single` value lies on the binary32 grid. -/
  | flt (fmt : Fmt) (bits : UInt64)
  | bool (b : Bool)
  /-- An enumeration literal: its enumeration and declaration position. -/
  | lit (enum : String) (ordinal : Nat)
  /-- A group or class value. -/
  | record (name : String) (fields : List (String × Val))
  /-- A union member: one tag, fixed at injection, plus payload. -/
  | tagged (tag : String) (payload : Val)
  | none
  | some (v : Val)
  /-- A finite sequence, in insertion order. -/
  | list (elems : List Val)
  /-- Invariant: strictly ascending (ruling R5). -/
  | set (elems : List Val)
  /-- Invariant: strictly ascending by key (ruling R5). -/
  | map (entries : List (Val × Val))
  /-- A function value: a top-level function plus the record of the values it
  captured (closure conversion, §4 "Nested functions", R-11-NEST-2). -/
  | closure (fn : String) (env : Val)
  /-- An iterator: source description plus position; advanced by loan
  (spec §6.4.1). -/
  | iter (source : Val) (pos : Nat)
  /-- A `Releasable` token: the only value with an owner. -/
  | handle (id : HandleId)
  deriving Repr, Inhabited

/- Structural equality of values, lawful like `Ty.beq`. -/
mutual
def Val.beq : Val → Val → Bool
  | .int a, .int b => a == b
  | .dec a p, .dec b q => a == b && p == q
  | .flt f a, .flt g b => f == g && a == b
  | .bool a, .bool b => a == b
  | .lit e a, .lit f b => e == f && a == b
  | .record n fs, .record m gs => n == m && Val.beqFields fs gs
  | .tagged t p, .tagged u q => t == u && Val.beq p q
  | .none, .none => true
  | .some a, .some b => Val.beq a b
  | .list as, .list bs => Val.beqList as bs
  | .set as, .set bs => Val.beqList as bs
  | .map es, .map fs => Val.beqPairs es fs
  | .closure f a, .closure g b => f == g && Val.beq a b
  | .iter a i, .iter b j => Val.beq a b && i == j
  | .handle a, .handle b => a == b
  | _, _ => false
def Val.beqFields : List (String × Val) → List (String × Val) → Bool
  | [], [] => true
  | (f, a) :: fs, (g, b) :: gs => f == g && Val.beq a b && Val.beqFields fs gs
  | _, _ => false
def Val.beqList : List Val → List Val → Bool
  | [], [] => true
  | a :: as, b :: bs => Val.beq a b && Val.beqList as bs
  | _, _ => false
def Val.beqPairs : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (a, b) :: es, (c, d) :: fs => Val.beq a c && Val.beq b d && Val.beqPairs es fs
  | _, _ => false
end

instance : BEq Val := ⟨Val.beq⟩

mutual
theorem Val.eq_of_beq : ∀ {a b : Val}, Val.beq a b = true → a = b
  | .record n fs, b, h => by
      cases b <;> simp only [Val.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      rw [h.1, Val.eq_of_beqFields h.2]
  | .tagged t p, b, h | .closure t p, b, h => by
      cases b <;> simp only [Val.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      all_goals rw [h.1, Val.eq_of_beq h.2]
  | .some a, b, h => by
      cases b <;> simp only [Val.beq, Bool.false_eq_true] at h
      rw [Val.eq_of_beq h]
  | .list as, b, h | .set as, b, h => by
      cases b <;> simp only [Val.beq, Bool.false_eq_true] at h
      all_goals rw [Val.eq_of_beqList h]
  | .map es, b, h => by
      cases b <;> simp only [Val.beq, Bool.false_eq_true] at h
      rw [Val.eq_of_beqPairs h]
  | .iter a i, b, h => by
      cases b <;> simp only [Val.beq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
      rw [Val.eq_of_beq h.1, h.2]
  | .int _, b, h | .dec .., b, h | .flt .., b, h | .bool _, b, h | .lit .., b, h
  | .none, b, h | .handle _, b, h => by
      cases b <;> simp_all [Val.beq]
theorem Val.eq_of_beqFields : ∀ {fs gs : List (String × Val)}, Val.beqFields fs gs = true → fs = gs
  | [], [], _ => rfl
  | (f, a) :: fs, (g, b) :: gs, h => by
      simp only [Val.beqFields, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Val.eq_of_beq h.1.2, Val.eq_of_beqFields h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqFields] at h
theorem Val.eq_of_beqList : ∀ {as bs : List Val}, Val.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [Val.beqList, Bool.and_eq_true] at h
      rw [Val.eq_of_beq h.1, Val.eq_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqList] at h
theorem Val.eq_of_beqPairs : ∀ {es fs : List (Val × Val)}, Val.beqPairs es fs = true → es = fs
  | [], [], _ => rfl
  | (a, b) :: es, (c, d) :: fs, h => by
      simp only [Val.beqPairs, Bool.and_eq_true] at h
      rw [Val.eq_of_beq h.1.1, Val.eq_of_beq h.1.2, Val.eq_of_beqPairs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Val.beqPairs] at h
end

mutual
theorem Val.beq_refl : ∀ a : Val, Val.beq a a = true
  | .record _ fs => by simp [Val.beq, Val.beqFields_refl fs]
  | .tagged _ p | .closure _ p => by simp [Val.beq, Val.beq_refl p]
  | .some a => by simp [Val.beq, Val.beq_refl a]
  | .list as | .set as => by simp [Val.beq, Val.beqList_refl as]
  | .map es => by simp [Val.beq, Val.beqPairs_refl es]
  | .iter a _ => by simp [Val.beq, Val.beq_refl a]
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none | .handle _ => by simp [Val.beq]
theorem Val.beqFields_refl : ∀ fs : List (String × Val), Val.beqFields fs fs = true
  | [] => by simp [Val.beqFields]
  | (_, a) :: fs => by simp [Val.beqFields, Val.beq_refl a, Val.beqFields_refl fs]
theorem Val.beqList_refl : ∀ as : List Val, Val.beqList as as = true
  | [] => by simp [Val.beqList]
  | a :: as => by simp [Val.beqList, Val.beq_refl a, Val.beqList_refl as]
theorem Val.beqPairs_refl : ∀ es : List (Val × Val), Val.beqPairs es es = true
  | [] => by simp [Val.beqPairs]
  | (a, b) :: es => by simp [Val.beqPairs, Val.beq_refl a, Val.beq_refl b, Val.beqPairs_refl es]
end

instance : LawfulBEq Val where
  eq_of_beq := Val.eq_of_beq
  rfl := Val.beq_refl _


/-! ## Panics (spec §15.6, R-15-CAT-6) -/

/-- Coordinates recorded by the native panic site hook for an explicit raise. -/
structure PanicSite where
  source : String
  line : Nat
  boxed : Bool := false
  deriving Repr, Inhabited, BEq

/-- A panic in flight: a catalogue group or a user payload, with the panics that releases raised
while it unwound (R-15-WITH-14). -/
inductive Panic where
  | runtime (group : Catalogue)
  | user (payload : Val)
  /-- The primary panic with the site and the presence bit of its saved payload slot. -/
  | located (p : Panic) (site : PanicSite) (present : Bool)
  /-- `p`, with the panics that releases raised while it unwound, oldest first: they are
  suppressed and recorded in `PanicInfo.suppressed` (R-15-WITH-14, R-15-INFO-2). `p` is what
  propagates and is caught, and its class is the class. -/
  | suppressing (p : Panic) (suppressed : List Panic)
  deriving Repr, Inhabited

def Panic.cls : Panic → PanicClass
  | .runtime g => g.cls
  | .user _ => .user
  | .located p _ _ | .suppressing p _ => p.cls

def Panic.site : Panic → Option PanicSite
  | .located _ site _ => some site
  | .suppressing p _ => p.site
  | _ => none

/-- Add a site only to an event that did not already carry its origin. -/
def Panic.atSite (p : Panic) (site : Option PanicSite) (present : Bool) : Panic :=
  match site, p.site with
  | some loc, none => .located p loc present
  | _, _ => p

@[simp] theorem Panic.cls_atSite (p : Panic) (site : Option PanicSite) (present : Bool) :
    (p.atSite site present).cls = p.cls := by
  unfold Panic.atSite
  split <;> rfl

/-- A panic followed by the panics it suppresses, oldest first. -/
def Panic.chain : Panic → List Panic
  | .suppressing p ps => p :: ps
  | p => [p]

/-- `p` suppresses `q`, a panic a release raised while `p` unwinds (R-15-WITH-14): `p` still
propagates, and `q`, with what `q` suppressed, joins `p`'s suppressed panics. -/
def Panic.suppress : Panic → Panic → Panic
  | .suppressing p ps, q => .suppressing p (ps ++ q.chain)
  | p, q => .suppressing p q.chain

/-- Suppressing a panic keeps the class of the one that propagates. -/
theorem Panic.cls_suppress (p q : Panic) : (p.suppress q).cls = p.cls := by
  cases p <;> rfl

/-! ## Syntax (rationale 27 §4)

Six expression forms and eleven statement forms are the whole core.
Everything else in Brava is defined by translation into them. -/

/-- The rounding modes of `Math.Rounding` (R-02-CONV-8, R-17-MATH-9). `round`
has no default mode, so every rounding names one. `halfUp` sends ties away
from zero, `halfDown` toward zero, `halfEven` to the even neighbour. -/
inductive RoundMode where
  | halfEven | halfUp | halfDown | floor | ceiling | towardZero | awayFromZero
  deriving Repr, DecidableEq, Inhabited

/-- Primitive operations: exact arithmetic, comparison, Boolean logic, and list
(a string is one) and collection primitives. Each either yields a value or begins a panic from
the catalogue; nothing else can (§5). The list grows as the translation needs
it; every addition is a primitive, never a new expression form. -/
inductive Prim where
  -- arithmetic (R-02-ARITH-*); range checks happen at binding, not here
  | add | sub | mul | neg
  /-- Division whose result kind is the operands' kind: on integers
  `Math.quotient` (Euclidean, §17.4), on floats IEEE `/` (R-09-DIV-7). Both
  raise `DivisionByZero` on a zero divisor. Decimal `/` is `roundDiv`. -/
  | quot
  /-- `round(a / b, to = T, mode = m)` on two decimals (R-09-DIV-6,
  R-02-DELTA-3): the dividend has `dividendPlaces` places, the divisor
  `divisorPlaces`, and the exact quotient is rounded to `places` places (those
  of `T`) with the named mode. `DivisionByZero` on a zero divisor; `T`'s range
  is checked when the result is bound. The operand places are part of the
  primitive (the core is monomorphic) so that the proof layer can scale the
  operand intervals. -/
  | roundDiv (dividendPlaces divisorPlaces places : Nat) (mode : RoundMode)
  /-- `a ** n` for an exponent `n` known at compile time (R-00-REALPOW-1): on an
  integer the exact power; on a decimal of `p` places the exact power, of `p·n`
  places (rounding to a type is a named `round`, R-02-DELTA-3); on a float the
  exact real power rounded once to the format (`fltPow`, R-17-MATH-12). The
  exponent is part of the primitive, as the places are of `roundDiv`. -/
  | pow (n : Nat)
  /-- `x ** k` for a float base `x` and an `Integral` exponent `k` known only at run
  time (R-00-REALPOW-1, `Math.power` with an `Integral` exponent): the exact real power
  `x^k` rounded once to the format (`fltPow` for `k ≥ 0`, `fltPowNeg` for `k < 0`,
  R-17-MATH-12). Its domain, `x <> 0.0 or k > 0` (R-17-MATH-4), is an obligation of the
  proof layer (`aprim`). -/
  | powI
  /-- The conversion of a float to the format `to` (R-02-FLOAT-1): to the format it has, or to the
  wider binary64, the same value; to binary32, the value rounded once to nearest even
  (`fltConv`). A result outside the target type's range is a `RangeOverflow` where it is bound.
  The proof layer abstracts the result by `top` (`aprim`). -/
  | fconv (to : Fmt)
  /-- `round(x, mode)` of a decimal of `places` places to an `Integral` (R-17-MATH-8): the value
  `u / 10^places` rounded with the named mode, exactly. The places are part of the primitive, as
  of `roundDiv`; a decimal of other places is stuck. -/
  | decInt (places : Nat) (m : RoundMode)
  /-- `a ** k` for an integer base and an integer exponent `k` known only at run time
  (R-00-SEM_ARITH-1, R-00-REALPOW-1, finding #996): the exact power `a^k`. The exponent of
  an integer power is a natural number: a negative one raises `RangeOverflow`, a logic
  panic, so the proof layer proves it non-negative (`aprim`). -/
  | ipow
  /-- `x ** y` for a float base `x` and an exponent `y` of the base's type
  (R-00-REALPOW-1, `Math.power` with a real exponent): the exact real power `x^y`
  rounded once to the format (R-17-MATH-12). Its exact value is in general
  transcendental, so the evaluator computes it with the platform's `pow`/`powf`
  (`fltPowR`, the runtime's kernel `powKernel`, opaque), exact on the cases IEEE fixes
  (`x ** ±0.0 = 1.0`). Its domain, `x > 0.0 or (x >= 0.0 and y > 0.0)`
  (R-17-MATH-4), is an obligation of the proof layer (`aprim`); it is never a
  run-time check. -/
  | powR
  /-- `Math.remainder`: `DivisionByZero` on a zero divisor. -/
  | rem
  -- comparison (derived `==` and `<` are translated to generated functions)
  | eq | ne | lt | le
  -- Boolean logic
  | and | or | not
  -- lists (R-03-STRING-4: a string is a `List(CodePoint)`, concatenated like any list)
  | concat
  -- collections
  /-- `count(xs)` of a list, set or map. -/
  | count
  /-- `xs[i]`, 1-based (finding #106): `IndexOutOfRange` outside `1..count`. -/
  | index
  /-- `xs` with element `i` replaced (the translation of `xs[i] = x`). -/
  | update
  | append
  /-- `first` / `last` of a list (§17.1.1): `AssertError` on an empty one (their `require count(s) >= 1`, #778). -/
  | first | last
  /-- Set/Map insertion keeping the ascending invariant. -/
  | insert
  | contains
  /-- Map lookup: `@V`, `NONE` on a miss (#235). -/
  | get
  /-- The subscript `m[k]` of a map (R-07-COLL-3): the value at key `k`; `IndexOutOfRange` on a
  key the map does not hold (finding #878). -/
  | mapAt
  /-- `remove(xs, i)`: the list without element `i`; `IndexOutOfRange`
  outside `1..count`. -/
  | remove
  /-- The bounds of a slice `slice(xs, a..b)` of a list (R-17-LIST-13): `true` when
  `1 <= a`, `b <= count(xs)` and `a <= b + 1` (`a = b + 1` is the empty slice),
  `IndexOutOfRange` otherwise. The proof translation (`core/proof.go`) emits it for a slice's
  obligation; the slice's value is outside the core. -/
  | sliceCheck
  -- positions (ruling R51); the list operand comes first where one is needed
  /-- `first_position(xs)` / `last_position(xs)`: `@Position(xs)`. -/
  | firstPos | lastPos
  /-- `Position(xs)'try(n)`: `n` if it is in `1..count(xs)`, else `NONE`. -/
  | tryPos
  /-- `next(p)` (written `next(xs, p)` in the core): `@Position(xs)`. -/
  | nextPos
  /-- `previous(p)`: `@Position(xs)`. -/
  | prevPos
  /-- `midpoint(a, b)`: a position between two positions of one list. -/
  | midpoint
  -- iterators (R-10-LOOP-4, R-07-COLL-4); a `for` over a collection is a hidden iterator
  -- advanced by a loaned `next`, written as a core function over these
  /-- `iterator(xs)` of a list, set or map: an iterator at its first element. A set or
  map iterates in ascending order (R-07-COLL-4, its stored order); a map yields its entries
  (`entryVal`, R-17-MAP-9). -/
  | iterOf
  /-- The element an iterator is at, or `NONE` past the end. -/
  | iterNext
  /-- The iterator one element on. -/
  | iterAdvance
  /-- `some(e)`: the optional `@T` holding `e` (R-08-PROMOTE-1). The core states every
  promotion of a `T` value to `@T` explicitly; this is that promotion. -/
  | some
  /-- `to_string(x)` / an f-string interpolation of a decimal or a float (R-17-FORMAT-2, 3): the
  exact text (`fmtDec`, `fmtFlt`, `Text.lean`). -/
  | text
  /-- The text of a code point: the one-character list of code points (`fmtCp`). -/
  | textCp
  /-- A string literal (proof mode, findings #1283, #1520): the list of its code points, each a
  valid code point (`codePointLit`), as `bravac`'s proof translation writes a quoted literal of
  type `List(CodePoint)`. It is the literal itself, and tells the analysis what the old string
  abstraction knew: every element is a `CodePoint`, so joining the text with another code
  point keeps `CodePoint`'s excluded surrogates (R-02-CODE-2). `Check` does not type it, so
  it is a proof-mode term. -/
  | cpList
  /-- A computed `step` of a `for` loop is not zero (R-00-VERIFY-4 item 3, R-10-STEP-1): `true`
  on a non-zero integer, `StepZero` on zero. The proof translation (`core/proof.go`) emits it
  for the step's obligation; the loop itself is outside the core (finding #910). -/
  | stepCheck
  /-- `x.value_or(d)` (R-08-CHECK-4): the value `x` holds, or `d` when `x` is `NONE`. The proof
  translation emits it (finding #910); `Check` does not type it, so it is a proof-mode term. -/
  | valueOr
  deriving Repr, DecidableEq, Inhabited

/-- The element type of an iterator over a `Map(K, V)`: the Collections group `KeyValue(K, V)`
(R-17-MAP-9), which `for key, value in m` destructures. -/
def entryTy (k v : Ty) : Ty := .record "KeyValue" [("key", k), ("value", v)]

/-- A map entry as an element. -/
def entryVal (k v : Val) : Val := .record "KeyValue" [("key", k), ("value", v)]

/-- `CodePoint` (R-02-CODE-1 … R-02-CODE-3): the core knows a code point by its number, its
`'code`, so `CodePoint` is the range type `CodePoint 0..0x10FFFF except 0xD800..0xDFFF`
(R-02-CODE-2) and a code point the integer `c.toNat`. Names (`Tab as 0x9`) and glyphs (`"A"`)
are compile-time spellings of a number, which the translation resolves to that number like every
other constant (R-02-CODE-1, R-02-GLYPH-*); the member set is the core's, so binding a surrogate
raises `RangeOverflow` (R-02-CODE-3). A Lean `Char` is never a surrogate, so every code point of
a string is a value of this type. -/
def codePointTy : Ty := .range "CodePoint" 0 0x10FFFF [] [(0xD800, 0xDFFF)]

/-- `String` (R-03-STRING-1): the surface name of `List(CodePoint)`, not a type of its own
(R-03-STRING-4, finding #1283). -/
def stringTy : Ty := .list codePointTy

attribute [simp] stringTy

/-- A character of a string as a `CodePoint`. -/
def codePointVal (c : Char) : Val := .int c.toNat

/-- A string as the `List(CodePoint)` it is (R-03-STRING-1): its code points, in order. -/
def strElems (s : String) : List Val := s.toList.map codePointVal

/-- A string literal (R-03-STRING-4 item 2): the `List(CodePoint)` value it writes, the list of
its code points. The core has no value of a string's own (finding #1283); this is the spelling
of a literal, a function, not a constructor. -/
def Val.str (s : String) : Val := .list (strElems s)

@[simp] theorem strElems_length (s : String) : (strElems s).length = s.length := by
  simp [strElems, String.length_toList]

/-- The elements an iterator goes through (`iterNext`): an iterator holds the list of them. -/
def iterElems : Val → List Val
  | .list xs => xs
  | _ => []

/-- Core expressions compute a value or panic; they never change anything. -/
inductive Expr where
  -- form 1: literal and variable
  | val (v : Val)
  | var (x : String)
  -- form 2: primitive operation
  | prim (op : Prim) (args : List Expr)
  -- form 3: record construction and field read
  | record (name : String) (fields : List (String × Expr))
  | field (e : Expr) (name : String)
  -- form 4: injection into a union
  | inject (tag : String) (payload : Expr)
  -- form 5: call of a top-level function or of a function value
  | call (fn : String) (args : List Expr)
  /-- A call through a function value, naming the effects of the value's static type
  (R-11-FNTYPE-3): whether it may be impure, and its panic clause. -/
  | callValue (fn : Expr) (args : List Expr) (impure : Bool) (panics : FnPanics)
  -- form 6: gateway call, one opaque step (§7): a value of the declared type,
  -- a registered handle, or the end of the program with `ForeignFault`
  | gateway (name : String) (args : List Expr)
  /-- Proof mode only (finding #910): a surface construct the core does not model, as bravac's
  proof translation writes it (`core/proof.go`, `llvm_compiler/specs/prover.md`). Its operands
  `args` are analysed, so their obligations stay; its value is the declared range of `ty` when
  `typed` (R-00-VERIFY-5: a callee's declared result, a field read), else nothing; `ob` is its own
  logic-panic obligation when the interval domain can never discharge it; `conv` makes it the
  explicit conversion of its one operand to `ty`, a binding (R-02-CONV-2; `scale` multiplies a
  decimal's units by `10^scale`); `inlined` makes it a constant read: its one operand is the
  constant's initialiser, whose obligations belong where it is declared, and its value is what
  that gives within `ty`, else `ty`'s declared range; `constval` the compile-time value of a constant, known by `ty` only. `why` names the
  construct. `Check` rejects it and the interpreter is stuck on it (T1–T7 never meet it). -/
  | opaque (ty : Option Ty) (args : List Expr) (why : String) (typed : Bool) (ob : Option String)
      (conv : Bool) (scale : Int) (inlined : Bool) (constval : Bool)
  deriving Repr, Inhabited

/-- The construct name (`Expr.opaque`'s `why`) of the trusted-base power `x ** y` (R-17-MATH-15):
bounded by the proof layer from `Math.power`'s clause and the axioms of `MathAxioms`
(`Proof.libPowA`); pure like `**` (`PureSet.pureE`). -/
def libPowWhy : String := "libpow"

/-- The construct names (`Expr.opaque`'s `why`) of the operations on a circle, the point type of a
modular scale (R-02-MOD-3 to R-02-MOD-5, finding #2635): `modreduce` the exact value of `p + d`,
`n * S`, `p to S` reduced into the circle's residues (`Proof.reduceItv`), `modahead` and
`modnearest` the difference of two points (typed by the range of the difference), `modwithin` an
arc test. Each is as pure as its operands (`PureSet.pureE`); like every opaque term none is a core
term, so T1–T7 say nothing of them. -/
def modReduceWhy : String := "modreduce"
def modAheadWhy : String := "modahead"
def modNearestWhy : String := "modnearest"
def modWithinWhy : String := "modwithin"

/-- The operation on a circle `why` names (`modReduceWhy`, `modAheadWhy`, `modNearestWhy`,
`modWithinWhy`). -/
def isModularWhy (why : String) : Bool :=
  why == modReduceWhy || why == modAheadWhy || why == modNearestWhy || why == modWithinWhy

/-- An argument of a statement-level call: an ordinary value, or a loan of a
local (`mutable x`), copied in and copied back on normal return. -/
inductive Arg where
  | value (e : Expr)
  | loan (x : String)
  deriving Repr, Inhabited

/-- `case` patterns: a union member, the two states of `@T`, or an enumeration
literal. Each branch narrows the scrutinee (§6 rule 1). -/
inductive Pat where
  | tag (tag : String) (binder : String)
  | none
  | some (binder : String)
  | lit (enum : String) (ordinal : Nat)
  /-- Proof mode only (finding #910): an arm the core does not model; no binder. -/
  | other
  deriving Repr, Inhabited

/-- What a `when` arm of a `try` catches (§15.3 class rules): a named catalogue
group (resource class only, R-15-TRY-3), a user payload by record name, or
`others` — never a logic or fatal panic (R-15-TRY-4). -/
inductive Catch where
  | group (g : Catalogue)
  | payload (recordName : String)
  /-- Catch by nominal name and bind an optional, structurally checked view of the payload. -/
  | typedPayload (recordName : String) (fields : List (String × Ty))
  | others
  /-- Select the same arm and bind its checked panic metadata. -/
  | observed (arm : Catch)
  deriving Repr, Inhabited

def Catch.filter : Catch → Catch
  | .observed arm => arm.filter
  | arm => arm

@[simp] theorem Catch.filter_filter (c : Catch) : c.filter.filter = c.filter := by
  induction c <;> simp_all [Catch.filter]

def Catch.viewName : String := "'panicView"

def Catch.viewFields (arm : Catch) : List (String × Ty) :=
  let fields := [("source", Ty.list codePointTy), ("line", Ty.integral), ("present", Ty.boolean)]
  match arm.filter with
  | .group g => fields ++ [("payload", .record g.name [])]
  | .typedPayload name types => fields ++ [("payload", .opt (.record name types))]
  | _ => fields

def Catch.binderTy : Catch → Ty
  | .group g => .record g.name []
  | .payload name => .record name []
  | .typedPayload name fields => .opt (.record name fields)
  | .others => .record "" []
  | .observed arm => .opt (.record Catch.viewName arm.viewFields)

/-- Core statements: the only things that change a frame's bindings or
transfer control. -/
inductive Stmt where
  /-- 1. `x: T = e` — declare and bind, with range check. -/
  | decl (x : String) (ty : Ty) (e : Expr)
  /-- 2. `x = e` — rebind an existing local, with range check. -/
  | assign (x : String) (e : Expr)
  /-- 3. `call f(mutable x, …)` — loan: copy in, run, copy back on normal
  return; on panic nothing is copied back and `x` is unreadable until
  reassigned (R-00-MUTABLE-20). -/
  | loanCall (fn : String) (args : List Arg)
  /-- 4a. `if`. -/
  | cond (c : Expr) (thenBranch elseBranch : List Stmt)
  /-- 4b. `case`: exhaustive over a union, `@T` or enumeration (§6 rule 1). -/
  | case (scrutinee : Expr) (arms : List (Pat × List Stmt))
  /-- 5. `while c invariant … loop`, with `exit` and `next` as structured
  jumps. Each invariant is checked at the head of every iteration
  (R-10-INVARIANT-2); a violation is a logic panic (`AssertError`). The
  proof layer assumes the invariants at the head of the body and after the
  loop. -/
  | while (c : Expr) (invariants : List Expr) (body : List Stmt)
  | exit
  | next
  /-- 6. `return e` — check `ensure` (which sees `result` and the entry values
  of the parameters), release the frame's remaining handles, pop. -/
  | ret (e : Expr)
  /-- 7. `panic e` — begin unwinding with a user payload. `record` names the payload's static
  record type when `Check` knows it (R-15-TRY-3): evaluation checks the payload is a record of
  that name, a stuck state T1 proves unreachable, so a `when record` arm covers it. -/
  | panic (e : Expr) (record : Option String := none) (site : Option PanicSite := none)
  /-- 7b. `raise g` — begin unwinding with the catalogue group `g` (R-15-CAT-1): the panic the
  runtime raises where a Brava operation has a defined failure the core has no primitive for
  (`DuplicateKey` of a Map literal with a repeated key, `RangeOverflow` of a float narrowing past
  the range of the target format, finding #2038, #2044). A resource group is an effect of the
  function; a logic group is an obligation of the prover, as a `require` that fails is. -/
  | raise (g : Catalogue)
  /-- 8. `try … when … end try` — catch by the §15.3 class rules; the binder
  names the payload in the handler. -/
  | try (body : List Stmt) (handlers : List (Catch × String × List Stmt))
  /-- 9. `with h: T = e … end with` — own a handle for the block, release it
  on every exit unless moved. -/
  | with (h : String) (ty : Ty) (e : Expr) (body : List Stmt)
  /-- Consume a transit wrapper. The successful payload becomes the owner `x` for
  `success`; an error payload, if present, is bound read-only for `failure`. -/
  | withMatch (src x : String) (success : List Stmt) (error : Option String) (failure : List Stmt)
  /-- 10. `move` — core-only: transfer ownership from `src` to `dst`; `src`
  is dead afterwards. In Brava a move is passing a `with` binding to a
  constructor in transit (R-15-WITH-3) or returning a `with mutable`
  binding (R-15-WITH-4). -/
  | move (dst src : String)
  /-- 11. `release h` — core-only: consume a handle. -/
  | release (h : String)
  /-- 12. `mapRelease m k` — core-only: if the map owner `m` has an entry at key `k`, remove it
  and release the removed value (put over a present key, `remove`, `clear`, `merge`: a replaced or
  dropped value is released, R-15-WITH-8). An absent key leaves `m` unchanged. -/
  | mapRelease (m : String) (k : Expr)
  /-- 13. `mapTake x m k body` — core-only: remove the entry at key `k` of the map owner `m` and
  move its value to the owner `x : @V` for `body`, released on every exit unless moved, exactly as
  a `with` binding (`with t: @V = take(mutable m, k)`, R-15-WITH-30, R-17-MAP-10, #713). On an
  absent key `m` is unchanged and `x` is `NONE`, which releases nothing. -/
  | mapTake (x m : String) (k : Expr) (body : List Stmt)
  /-- 14. `mapPut m k x` — core-only: `put(m, k, x)` of a `Releasable` value into the map owner
  `m` (R-15-WITH-10, R-17-MAP-2): the owner `x` gives its value up (transit, R-15-WITH-3) and is
  dead afterwards; a value already at `k` is replaced and released (R-15-WITH-8), after the new
  entry is in place, so the map owns the new value even if that release panics (R-15-WITH-13). -/
  | mapPut (m : String) (k : Expr) (x : String)
  /-- 15. `mapMerge a b f` — core-only: `a = merge(a, b, resolve = f)` of maps whose values are
  `Releasable` (R-17-MAP-4, R-15-WITH-8): `b`'s entries are merged into the map owner `a` in
  ascending key order. A key only in `b` moves its value into `a`; a key in both gets
  `f(key, value_in_a, value_in_b)` (the two values borrowed for the call), `a` owns the result, and
  both inputs are then released (`a`'s first). Each entry leaves `b` as it is merged, so a panic
  leaves every unmerged value owned by `b` (released at its scope exit, R-15-WITH-14); `b` is dead
  after a normal end (consumed, R-15-WITH-3). -/
  | mapMerge (a b f : String)
  /-- 16. `mapClear m` — core-only: `m = clear(m)` of a map owner whose values are `Releasable`
  (R-15-WITH-28, R-15-WITH-8, #811): the map is emptied, and then every value it held is released in
  ascending key order, the first panic propagating once all are released (R-15-WITH-13). `m` stays
  a live owner of the empty map, so a lent parameter keeps its binding for the copy-back. -/
  | mapClear (m : String)
  /-- Proof mode only (finding #910): a statement the core does not model (a field assignment, a
  destructuring, a `for` the core has no loop for, …), as bravac's proof translation writes it.
  Its expressions are analysed, then every variable it assigns is forgotten (back to its declared
  range); the blocks it runs follow it as `opaqueBlock`s. `Check` rejects it and the interpreter
  is stuck on it. -/
  | opaque (exprs : List Expr) (assigns : List String) (why : String)
  /-- Proof mode only (finding #910): a block an `opaque` statement runs, analysed from the state
  after it, with what the block assigns forgotten, as a loop body is; its `next` and `exit` go to
  the enclosing loop, and the state after it is the state before it. -/
  | opaqueBlock (body : List Stmt)
  deriving Repr, Inhabited

/-! ## Programs -/

structure Param where
  name : String
  ty : Ty
  /-- A `mutable` parameter receives a loan. -/
  isMutable : Bool := false
  deriving Repr, Inhabited

/-- A top-level function. `require` and `assert` translate to
`if not … panic` (§4); `require` is kept apart because the proof layer treats
it as a precondition at each call site. -/
structure Fn where
  name : String
  params : List Param
  result : Option Ty
  require : List Expr := []
  ensure : List Expr := []
  body : List Stmt
  /-- `some r`: the function is the declared `release` of the record type `r` (R-15-WITH-7). Its
  parameters are the record's fields, in field order, so that each `Releasable` member is an owner
  binding of the body (rationale 27 §8; README, "Release functions", design D1). -/
  releases : Option String := none
  /-- Proof mode only (finding #910): the signature and contract of a function whose body is not
  proven here (another unit's, or a library operation's spec contract); calls use it, the proof
  layer does not prove it (`proveProgram`). -/
  external : Bool := false
  /-- Proof mode only: an external function its interface records as pure (`proof_pure`,
  R-12-MULTIFILE-9), in place of the body that would decide that (`pureStep`). -/
  isPure : Bool := false
  /-- Proof mode only (R-17-MATH-15): `some k` marks a function of the trusted base, a `Math`
  function whose result is the kernel `k` of `MathAxioms` (`"ln"`: `lnKernel`, …), as bravac's
  proof translation writes it for the functions R-17-MATH-15 lists. The proof layer reads it only
  at the margin of `Math.power` (`Proof.libPowA`, `MathAxioms.pow_margin`). -/
  libKernel : Option String := none
  deriving Repr, Inhabited

/-- A gateway or `is separate` slot as the core sees it: a signature and the
`ensure` the consumer may assume (§7, R-12-IMPL-7, R-11-ENSURE-6). -/
structure Gateway where
  name : String
  params : List Ty
  /-- The parameters' names, which the `ensure` of an `is external` binding reads (R-16-EXT-2);
  empty for a gateway whose `ensure` is empty. -/
  pnames : List String := []
  result : Ty
  ensure : List Expr := []
  deriving Repr, Inhabited

structure Program where
  fns : List Fn
  gateways : List Gateway := []
  /-- The entry function. -/
  main : String
  /-- The effects of each function, when given (`Program.fxTable`): absent, they are inferred
  (`summaries`). Either way `accepts` checks that they are closed under the call graph. -/
  fx : Option Summaries := none
  deriving Repr, Inhabited

/-! ## A first program -/

/-- `function add_one(x: Small) return Small is return x + 1`, with
`type Small is 0..100` and `require x < 100`. -/
def example1 : Program where
  fns := [
    { name := "add_one"
      params := [{ name := "x", ty := .range "Small" 0 100 [] [] }]
      result := some (.range "Small" 0 100 [] [])
      require := [.prim .lt [.var "x", .val (.int 100)]]
      body := [.ret (.prim .add [.var "x", .val (.int 1)])] }]
  main := "add_one"

end Core
