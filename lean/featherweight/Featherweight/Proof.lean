/-
Featherweight Brava — the proof layer: absence of logic panics (T7).

R-00-VERIFY-7 fixes the technique exactly — path-sensitive interval
analysis (abstract interpretation) from the assumptions of R-00-VERIFY-5 —
and says that once this reference core exists it, not the prose, defines
the analysis (ruling R37). This file is that definition for the core.

A program the checker (`Check`) has accepted is *proven* when every logic
panic site of R-00-VERIFY-4 is shown unreachable:

1. every binding to a range or bounded decimal type lies in the type's
   range — declaration, assignment, return, argument passing, loan copy-in
   and copy-back, and every field and element of a bound value;
2. every index lies in `1..count`, and `first`/`last` see a non-empty list;
3. every divisor is non-zero;
4. every callee `require` holds at the call site (for a function value,
   where it is created: see "Function values" below), every `ensure` at
   each normal return, every loop invariant on entry and after each
   iteration;
5. no approximate-real operation reaches NaN or ±∞ (R-02-FLOAT-NAN,
   R-02-FLOAT-INF, R-09-DIV-7) — see "Floats" below.

Floats (findings #445, #479, #480). A float is known by an interval of keys
(`AVal.flt fmt lo hi`: not NaN, `fltKey` in `lo..hi`, `fltKey` being the IEEE
order on the bits). A variable, parameter, call or gateway result starts at its
declared type's bounds, a literal at its own key. `+`, `-`, `*`, `/` compute
their result interval with the core's own IEEE arithmetic (`fltArith`): the
exact result over the operands' box lies between the exact results at its
corners and rounding is monotone (`IeeeSound`), so the rounded corners bound
the result; negation negates the keys. Comparisons `<`, `<=` narrow float
variables by key (`narrowKey`), sound because a comparison that holds, or one
that fails between two floats known not to be NaN, orders their keys. A
binding is proven when the interval is finite and inside the type's bounds
(obligation 1); a divisor when its keys exclude 0 (obligation 3, R-09-DIV-7).
What the analysis proves about floats it proves on the bits; Lean's `Float` is
used only to print values.

The float ceiling (R-02-FLOAT-CEILING, `E_FLOAT_CEILING`, `fceil`): a float
`+`, `-`, `*`, `/` must have a result interval strictly inside `-∞..+∞` of its
format. It is exact for the analysis's intervals, so in an accepted program no
float intermediate reaches ±∞ and none is NaN (R-02-FLOAT-NAN: operands
finite, divisors non-zero). T7 does not need it (an intermediate ±∞ is not a
panic in the core).

What the analysis may assume (R-00-VERIFY-5): declared ranges; path
conditions (`if`, `while`, `and`/`or` operands); the function's own
`require`; callees' declared result types and `ensure`; loop invariants;
and `MAX_LENGTH` for lengths. It is modular (R-00-VERIFY-6): a call is
analysed from the callee's signature and contract, never its body.

Booleans (finding #460). R-00-VERIFY-7's interval analysis covers every
scalar type, `Boolean` included: a Boolean's interval lies in `FALSE..TRUE`,
so it is a single known value (`AVal.bool`) or the whole range (`ofTy
.boolean`, `top`). A literal is known; a variable used as a path condition is
known on each branch, as is one compared with `==` / `<>` to a known Boolean;
`if flag` with `flag` known decides the branch.

Loops. At the head of a `while`, every variable the body assigns (or lends)
is reset to its declared range and then narrowed by the invariants. Both
are sound: every binding inside the loop is itself proven to stay in its
declared range, and the invariants are proven on entry and preserved. So
one pass over the body, from that head state, covers every iteration; no
fixpoint iteration or widening is needed, and the result is the same for
every compiler. The trip-count rule of R-10-INVARIANT-1 (`tripHead`): a
counted loop, the shape the translation of a range `for` emits, narrows its
head further, each additive accumulator to its entry range plus the trip
count times its increment (finding #451), and, with no other `exit`, narrows
where the loop is left by the least and greatest number of updates (#483).

Theorem T7, to be proved over this definition and `Eval`: if `checkProgram`
and `proveProgram` accept a program, no run of it ends in a logic panic.
Random testing checks it first (`Gen`).
-/
import Featherweight.Check
import Featherweight.PureSet
import Featherweight.MathAxioms

namespace Core.Proof

open Core

/-! ## Intervals over the integers, with infinite ends -/

/-- `none` is an infinite end: `lo = none` is −∞, `hi = none` is +∞. -/
structure Itv where
  lo : Option Int := none
  hi : Option Int := none
  deriving Repr, BEq, Inhabited

namespace Itv

def top : Itv := {}
def pt (n : Int) : Itv := ⟨some n, some n⟩
def range (lo hi : Int) : Itv := ⟨some lo, some hi⟩

/-- `MAX_LENGTH` (R-07-COLL-6): `2 ** 32`, the same on every target. -/
def maxLength : Int := 2 ^ 32
def len : Itv := range 0 maxLength

def isEmpty (i : Itv) : Bool :=
  match i.lo, i.hi with
  | some a, some b => b < a
  | _, _ => false

def join (a b : Itv) : Itv :=
  { lo := do pure (min (← a.lo) (← b.lo)), hi := do pure (max (← a.hi) (← b.hi)) }

def meet (a b : Itv) : Itv :=
  { lo := match a.lo, b.lo with
      | some x, some y => some (max x y) | some x, none => some x | none, y => y
    hi := match a.hi, b.hi with
      | some x, some y => some (min x y) | some x, none => some x | none, y => y }

def add (a b : Itv) : Itv :=
  { lo := do pure ((← a.lo) + (← b.lo)), hi := do pure ((← a.hi) + (← b.hi)) }

def neg (a : Itv) : Itv := { lo := a.hi.map (- ·), hi := a.lo.map (- ·) }
def sub (a b : Itv) : Itv := a.add b.neg

def mul (a b : Itv) : Itv :=
  match a.lo, a.hi, b.lo, b.hi with
  | some w, some x, some y, some z =>
      let ps := [w * y, w * z, x * y, x * z]
      range (ps.foldl min (w * y)) (ps.foldl max (w * y))
  | _, _, _, _ => top

/-- The least and the greatest `x ^ n` over `x ∈ l..h`: monotone on a non-negative
interval; otherwise bounded by the largest magnitude `m`, `x ^ n ∈ -m^n..m^n`, and
non-negative for an even `n` (R-00-REALPOW-1). -/
def powLo (n : Nat) (l h : Int) : Int :=
  if 0 ≤ l then l ^ n else if n % 2 = 0 then 0 else -(((max l.natAbs h.natAbs) ^ n : Nat) : Int)
def powHi (n : Nat) (l h : Int) : Int :=
  if 0 ≤ l then h ^ n else (((max l.natAbs h.natAbs) ^ n : Nat) : Int)

/-- `a ** n` for an exponent known exactly (`Prim.pow`). -/
def powN (n : Nat) (a : Itv) : Itv :=
  match a.lo, a.hi with
  | some l, some h => range (powLo n l h) (powHi n l h)
  | _, _ => top

/-- `a ⊆ b`. -/
def subset (a b : Itv) : Bool :=
  a.isEmpty ||
  ((match b.lo with | none => true | some y => match a.lo with | some x => y ≤ x | none => false) &&
   (match b.hi with | none => true | some y => match a.hi with | some x => x ≤ y | none => false))

def has (a : Itv) (n : Int) : Bool := !(a.meet (pt n)).isEmpty

/-- `a` misses every excluded interval of a range (R-02-EXCEPT-1): it is bounded and lies wholly
below or above each. -/
def missesAll (ex : List (Int × Int)) (a : Itv) : Bool :=
  ex.all fun p => match a.lo, a.hi with
    | some x, some y => decide (y < p.1) || decide (p.2 < x)
    | _, _ => false

/-- The largest magnitude, if finite. -/
def mag (a : Itv) : Option Nat := do pure (max (← a.lo).natAbs (← a.hi).natAbs)

/-- The least and the greatest Euclidean quotient `n / d` at the corners of
`n ∈ w..x`, `d ∈ y..z` (the divisor of one sign); as in `aprim .quot`. -/
def cornerMin (w x y z : Int) : Int := [w.ediv y, w.ediv z, x.ediv y, x.ediv z].foldl min (w.ediv y)
def cornerMax (w x y z : Int) : Int := [w.ediv y, w.ediv z, x.ediv y, x.ediv z].foldl max (w.ediv y)

/-- A rounded quotient `n / d` (any mode) over `n ∈ w..x`, `d ∈ y..z`, the
divisor of one sign. It lies between the floor and the ceiling of the exact
quotient; by a positive divisor the floor is `n / d` and the ceiling
`-((-n) / d)`, by a negative one the other way round. Each is monotone in each
operand, so its extremes are at the corners (`-n ∈ -x..-w`). -/
def roundDiv (w x y z : Int) : Itv :=
  if 0 < y then range (cornerMin w x y z) (-(cornerMin (-x) (-w) y z))
  else range (-(cornerMax (-x) (-w) y z)) (cornerMax w x y z)

/-- The powers `a^k` of an integer `a` in `b` and an exponent `k` in `m..M` (`0 ≤ m`;
finding #996): between `lo^m` and `hi^M` for a base at least 1; in `0..max 1 (hi^M)` for a
non-negative one; within `±max 1 (B^M)`, `B` the base's magnitude, otherwise. Unbounded for
an exponent with no upper bound or above 4096. -/
def ipow (b : Itv) (m : Int) (M : Option Int) : Itv :=
  match b.lo, b.hi, M with
  | some lo, some hi, some M =>
      if M ≤ 4096 then
        if 1 ≤ lo then range (lo ^ m.toNat) (hi ^ M.toNat)
        else if 0 ≤ lo then range 0 (max 1 (hi ^ M.toNat))
        else range (-(max 1 ((max lo.natAbs hi.natAbs) ^ M.toNat : Nat) : Int))
          (max 1 ((max lo.natAbs hi.natAbs) ^ M.toNat : Nat) : Int)
      else top
  | _, _, _ => top

def fmt (i : Itv) : String :=
  let l := match i.lo with | some x => toString x | none => "-∞"
  let h := match i.hi with | some x => toString x | none => "+∞"
  s!"{l}..{h}"

end Itv

/-! ## Abstract values -/

/-- What the analysis knows about a value. Integers and decimal units are
intervals; a collection has a length interval and an abstraction of its
elements (a map, of its keys and of its values); records, union members and
optionals are tracked field by field. -/
inductive AVal where
  /-- No value (an empty list's elements; an unreachable path). -/
  | bot
  | num (i : Itv)
  /-- A Boolean known to be exactly `b`: the interval `b..b` of the two-valued
  range `FALSE..TRUE` (finding #460). A Boolean that may be either is
  `ofTy .boolean` (the whole range) or `top`. -/
  | bool (b : Bool)
  /-- A list, set or string, or an iterator (by what it may yield; its length is meaningless). -/
  | coll (len : Itv) (elem : AVal)
  /-- A map: its keys and its values. Both are tracked, since binding a map
  checks both against their declared types (finding #404). `has` lists keys the map
  certainly holds (finding #878): literal keys of a map literal or of an `insert`, which
  prove a subscript `m[k]` (`mapAt`) at such a key. -/
  | dict (len : Itv) (key val : AVal) (has : List Val)
  | record (fields : List (String × AVal))
  | tagged (tag : String) (payload : AVal)
  /-- A union value whose member is one of the listed tags, with what is known of that
  member's payload (finding #894): values of different members joined at a branch, or any
  value of the union's type (`topOf`). A tag may be listed more than once. -/
  | tags (ms : List (String × AVal))
  /-- `NONE`, or present with `elem`. -/
  | opt (elem : AVal)
  /-- Present with `elem`, never `NONE`: a literal `some`, or an optional on a
  path where `x?` (the core's `x <> NONE`, R-08-CHECK-1, R-08-CHECK-3) held. -/
  | present (elem : AVal)
  /-- A float of format `fmt`, not NaN, whose key (`fltKey`, the IEEE order on the
  bits) lies in `lo..hi` (finding #480). Its exact value then lies between those of
  the keys `lo` and `hi`; `-0.0` and `+0.0` share the key 0. -/
  | flt (fmt : Fmt) (lo hi : Int)
  /-- An enumeration value known to be exactly the literal at position `ord` of
  enumeration `enum` (finding #971): a literal, or a variable on a path where it
  compared equal to one. Two known literals decide `==` and `<>`. -/
  | lit (enum : String) (ord : Nat)
  /-- An enumeration value known to be one of the literals at these positions of enumeration `enum`
  (finding #1329): the literals a variable of the enumeration keeps after comparing unequal to
  others. A single position is `lit`. -/
  | lits (enum : String) (ords : List Nat)
  /-- Some value of exactly this type, nothing more known. -/
  | ofTy (t : Ty)
  /-- Nothing known. -/
  | top
  deriving Repr, Inhabited

/-- The positions of `os`, then those of `ps` it lacks (finding #1357): the positions two joined
enumeration values may be at. A repeated join of the same literals changes nothing, so a loop's
state settles. -/
def ordsJoin (os ps : List Nat) : List Nat :=
  ps.foldl (fun acc x => if acc.contains x then acc else x :: acc) os

/-- Position `o` of an enumeration subset with literals `ls` and window `w` (`Ty.enumSub`, finding
#2780): one of the literals, and inside the window. -/
def subHas (ls : List String) (w : Nat × Nat) (o : Nat) : Bool :=
  decide (o < ls.length) && decide (w.1 ≤ o ∧ o ≤ w.2)

/-- The first of the positions `os` that is no position of the subset (finding #2780). -/
def subOut (ls : List String) (w : Nat × Nat) (os : List Nat) : Option Nat :=
  os.find? fun o => !subHas ls w o

/-- The keys two maps both certainly hold. -/
def keysMeet (a b : List Val) : List Val := a.filter (b.contains ·)

/-- One layer of an opaque recursive union. Keeping payloads by their declared types
leaves recursive children opaque. -/
def opaqueUnionMembers (t : Ty) : Option (List (String × AVal)) :=
  match t.unfold with
  | some (.union _ mems) => some (mems.map fun (tag, ty) => (tag, .ofTy ty))
  | _ => none

mutual
def AVal.join : AVal → AVal → AVal
  | .bot, b => b
  | a, .bot => a
  | .num a, .num b => .num (a.join b)
  | .coll la ea, .coll lb eb => .coll (la.join lb) (ea.join eb)
  | .dict la ka va ha, .dict lb kb vb hb => .dict (la.join lb) (ka.join kb) (va.join vb) (keysMeet ha hb)
  | .record fa, .record fb => match joinFields fa fb with
    | some fs => .record fs
    | none => .top
  | .tagged ta pa, .tagged tb pb => if ta == tb then .tagged ta (pa.join pb) else .tags [(ta, pa), (tb, pb)]
  -- union values of different members (finding #894): each listed
  | .tags ms, .tags ns => .tags (ms ++ ns)
  | .tags ms, .tagged t p => .tags (ms ++ [(t, p)])
  | .tagged t p, .tags ns => .tags ((t, p) :: ns)
  | .ofTy ty, .tagged t p => match opaqueUnionMembers ty with
    | some ms => .tags (ms ++ [(t, p)])
    | none => .top
  | .ofTy ty, .tags ns => match opaqueUnionMembers ty with
    | some ms => .tags (ms ++ ns)
    | none => .top
  | .tagged t p, .ofTy ty => match opaqueUnionMembers ty with
    | some ns => .tags ((t, p) :: ns)
    | none => .top
  | .tags ms, .ofTy ty => match opaqueUnionMembers ty with
    | some ns => .tags (ms ++ ns)
    | none => .top
  | .opt a, .opt b => .opt (a.join b)
  | .present a, .present b => .present (a.join b)
  | .present a, .opt b => .opt (a.join b)
  | .opt a, .present b => .opt (a.join b)
  | .ofTy a, .ofTy b => if a == b then .ofTy a else .top
  | .bool a, .bool b => if a == b then .bool a else .top
  -- enumeration values (finding #1357): the literals of either side (a value of the enumeration's
  -- own type joined with literals of it is of the type), so a value known to be one of them keeps
  -- its enumeration when it is later compared unequal. A subset of an enumeration (`Ty.enumSub`)
  -- joined with literals is nothing known (the last arm): no value has its type (`HasTy`), so
  -- `Conc` could not admit the literals. Go's `join` keeps the subset only for literals tagged with
  -- its own name, which the translation never writes (a literal carries its parent enumeration)
  | .lit e a, .lit f b => if e == f then (if a == b then .lit e a else .lits e (ordsJoin [a] [b])) else .top
  | .lits e os, .lit f b => if e == f then .lits e (ordsJoin os [b]) else .top
  | .lit e a, .lits f os => if e == f then .lits e (ordsJoin [a] os) else .top
  | .lits e os, .lits f ps => if e == f then .lits e (ordsJoin os ps) else .top
  | .ofTy (.enum e ls), .lit f o => if e == f && decide (o < ls.length) then .ofTy (.enum e ls) else .top
  | .lit f o, .ofTy (.enum e ls) => if e == f && decide (o < ls.length) then .ofTy (.enum e ls) else .top
  | .ofTy (.enum e ls), .lits f os =>
      if e == f && os.all (fun o => decide (o < ls.length)) then .ofTy (.enum e ls) else .top
  | .lits f os, .ofTy (.enum e ls) =>
      if e == f && os.all (fun o => decide (o < ls.length)) then .ofTy (.enum e ls) else .top
  | .flt f l h, .flt g l' h' => if f = g then .flt f (min l l') (max h h') else .top
  -- a whole number of no known bound joined with an interval is the interval with no
  -- bounds: the branches of a disjunctive clause stay an open number that the next clause
  -- narrows (finding #2260; a top would lose it)
  | .ofTy .integral, .num _ => .num Itv.top
  | .num _, .ofTy .integral => .num Itv.top
  | _, _ => .top

def joinFields : List (String × AVal) → List (String × AVal) → Option (List (String × AVal))
  | [], [] => some []
  | (f, a) :: fa, (g, b) :: fb =>
      if f == g then (fun rest => (f, a.join b) :: rest) <$> joinFields fa fb else none
  | _, _ => none
end

/-- What a union abstraction knows of the payload of member `tag`: the join of its
entries for `tag`, nothing when it lists none (finding #894). -/
def tagsAt (tag : String) : List (String × AVal) → AVal
  | [] => .bot
  | (t, a) :: ms => if t == tag then a.join (tagsAt tag ms) else tagsAt tag ms

mutual
/-- Everything a value of type `t` may be: its declared range (R-00-VERIFY-5). -/
def topOf : Ty → AVal
  -- a range with holes is known by its type, which keeps them (R-02-EXCEPT-1)
  | .range _ lo hi _ [] | .decimal _ _ lo hi _ => .num (.range lo hi)
  -- an `Integral` is a whole number of no known bound: `.ofTy .integral` (never a float), so
  -- facts over it are kept (`numAV`, finding #906); a condition narrows it to an interval
  | .integral => .ofTy .integral
  | .list t | .set t => .coll .len (topOf t)
  | .map k v => .dict .len (topOf k) (topOf v) []
  -- an iterator yields values of its element type (`conform` checks them at binding)
  | .iter t => .coll .top (topOf t)
  | .record _ fts => .record (topFields fts)
  -- any member, its payload a value of the member's type (finding #894)
  | .union _ mems => .tags (topFields mems)
  | .opt t => .opt (topOf t)
  | .position _ => .num (.range 1 Itv.maxLength)
  -- a float of the type's format between its bounds (R-02-FLOAT-INF)
  | .float _ d lo hi _ => .flt (Fmt.ofDigits d) (fltKey lo) (fltKey hi)
  | t => .ofTy t

def topFields : List (String × Ty) → List (String × AVal)
  | [] => []
  | (f, t) :: fs => (f, topOf t) :: topFields fs
end

def handlerAV (c : Catch) : AVal :=
  match c with
  | .typedPayload .. | .observed _ => topOf c.binderTy
  | _ => .top

mutual
/-- The abstraction of a literal value. -/
def avalOf : Val → AVal
  | .int n => .num (.pt n)
  | .dec u _ => .num (.pt u)
  | .bool b => .bool b
  | .record _ fvs => .record (avalFields fvs)
  | .tagged t p => .tagged t (avalOf p)
  | .none => .opt .bot
  | .some v => .present (avalOf v)
  | .list vs => .coll (.pt vs.length) (avalJoin vs)
  | .set vs => .coll (.pt vs.length) (avalJoin vs)
  | .map es => .dict (.pt es.length) (avalJoinFst es) (avalJoinSnd es) (es.map Prod.fst)
  -- a normalised float literal: the one-point float type of its own bits
  | .flt f b => if fnan? b then .top else .flt f (fltKey b) (fltKey b)
  -- an enumeration literal is known exactly (finding #971)
  | .lit e o => .lit e o
  | _ => .top

def avalFields : List (String × Val) → List (String × AVal)
  | [] => []
  | (f, v) :: fs => (f, avalOf v) :: avalFields fs

def avalJoin : List Val → AVal
  | [] => .bot
  | v :: vs => (avalOf v).join (avalJoin vs)

def avalJoinFst : List (Val × Val) → AVal
  | [] => .bot
  | (k, _) :: es => (avalOf k).join (avalJoinFst es)

def avalJoinSnd : List (Val × Val) → AVal
  | [] => .bot
  | (_, v) :: es => (avalOf v).join (avalJoinSnd es)
end

mutual
/-- Does binding a value to `t` involve a logic check? Only bounded types
do (ranges, decimals, floats), here or inside. -/
def _root_.Core.Ty.checked : Ty → Bool
  | .range .. | .decimal .. | .float .. => true
  | .list t | .set t | .opt t | .iter t => t.checked
  | .map k v => k.checked || v.checked
  | .record _ fts | .union _ fts => fieldsChecked fts
  -- a proof-mode type (finding #910) says whether it holds a bounded scalar
  | .opaque _ c _ => c
  -- a member of a recursive group (#897): taken to hold one (its definitions are not inspected)
  | .named .. => true
  -- a subset of an enumeration: a binding is proven to stay in the window (finding #2780)
  | .enumSub .. => true
  | _ => false

def fieldsChecked : List (String × Ty) → Bool
  | [] => false
  | (_, t) :: fs => t.checked || fieldsChecked fs
end

/-! ## Obligations -/

/-- A float's bits, printed as its value. -/
def fmtFlt (b : UInt64) : String := toString (Float.ofBits b)

/-- A key, printed as the value of its bits. -/
def fmtKey (k : Int) : String :=
  fmtFlt (if 0 ≤ k then UInt64.ofNat k.toNat else UInt64.ofNat (-k).toNat + signBit)

/-- The name of the literal at position `o` of an enumeration, or the position itself (finding #2780). -/
def enumLitName (ls : List String) (o : Nat) : String := (ls[o]?).getD (toString o)

abbrev P := Except String

def unproven (msg : String) : P α := throw s!"E_UNPROVEN: {msg}"

mutual
/-- Does binding to `t` return the value unchanged (`conform t v = v` when it succeeds)? Every
scalar type but a float (binding a float normalises `-0.0`), and a list or a record of such types
(`RelEval.conf_id`). A call atom's argument renames through a parameter of such a type: the
caller's variable holds the value the parameter holds (findings #814, #819). -/
def _root_.Core.Ty.confId : Ty → Bool
  | .range .. | .integral | .decimal .. | .boolean | .enum .. | .position _ => true
  | .record _ fts => Ty.confIdFs fts
  | .list t => t.confId
  | _ => false
/-- `Ty.confId` of every field type. -/
def _root_.Core.Ty.confIdFs : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fts => t.confId && Ty.confIdFs fts
end

mutual
/-- Obligation 1: binding `v` to `t` stays in range, at every depth.
Returns what is known after the binding. -/
def bindTo (what : String) : Ty → AVal → P AVal
  | _, .bot => pure .bot
  -- a range with excluded intervals: the value misses each of them (R-02-EXCEPT-1)
  | .range _ lo hi _ ex, .num i =>
      if i.subset (.range lo hi) && Itv.missesAll ex i then pure (.num i)
      else unproven s!"RangeOverflow at {what}: computed {i.fmt} against {lo}..{hi}{if ex.isEmpty then "" else " except " ++ toString ex}"
  | .decimal _ _ lo hi _, .num i =>
      if i.subset (.range lo hi) then pure (.num i)
      else unproven s!"RangeOverflow at {what}: computed {i.fmt} against {lo}..{hi}"
  | .integral, .num i => pure (.num i)
  | .list t, .coll l e | .set t, .coll l e | .iter t, .coll l e => .coll l <$> bindTo what t e
  -- binding a key of a `confId` type keeps it (`conform_id`), so the keys the map holds stay its keys
  | .map kt vt, .dict l k v hs => do
      pure (.dict l (← bindTo what kt k) (← bindTo what vt v) (if kt.confId then hs else []))
  | .record _ fts, .record fvs => .record <$> bindFields what fts fvs
  | .opt t, .opt e => .opt <$> bindTo what t e
  | .opt t, .present e => .present <$> bindTo what t e
  | .union _ mems, .tagged tag p => match mems.lookup tag with
    | some mt => .tagged tag <$> bindTo what mt p
    | none => unproven s!"{what}: union has no member {tag}"
  -- a value of one of several members (finding #894): each listed member is one of the
  -- union's, its payload bound to the member's type
  | .union _ mems, .tags ms => .tags <$> bindTags what mems ms
  -- a member of a recursive group (#897): a record or union value is bound to the member's
  -- definition, closed (`Ty.closeFields`); the recursion is on what is known of the value
  | .named n g, .record fvs => match g.lookup n with
    | some (.record _ fts) => .record <$> bindFields what (Ty.closeFields g fts) fvs
    | _ => unproven s!"{what}: a record is not a value of {n}"
  | .named n g, .tagged tag p => match g.lookup n with
    | some (.union _ mems) => match (Ty.closeFields g mems).lookup tag with
      | some mt => .tagged tag <$> bindTo what mt p
      | none => unproven s!"{what}: union has no member {tag}"
    | _ => unproven s!"{what}: a union value is not a value of {n}"
  | .named n g, .tags ms => match g.lookup n with
    | some (.union _ mems) => .tags <$> bindTags what (Ty.closeFields g mems) ms
    | _ => unproven s!"{what}: a union value is not a value of {n}"
  -- a float known by its keys fits a float type of its format whose bounds contain
  -- them, if it is known finite (strictly between the keys of `-∞` and `+∞`)
  | .float n d lo hi _, .flt f l h =>
      if f = Fmt.ofDigits d ∧ fltKey lo ≤ l ∧ h ≤ fltKey hi ∧ -(infMag : Int) < l ∧ h < infMag then
        pure (.flt f l h)
      else unproven s!"RangeOverflow at {what}: a float in {fmtKey l}..{fmtKey h} against {fmtFlt lo}..{fmtFlt hi}"
  -- a float known to lie in `lo'..hi'` fits a float type whose range contains it
  | .float n d lo hi sup, .ofTy (.float _ d' lo' hi' _) =>
      if Fmt.ofDigits d' = Fmt.ofDigits d ∧ fltKey lo ≤ fltKey lo' ∧ fltKey hi' ≤ fltKey hi then
        pure (.ofTy (.float n d lo hi sup))
      else unproven s!"RangeOverflow at {what}: a float in {fmtFlt lo'}..{fmtFlt hi'} against {fmtFlt lo}..{fmtFlt hi}"
  -- literals of an enumeration bound to a subset of it: each lies in its window (finding #2780)
  | .enumSub nm ls w, .lit e o =>
      if subHas ls w o then pure (.lit e o)
      else unproven s!"{what}: {enumLitName ls o} is not in the subset {nm}"
  | .enumSub nm ls w, .lits e os =>
      match subOut ls w os with
      | none => pure (.lits e os)
      | some o => unproven s!"{what}: {enumLitName ls o} is not in the subset {nm}"
  | t, .ofTy t' =>
      if t == t' || !t.checked then pure (.ofTy t)
      else unproven s!"{what}: a value of {repr t'} is not known to fit {repr t}"
  | t, v =>
      if t.checked then unproven s!"{what}: nothing is known that keeps it in {repr t}"
      else pure (match v with | .top => topOf t | v => v)
termination_by _ a => sizeOf a
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [AVal.coll.sizeOf_spec, AVal.dict.sizeOf_spec, AVal.record.sizeOf_spec,
    AVal.opt.sizeOf_spec, AVal.present.sizeOf_spec, AVal.tagged.sizeOf_spec, AVal.tags.sizeOf_spec])
  all_goals omega

def bindFields (what : String) : List (String × Ty) → List (String × AVal) → P (List (String × AVal))
  | [], [] => pure []
  | (f, t) :: fts, (g, v) :: fvs =>
      if f == g then do pure ((f, ← bindTo s!"{what}.{f}" t v) :: (← bindFields what fts fvs))
      else unproven s!"{what}: record fields do not match"
  | _, _ => unproven s!"{what}: record fields do not match"
termination_by _ fvs => sizeOf fvs
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec])
  all_goals omega

/-- Each listed member of a union value, its payload bound to the member's type (finding #894). -/
def bindTags (what : String) (mems : List (String × Ty)) : List (String × AVal) → P (List (String × AVal))
  | [] => pure []
  | (tag, p) :: ms => match mems.lookup tag with
    | some mt => do pure ((tag, ← bindTo what mt p) :: (← bindTags what mems ms))
    | none => unproven s!"{what}: union has no member {tag}"
termination_by ms => sizeOf ms
decreasing_by
  all_goals simp_wf
  all_goals (try simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec])
  all_goals omega
end

/-! ## States and path conditions -/

/-- Each visible binding with its declared type and what is known of it,
innermost first (as in `Eval` and `Check`). -/
abbrev AState := List (String × Ty × AVal)

def AState.get (st : AState) (x : String) : AVal :=
  match st.lookup x with
  | some (_, v) => v
  | none => .top

def AState.tyOf (st : AState) (x : String) : Option Ty := (st.lookup x).map (·.1)

def AState.set (st : AState) (x : String) (v : AVal) : AState :=
  st.map fun (y, t, w) => if y == x then (y, t, v) else (y, t, w)

/-- The outer `n` bindings (a block's declarations are a prefix). -/
def AState.outer (st : AState) (n : Nat) : AState := st.drop (st.length - n)

def AState.join (a b : AState) : AState :=
  (a.zip b).map fun ((x, t, v), (_, _, w)) => (x, t, v.join w)

/-! ### The fact component (finding #701)

The relational facts of `RelDom` are a second component of the analysis state,
beside the bindings: `AFState` pairs an `AState` with the `Facts` known on the
path. `AState` stays the list of bindings, so every unary lemma over it (lookup,
`set`, `havoc`, `join`, `Covers`) keeps its statement; the facts are threaded as
a sibling and their soundness is a separate `Holds` conjunct beside `Covers`.
The statement analysis (`astmt`, `ablock`, `aarms`, `ahandlers`, the loop
functions, `Flow`) runs on `AFState`; the statement proofs read `s.b` and carry
`RelDom.FHolds s.f` beside `SInv`. The analysis produces no fact yet: every
state it builds is `AFState.ofB` (no facts), and `aexpr` reads `s.b` alone. -/

/-- Is binding to `t` the identity on numbers (a range, `Integral`, a decimal, a position)? -/
def _root_.Core.Ty.numRen : Ty → Bool
  | .range .. | .integral | .decimal .. | .position _ => true
  | _ => false

namespace RelDom

/-- An atom: a variable and a path of field names in it (`a.us` is `("a", ["us"])`).
Structured, so two different paths are two different atoms. -/
abbrev Atom := String × List String

abbrev Terms := List (Atom × Int)

/-- `c + Σ k·x`. -/
structure Lin where
  c : Int
  ts : Terms
  deriving Repr, BEq, Inhabited

/-- Each fact `f` says `f ≤ 0`. -/
abbrev Facts := List Lin

/-- The path step of a length: `count(xs)` of a variable `xs` is the atom `(xs, [countF])`
(finding #756). Its value is the length of the list, set, map or string `xs` holds; a record
never holds both a field and a length, so the step never names two values. -/
def countF : String := "#count"

/-- The path step of a call atom (findings #814, #819): `f(y1, …, yn)` of variables `yi` is the
atom `(f, [callF, y1, …, yn])`. Its value is the number the call returns in the frame. A field
named `callF` is no atom (`atomOf`), so no path of a variable is a call atom. -/
def callF : String := "#call"

/-- Is the atom a call atom? -/
def isCallA (a : Atom) : Bool := a.2.head? == some callF

/-- Is the name an argument key of a call atom that is no variable (it starts with `#`, which
no translated variable does, `Deloan.NameOK`)? -/
def isKey (y : String) : Bool := y.toList.head? == some '#'

/-- A frame-dependent argument key names a variable and a nonempty field path. -/
def argPathDec (y : String) : Option (String × List String) :=
  match y.toList with
  | '#' :: 'p' :: ':' :: tail =>
      match (String.ofList tail).splitOn ":" with
      | x :: f :: fs => if isKey x then none else some (x, f :: fs)
      | _ => none
  | _ => none

def argPath (x : String) (fs : List String) : Option String :=
  let key := String.intercalate ":" ("#p" :: x :: fs)
  if argPathDec key == some (x, fs) && !isKey x then some key else none

theorem argPath_spec {x : String} {fs : List String} {y : String} (h : argPath x fs = some y) :
    argPathDec y = some (x, fs) := by
  dsimp only [argPath] at h
  split at h
  · rename_i hkey
    cases h
    simp only [Bool.and_eq_true] at hkey
    exact beq_iff_eq.mp hkey.1
  · cases h

def exprArgPath : Expr → Option (String × List String)
  | .var x => some (x, [])
  | .field e f => (exprArgPath e).map fun (x, fs) => (x, fs ++ [f])
  | _ => none

/-- A projected argument reads fields only, even when a name matches a synthetic path step. -/
def argFieldVal (o : Option Val) (f : String) : Option Val :=
  match o with
  | some (.record _ fs) => fs.lookup f
  | _ => none

/-- A key depends on its base variable; literal and nullary keys have no frame dependency. -/
def argBase (y : String) : String := ((argPathDec y).map Prod.fst).getD y

def argDepends (x y : String) : Bool := argBase y == x

theorem argPathDec_base {y x : String} {fs : List String} (h : argPathDec y = some (x, fs)) :
    isKey x = false := by
  unfold argPathDec at h
  split at h
  · split at h
    · split at h
      · cases h
      · rename_i hk
        cases h
        simpa using hk
    · cases h
  · cases h

theorem argPathDec_noKey {y : String} (h : isKey y = false) : argPathDec y = none := by
  unfold argPathDec
  split
  · rename_i hl
    simp [isKey, hl] at h
  · rfl

/-- The key of a call atom's argument (findings #814): a variable is its name (a name that is no
key, `isKey`); a nullary call `g()` is `#c:g`; an integer literal `n` is `#i:n`. The value of a
key is read off the frame (`RelEval.argDec`): a variable's value, the value a pure `g()` returns,
the literal's integer. -/
def argV : Expr → Option String
  | .var y => if isKey y then none else some y
  | .call g [] => some ("#c:" ++ g)
  | .val (.int n) => some ("#i:" ++ n.repr)
  | e@(.field ..) => (exprArgPath e).bind fun (x, fs) => argPath x fs
  | _ => none

/-- A call atom's argument is of a pure function when it is a call (`PureCall.pureSet`): the
value its key reads is the one the call returns (`PureCall.call_det`). -/
def argPure (p : Program) : Expr → Bool
  | .call g _ => (PureCall.pureSet p).contains g
  | _ => true

/-- Does `f` return a number (its result type is numeric, `Ty.numRen`)? -/
def resNum (p : Program) (f : String) : Bool :=
  match p.fns.find? (·.name == f) with
  | some fn => match fn.result with
    | some t => t.numRen
    | none => false
  | none => false

/-- The atom of a call `f(y1, …, yn)`: `f` is pure (`PureCall.pureSet`: its value is a function
of its arguments, `PureCall.pure_det`), returns a number, and every argument has a key (`argV`) of a pure function (`argPure`). -/
def callAtom (p : Program) (f : String) (args : List Expr) : Option Atom :=
  if (PureCall.pureSet p).contains f && resNum p f && args.all (argPure p) then
    (args.mapM argV).map fun ys => (f, callF :: ys)
  else none

/-- Does `f` return a Boolean? -/
def resBool (p : Program) (f : String) : Bool :=
  match p.fns.find? (·.name == f) with
  | some fn => match fn.result with
    | some .boolean => true
    | _ => false
  | none => false

/-- The atom of a Boolean call `f(y1, …, yn)` (finding #819): `f` is pure, returns a Boolean,
and every argument has a key (`argV`, `argPure`). It reads 1 for a call that returns `TRUE`, 0 for `FALSE`
(`RelEval.atomNum`); only a condition gives facts over it (`condF`). -/
def callAtomB (p : Program) (f : String) (args : List Expr) : Option Atom :=
  if (PureCall.pureSet p).contains f && resBool p f && args.all (argPure p) then
    (args.mapM argV).map fun ys => (f, callF :: ys)
  else none

/-- The path step of a product atom (finding #875): the product `p * q` of two atoms
`(x, px)` and `(y, py)` is the atom `(x, px ++ mulF :: y :: py)` (`mulA`). Its value is the
product of the two atoms' values (`RelEval.MulAgree`). A field named `mulF` is no atom
(`atomOf`), so no path of a variable is a product atom. -/
def mulF : String := "#mul"

/-- The product atom of two atoms. -/
def mulA (a b : Atom) : Atom := (a.1, a.2 ++ mulF :: b.1 :: b.2)

/-- The path step of a power atom (finding #996): `2 ** p` of an atom `(x, px)` is the atom
`(x, px ++ [powF])`. Its value is 2 raised to the atom's value, when that is a natural number
(`RelEval.stepV`); a field named `powF` is no atom (`atomOf`), and renaming the atom renames its
exponent (`renAtom`), so a callee's `ensure result < 2 ** width` is a fact over the caller's
argument. -/
def powF : String := "#pow2"

/-- The path step of a halved power atom (finding #996): `2 ** (p - 1)` of an atom `(x, px)` is
the atom `(x, px ++ [powFm])`, its value 2 raised to one less than the atom's value when that is
at least 1 (`RelEval.stepV`). Where an evaluated condition reads it, `2 ** p` is twice it
(`powRels`). -/
def powFm : String := "#pow2m1"

/-- A path split at its first `mulF`. -/
def splitMul : List String → Option (List String × List String)
  | [] => none
  | f :: fs => if f = mulF then some ([], fs) else (splitMul fs).map fun pq => (f :: pq.1, pq.2)

/-- The two factors of a product atom: neither is a call atom or a product atom, and neither
is read from a key (`isKey`, so a key bound in a frame never changes a product). -/
def mulDec (a : Atom) : Option (Atom × Atom) :=
  match splitMul a.2 with
  | some (pre, y :: post) =>
      if !isCallA a && !isCallA (y, post) && !post.contains mulF && !isKey a.1 && !isKey y then
        some ((a.1, pre), (y, post))
      else none
  | _ => none

/-- Is the atom a product atom? -/
def isMulA (a : Atom) : Bool := (mulDec a).isSome

/-- The atom of a variable, a field path of one, or the length `count(p)` of either (`count(q.items)`
is `(q, [items, countF])`, finding #814 (c)). -/
def atomOf : Expr → Option Atom
  | .var x => some (x, [])
  | .field e f => if f = callF ∨ f = mulF ∨ f = powF ∨ f = powFm then none else (atomOf e).map fun a => (a.1, a.2 ++ [f])
  | .prim .count [e] => (atomOf e).map fun a => (a.1, a.2 ++ [countF])
  -- `2 ** (p - 1)` of an atom read from no key (finding #996)
  | .prim .ipow [.val (.int 2), .prim .sub [e, .val (.int 1)]] =>
      (atomOf e).bind fun a => if isKey a.1 then none else some (a.1, a.2 ++ [powFm])
  -- a power of an atom read from no key (`isKey`, as a product's factors, finding #996)
  | .prim .ipow [.val (.int 2), e] => (atomOf e).bind fun a => if isKey a.1 then none else some (a.1, a.2 ++ [powF])
  | _ => none

namespace Lin
def const (n : Int) : Lin := ⟨n, []⟩
def atom (x : Atom) : Lin := ⟨0, [(x, 1)]⟩
def add (a b : Lin) : Lin := ⟨a.c + b.c, a.ts ++ b.ts⟩
def scale (k : Int) (a : Lin) : Lin := ⟨k * a.c, a.ts.map fun p => (p.1, k * p.2)⟩
def sub (a b : Lin) : Lin := a.add (b.scale (-1))
end Lin

/-- Proof mode (finding #910): an `opaque` term whose value is its one operand's — a constant
read (`inl`), or an explicit conversion of one scale to a type that is not a float. -/
def opaqueSees (ty : Option Ty) (conv : Bool) (scale : Int) (inl : Bool) : Bool :=
  inl || (conv && scale == 0 && !(match ty with | some (.float ..) | none => true | _ => false))

/-- The linear form of an integer expression, if it is one. A call is an atom when `callAtom`
admits it (a pure function of `p` with a numeric result, on variables). -/
def linOf (p : Program) : Expr → Option Lin
  | .val (.int n) => some (.const n)
  | .prim .add [a, b] => do pure ((← linOf p a).add (← linOf p b))
  | .prim .sub [a, b] => do pure ((← linOf p a).sub (← linOf p b))
  | .prim .neg [a] => do pure ((← linOf p a).scale (-1))
  | .prim .mul [.val (.int k), a] => do pure ((← linOf p a).scale k)
  | .prim .mul [a, .val (.int k)] => do pure ((← linOf p a).scale k)
  | .var x => some (.atom (x, []))
  | .field e f => (atomOf (.field e f)).map Lin.atom
  | .prim .count [e] => (atomOf (.prim .count [e])).map Lin.atom
  | .prim .ipow [.val (.int 2), e] => (atomOf (.prim .ipow [.val (.int 2), e])).map Lin.atom
  | .call f args => (callAtom p f args).map Lin.atom
  -- a product of two atoms (finding #875): the product atom
  | .prim .mul [a, b] => match atomOf a, atomOf b with
    | some x, some y => if isKey x.1 || isKey y.1 then none else some (.atom (mulA x y))
    | _, _ => none
  -- proof mode (finding #910): a constant read is its initialiser; an explicit integer
  -- conversion that succeeds is its operand
  | .opaque ty [a] _ _ _ conv scale inl _ => if opaqueSees ty conv scale inl then linOf p a else none
  | _ => none

def addTerm (x : Atom) (k : Int) : Terms → Terms
  | [] => [(x, k)]
  | (y, j) :: ts => if y == x then (y, j + k) :: ts else (y, j) :: addTerm x k ts

def normT : Terms → Terms
  | [] => []
  | (x, k) :: ts => addTerm x k (normT ts)

def dropZero (ts : Terms) : Terms := ts.filter (·.2 != 0)

/-- One term per atom, no zero terms. -/
def Lin.norm (l : Lin) : Lin := ⟨l.c, dropZero (normT l.ts)⟩

/-- What is known of each atom on its own. -/
abbrev Box := Atom → Itv

def termHi (box : Box) (x : Atom) (k : Int) : Option Int :=
  if 0 ≤ k then (box x).hi.map (k * ·) else (box x).lo.map (k * ·)

def sumHi (box : Box) : Terms → Option Int
  | [] => some 0
  | (x, k) :: ts => do pure ((← termHi box x k) + (← sumHi box ts))

/-- The upper bound of a form from the intervals alone, on its normal form. -/
def upperI (box : Box) (l : Lin) : Option Int := (sumHi box l.norm.ts).map (l.c + ·)

/-- A fact `k·T + c ≤ 0` whose normalised terms all divide by `d = |k|`, its first coefficient,
with `d > 1`, as `T + ⌈c / d⌉ ≤ 0` (finding #909): on integers `d·T ≤ -c` gives
`T ≤ ⌊-c / d⌋`. A sum of a quotient's fact `8·q - y ≤ 0` and a bound `y - 8·n + 1 ≤ 0` is
`8·q - 8·n + 1 ≤ 0`, so `q - n + 1 ≤ 0`. -/
def tighten (f : Lin) : Option Lin :=
  match f.norm.ts with
  | [] => none
  | (_, k) :: _ =>
      if 1 < k.natAbs && f.norm.ts.all (fun p => p.2 % (k.natAbs : Int) == 0) then
        some ⟨-((-f.norm.c) / (k.natAbs : Int)), f.norm.ts.map (fun p => (p.1, p.2 / (k.natAbs : Int)))⟩
      else none

/-- The facts and the sums of two of them (a difference chain `i ≤ j`, `j ≤ n` gives `i ≤ n`),
and each of those tightened (`tighten`, finding #909). -/
def combos (fs : Facts) : List Lin :=
  let b := fs ++ fs.flatMap fun f => fs.map fun g => f.add g
  b ++ b.filterMap tighten

def minOpt : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- An upper bound of `t`: from the intervals, or from a fact (or a sum of two) and the
intervals of what the fact leaves over (`t ≤ (t - f) + f ≤ t - f` as `f ≤ 0`). -/
def upper (fs : Facts) (box : Box) (t : Lin) : Option Int :=
  (combos fs).foldl (fun acc f => minOpt acc (upperI box (t.sub f))) (upperI box t)

/-- A lower bound: the negated upper bound of `-t`. -/
def lower (fs : Facts) (box : Box) (t : Lin) : Option Int := (upper fs box (t.scale (-1))).map (- ·)

/-- The facts cannot all hold of a valuation in the box: some fact, or a sum of two, is
positive throughout it (`-g ≤ u < 0`). A branch whose facts are infeasible is never taken. -/
def infeasible (fs : Facts) (box : Box) : Bool :=
  (combos fs).any fun g => match upperI box (g.scale (-1)) with
    | some u => decide (u < 0)
    | none => false

/-- Does `f` cancel a term of `g`: some atom with coefficients of opposite signs? -/
def cancels (g f : Lin) : Bool :=
  g.ts.any fun p => f.ts.any fun q => p.1 == q.1 && decide (p.2 * q.2 < 0)

/-- The two facts `d` and `f` combined to eliminate the first atom of `d` that `f` has with the
opposite sign (Fourier-Motzkin): `|q|·d + |p|·f`, normalised, and tightened where it divides
(`tighten`). -/
def elimPair (d f : Lin) : Option Lin :=
  match d.ts.find? (fun p => f.ts.any fun q => q.1 == p.1 && decide (p.2 * q.2 < 0)) with
  | some p => match f.ts.find? (fun q => q.1 == p.1 && decide (p.2 * q.2 < 0)) with
    | some q =>
        let g := ((d.scale (q.2.natAbs : Int)).add (f.scale (p.2.natAbs : Int))).norm
        some ((tighten g).getD g)
    | none => none
  | none => none

/-- The negated goal `gs` and each of its facts with an atom eliminated by a fact of `fs`
(`elimPair`). -/
def goalSteps (fs gs : Facts) : Facts :=
  gs ++ gs.flatMap fun g => fs.filterMap (elimPair g)

/-- `fs` and `gs` cannot all hold of a valuation in the box: `infeasible`, or a fact of `gs`
(or one with an atom eliminated by a fact of `fs`, `goalSteps`) plus a fact or a sum of two of
`fs` is positive throughout it (finding #996). `gs` is the negated goal of a proof, a fact or
two: a chain through it of three or four facts is found, at about the cost of `infeasible`. -/
def infeasibleWith (fs gs : Facts) (box : Box) : Bool :=
  infeasible (fs ++ gs) box || (goalSteps fs gs).any fun g => (combos fs).any fun f =>
    match upperI box ((g.add f).scale (-1)) with
    | some u => decide (u < 0)
    | none => false

/-- The facts give `t ≤ 0`: its upper bound, or `t ≥ 1` (the fact `1 - t ≤ 0`) contradicts them
(`infeasibleWith`, finding #996: a chain of three or four facts). -/
def atMost0 (fs : Facts) (box : Box) (t : Lin) : Bool :=
  (match upper fs box t with | some u => decide (u ≤ 0) | none => false) ||
    infeasibleWith fs [(t.scale (-1)).add (.const 1)] box

/-- The facts give `t ≥ 1`: its lower bound, or `t ≤ 0` contradicts them. -/
def atLeast1 (fs : Facts) (box : Box) (t : Lin) : Bool :=
  (match lower fs box t with | some v => decide (1 ≤ v) | none => false) || infeasibleWith fs [t] box

/-- The interval of an expression from the facts and the atoms' intervals. -/
def relItv (p : Program) (fs : Facts) (box : Box) (e : Expr) : Itv :=
  match linOf p e with
  | some l => ⟨lower fs box l, upper fs box l⟩
  | none => .top

/-- `l - r ≤ k`, as the fact `l - r - k ≤ 0`, when both sides are linear. -/
def diffFact (p : Program) (l r : Expr) (k : Int) : Facts :=
  match linOf p l, linOf p r with
  | some a, some b => [(a.sub b).add (.const (-k))]
  | _, _ => []

/-- The facts of a condition assumed true: `l <= r`, `l < r`, `l == r`, `and`, and `not` of
an order comparison. -/
def factsOf (pg : Program) : Expr → Facts
  | .prim .le [l, r] => diffFact pg l r 0
  | .prim .lt [l, r] => diffFact pg l r (-1)
  | .prim .eq [l, r] => diffFact pg l r 0 ++ diffFact pg r l 0
  | .prim .and [p, q] => factsOf pg p ++ factsOf pg q
  | .prim .not [.prim .lt [l, r]] => diffFact pg r l 0
  | .prim .not [.prim .le [l, r]] => diffFact pg r l (-1)
  | _ => []

/-- Does atom `a` depend on variable `x`: is it `x` or a field path of `x`, a call atom
with `x` among its arguments, or a product atom with `x` in its path (its second factor)? -/
def mentionsA (x : String) (a : Atom) : Bool :=
  a.1 == x || ((isCallA a || isMulA a) && a.2.contains x) ||
    (isCallA a && a.2.any (argDepends x))

def Lin.mentions (x : String) (l : Lin) : Bool := l.ts.any fun p => mentionsA x p.1

/-- Drop every fact that mentions `x`. -/
def kill (x : String) (fs : Facts) : Facts := fs.filter fun f => !f.mentions x

/-- A projected argument of the source only reads fields preserved by the copy. -/
def keepCallArg (src : String) (fields : List String) (y : String) : Bool :=
  if argDepends src y then
    match argPathDec y with
    | some (_, g :: _) => fields.contains g
    | _ => false
  else true

/-- Is the atom a plain path of `x` whose first step is a field of `U` (finding #1343)? Not a call
atom (the first step is no `callF`) and no product atom (no `mulF` in the path), so its value is
read off the frame as the path of its variable. -/
def keepPathA (x : String) (U : List String) (a : Atom) : Bool :=
  a.1 == x && (match a.2 with
    | g :: _ => U.contains g && g != callF
    | [] => false) && !a.2.contains mulF

/-- A copy also preserves a call whose dependent arguments read retained fields. -/
def keepA (x : String) (U : List String) (a : Atom) : Bool :=
  if isCallA a then a.2.tail.all (keepCallArg x U) else keepPathA x U a

/-- An atom that survives a change to `x` that keeps the fields `U`: one that does not mention `x`,
or a path of a kept field of `x`. -/
def stableA (x : String) (U : List String) (a : Atom) : Bool := !mentionsA x a || keepA x U a

/-- The facts that mention `x` and read it only through kept fields (finding #1343): `x = T(from x,
…)` copies the fields `U` unchanged, so a fact over them holds after the assignment. -/
def partKeep (x : String) (U : List String) (fs : Facts) : Facts :=
  fs.filter fun f => f.mentions x && f.ts.all fun p => stableA x U p.1

/-- Is the atom read from the variables `names` alone: a path of one of them, a call
atom whose arguments are all among them, or a product atom both of whose factors are paths of
them? -/
def atomIn (names : List String) (a : Atom) : Bool :=
  if isCallA a then a.2.tail.all fun y => names.contains (argBase y) else
  match mulDec a with
  | some (_, a2) => names.contains a.1 && names.contains a2.1
  | none => names.contains a.1

/-- The facts whose atoms are all read from the variables `names`. -/
def keepIn (names : List String) (fs : Facts) : Facts :=
  fs.filter fun f => f.ts.all fun p => atomIn names p.1

/-- The facts after `x = e`: those not mentioning `x`, and `x = e` itself when `e` is
linear and does not mention `x`. -/
def assignFacts (p : Program) (x : String) (e : Expr) (fs : Facts) : Facts :=
  match linOf p e with
  | some l => if l.mentions x then kill x fs else
      let d := (Lin.atom (x, [])).sub l
      d :: d.scale (-1) :: kill x fs
  | none => kill x fs

/-- The sum of the coefficients of `count(x)` in a form. -/
def countCoef (x : String) : Terms → Int
  | [] => 0
  | (a, k) :: ts => (if a = (x, [countF]) then k else 0) + countCoef x ts

/-- Does a form read `x` only through its length `count(x)`? -/
def onlyCount (x : String) (l : Lin) : Bool :=
  l.ts.all fun p => !(mentionsA x p.1) || decide (p.1 = (x, [countF]))

/-- The facts after `x = append(x, v)` (finding #756): the list gained one element and nothing
else of it is read, so a fact over `count(x)` (and other atoms) holds with `count(x) - 1` in
place of `count(x)`: `k·count(x)` becomes `k·count(x) - k`. A fact that reads `x` otherwise is
dropped. -/
def growFacts (x : String) (fs : Facts) : Facts :=
  fs.filterMap fun f => if onlyCount x f then some ⟨f.c - countCoef x f.ts, f.ts⟩ else none

/-- The facts after `x = update(x, i, v)` (an element assignment `x[i] = v`): the list keeps its
length and nothing else of it is read, so a fact over `count(x)` (and other atoms) holds as it
was. A fact that reads `x` otherwise is dropped. -/
def sameLenFacts (x : String) (fs : Facts) : Facts :=
  fs.filter (onlyCount x)

/-- `x = append(x, v)`: the assignment that grows the list `x` by one element. -/
def growOf (x : String) : Expr → Bool
  | .prim .append [.var y, _] => decide (y = x)
  | _ => false

/-- The sum of the coefficients of the bare atom `x` in a form. -/
def bareCoef (x : String) : Terms → Int
  | [] => 0
  | (a, k) :: ts => (if a = (x, []) then k else 0) + bareCoef x ts

/-- Does a form read `x` only as the bare atom `x` (no field path or length of it)? -/
def onlyBare (x : String) (l : Lin) : Bool :=
  l.ts.all fun p => !(mentionsA x p.1) || decide (p.1 = (x, []))

/-- The facts after `x = x + c` (finding #777): the old `x` is the new `x - c`, so a fact
over the bare `x` (and other atoms) holds with `x - c` in place of `x`: `k·x` becomes
`k·x - k·c`. A fact that reads `x` otherwise is dropped. -/
def shiftFacts (x : String) (c : Int) (fs : Facts) : Facts :=
  fs.filterMap fun f => if onlyBare x f then some ⟨f.c - c * bareCoef x f.ts, f.ts⟩ else none

/-- `x = x + c` or `x = x - c` with an integer literal `c`: the step it adds to `x`. -/
def shiftOf (x : String) : Expr → Option Int
  | .prim .add [.var y, .val (.int c)] => if y = x then some c else none
  | .prim .sub [.var y, .val (.int c)] => if y = x then some (-c) else none
  | _ => none

/-- `x = x + e'` or `x = x - e'` (`true`: subtracted): the increment `e'` (finding #1332, stage B). -/
def incOf (x : String) : Expr → Option (Expr × Bool)
  | .prim .add [.var y, e'] => if y = x then some (e', false) else none
  | .prim .sub [.var y, e'] => if y = x then some (e', true) else none
  | _ => none

/-- The facts after `x` grew by an amount in `lo..hi` (`none`: unbounded): the old `x` is the new
`x` less the step, so a fact over the bare `x` alone, of coefficient `a`, holds with its constant
lowered by `a·hi` (`0 < a`) or `a·lo` (`a < 0`); a fact the bound does not exist for, or that
reads `x` otherwise, is dropped (`shiftFacts` with a step in an interval). -/
def shiftFactsI (x : String) (lo hi : Option Int) (fs : Facts) : Facts :=
  fs.filterMap fun f => if onlyBare x f then
      (if bareCoef x f.ts = 0 then some f else
        match (if 0 < bareCoef x f.ts then hi else lo) with
        | some d => some ⟨f.c - bareCoef x f.ts * d, f.ts⟩
        | none => none)
    else none


/-- Each fact of `ds` combined with each fact of `fs` that it shares an atom of opposite sign
with (`elimPair`). -/
def elimStep1 (ds fs : Facts) : Facts :=
  ds.flatMap fun d => fs.filterMap (elimPair d)

/-- The defining facts of a binding combined with the kept facts, twice (finding #996): the
bound of `e` carried to `x` at `x = e` through two of its atoms; at most 64 facts. -/
def elimSteps (ds fs : Facts) : Facts :=
  let s1 := elimStep1 ds fs
  (s1 ++ elimStep1 s1 fs).take 64

/-! ### Facts through flows (finding #1332, stage A)

What a scope's pop, the join of two branches and a loan do to the facts of a state. Every
definition has a Go mirror of the same name (`llvm_compiler/prove/flowfacts.go`). -/

/-- The most facts a scope's pop adds by elimination (`elimVar`). -/
def elimCap : Nat := 64

/-- The facts `d` and `f`, with the bare atom of a variable of coefficients `p` and `q` (of opposite
signs) in them, combined to cancel it (Fourier-Motzkin): `|q|·d + |p|·f`, normalised and tightened
where it divides (`tighten`). Any `p`, `q` give a consequence of `d` and `f`. -/
def elimOn (p q : Int) (d f : Lin) : Lin :=
  let g := ((d.scale (q.natAbs : Int)).add (f.scale (p.natAbs : Int))).norm
  (tighten g).getD g

/-- The facts after the variable `x` leaves scope, by Fourier-Motzkin elimination of its bare atom: the
facts that do not mention `x`, and each pair of a fact reading `x` only as its bare atom with a
positive coefficient and one with a negative coefficient combined to cancel it (`elimOn`), at most
`elimCap`. A fact that reads `x` otherwise, or whose bare coefficient is `0`, is dropped. -/
def elimVar (x : String) (fs : Facts) : Facts :=
  let pos := fs.filter fun f => f.mentions x && onlyBare x f && decide (0 < bareCoef x f.ts)
  let neg := fs.filter fun f => f.mentions x && onlyBare x f && decide (bareCoef x f.ts < 0)
  fs.filter (fun f => !f.mentions x) ++
    (pos.flatMap fun d => neg.map fun f => elimOn (bareCoef x d.ts) (bareCoef x f.ts) d f).take elimCap

/-- The facts `fs` of a state `sb` once its bindings beyond those of `st` are popped (the newest
first): each eliminated (`elimVar`), then the facts over the variables of `st` kept. -/
def popFacts (fs : Facts) (sb st : AState) : Facts :=
  keepIn (st.map (·.1)) (((sb.take (sb.length - st.length)).map (·.1)).foldl (fun acc x => elimVar x acc) fs)

/-- The most multiple of a fact `entails` tries. -/
def entailMult : Nat := 8

/-- The most facts `entails` searches for a pair. -/
def entailPairs : Nat := 48

/-- The facts `fs` give `g ≤ 0` on their own: one fact, or the sum of two with multipliers `1..8`,
whose terms are `g`'s and whose constant is at least `g`'s. No interval is consulted, so the
conclusion holds wherever the facts do. -/
def entails (fs : Facts) (g : Lin) : Bool :=
  let gt := g.norm
  let gn := fs.map Lin.norm
  gn.any (fun f => decide (f.ts = gt.ts ∧ gt.c ≤ f.c)) ||
    (!gt.ts.isEmpty && decide (gn.length ≤ entailPairs) &&
      gn.any fun f1 => gn.any fun f2 => (List.range entailMult).any fun i => (List.range entailMult).any fun j =>
        let s := ((f1.scale ((i + 1 : Nat) : Int)).add (f2.scale ((j + 1 : Nat) : Int))).norm
        decide (s.ts = gt.ts ∧ gt.c ≤ s.c))

/-- One constant and one list of terms. -/
def Lin.same (a b : Lin) : Bool := decide (a.c = b.c ∧ a.ts = b.ts)

/-- The facts of the join of two branches: those of one that the other entails; each holds on
whichever branch ran. -/
def factsJoin (a b : Facts) : Facts :=
  let l := a.filter fun g => entails b g
  l ++ b.filter fun g => !(l.any (Lin.same g)) && entails a g

/-- The facts after a call lent the variables `xs`: those that mention none of them. -/
def killAll (xs : List String) (fs : Facts) : Facts :=
  fs.filter fun f => xs.all fun x => !f.mentions x

end RelDom

/-- The analysis state with its relational facts. -/
structure AFState where
  b : AState
  f : RelDom.Facts := []

/-- A state with no facts. -/
def AFState.ofB (st : AState) : AFState := { b := st }

@[simp] theorem AFState.ofB_b (st : AState) : (AFState.ofB st).b = st := rfl
@[simp] theorem AFState.ofB_f (st : AState) : (AFState.ofB st).f = [] := rfl

def AFState.get (s : AFState) (x : String) : AVal := s.b.get x
def AFState.set (s : AFState) (x : String) (v : AVal) : AFState := { s with b := s.b.set x v }

@[simp] theorem AFState.get_eq (s : AFState) (x : String) : s.get x = s.b.get x := rfl
@[simp] theorem AFState.set_b (s : AFState) (x : String) (v : AVal) : (s.set x v).b = s.b.set x v := rfl

def joinOpt : Option AState → Option AState → Option AState
  | none, b => b
  | a, none => a
  | some a, some b => some (a.join b)

/-- Forget what is known of `xs`: back to their declared ranges. -/
def AState.havoc (st : AState) (xs : List String) : AState :=
  st.map fun (y, t, v) => if xs.contains y then (y, t, topOf t) else (y, t, v)

/-- The Boolean an abstract value is known to be. -/
def AVal.known : AVal → Option Bool
  | .bool b => some b
  | _ => none

/-- Integer view of an abstract value. -/
def AVal.itv : AVal → Itv
  | .num i => i
  -- a value of a range type lies between its bounds (a string's code point, `codePointTy`)
  | .ofTy (.range _ lo hi _ _) => .range lo hi
  | _ => .top

namespace RelDom

/-! ### The facts in the analysis (finding #701)

A fact is produced where a condition is known (a `require` at a function's entry, an `if`
condition in each branch) and consulted where an integer expression's interval is bound
(a declaration, an assignment, a return). Its atoms are read in the analysis state
(`pathAV`); a fact is kept only when each atom is known to hold a number there (`numAV`: an
interval with a bound, or a value of a range type, so never a float), which is what makes
`l <= r` over them a relation between integers (or decimal units of one scale). -/

/-- What is known of `2 ** p` from what is known of `p` (finding #996): the power of an exponent
known exactly, else `Itv.ipow` from at least 0, and at least 1 in any case. -/
def powAV (v : AVal) : AVal :=
  match v.itv.lo, v.itv.hi with
  | some a, some b =>
      if a = b ∧ 0 ≤ a then .num (.pt (2 ^ a.toNat))
      else .num ⟨some (max 1 (((Itv.range 2 2).ipow (max 0 a) (some b)).lo.getD 1)),
        ((Itv.range 2 2).ipow (max 0 a) (some b)).hi⟩
  | lo, hi => .num ⟨some (max 1 (((Itv.range 2 2).ipow (max 0 (lo.getD 0)) hi).lo.getD 1)),
        ((Itv.range 2 2).ipow (max 0 (lo.getD 0)) hi).hi⟩

/-- What is known of `2 ** (p - 1)` from what is known of `p` (finding #996): `powAV` of `p - 1`. -/
def powAVm (v : AVal) : AVal := powAV (.num (v.itv.add (.pt (-1))))

/-- One field step of an atom's path in the abstract state. -/
def fieldAV (v : AVal) (f : String) : AVal :=
  match v with
  | .record fs => (fs.lookup f).getD .top
  | .coll l _ | .dict l _ _ _ => if f = countF then .num l else .top
  | .num _ | .ofTy (.range ..) | .ofTy .integral | .lit .. => if f = powF then powAV v else if f = powFm then powAVm v else .top
  | _ => .top

/-- What the state knows of an atom's path. -/
def pathAV (st : AState) (a : Atom) : AVal := a.2.foldl fieldAV (st.get a.1)

/-- The abstract value is of a number: an interval with a bound, a range type's value, or an
enumeration value (its ordinal, finding #995). -/
def numAV : AVal → Bool
  | .num i => i.lo.isSome || i.hi.isSome
  | .ofTy (.range ..) | .ofTy (.enum ..) | .ofTy .integral | .lit .. => true
  | _ => false

/-- The atom is known to hold a number: its path, or for a product atom both factors' paths
(finding #875). -/
def numA (st : AState) (a : Atom) : Bool :=
  match mulDec a with
  | some (a1, a2) => numAV (pathAV st a1) && numAV (pathAV st a2)
  | none => numAV (pathAV st a)

/-- Every atom of the fact is known to hold a number. -/
def guarded (st : AState) (f : Lin) : Bool := f.ts.all fun p => isCallA p.1 || numA st p.1

/-- The atoms' intervals from the state (an empty one is widened to `top`; a call atom's and
a product atom's is `top`). -/
def boxOf (st : AState) : Box := fun a =>
  let i := (pathAV st a).itv
  if isCallA a || isMulA a || i.isEmpty then .top else i

/-- The bounds of the step `x = x + e'` (`neg`: `x = x - e'`) adds to `x`: the relational interval
of `e'` from the facts and the state, negated when subtracted. -/
def incBounds (p : Program) (fs : Facts) (st : AState) (e' : Expr) (neg : Bool) : Option Int × Option Int :=
  let it := relItv p fs (boxOf st) e'
  if neg then (it.hi.map (- ·), it.lo.map (- ·)) else (it.lo, it.hi)

/-- The facts of condition `c` evaluated to `b`: `l <= r`, `l < r` either way, `l == r` true,
`and` true, `or` false, `not`. -/
def condF (pg : Program) : Expr → Bool → Facts
  | .prim .le [l, r], true => diffFact pg l r 0
  | .prim .le [l, r], false => diffFact pg r l (-1)
  | .prim .lt [l, r], true => diffFact pg l r (-1)
  | .prim .lt [l, r], false => diffFact pg r l 0
  | .prim .and [p, q], true => condF pg p true ++ condF pg q true
  | .prim .or [p, q], false => condF pg p false ++ condF pg q false
  | .prim .not [p], b => condF pg p !b
  -- `l == r` taken true: equal values have equal numbers (value equality is structural,
  -- `LawfulBEq Val`), so `l - r ≤ 0` and `r - l ≤ 0`
  | .prim .eq [l, r], true => diffFact pg l r 0 ++ diffFact pg r l 0
  | .call f args, b => match callAtomB pg f args with
    | some a => [(Lin.atom a).sub (.const (if b then 1 else 0)),
        ((Lin.atom a).sub (.const (if b then 1 else 0))).scale (-1)]
    | none => []
  | _, _ => []

/-- The guarded facts of `c` evaluated to `b` in state `st`. -/
def condFacts (p : Program) (st : AState) (c : Expr) (b : Bool) : Facts := (condF p c b).filter (guarded st)

/-- The exponents `e` of the powers `2 ** (e - 1)` that an evaluation of the integer expression
evaluates: through `+`, `-`, `*` (each evaluates both operands) and negation (finding #996). -/
def powHalfL : Expr → List Expr
  | .prim .ipow [.val (.int 2), .prim .sub [e, .val (.int 1)]] => [e]
  | .prim .add [a, b] => powHalfL a ++ powHalfL b
  | .prim .sub [a, b] => powHalfL a ++ powHalfL b
  | .prim .mul [a, b] => powHalfL a ++ powHalfL b
  | .prim .neg [a] => powHalfL a
  | _ => []

/-- The exponents `e` of the powers `2 ** (e - 1)` that condition `c` evaluated to `b` evaluated:
in the operands of a comparison, through `and` taken true and `or` taken false (both operands
ran) and `not`. -/
def powHalfC : Expr → Bool → List Expr
  | .prim .le [l, r], _ => powHalfL l ++ powHalfL r
  | .prim .lt [l, r], _ => powHalfL l ++ powHalfL r
  | .prim .eq [l, r], _ => powHalfL l ++ powHalfL r
  | .prim .and [p, q], true => powHalfC p true ++ powHalfC q true
  | .prim .or [p, q], false => powHalfC p false ++ powHalfC q false
  | .prim .not [p], b => powHalfC p !b
  | _, _ => []

/-- `2 ** e = 2 · 2 ** (e - 1)` over the power atoms of an atom `e` read from no key, as two
facts: where `2 ** (e - 1)` evaluated, `e` holds a natural number at least 1, so both atoms read
powers of two, the first twice the second. -/
def powRel (e : Expr) : Facts :=
  match atomOf e with
  | some a => if isKey a.1 then [] else
      let d := (Lin.atom (a.1, a.2 ++ [powF])).sub ((Lin.atom (a.1, a.2 ++ [powFm])).scale 2)
      [d, d.scale (-1)]
  | none => []

/-- The power relations of condition `c` evaluated to `b` (finding #996). -/
def powRels (c : Expr) (b : Bool) : Facts := (powHalfC c b).flatMap powRel

/-- The value of `e` met with its relational interval, for an integer interval with a bound. -/
def relMeet (p : Program) (fs : Facts) (st : AState) (e : Expr) : AVal → AVal
  | .num i => if i.lo.isSome || i.hi.isSome then .num (i.meet (relItv p fs (boxOf st) e)) else .num i
  | v => v

/-- The facts `x = e` once `x` is bound to the value of `e` (a declaration, an assignment):
`x - e <= 0` and `e - x <= 0`, when `e` is linear, does not mention `x`, and `e`'s abstract
value `v` is known to be a number (binding a number keeps it, so the atom `x` reads it). -/
def linEqFacts (p : Program) (x : String) (e : Expr) (v : AVal) : Facts :=
  match linOf p e with
  | some l => if !l.mentions x && numAV v then
      let d := (Lin.atom (x, [])).sub l
      [d, d.scale (-1)]
    else []
  | none => []

/-- `x = quotient(y, c)` of a linear `y` not mentioning `x` by a positive literal `c`:
`c·x ≤ y ≤ c·x + c - 1` (Euclidean division, finding #909). -/
def quotFacts (p : Program) (x : String) : Expr → Facts
  | .prim .quot [y, .val (.int c)] =>
      match linOf p y with
      | some l => if 0 < c && !l.mentions x then
          let q := (Lin.atom (x, [])).scale c
          [q.sub l, (l.sub q).add (.const (1 - c))]
        else []
      | none => []
  | _ => []

/-- The facts of `x = e` once `x` is bound to `e`'s value: `x = e` for a linear `e`
(`linEqFacts`), the quotient's bounds (`quotFacts`). -/
def eqFacts (p : Program) (x : String) (e : Expr) (v : AVal) : Facts :=
  quotFacts p x e ++ linEqFacts p x e v

end RelDom

/-- `not` of a Boolean known exactly (finding #1329). -/
def notA : AVal → AVal
  | .bool b => .bool (!b)
  | _ => .top

/-- `and` over Booleans known exactly (finding #1329): an operand known as `FALSE` decides it either
way, since `and` stops at the first operand that does (R-09-SHORT-1). -/
def andA : AVal → AVal → AVal
  | .bool false, _ => .bool false
  | _, .bool false => .bool false
  | .bool true, .bool true => .bool true
  | _, _ => .top

/-- `or`, dually. -/
def orA : AVal → AVal → AVal
  | .bool true, _ => .bool true
  | _, .bool true => .bool true
  | .bool false, .bool false => .bool false
  | _, _ => .top

/-- The pure part of abstract evaluation, used by path conditions: no
obligations, and calls are opaque (their results are only their declared
types, which the full evaluation uses). -/
def peval (st : AState) : Expr → AVal
  | .val v => avalOf v
  | .var x => st.get x
  | .prim .add [a, b] => .num ((peval st a).itv.add (peval st b).itv)
  | .prim .sub [a, b] => .num ((peval st a).itv.sub (peval st b).itv)
  | .prim .mul [a, b] => .num ((peval st a).itv.mul (peval st b).itv)
  | .prim .neg [a] => .num (peval st a).itv.neg
  -- an integer power with a run-time exponent (finding #991): an evaluation that succeeds has a
  -- non-negative exponent, so the power lies in `Itv.ipow` from at least `0`
  | .prim .ipow [a, b] => .num ((peval st a).itv.ipow (max 0 ((peval st b).itv.lo.getD 0)) (peval st b).itv.hi)
  -- the Euclidean quotient by a positive literal (finding #996): monotone in the dividend
  | .prim .quot [a, .val (.int c)] =>
      if 0 < c then
        match (peval st a).itv.lo, (peval st a).itv.hi with
        | some w, some x => .num (.range (w / c) (x / c))
        | _, _ => .top
      else .top
  -- the Euclidean remainder of two integers known exactly (finding #996)
  | .prim .rem [a, b] =>
      match (peval st a).itv.lo, (peval st a).itv.hi, (peval st b).itv.lo, (peval st b).itv.hi with
      | some x, some x', some k, some k' =>
          if x = x' ∧ k = k' ∧ k ≠ 0 then .num (.pt (x.emod k)) else .top
      | _, _, _, _ => .top
  | .prim .count [a] => match peval st a with
    | .coll l _ | .dict l _ _ _ => .num l
    | _ => .num .len
  | .prim .mapAt [a, _] => match peval st a with
    | .dict _ _ v _ => v
    | _ => .top
  | .prim .index [a, _] => match peval st a with
    | .coll _ v => v
    | _ => .top
  -- `not`, `and`, `or` over Booleans known exactly (finding #1329); `and` and `or` stop at the
  -- first operand that decides them (R-09-SHORT-1), and a result that is evaluated is one an
  -- operand known as `FALSE` (`TRUE` for `or`) gives either way
  | .prim .not [a] => notA (peval st a)
  | .prim .and [a, b] => andA (peval st a) (peval st b)
  | .prim .or [a, b] => orA (peval st a) (peval st b)
  -- a field of a record: what the record's abstraction knows of it (fields are
  -- immutable, R-07-IMMUT-1, so it is the field's value wherever the record is)
  | .field r f => match peval st r with
    | .record fs => (fs.lookup f).getD .top
    | _ => .top
  -- proof mode (finding #910): a constant read is its initialiser, a conversion that succeeds
  -- its operand (in the same format); a typed opaque value is in its declared type, as `aexpr`
  -- evaluates it (finding #837)
  | .opaque ty args _ typed ob conv scale inl _ =>
      let typedV : AVal := if typed && ob.isNone && !conv && !inl then
          (match ty with | some t => topOf t | none => .top) else .top
      match args with
      | [a] => if RelDom.opaqueSees ty conv scale inl then peval st a else typedV
      | _ => typedV
  | _ => .top

/-- A record's fields with field `f` known as `v` (the first field of that name, the one a
read finds). -/
def setFieldAV : List (String × AVal) → String → AVal → List (String × AVal)
  | [], _, _ => []
  | (g, a) :: fs, f, v => if f == g then (g, v) :: fs else (g, a) :: setFieldAV fs f v

/-- Narrow the length of a collection inside a record, keeping its siblings. -/
def narrowCollectionPath (i : Itv) : List String → AVal → Option AVal
  | [], .coll l el => let k := l.meet i; if k.isEmpty then none else some (.coll k el)
  | [], .dict l ka va hs => let k := l.meet i; if k.isEmpty then none else some (.dict k ka va hs)
  | f :: path, .record fs => match fs.lookup f with
    | some a => (narrowCollectionPath i path a).map (fun a' => .record (setFieldAV fs f a'))
    | none => some (.record fs)
  | _, a => some a

/-- Find the variable at the base of the collection field projection. -/
def narrowCollectionField (st : AState) (i : Itv) : Expr → List String → Option AState
  | .var x, path => (narrowCollectionPath i path (st.get x)).map (st.set x)
  | .field base f, path => narrowCollectionField st i base (f :: path)
  | _, _ => some st

/-- The integers `x` with `k * x` in `i`, for `k > 0`: the ends divided by `k`, rounded inward. -/
def Itv.divBy (i : Itv) (k : Int) : Itv := ⟨i.lo.map (fun l => -((-l) / k)), i.hi.map (· / k)⟩

/-- Narrow the integer known of an expression that names a variable, a number field of a
record variable, or the length of a variable's collection, to `i`. `none` if that is empty. -/
def narrowTo1 (st : AState) (e : Expr) (i : Itv) : Option AState :=
  match e with
  | .var x => match st.get x with
    | .num j => let k := j.meet i; if k.isEmpty then none else some (st.set x (.num k))
    -- an `Integral` of no known bound narrows to the interval (finding #906)
    | .ofTy .integral => let k := Itv.top.meet i; if k.isEmpty then none else some (st.set x (.num k))
    | _ => some st
  | .prim .count [.var x] => match st.get x with
    | .coll l el => let k := l.meet i; if k.isEmpty then none else some (st.set x (.coll k el))
    | .dict l ka va hs => let k := l.meet i; if k.isEmpty then none else some (st.set x (.dict k ka va hs))
    | _ => some st
  | .prim .count [.field base f] =>
      if ((peval st e).itv.meet i).isEmpty then none else narrowCollectionField st i base [f]
  -- a number field of a record variable (finding #803; fields are immutable, R-07-IMMUT-1)
  | .field (.var x) f => match st.get x with
    | .record fs => match fs.lookup f with
      | some (.num j) => let k := j.meet i
          if k.isEmpty then none else some (st.set x (.record (setFieldAV fs f (.num k))))
      | _ => some st
    | _ => some st
  | _ =>
      -- not a variable: still infeasible if it cannot meet `i`
      if ((peval st e).itv.meet i).isEmpty then none else some st

/-- `narrowTo1`, and through a product by a positive literal (`count(xs) * 8 >= n`, finding #996):
`k * e` in `i` puts `e` in `i` divided by `k`. -/
def narrowTo (st : AState) (e : Expr) (i : Itv) : Option AState :=
  match e with
  | .prim .mul [a, .val (.int k)] => if 0 < k then narrowTo1 st a (i.divBy k) else narrowTo1 st e i
  | .prim .mul [.val (.int k), a] => if 0 < k then narrowTo1 st a (i.divBy k) else narrowTo1 st e i
  | _ => narrowTo1 st e i

/-- The keys of a float known by its keys; nothing for anything else. -/
def AVal.keys : AVal → Itv
  | .flt _ l h => .range l h
  | _ => .top

/-- The tighter of a lower key bound and an optional one; likewise for upper bounds. -/
def keyLo (l : Int) : Option Int → Int
  | some a => max l a
  | none => l
def keyHi (h : Int) : Option Int → Int
  | some b => min h b
  | none => h

/-- Narrow the keys of a float variable to `i`; `none` if that is empty. -/
def narrowKey (st : AState) (e : Expr) (i : Itv) : Option AState :=
  match e with
  | .var x => match st.get x with
    | .flt f l h =>
        if keyHi h i.hi < keyLo l i.lo then none else some (st.set x (.flt f (keyLo l i.lo) (keyHi h i.hi)))
    | _ => some st
  | _ => some st

/-- Is `e` known to be exactly the single value `k` (both ends of its
interval are `k`)? -/
def pinned (st : AState) (e : Expr) (k : Int) : Bool :=
  match (peval st e).itv.lo, (peval st e).itv.hi with
  | some a, some b => a == k && b == k
  | _, _ => false

/-- Narrow a variable known to differ from the single value `i`: only an
endpoint can move (intervals cannot have holes). Any other expression is
still infeasible when it is known to be that very value (finding #459), as
in `narrowTo`. -/
def exclude (st : AState) (e : Expr) (i : Itv) : Option AState :=
  match e, i.lo, i.hi with
  | .var x, some k, some k' =>
      if k != k' then some st else
      match st.get x with
      | .num j =>
          let j := if j.lo == some k then { j with lo := some (k + 1) } else j
          let j := if j.hi == some k then { j with hi := some (k - 1) } else j
          if j.isEmpty then none else some (st.set x (.num j))
      | _ => some st
  -- `count(x) <> k`: the length of a variable's collection excludes an end of its interval
  -- (`count(xs) == 0` taken false gives `count(xs) >= 1`, finding #907 item 5)
  | .prim .count [.var x], some k, some k' =>
      if k != k' then some st else
      match st.get x with
      | .coll j el =>
          let j := if j.lo == some k then { j with lo := some (k + 1) } else j
          let j := if j.hi == some k then { j with hi := some (k - 1) } else j
          if j.isEmpty then none else some (st.set x (.coll j el))
      | .dict j ka kv hs =>
          let j := if j.lo == some k then { j with lo := some (k + 1) } else j
          let j := if j.hi == some k then { j with hi := some (k - 1) } else j
          if j.isEmpty then none else some (st.set x (.dict j ka kv hs))
      | _ => if pinned st e k then none else some st
  | _, some k, some k' => if k == k' && pinned st e k then none else some st
  | _, _, _ => some st

/-- The one value an abstract value admits, when it is known exactly: a Boolean
(finding #460) or an enumeration literal (finding #971). -/
def AVal.exact : AVal → Option Val
  | .bool b => some (.bool b)
  | .lit e o => some (.lit e o)
  | _ => none

/-- An enumeration value known as the literals at `ords`, or the single one (`lit`), or none. -/
def mkLits (nm : String) : List Nat → Option AVal
  | [] => none
  | [o] => some (.lit nm o)
  | os => some (.lits nm os)

/-- What a variable (or a field of a record variable) known as `cur` is known as once it compared
`same` (equal, or unequal) to the value `rv` that is known exactly as `rav` (findings #460, #971,
#1329): equal, it is known as `rav` (`none` when `cur` excludes it); unequal to an enumeration literal,
it is known as the literals of its enumeration (or of its `lits`) but that one (`none` when none is
left). -/
def narrowExact (rv : Val) (rav : AVal) (same : Bool) (cur : AVal) : Option AVal :=
  match same, rv with
  | true, .lit nm c => match cur with
      | .lits e os => if e == nm && os.contains c then some rav else none
      | _ => some rav
  | false, .lit nm c => match cur with
      | .ofTy (.enum e lits) =>
          if e == nm then mkLits nm ((List.range lits.length).filter (· != c)) else some cur
      -- a subset of an enumeration keeps the positions of its window (finding #2780)
      | .ofTy (.enumSub e lits w) =>
          if e == nm then mkLits nm ((List.range lits.length).filter fun k => subHas lits w k && k != c)
          else some cur
      | .lits e os => if e == nm then mkLits nm (os.filter (· != c)) else some cur
      | _ => some cur
  | true, _ => some rav
  | false, _ => some cur

/-- A variable, or a field of a record variable (fields are immutable, R-07-IMMUT-1), known as `f` of
what the state knows of it (`none`: no value is possible); any other expression keeps the state. -/
def updPath (st : AState) (l : Expr) (f : AVal → Option AVal) : Option AState :=
  match l with
  | .var x => (f (st.get x)).map (st.set x)
  | .field (.var x) g => match st.get x with
    | .record fs => (f ((fs.lookup g).getD .top)).map fun a => st.set x (.record (setFieldAV fs g a))
    | _ => some st
  | _ => some st

/-- `l == r` is `same` (`l <> r` when `same` is false), for values known exactly
(`AVal.exact`: Booleans, enumeration literals): two known sides decide it, and a
variable equal to a known side is known as it (findings #460, #971). Anything
else is left to the interval narrowing. -/
def refineBoolEq (st : AState) (l r : Expr) (same : Bool) : Option AState :=
  match (peval st l).exact, (peval st r).exact with
  | some a, some c => if (a == c) == same then some st else none
  | none, some rv => updPath st l (narrowExact rv (peval st r) same)
  | some rv, none => updPath st r (narrowExact rv (peval st l) same)
  | none, none => some st

/-- `l == r` is `same`, where one side is the literal `NONE` and the other a
variable: the variable is `NONE` (`same`), or present (`x?`, R-08-CHECK-1);
the path is infeasible if it is known to be the other. -/
def AVal.isBot : AVal → Bool
  | .bot => true
  | _ => false

def noneVar (st : AState) (x : String) (same : Bool) : Option AState :=
  match st.get x, same with
  | .present _, true => none
  | .opt _, true => some (st.set x (.opt .bot))
  | .opt e, false => if e.isBot then none else some (st.set x (.present e))
  | _, _ => some st

def refineNone (st : AState) (l r : Expr) (same : Bool) : Option AState :=
  match l, r with
  | .var x, .val .none => noneVar st x same
  | .val .none, .var x => noneVar st x same
  | _, _ => some st

/-- Below / above an interval: `lt i` is everything strictly below some
value of `i`, and so on. -/
def below (i : Itv) (strict : Bool) : Itv :=
  { hi := i.hi.map (fun h => if strict then h - 1 else h) }
def above (i : Itv) (strict : Bool) : Itv :=
  { lo := i.lo.map (fun l => if strict then l + 1 else l) }

/-- `l < r` (strict) or `l <= r` of two literals of one enumeration known exactly: decided by
their ordinals (`cmpVal`, finding #995). Anything else is left to the interval narrowing. -/
def ordLess (st : AState) (l r : Expr) (strict : Bool) : Option AState :=
  match (peval st l).exact, (peval st r).exact with
  | some (.lit e a), some (.lit f c) =>
      if e == f && !(if strict then decide (a < c) else decide (a ≤ c)) then none else some st
  | _, _ => some st

/-- `l < r` (strict) or `l <= r`: narrow both sides. -/
def narrowLess (st : AState) (l r : Expr) (strict : Bool) : Option AState := do
  let st ← ordLess st l r strict
  let st ← narrowTo st l (below (peval st r).itv strict)
  let st ← narrowTo st r (above (peval st l).itv strict)
  -- floats, by key (finding #480): `l < r` on floats is `fltKey l < fltKey r`, both not NaN
  let st ← narrowKey st l (below (peval st r).keys strict)
  narrowKey st r (above (peval st l).keys strict)

/-- Assume `c` evaluates to `b`; `none` when that cannot happen. This is the
path-sensitivity of R-00-VERIFY-5: `if` and `while` conditions, and the
left operand of `and` / `or` for the right one. -/
def refine (st : AState) : Expr → Bool → Option AState
  | .val (.bool v), b => if v == b then some st else none
  | .prim .not [c], b => refine st c (!b)
  | .prim .and [a, c], true => do refine (← refine st a true) c true
  | .prim .and [a, c], false =>
      joinOpt (refine st a false) ((refine st a true).bind (refine · c false))
  | .prim .or [a, c], true =>
      joinOpt (refine st a true) ((refine st a false).bind (refine · c true))
  | .prim .or [a, c], false => do refine (← refine st a false) c false
  | .prim .lt [l, r], true => narrowLess st l r true
  | .prim .lt [l, r], false => narrowLess st r l false
  | .prim .le [l, r], true => narrowLess st l r false
  | .prim .le [l, r], false => narrowLess st r l true
  | .prim .eq [l, r], true => do
      let st ← refineBoolEq st l r true
      let st ← refineNone st l r true
      let st ← narrowTo st l (peval st r).itv
      narrowTo st r (peval st l).itv
  | .prim .ne [l, r], false => do
      let st ← refineBoolEq st l r true
      let st ← refineNone st l r true
      let st ← narrowTo st l (peval st r).itv
      narrowTo st r (peval st l).itv
  | .prim .ne [l, r], true | .prim .eq [l, r], false => do
      let st ← refineBoolEq st l r false
      let st ← refineNone st l r false
      let st ← exclude st l (peval st r).itv
      exclude st r (peval st l).itv
  -- a Boolean variable as a condition: known to be `b` on this path, and the
  -- path is infeasible if it is known to be `!b` (finding #460)
  | .var x, b => match st.get x with
    | .bool v => if v == b then some st else none
    | _ => some (st.set x (.bool b))
  -- a Boolean field of a record variable as a condition (finding #1329): known to be `b` on
  -- this path, and the path is infeasible if it is known to be `!b` (fields are immutable,
  -- R-07-IMMUT-1)
  | .field (.var x) f, b => match st.get x with
    | .record fs => match fs.lookup f with
      | some (.bool v) => if v == b then some st else none
      | _ => some (st.set x (.record (setFieldAV fs f (.bool b))))
    | _ => some st
  -- proof mode (finding #910): a Boolean constant is its initialiser
  | .opaque _ [a] _ _ _ _ _ true _, b => refine st a b
  | _, _ => some st

/-- `c` is proven: assuming it false is infeasible. -/
def proven (st : AState) (c : Expr) : Bool := (refine st c false).isNone

def assumeAll (st : AState) (cs : List Expr) : Option AState :=
  cs.foldlM (fun s c => refine s c true) st

/-! ## Predicate calls in conditions (findings #803, #1340, R-11-REQUIRE-1, R-02-CONV-2)

A contract or a branch condition stated through a Boolean predicate (`require is_reading(i)`)
is read as the predicate's condition with the arguments for the parameters. A *predicate* is a
function of the program whose body is the single statement `return c`, with a `Boolean`
result, no `require`, parameters whose binding returns the argument unchanged (`idConf`:
ranges, `Integral`, decimals, `Boolean`, enumerations, and records of those, R-02-CONV-2), and
`c` in the predicate fragment over its parameters (`flatX`: literals, enumeration literals
included, the parameters, field reads, `+ - *`, negation, comparisons, `not`, `and`, `or`, and
a call of another predicate on arguments that are field paths over the parameters, to the depth
`predDepth`; one that calls itself runs out of the depth and is no predicate; a predicate another
predicate calls has no `ensure`, so that a call of it signals no `return`). A call of it whose
arguments are field paths (`config_ok(s.cfg)`) that yields `b` has bound each parameter to its
argument's value and evaluated `c` there to `b`, so `c`, its calls read the same way, with each
parameter replaced by its argument (`substE`, `callK`) evaluates to `b` in the caller's frame
(`expandC1_run`, `PredFrag.lean`). `expandC1` performs that reading at the top of a condition and
`expandC` at every operand of `not`/`and`/`or` (finding #802); the analysis applies it where a
condition is assumed or proven (`acheckAll`, `refineF`, `proveEnsures`, `reqAt1`, `callResult`).
The call itself is still analysed as a call by `aexpr` (its argument bindings stay obligations). -/

/-- A type whose binding returns the value it checks unchanged: a range, `Integral`, a
decimal, `Boolean` (R-02-CONV-2). -/
def _root_.Core.Ty.scalarId : Ty → Bool
  | .range .. | .integral | .decimal .. | .boolean => true
  | _ => false

mutual
/-- A predicate's parameter type: a scalar of `scalarId`, or a record (a group, a class, a
scalar class) of such fields, a field that is itself a record included (finding #1338: a group
holding a group, to any depth). -/
def _root_.Core.Ty.idConf : Ty → Bool
  | .record _ fts => Ty.idConfFs fts
  | .enum .. => true
  | t => t.scalarId
/-- `Ty.idConf` of every field type. -/
def _root_.Core.Ty.idConfFs : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fts => t.idConf && Ty.idConfFs fts
end

/-- The predicate fragment over the parameters `ps`. -/
def predOk (ps : List String) : Expr → Bool
  | .val (.int _) | .val (.bool _) | .val (.lit ..) => true
  | .var x => ps.contains x
  | .field e _ => predOk ps e
  | .prim op [a] => (op == .neg || op == .not) && predOk ps a
  | .prim op [a, b] =>
      (op == .add || op == .sub || op == .mul || op == .lt || op == .le || op == .eq || op == .ne ||
        op == .and || op == .or) && predOk ps a && predOk ps b
  | _ => false

/-- The header of a predicate (R-11-REQUIRE-1): a function of the program whose body is the single
statement `return c`, with a `Boolean` result, no `require`, parameters whose binding returns the
argument unchanged (`idConf`), and (when another predicate calls it, `nested`) no `ensure`. Its
condition `c`. -/
def predHdr (fn : Fn) (nested : Bool) : Option Expr :=
  -- an external function that carries a body (its own, or the interface's `is e` record, finding #902)
  -- is read like any predicate; one without a body falls to `none` through the `match`
  match fn.body, fn.result with
  | [.ret c], some .boolean =>
      if fn.require.isEmpty && (!nested || fn.ensure.isEmpty) && fn.params.all (·.ty.idConf)
      then some c else none
  | _, _ => none

/-- A field path (a variable or a field of a path) over the variables `ok` accepts, or a literal
(an integer, a Boolean or an enumeration literal, finding #814: `permitted(r, ArchiveLog)`). -/
def isPath (ok : String → Bool) : Expr → Bool
  | .var x => ok x
  | .field e _ => isPath ok e
  | .val (.int _) | .val (.bool _) | .val (.lit ..) => true
  | _ => false

/-- Each variable of the fragment replaced by the expression `σ` gives it (a variable `σ` does
not name stays); the first entry of a name wins. The fragment's other forms are kept. -/
def substE (σ : List (String × Expr)) : Expr → Expr
  | .var x => (σ.lookup x).getD (.var x)
  | .field e f => .field (substE σ e) f
  | .prim op [a] => .prim op [substE σ a]
  | .prim op [a, b] => .prim op [substE σ a, substE σ b]
  | e => e

/-- The predicate fragment with calls (finding #1340), flattened: the condition `c` over the
parameters `ps` as a call-free fragment expression, where a call is read by `κ` (when each
argument is a field path over `ps`). `none` when `c` is outside the fragment. -/
def flatX (κ : String → List Expr → Option Expr) (ps : List String) : Expr → Option Expr
  | .val v => match v with
      | .int _ | .bool _ | .lit .. => some (.val v)
      | _ => none
  | .var x => if ps.contains x then some (.var x) else none
  | .field e f => (flatX κ ps e).map (.field · f)
  | .prim op [a] =>
      if op == .neg || op == .not then (flatX κ ps a).map (fun a' => .prim op [a']) else none
  | .prim op [a, b] =>
      if op == .add || op == .sub || op == .mul || op == .lt || op == .le || op == .eq || op == .ne ||
        op == .and || op == .or then
        (flatX κ ps a).bind fun a' => (flatX κ ps b).map fun b' => .prim op [a', b']
      else none
  | .call g args => if args.all (isPath ps.contains) then κ g args else none
  | _ => none

/-- How many predicates may nest: a call of a predicate whose condition calls a predicate whose
condition calls one, to this depth (a predicate calling itself runs out of it and is not
unfolded). -/
def predDepth : Nat := 5

/-- The call of the predicate `g` on arguments `args` (field paths over the caller's variables) as
a call-free condition over those variables (finding #1340): `g`'s condition, its calls read the
same way to the depth `d`, with each parameter replaced by its argument. -/
def callK (p : Program) : Nat → Bool → String → List Expr → Option Expr
  | 0, _, _, _ => none
  | d + 1, nested, g, args =>
      (p.fns.find? (·.name == g)).bind fun fn =>
        (predHdr fn nested).bind fun c =>
          if fn.params.length = args.length then
            (flatX (callK p d true) (fn.params.map (·.name)) c).map fun b =>
              substE ((fn.params.map (·.name)).zip args) b
          else none

/-- A call of a predicate of `p` whose arguments are field paths, as the predicate's condition
over those paths (`callK`); any other condition unchanged. -/
def expandC1 (p : Program) (c : Expr) : Expr :=
  match c with
  | .call g args =>
      if args.all (isPath fun _ => true) then (callK p predDepth false g args).getD c else c
  | _ => c

/-- `expandC1` at every operand of `not`, `and` and `or` in a condition (finding #802): a
predicate call nested in a Boolean combination is read as its condition there too. The
analysis consumes the result through `refine`, which reads `not`/`and`/`or` operand by
operand, so each operand's reading needs only that operand's evaluation
(`refineX_sound`, `PredSound.lean`). -/
def expandC (p : Program) : Expr → Expr
  | .prim .not [a] => .prim .not [expandC p a]
  | .prim .and [a, b] => .prim .and [expandC p a, expandC p b]
  | .prim .or [a, b] => .prim .or [expandC p a, expandC p b]
  | c => expandC1 p c

/-- The facts of a condition that is, or combines with `and`, `or` and `not`, calls of predicates
(finding #1338, R-11-REQUIRE-1): a call is read as its predicate's condition over the arguments
(`expandC1`), and that condition gives its facts (`condF`), those over the fields of a group
holding groups (`c.cfg.keep <= 5`) included. A call of no predicate gives none. -/
def predCondF (p : Program) : Expr → Bool → RelDom.Facts
  | .prim .and [a, c], true => predCondF p a true ++ predCondF p c true
  | .prim .or [a, c], false => predCondF p a false ++ predCondF p c false
  | .prim .not [a], b => predCondF p a !b
  | .call f args, b => match expandC1 p (.call f args) with
      | .call _ _ => []
      | c' => RelDom.condF p c' b
  | _, _ => []

/-- The alternatives `refine` joins (finding #1328): the states reached where the condition `c`,
read through `expandC`, is `b`, one per way `or`/`and` can take that value, none of them
joined with another (`refine` joins them into one state and loses what only each alternative
knows: `r == Admin or r == Guard` leaves `r` known as neither). -/
def refineAlts (p : Program) (st : AState) : Expr → Bool → List AState
  | .prim .not [a], b => refineAlts p st a (!b)
  | .prim .and [a, c], true => (refineAlts p st a true).flatMap fun s => refineAlts p s c true
  | .prim .and [a, c], false =>
      refineAlts p st a false ++ (refineAlts p st a true).flatMap fun s => refineAlts p s c false
  | .prim .or [a, c], true =>
      refineAlts p st a true ++ (refineAlts p st a false).flatMap fun s => refineAlts p s c true
  | .prim .or [a, c], false => (refineAlts p st a false).flatMap fun s => refineAlts p s c false
  | c, b => (refine st (expandC1 p c) b).toList

/-! ## Calls, from the callee's contract (R-00-VERIFY-6) -/

/-- The callee's frame as the contract sees it: each parameter bound to its
argument (obligation 1) with its entry value `p'old`. -/
def calleeFrame (f : Fn) (args : List AVal) : P AState := do
  let mut st : AState := []
  for (p, v) in f.params.zip args do
    let v ← bindTo s!"argument {p.name} of {f.name}" p.ty v
    st := (p.name, p.ty, v) :: st
    st := (p.name ++ "'old", p.ty, v) :: st
  pure st

/-- Obligation 4 at a call: every `require` of the callee holds. -/
def proveRequires (f : Fn) (st : AState) : P Unit := do
  for r in f.require do
    unless proven st r do unproven s!"AssertError: require {repr r} of {f.name} at this call"

/-- What the caller may assume of a call's result: its declared type,
narrowed by `ensure`. -/
def callResult (p : Program) (f : Fn) (frame : AState) : AVal :=
  match f.result with
  | none => .top
  | some t =>
      let st := ("result", t, topOf t) :: frame
      match assumeAll st (f.ensure.map (expandC p)) with
      | some st => st.get "result"
      | none => .bot

/-- The context of one function's analysis. -/
structure PCx where
  prog : Program
  fn : Fn
  /-- Whether the relational facts are produced and consulted (finding #701); `Gen`
  turns them off to count the programs proven thanks to them. -/
  rel : Bool := true
  /-- The facts known where the expression is analysed (finding #701): `aexpr` meets each
  primitive application's interval with them, so a sum nested in a conversion or a call
  argument is bounded by a `require` over it. A statement sets them (`withF`) to its state's
  facts; conditions with no facts in scope (invariants, `ensure`, loop heads) set none. -/
  fs : RelDom.Facts := []

/-- The context with the facts `fs` in scope. -/
abbrev PCx.withF (fc : PCx) (fs : RelDom.Facts) : PCx := { fc with fs := fs }

/-- The facts of a function's `ensure`, each taken true. -/
def ensFacts (p : Program) (fn : Fn) : RelDom.Facts := fn.ensure.flatMap fun c =>
  RelDom.condF p c true ++
    (match fn.result with
    | some (.record name _) => if name.startsWith "Ret'" then predCondF p c true else []
    | _ => [])

/-! ### Pure calls evaluated at analysis time (finding #814 (b)(ii), (b)(iii))

A call atom whose arguments all have known values (keys, `#i:n` and `#c:g`, and the variables
of a valuation `σ`) is evaluated by running the callee with the bounded fuel `evalFuel`, with no
gateway (a pure function reaches none, `PureCall.pureSet`). A run that returns `v` is a witness
that a call on those values can return `v`; a pure call returns one value (`PureCall.call_det`),
so the atom reads `v`'s number in every frame where the arguments hold those values
(`EnsAtom.callVals_holds`). A run that fails or runs out of fuel gives no fact. -/

/-- The fuel of a call evaluated at analysis time. -/
def evalFuel : Nat := 64

/-- The value a call of `g` on `vs` returns when run at analysis time, if the run returns one. -/
def runRet (p : Program) (g : String) (vs : List Val) : Option Val :=
  match p.fns.find? (·.name == g) with
  | some fn => match (ExceptT.run (callFn ⟨p, noGateways⟩ evalFuel fn vs)).run { stack := evalFuel } with
    | (.ok (some v, _), _) => some v
    | _ => none
  | none => none

/-- An argument key's value at analysis time: an integer literal's, a pure nullary call's
(`runRet`), a variable's from `σ`. -/
def argEval (p : Program) (σ : List (String × Val)) (y : String) : Option Val :=
  if let some (x, fs) := RelDom.argPathDec y then
    fs.foldl RelDom.argFieldVal (σ.lookup x)
  else if RelDom.isKey y then
    match y.toList with
    | '#' :: 'c' :: ':' :: g =>
        if (PureCall.pureSet p).contains (String.ofList g) then runRet p (String.ofList g) [] else none
    | '#' :: 'i' :: ':' :: ds => (String.ofList ds).toInt?.map .int
    | _ => none
  else σ.lookup y

/-- The number a call atom reads of a value (`RelEval.atomNum`). -/
def valNum : Val → Option Int
  | .bool b => some (if b then 1 else 0)
  | .int m => some m
  | .dec u _ => some u
  | .lit _ o => some o
  | _ => none

/-- The number a call atom reads when evaluated at analysis time. -/
def callNum (p : Program) (σ : List (String × Val)) (a : RelDom.Atom) : Option Int :=
  if RelDom.isCallA a && (PureCall.pureSet p).contains a.1 then
    match a.2.tail.mapM (argEval p σ) with
    | some vs => (runRet p a.1 vs).bind valNum
    | none => none
  else none

/-- The facts `l = 0`. -/
def eqLin (l : RelDom.Lin) : RelDom.Facts := [l, l.scale (-1)]

/-- The evaluated call atoms of the facts `fs`, with their numbers. -/
def callNums (p : Program) (σ : List (String × Val)) (fs : RelDom.Facts) : List (RelDom.Atom × Int) :=
  fs.flatMap fun f => f.ts.filterMap fun q => (callNum p σ q.1).map (q.1, ·)

/-- The facts of the evaluated call atoms of `fs`: `a = m` for each, and `a - b = m - k` for each
two (a contradiction with one comparison of two of them is then a sum of two facts, `combos`). -/
def callVals (p : Program) (σ : List (String × Val)) (fs : RelDom.Facts) : RelDom.Facts :=
  let ks := callNums p σ fs
  ks.flatMap (fun am => eqLin ((RelDom.Lin.atom am.1).sub (RelDom.Lin.const am.2))) ++
    ks.flatMap fun am => ks.flatMap fun bk =>
      eqLin (((RelDom.Lin.atom am.1).sub (RelDom.Lin.atom bk.1)).sub (RelDom.Lin.const (am.2 - bk.2)))

/-- The value `return e` returns, bound to the result type `t`, when it is known at analysis time:
`e` is a pure call on keys (`argV`, `argPure`) that `runRet` evaluates. -/
def retKnown (p : Program) (t : Ty) : Expr → Option Val
  | .call g args =>
    if (PureCall.pureSet p).contains g && args.all (RelDom.argPure p) then
      match args.mapM RelDom.argV with
      | some ys => if ys.all RelDom.isKey then
          match ys.mapM (argEval p []) with
          | some vs => match runRet p g vs with
            | some w => match (ExceptT.run (conform t w)).run {} with
              | (.ok w', _) => some w'
              | _ => none
            | none => none
          | none => none
        else none
      | none => none
    else none
  | _ => none

/-- Does binding to `t` keep `count` (a list, a string)? -/
def _root_.Core.Ty.lenRen : Ty → Bool
  | .list _ => true
  | _ => false

/-- The type at a field path of `t` (finding #814 (c)(2)): `t` itself at `[]`, a field's type
at `f :: fs` of a record. A parameter's value holds a list or string at `fs` when its type does
there (`lenRen`), and binding keeps that length (`conformFields` binds field by field,
`ExprT7.conf_path`), so the length atom `(p, fs ++ [countF])` renames to the argument's. -/
def _root_.Core.Ty.atPath : Ty → List String → Option Ty
  | t, [] => some t
  | .record _ fts, f :: fs => match fts.lookup f with
    | some t => t.atPath fs
    | none => none
  | _, _ :: _ => none

/-- The renaming of a call: parameter name to the caller variable passed for it, with the
parameter's type. `names` gives, argument by argument, the variable it is, if any. -/
def argRen (f : Fn) (names : List (Option String)) : List (String × String × Ty) :=
  (f.params.zip names).filterMap fun pa => pa.2.map fun y => (pa.1.name, y, pa.1.ty)

/-- The variable an expression argument is. -/
def exprVar : Expr → Option String
  | .var y => some y
  | _ => none

/-- The variable a loan-call argument is: a lent variable or a variable passed by value. -/
def argVar : Arg → Option String
  | .loan x => some x
  | .value e => exprVar e

namespace RelDom

/-- The caller's key for a call atom's argument: a key that is no variable (`isKey`) itself (its
value reads no frame), a variable the renaming's variable, when the parameter's type binds a
value unchanged (`Ty.confId`) and the variable is no key. -/
def renArg (σ : List (String × String × Ty)) (y : String) : Option String :=
  if let some (x, fs) := argPathDec y then
    match σ.lookup x with
    | some (z, t) => if t.confId then argPath z fs else none
    | none => none
  else if isKey y then some y else
  match σ.lookup y with
  | some (z, t) => if t.confId && !isKey z then some z else none
  | none => none

/-- The caller's atom for a callee atom, through the renaming. A call atom renames each of its
arguments (`renArg`): the caller's variables hold the values the callee's parameters hold, so
the pure call returns the same value (findings #814, #819). A variable's atom renames when it
is the number itself, a length at a path of it, or a numeric field path of a parameter whose
type binds identically (`Ty.confId`, finding #856): the caller's variable holds the same value,
so every path reads the same number. A product atom renames factor by factor (finding #991):
each caller factor holds its callee factor's number, so their product is the same. -/
def renAtom0 (σ : List (String × String × Ty)) (a : Atom) : Option Atom :=
  match σ.lookup a.1 with
  | some (y, t) => if ((a.2 = [] ∨ (a.2 = [powF] ∧ isKey y = false)) ∧ t.numRen = true) ∨
      (a.2.getLast? = some countF ∧ powF ∉ a.2 ∧ powFm ∉ a.2 ∧ (t.atPath a.2.dropLast).map Ty.lenRen = some true) ∨
      (t.confId = true ∧ countF ∉ a.2 ∧ powF ∉ a.2 ∧ powFm ∉ a.2 ∧ (t.atPath a.2).map Ty.numRen = some true)
      then some (y, a.2) else none
  | none => none

/-- Two atoms form a product atom that splits back into them (finding #991). -/
def mulOK (a b : Atom) : Bool := mulDec (mulA a b) == some (a, b)

def renAtom (σ : List (String × String × Ty)) (a : Atom) : Option Atom :=
  if isCallA a then (a.2.tail.mapM (renArg σ)).map fun zs => (a.1, callF :: zs) else
  match mulDec a with
  | some (a1, a2) => match renAtom0 σ a1, renAtom0 σ a2 with
    | some b1, some b2 => if mulOK b1 b2 then some (mulA b1 b2) else none
    | _, _ => none
  | none => renAtom0 σ a

/-- A form renamed, when every atom of it renames. -/
def renLin (σ : List (String × String × Ty)) (l : Lin) : Option Lin :=
  (l.ts.mapM fun t => (renAtom σ t.1).map fun b => (b, t.2)).map fun ts => ⟨l.c, ts⟩

/-- The facts that rename, renamed. -/
def renFacts (σ : List (String × String × Ty)) (fs : Facts) : Facts := fs.filterMap (renLin σ)

/-! ### Facts multiplied by an atom at least 0 (finding #991)

A goal over a product atom `u·v` (`a * 2 ** n <= T'last`, `shift_left`'s `require`) is reached
from facts over its factor: `y ≤ m` and `w ≥ 0` give `y·w ≤ m·w`. `mulScale` multiplies each fact
over plain atoms that mentions one factor by the other, when that one is at least 0 in the box;
every product it forms splits back into its factors (`mulOK`), so it reads the product of their
values (`MulAgree`). -/

/-- The atom is at least 0 throughout the box. -/
def nonNeg (box : Box) (w : Atom) : Bool :=
  match (box w).lo with
  | some l => decide (0 ≤ l)
  | none => false

/-- The product of a term's atom and `w` (`w·b` when `left`), when it forms. -/
def scaleTerm (left : Bool) (w : Atom) (t : Atom × Int) : Option (Atom × Int) :=
  let xy := if left then (w, t.1) else (t.1, w)
  if mulOK xy.1 xy.2 then some (mulA xy.1 xy.2, t.2) else none

/-- `f` multiplied by `w`, when `w` is at least 0, `f` mentions `a` and every product forms: each
term `k·b` is `k·(b·w)` (`k·(w·b)` when `left`), the constant `c` the term `c·w`. -/
def scaleBy (box : Box) (left : Bool) (a w : Atom) (f : Lin) : Option Lin :=
  if nonNeg box w && f.ts.any (fun t => t.1 == a) then
    (f.ts.mapM (scaleTerm left w)).map fun ts => ⟨0, ts ++ [(w, f.c)]⟩
  else none

/-- For each product atom `u·v` of `gs`, the facts of `fs` multiplied by `v` (those mentioning
`u`) and by `u` (those mentioning `v`). -/
def mulScale (fs gs : Facts) (box : Box) : Facts :=
  ((gs.flatMap fun g => g.ts.filterMap fun t => mulDec t.1).eraseDups).flatMap fun uv =>
    fs.flatMap fun f => (scaleBy box false uv.1 uv.2 f).toList ++ (scaleBy box true uv.2 uv.1 f).toList

end RelDom

/-- Variables a block assigns or lends, at any depth. -/
def assignedIn (b : List Stmt) : List String :=
  (flattenBlock b).flatMap fun
    | .assign x _ => [x]
    | .loanCall _ args => args.filterMap fun | .loan x => some x | _ => none
    -- the map release/move step rebinds its map owner to the remaining entries
    | .mapRelease m _ => [m]
    | .mapClear m => [m]
    | .mapTake _ m _ _ => [m]
    | .mapPut m _ _ => [m]
    | .mapMerge a b _ => [a, b]
    -- a proof-mode statement (finding #910) assigns what it lists
    | .opaque _ as _ => as
    | _ => []

/-! ### A call's `ensure` at the binding of its result (findings #804, #756, R-11-ENSURE)

At `x = f(y1, …, yn)` whose callee returns a number, the callee's `ensure` is a fact over its
frame at the return: `result` holds the value `x` is bound to, and a parameter that the body
neither assigns nor lends still holds the value it was bound to, which is its argument's (a
number, or a list or string of the same length, R-02-CONV-2). The facts of each `ensure` taken
true, over `result` and such parameters, renamed to `x` and to the argument variables
(`ensRen`), hold after the binding (`CallFacts.callFacts_sound`): the call returned, so every
`ensure` evaluated to `true` there. A fact over any other atom of the callee is dropped. -/

/-- The renaming of a call's `ensure` at `x = f(…)`: `result` to `x`, and each parameter the
body neither assigns nor lends to the caller variable passed for it (`argRen`). -/
def ensRen (fn : Fn) (x : String) (t : Ty) (names : List (Option String)) : List (String × String × Ty) :=
  ("result", x, t) :: (argRen fn names).filter fun e => !((assignedIn fn.body).contains e.1)

/-- The caller name a call atom's argument key renames a parameter to: a variable (a name that is no
key, `RelDom.isKey`). A key `#c:g`, `#i:n` names no variable. -/
def argName (y : String) : Option String := if RelDom.isKey y then none else some y

/-- The name `result` reads as inside `atomEns`: a key, so no variable of any frame is it and no
argument renames to it. -/
def resKey : String := "#r"

/-- The facts of a function whose body is the single `return c` (finding #856 option (b)):
`result - c ≤ 0` and `c - result ≤ 0`, when `c` is a linear form in the call-free predicate
fragment over the parameters (`predOk`, so its run never returns early, `PredSound.frag_nr`)
that does not mention `result`. The body ran in the frame of the parameters, so `c` held the
returned number there (`EnsCond.bodyFacts_hold`); a call atom reads them like its `ensure`. -/
def bodyFacts (p : Program) (fn : Fn) : RelDom.Facts :=
  -- an external function that carries a body is read like any function (finding #902)
  match fn.body with
  | [.ret c] =>
      if predOk (fn.params.map (·.name)) c then
        match RelDom.linOf p c with
        | some l => if l.mentions "result" then [] else
            let d := (RelDom.Lin.atom ("result", [])).sub l
            [d, d.scale (-1)]
        | none => []
      else []
  | _ => []

/-- The `ensure` facts of a call atom (finding #814 item 3 and (c)(2), R-11-ENSURE-1,
R-11-PARAM): for the atom `a` of a call of a function `f` with a numeric result, the facts of
`f`'s `ensure` renamed as at a binding of the call (`ensRen`): `result` to the atom, and each
parameter the body does not assign whose argument is a caller variable to that variable (its
number, or a length at a path of it). The renaming takes `result` to the key `resKey`, which
then reads as `a`. Where the call atom occurs in a condition that evaluated, the call returned,
after every `ensure` evaluated to `true` in the frame where `result` holds the value the atom
reads and each such parameter its argument (`EnsCond.atomEns_holds`). The facts of a body
`return c` (`bodyFacts`) are read the same way. A fact over any other atom of the callee is
dropped. -/
def atomEns (p : Program) (a : RelDom.Atom) : RelDom.Facts :=
  if RelDom.isCallA a then
    match p.fns.find? (·.name == a.1) with
    | some fn => match fn.result with
      | some t => if t.numRen then
          (RelDom.renFacts (ensRen fn resKey t (a.2.tail.map argName)) (ensFacts p fn ++ bodyFacts p fn)).map fun l =>
            ⟨l.c, l.ts.map fun q => (if q.1 == (resKey, []) then a else q.1, q.2)⟩
          else []
      | none => []
    | none => []
  else []

/-- The `ensure` and body facts of the call atoms of `e`'s linear form (finding #856 (iii)). -/
def selfEns (p : Program) (e : Expr) : RelDom.Facts :=
  match RelDom.linOf p e with
  | some l => l.ts.flatMap fun q => atomEns p q.1
  | none => []

/-- The facts a call's value is met with (finding #856 (iii)): those in scope, or, when the
call atom has facts of its own (`selfEns`), the sums of two of them all (`RelDom.combos`), so a
chain through the atom's facts (`total_microseconds(d) = d.us`, `order_key(d) = d.us`) is one
fact. A call atom that occurs in no condition (a divisor) is bounded by them. -/
def callFs (p : Program) (fs : RelDom.Facts) (e : Expr) : RelDom.Facts :=
  if (selfEns p e).isEmpty then fs else RelDom.combos (fs ++ selfEns p e)

/-- The `ensure` facts of the call atoms of the facts `fs` (`atomEns`). -/
def callEns (p : Program) (fs : RelDom.Facts) : RelDom.Facts :=
  fs.flatMap fun f => f.ts.flatMap fun q => atomEns p q.1

/-- The facts of condition `c` evaluated to `b`, when the facts are on: the guarded facts of
`c` and the `ensure` facts of their call atoms. -/
def condFactsC (fc : PCx) (st : AState) (c : Expr) (b : Bool) : RelDom.Facts :=
  if fc.rel then RelDom.condFacts fc.prog st c b ++ callEns fc.prog (RelDom.condFacts fc.prog st c b) ++
    callVals fc.prog [] (RelDom.condFacts fc.prog st c b) ++ RelDom.powRels c b ++
    (predCondF fc.prog c b).filter (RelDom.guarded st) else []

/-- The facts of a function's `require`, each assumed true at the entry. -/
def reqFacts (fc : PCx) (st : AState) (cs : List Expr) : RelDom.Facts :=
  cs.flatMap fun c => condFactsC fc st c true

/-! ## The alternatives of a function's `require` (finding #1341, R-11-REQUIRE-6)

A `require` that is a disjunction (`s.latch == Locked or s.now < s.deadline`, or a predicate whose
condition has one) is assumed by `refine` as the join of its alternatives, which forgets which
alternative holds. The function body is instead analysed once per alternative, each with the facts
that alternative gives (`refineAltsP`, `entryAlts`). The alternatives together cover every frame
that satisfies the `require`s (`entryAlts_sound`, `EntryAlts.lean`), so a result proven on each
is proven. -/

/-- The alternatives of a condition with their relational facts (finding #1341): the states and
facts reached where `c` is `b`, one per way `or`/`and` can take that value (as `refineAlts`), each
leaf adding its own facts (`condFactsC`). -/
def refineAltsF (fc : PCx) (s : AFState) : Expr → Bool → List AFState
  | .prim .not [a], b => refineAltsF fc s a (!b)
  | .prim .and [a, c], true => (refineAltsF fc s a true).flatMap fun s' => refineAltsF fc s' c true
  | .prim .and [a, c], false =>
      refineAltsF fc s a false ++ (refineAltsF fc s a true).flatMap fun s' => refineAltsF fc s' c false
  | .prim .or [a, c], true =>
      refineAltsF fc s a true ++ (refineAltsF fc s a false).flatMap fun s' => refineAltsF fc s' c true
  | .prim .or [a, c], false => (refineAltsF fc s a false).flatMap fun s' => refineAltsF fc s' c false
  | c, b => (refine s.b (expandC1 fc.prog c) b).toList.map fun st' =>
      { b := st', f := s.f ++ condFactsC fc s.b c b }

/-- `refineAltsF` where a call of a predicate is read as its condition first (`expandC1`), so the
alternatives of the predicate's own `or`/`and` are kept apart too. -/
def refineAltsP (fc : PCx) (s : AFState) : Expr → Bool → List AFState
  | .prim .not [a], b => refineAltsP fc s a (!b)
  | .prim .and [a, c], true => (refineAltsP fc s a true).flatMap fun s' => refineAltsP fc s' c true
  | .prim .and [a, c], false =>
      refineAltsP fc s a false ++ (refineAltsP fc s a true).flatMap fun s' => refineAltsP fc s' c false
  | .prim .or [a, c], true =>
      refineAltsP fc s a true ++ (refineAltsP fc s a false).flatMap fun s' => refineAltsP fc s' c true
  | .prim .or [a, c], false => (refineAltsP fc s a false).flatMap fun s' => refineAltsP fc s' c false
  | c, b => refineAltsF fc s (expandC1 fc.prog c) b

/-- The most alternatives an entry is split into. -/
def maxEntryAlts : Nat := 8

/-- The cap of the second attempt (finding #1357): the alternatives of the `require`s are tried with
`maxEntryAlts` first, and, when the body is still unproven, with this. A state invariant of
six disjunctive clauses is 64 combinations. -/
def maxEntryAltsHigh : Nat := 64

/-- The number of alternatives `refineAltsP` builds for `c` taken `b`, at most (finding #1354): the
product and sum its `and`/`or` structure gives, a predicate call counted through its condition, a
leaf one. Computed from the condition alone, so a split past the cap is never built; the
fuel running out counts as past it. -/
def altBound (p : Program) : Nat → Expr → Bool → Nat
  | 0, _, _ => maxEntryAltsHigh + 1
  | n + 1, .prim .not [a], b => altBound p n a (!b)
  | n + 1, .prim .and [a, c], true => altBound p n a true * altBound p n c true
  | n + 1, .prim .and [a, c], false => altBound p n a false + altBound p n a true * altBound p n c false
  | n + 1, .prim .or [a, c], true => altBound p n a true + altBound p n a false * altBound p n c true
  | n + 1, .prim .or [a, c], false => altBound p n a false * altBound p n c false
  | n + 1, .call f args, b => match expandC1 p (.call f args) with
      | .call _ _ => 1
      | c' => altBound p n c' b
  | _, _, _ => 1

/-- The fuel of `altBound`: the nesting of an expanded condition. -/
def altFuel : Nat := 200

/-- One `require`'s split of each alternative; left unsplit if it would pass `maxEntryAlts`
(`altBound`, checked before anything is built). -/
def entryStep (fc : PCx) (cap : Nat) (as : List AFState) (r : Expr) : List AFState :=
  if as.length * altBound fc.prog altFuel r true ≤ cap then
    as.flatMap fun a => refineAltsP fc a r true
  else as

/-- The states the body of a function is analysed from: the entry state split by each `require`
in turn. -/
def entryAlts (fc : PCx) (cap : Nat) (s : AFState) (cs : List Expr) : List AFState :=
  cs.foldl (entryStep fc cap) [s]

/-- The facts `-count(q) ≤ 0` of the list and string parameters of `fn` at its entry (finding #1332,
stage D): a parameter holds a value, whose length is a natural number. -/
def nonnegCounts (fn : Fn) : RelDom.Facts :=
  (fn.params.filter fun q => q.ty.lenRen).map fun q =>
    (RelDom.Lin.atom (q.name, [RelDom.countF])).scale (-1)

/-- `l == r` proven by splitting its negation (finding #814 (c)(3)): `l < r` and `r < l` each
contradict the facts, and two different numbers of one kind are ordered one way or the other
(`num_ne`; decimals of two scales are never compared). -/
def eqSplit (fc : PCx) (fs : RelDom.Facts) (st : AState) : Expr → Bool
  | .prim .eq [l, r] =>
      RelDom.infeasible (fs ++ (RelDom.diffFact fc.prog l r (-1)).filter (RelDom.guarded st)) (RelDom.boxOf st) &&
        RelDom.infeasible (fs ++ (RelDom.diffFact fc.prog r l (-1)).filter (RelDom.guarded st)) (RelDom.boxOf st)
  | _ => false

/-- `c` is proven where the facts `fs` are in scope (finding #774): `proven`, or, when the
facts are on, assuming `c` false contradicts `fs` and the facts of `c` taken false in the box
of `st` (`RelDom.infeasible`). A loop invariant on entry is checked this way, so `k >= first`
holds right after `k: Integral = first`. -/
def provenF1 (fc : PCx) (fs : RelDom.Facts) (st : AState) (c : Expr) : Bool :=
  proven st c || (fc.rel && (RelDom.infeasibleWith fs (condFactsC fc st c false) (RelDom.boxOf st) ||
    eqSplit fc fs st c))

/-- `provenF1`, or a conjunction whose operands are each proven, or a disjunction one of whose
operands is (finding #995: `a and b` is `false` only when an operand is, `a or b` only when
both are, R-09-SHORT-1). -/
def provenF (fc : PCx) (fs : RelDom.Facts) (st : AState) : Expr → Bool
  | .prim .and [a, b] => (provenF fc fs st a && provenF fc fs st b) || provenF1 fc fs st (.prim .and [a, b])
  | .prim .or [a, b] => provenF1 fc fs st (.prim .or [a, b]) || provenF fc fs st a || provenF fc fs st b
  | c => provenF1 fc fs st c

/-- `provenF`, where a call of a predicate is also read as its condition (`expandC1`) and the
condition's `and`/`or` operands are each proven by the facts (finding #1341): an `ensure
inv(result)` is the predicate's conjunction of disjunctions, each of which the facts of the
alternative prove, though the call as a whole gives no fact when taken false. -/
def provenFP (fc : PCx) (fs : RelDom.Facts) (st : AState) : Expr → Bool
  | .prim .and [a, b] => (provenFP fc fs st a && provenFP fc fs st b) || provenF1 fc fs st (.prim .and [a, b])
  | .prim .or [a, b] => provenF1 fc fs st (.prim .or [a, b]) || provenFP fc fs st a || provenFP fc fs st b
  | .call f args => provenF1 fc fs st (.call f args) || provenF fc fs st (expandC1 fc.prog (.call f args))
  | c => provenF1 fc fs st c

/-- `provenF` where the facts each test uses are chosen by the expression tested, `mk c`
(finding #1357): an `ensure` over many atoms is tested operand by operand with the facts of each
operand's cone (`coneOf`), not with the facts of the whole return point. -/
def provenFm (fc : PCx) (mk : Expr → RelDom.Facts) (st : AState) : Expr → Bool
  | .prim .and [a, b] =>
      (provenFm fc mk st a && provenFm fc mk st b) || provenF1 fc (mk (.prim .and [a, b])) st (.prim .and [a, b])
  | .prim .or [a, b] =>
      provenF1 fc (mk (.prim .or [a, b])) st (.prim .or [a, b]) || provenFm fc mk st a || provenFm fc mk st b
  | c => provenF1 fc (mk c) st c

/-- `provenFP` with the facts of each test chosen by `mk` (finding #1357). -/
def provenFPm (fc : PCx) (mk : Expr → RelDom.Facts) (st : AState) : Expr → Bool
  | .prim .and [a, b] =>
      (provenFPm fc mk st a && provenFPm fc mk st b) || provenF1 fc (mk (.prim .and [a, b])) st (.prim .and [a, b])
  | .prim .or [a, b] =>
      provenF1 fc (mk (.prim .or [a, b])) st (.prim .or [a, b]) || provenFPm fc mk st a || provenFPm fc mk st b
  | .call f args =>
      provenF1 fc (mk (.call f args)) st (.call f args) || provenFm fc mk st (expandC1 fc.prog (.call f args))
  | c => provenF1 fc (mk c) st c

/-! ### A callee's `require` from the caller's facts (finding #779, R-11-REQUIRE-1)

At a call, each parameter whose argument is a caller variable `y` (an argument `y`, or a loan
of `y`) holds `y`'s value, bound to the parameter's type. A fact over such parameters is
therefore a fact over the caller's variables: the renaming `argRen` maps the parameter to `y`.
It covers the parameter itself when its type is numeric (binding a number returns it
unchanged) and its length `count(p)` when its type is a list or a string (binding keeps the
length); a fact over any other atom of the callee is dropped. -/

/-- One `require` `c` of a callee at a call: proven in the callee's frame, or, when the facts
are on, `c` taken false contradicts the caller's facts in scope with the facts of `c` false
renamed to the caller's variables, in the caller's box (finding #779). -/
def reqChk (fc : PCx) (st : AState) (σ : List (String × String × Ty)) (g : RelDom.Facts) : Bool :=
  RelDom.infeasibleWith (fc.fs ++ RelDom.mulScale fc.fs (RelDom.renFacts σ g) (RelDom.boxOf st))
    (RelDom.renFacts σ g) (RelDom.boxOf st)

/-- A callee `require` `l == r`, split as `eqSplit` splits a proof obligation (finding #1360): the
facts of `l < r` and of `r < l` in the callee's frame, each renamed to the caller's variables,
contradict the caller's facts; two different numbers of one kind are ordered one way or the other. -/
def reqEq (fc : PCx) (st : AState) (σ : List (String × String × Ty)) (frame : AState) : Expr → Bool
  | .prim .eq [l, r] =>
      reqChk fc st σ ((RelDom.diffFact fc.prog l r (-1)).filter (RelDom.guarded frame)) &&
        reqChk fc st σ ((RelDom.diffFact fc.prog r l (-1)).filter (RelDom.guarded frame))
  | _ => false

def reqAt1 (fc : PCx) (st : AState) (σ : List (String × String × Ty)) (frame : AState) (c : Expr) : Bool :=
  proven frame (expandC fc.prog c) ||
    (fc.rel && (reqChk fc st σ (condFactsC fc frame c false) || reqEq fc st σ frame c))

/-- `reqAt1`, or a conjunction `a and b` whose operands each hold (R-09-SHORT-1: it is `false`
only when one operand is). -/
def reqAt (fc : PCx) (st : AState) (σ : List (String × String × Ty)) (frame : AState) : Expr → Bool
  | .prim .and [a, b] =>
      reqAt1 fc st σ frame (.prim .and [a, b]) || (reqAt fc st σ frame a && reqAt fc st σ frame b)
  | c => reqAt1 fc st σ frame c

/-- Obligation 4 at a call: every `require` of the callee holds (`reqAt`). -/
def proveRequiresAt (fc : PCx) (st : AState) (σ : List (String × String × Ty)) (f : Fn) (frame : AState) :
    P Unit := do
  for r in f.require do
    unless reqAt fc st σ frame r do unproven s!"AssertError: require {repr r} of {f.name} at this call"

/-- An argument formerly read from the overwritten binding cannot name its old value. -/
def retainedArgName (x : String) (e : Expr) : Option String :=
  match Proof.exprVar e with
  | some y => if y = x then none else some y
  | none => none

/-- The facts a call's `ensure` gives at `x = e` (findings #804, #756): for a call of a function
whose result type is numeric, retain ensure facts on the result and arguments that survive the binding. -/
def callFacts (p : Program) (x : String) : Expr → RelDom.Facts
  | .call f args =>
      match p.fns.find? (·.name == f) with
      | some fn =>
          match fn.result with
          | some t =>
              if t.numRen then
                RelDom.renFacts (ensRen fn x t (args.map (retainedArgName x))) (ensFacts p fn)
              else []
          | none => []
      | none => []
  | _ => []

/-- At `x = f(y1, …, yn)` of a callee returning a list or string, or any other result that binds
identically (`Ty.confId`, a group: finding #1353), `x` of a type that binds identically (so `x`
holds the returned value): the callee's `ensure` facts renamed as `callFacts` renames them
(finding #996), so `count(f'result) == count(p)` is a fact over `count(x)` and the argument's
length, and `ensure group_invariant_of_g(f'result)` (R-04-INV-3), a call atom over `result`, is a
fact over the call atom of `x` (R-04-INV-7). -/
def lenCallFacts (p : Program) (x : String) (tx : Ty) : Expr → RelDom.Facts
  | .call f args =>
      match p.fns.find? (·.name == f) with
      | some fn =>
          match fn.result with
          | some t =>
              if (t.lenRen || (t.confId && !t.numRen)) && tx.confId then
                RelDom.renFacts (ensRen fn x t (args.map (retainedArgName x))) (ensFacts p fn)
              else []
          | none => []
      | none => []
  | _ => []

/-- The facts `count(x) = count(y)` after binding `x` of a list or string type to the variable
`y` (finding #996): binding keeps the length (`ExprRen.conf_len`). -/
def RelDom.lenEqFacts (x : String) (t : Ty) : Expr → RelDom.Facts
  | .var y => if t.lenRen && y != x then
      [(RelDom.Lin.atom (x, [RelDom.countF])).sub (RelDom.Lin.atom (y, [RelDom.countF])),
       ((RelDom.Lin.atom (x, [RelDom.countF])).sub (RelDom.Lin.atom (y, [RelDom.countF]))).scale (-1)]
    else []
  | _ => []

/-- The facts `x = e` after binding `x` to `v`, when the facts are on: `x - e` for a linear `e`
(`eqFacts`) and a call's `ensure` (`callFacts`). -/
def eqFactsC (fc : PCx) (x : String) (e : Expr) (v : AVal) : RelDom.Facts :=
  if fc.rel then RelDom.eqFacts fc.prog x e v ++ callFacts fc.prog x e else []

/-- The pivots of `x = e` that `elimSteps` combines with the kept facts: those of a copy, a field
or a call (finding #815); the facts of any other `e` are kept without pivoting, which bounds the
growth of the fact set across a long run of bindings. -/
def pivEq (e : Expr) (fs : RelDom.Facts) : RelDom.Facts :=
  match e with
  | .var _ => fs
  | .field _ _ => fs
  | .call _ _ => fs
  | _ => []

/-- A field name that is an ordinary path step (no call, product or power atom marker). -/
def okStep (f : String) : Bool := f != RelDom.callF && f != RelDom.mulF && f != RelDom.powF && f != RelDom.powFm

/-- A numeric leaf of a projected group can read the bound copy once the
binding has conformed identically. Other terms keep their original atoms. -/
def projectAtom (x y field : String) (t : Ty) (a : RelDom.Atom) : RelDom.Atom :=
  match a.2 with
  | f :: path =>
      if a.1 == y && f == field && (f :: path).all okStep &&
          ((t.atPath path).map Ty.numRen == some true) then (x, path) else a
  | [] => a

def projectionFacts (x : String) (t : Ty) (e : Expr) (fs : RelDom.Facts) : RelDom.Facts :=
  match t, e with
  | .record _ _, .field (.var y) field =>
      if t.confId && x != y then fs.filterMap fun l =>
        if l.ts.any (fun z => projectAtom x y field t z.1 != z.1) then
          some ⟨l.c, l.ts.map fun z => (projectAtom x y field t z.1, z.2)⟩
        else none
      else []
  | _, _ => []

/-- The facts after binding `x` of type `t` to `e` (value `v`) over the facts `fs` (finding #996):
`x = e` and the call's `ensure` (`eqFactsC`), a list copy's length (`lenEqFacts`), each defining
fact summed with a fact that shares an atom of opposite sign (`elimSteps`: the bound of `e`
carried to `x`), and the facts that do not mention `x`. -/
def bindFacts (fc : PCx) (x : String) (t : Ty) (e : Expr) (v : AVal) (fs : RelDom.Facts) : RelDom.Facts :=
  if fc.rel then
    RelDom.eqFacts fc.prog x e v ++ callFacts fc.prog x e ++ RelDom.lenEqFacts x t e ++
      lenCallFacts fc.prog x t e ++
      RelDom.elimSteps (pivEq e (RelDom.eqFacts fc.prog x e v ++ callFacts fc.prog x e) ++
        RelDom.lenEqFacts x t e ++ lenCallFacts fc.prog x t e) (RelDom.kill x fs) ++
      projectionFacts x t e (RelDom.kill x fs) ++ RelDom.kill x fs
  else RelDom.kill x fs

/-- Is it a list type? -/
def _root_.Core.Ty.isList : Ty → Bool
  | .list _ => true
  | _ => false

/-- The fields `x = T(f = x.f, …)` copies from `x` itself unchanged (finding #1343), for a record
type that binds identically (`Ty.confId`, so the value built is the value bound): the names `g`
whose expression (the first of that name) is the field `g` of `x`. -/
def copiedFields (x : String) (t : Ty) (e : Expr) : List String :=
  match t, e with
  | .record _ _, .record _ fes =>
      if t.confId then (fes.map (·.1)).filter fun g =>
        match fes.lookup g with
        | some (.field (.var y) g') =>
            y == x && g' == g && g != RelDom.callF && g != RelDom.mulF && g != RelDom.powF && g != RelDom.powFm
        | _ => false
      else []
  | _, _ => []

/-- The facts after `x = e` with `x` of type `t` bound to `v`: for `x = append(x, w)` of a list
those of `growFacts`, for `x = update(x, i, w)` of a list those of `sameLenFacts`, for
`x = x + c` / `x = x - c` of a number those of `shiftFacts` (when the facts are on), otherwise `x = e` and the facts not mentioning `x`. -/
def assignF0 (fc : PCx) (st : AState) (x : String) (t : Ty) (e : Expr) (v : AVal) (fs : RelDom.Facts) : RelDom.Facts :=
  if fc.rel && RelDom.growOf x e && t.isList then RelDom.growFacts x fs
  else if fc.rel && keepsLength x e && t.isList then RelDom.sameLenFacts x fs
  else match RelDom.shiftOf x e with
    | some c => if fc.rel && RelDom.numAV v then RelDom.shiftFacts x c fs
        else bindFacts fc x t e v fs
    | none => match RelDom.incOf x e with
      | some (e', neg) =>
          if fc.rel && RelDom.numAV v && (RelDom.linOf fc.prog e').isSome then
            RelDom.shiftFactsI x (RelDom.incBounds fc.prog fs st e' neg).1
              (RelDom.incBounds fc.prog fs st e' neg).2 fs
          else bindFacts fc x t e v fs
      | none => bindFacts fc x t e v fs

/-- The facts after `x = e`: those of `assignF0`, and the facts over the fields `x = T(from x, …)`
copies unchanged (`partKeep`, finding #1343). -/
def assignF (fc : PCx) (st : AState) (x : String) (t : Ty) (e : Expr) (v : AVal) (fs : RelDom.Facts) : RelDom.Facts :=
  assignF0 fc st x t e v fs ++ (if fc.rel then RelDom.partKeep x (copiedFields x t e) fs else [])

/-- `refine` for an `if` branch: also `none` when the branch's facts (`fs` and the
condition's) cannot hold together in the refined state (`RelDom.infeasible`): a path
condition over a sum (`a.us + b.us > SPAN` under `require a.us + b.us <= SPAN`) makes the
branch infeasible, as `narrowTo` does for one over a variable (finding #701). -/
def refineF (fc : PCx) (fs : RelDom.Facts) (st : AState) (c : Expr) (b : Bool) : Option AState :=
  match refine st (expandC fc.prog c) b with
  | some s' => if fc.rel && RelDom.infeasible (fs ++ condFactsC fc st c b) (RelDom.boxOf s') then none
      else some s'
  | none => none

/-- An integer value met with the relational interval, when there are facts. -/
def relMeetC (fc : PCx) (fs : RelDom.Facts) (st : AState) (e : Expr) (v : AVal) : AVal :=
  if fc.rel && !fs.isEmpty then RelDom.relMeet fc.prog fs st e v else v

/-- A subscript of the list or string of a variable or a field path of one proven in range by
the facts in scope (findings #756, #814 (c)): the index is a linear form over atoms known to
hold numbers, its lower bound from the facts is at least 1, and the facts bound
`index - count(p)` by 0 (a `k <= count(xs)` loop condition, an `i > count(cs)` exit taken the
other way). -/
def relSubscript (fc : PCx) (st : AState) : Prim → List Expr → Bool
  | .index, [p, i] | .remove, [p, i] | .update, [p, i, _] =>
      fc.rel && match RelDom.atomOf (.prim .count [p]), RelDom.linOf fc.prog i with
      | some ca, some l => RelDom.guarded st l && RelDom.atLeast1 fc.fs (RelDom.boxOf st) l &&
          RelDom.atMost0 fc.fs (RelDom.boxOf st) (l.sub (.atom ca))
      | _, _ => false
  | _, _ => false

/-- The bounds of a slice `sliceCheck(p, a, b)` (R-17-LIST-13) proven by the facts in scope, each
end as `relSubscript` proves a subscript: `a` and `b` linear forms over atoms known to hold
numbers, the facts' lower bound of `a` at least 1, their upper bound of `b - count(p)` at most
0 and of `a - b` at most 1. -/
def relSlice (fc : PCx) (st : AState) : Prim → List Expr → Bool
  | .sliceCheck, [p, a, b] =>
      fc.rel && match RelDom.atomOf (.prim .count [p]), RelDom.linOf fc.prog a, RelDom.linOf fc.prog b with
      | some ca, some la, some lb => RelDom.guarded st la && RelDom.guarded st lb &&
          (match RelDom.lower fc.fs (RelDom.boxOf st) la with
            | some v => decide (1 ≤ v) | none => false) &&
          (match RelDom.upper fc.fs (RelDom.boxOf st) (lb.sub (.atom ca)) with
            | some u => decide (u ≤ 0) | none => false) &&
          (match RelDom.upper fc.fs (RelDom.boxOf st) (la.sub lb) with
            | some u => decide (u ≤ 1) | none => false)
      | _, _, _ => false
  | _, _ => false


/-! ### Lists a loop only grows (finding #820, R-10-LOOP-5)

A list that every iteration of a loop only appends to keeps, at the head of each iteration, at
least the length it had on entry: `append` adds one element and nothing else of the body
rebinds it. Such a list is one whose every assignment in the body is `x = append(x, _)`
(`RelDom.growOf`), that the body never lends to a call and that is no map owner of `put`,
`take`, `release` or `merge` (`growSafe`). At the head (`loopHead0`) it keeps the entry lower
bound of its length (`AVal.grow`); the rest of what the body assigns is havocked. The runtime
side is `GrowAt` (`FrameGrow.lean`): every statement keeps such a list as long as it was or
longer, or dead. -/

/-- A statement rebinds `x` only by growing it: `x = append(x, _)`, never a loan or a map step. -/
def stmtGrowSafe (x : String) : Stmt → Bool
  | .assign y e => y != x || RelDom.growOf x e
  | .loanCall _ args => args.all fun | .loan y => y != x | _ => true
  | .mapRelease m _ => m != x
  | .mapClear m => m != x
  | .withMatch src _ _ _ _ => src != x
  | .mapTake _ m _ _ => m != x
  | .mapPut m _ _ => m != x
  | .mapMerge a b _ => a != x && b != x
  | .opaque _ as _ => !as.contains x
  | _ => true

/-- A block rebinds `x` only by growing it, at any depth. -/
def growSafe (x : String) (b : List Stmt) : Bool := (flattenBlock b).all (stmtGrowSafe x)

/-- The variables a loop body assigns only by growing them. -/
def growSet (body : List Stmt) : List String := (assignedIn body).filter fun x => growSafe x body

/-- A collection's length interval at the head: at least the entry's lower bound, at most the
havocked value's upper bound. Anything else is the havocked value. -/
def AVal.grow : AVal → AVal → AVal
  | .coll l _, .coll l' e => .coll ⟨l.lo, l'.hi⟩ e
  | _, n => n

/-- The havocked head `h` with the lists of `G` bounded below by their entry length in `st0`. -/
def AState.growHead (h st0 : AState) (G : List String) : AState :=
  h.map fun (y, t, v) => if G.contains y then (y, t, (st0.get y).grow v) else (y, t, v)

/-- The head of every iteration of a loop entered in `st`: what the body assigns is anywhere in
its declared range, except that a list it only grows keeps its entry length as a lower bound. -/
def loopHead0 (st : AState) (body : List Stmt) : AState :=
  (st.havoc (assignedIn body)).growHead st (growSet body)

def findFnP (p : Program) (f : String) : P Fn :=
  match p.fns.find? (·.name == f) with
  | some fn => pure fn
  | none => unproven s!"no function {f}"

/-! ## Function values (finding #450)

A function type carries effects only, no `require` (R-11-FNTYPE-1..4), and a
call through a function value is an ordinary typed call with no run-time
contract dispatch (R-11-FNARG-2). So the obligations move to where the value
is created, as R-11-FNTYPE-2 checks effects there: creating `closure f env`
binds the captured record to `f`'s environment parameter (obligation 1) and
proves `f`'s `require` for every argument of its parameter types, from their
declared ranges alone (obligation 4, the state `stInit` that `proveFn` starts
from). A call through the value binds its arguments to the function type's
parameter types (obligation 1), has no `require` to prove, and assumes the
result type's declared range (R-00-VERIFY-5). -/

/-- The analysis's state at a function's entry: every parameter, and its entry
value `p'old`, anywhere in its declared type. -/
def stInit (fn : Fn) : AState :=
  fn.params.foldl (fun st q => (q.name ++ "'old", q.ty, topOf q.ty) :: (q.name, q.ty, topOf q.ty) :: st) []

/-- The analysis's state at a `release` function's entry: every parameter anywhere in its declared
type. A release frame binds its parameters as they are (`bindRelease`), with no `p'old`: a release
function has no `require` or `ensure`. -/
def stRel (fn : Fn) : AState :=
  fn.params.foldl (fun st q => (q.name, q.ty, topOf q.ty) :: st) []

/-- What a binding to a parameter of a function value is called in a message: the
captured record at the creation, an argument at a call. -/
def fnValueParam : String := "a parameter of a function value"

/-- The obligations of creating the function value `closure f env`. -/
def proveClosure (p : Program) (f : String) (env : Val) : P Unit := do
  let fn ← findFnP p f
  match fn.params with
  | envP :: _ =>
      let _ ← bindTo fnValueParam envP.ty (avalOf env)
      for r in fn.require do
        unless proven (stInit fn) r do
          unproven s!"AssertError: require {repr r} of {f} where it becomes a function value (a function type has no `require`: it must hold for every argument of the parameter types)"
  | [] => unproven s!"{f} takes no environment"

/-! ## Float arithmetic (finding #480)

The interval of a float `+`, `-`, `*`, `/` from its operands' intervals, computed
with the core's own IEEE arithmetic (`Ieee`): the exact result of the operation on
operands in two key intervals lies between the exact results at the extreme corners,
and rounding is monotone, so the result's key lies between the keys of the rounded
corners (`rkey`, `IeeeSound`). The operands must be finite (their keys strictly
between those of `-∞` and `+∞`); a result may then reach ±∞ but never NaN, and the
float ceiling (`fceil`) rejects one that may reach ±∞. -/

/-- Keys strictly between those of `-∞` and `+∞`: finite floats. -/
def fltFin (l h : Int) : Bool := decide (-(infMag : Int) < l) && decide (h < infMag)

/-- `x / y` scaled: the exact quotient in units of `2^-1074`. -/
def qdiv (x y : Int) : Rat := ((x * unitScale : Int) : Rat) / (y : Rat)

/-- The float result of `op` on two floats known by their keys, if both are finite
and of one format. -/
def fltArith (op : Prim) (a b : AVal) : Option AVal :=
  match a, b with
  | .flt f l1 h1, .flt g l2 h2 =>
    if f = g ∧ fltFin l1 h1 = true ∧ fltFin l2 h2 = true then
      let A := keyVal l1
      let B := keyVal h1
      let C := keyVal l2
      let D := keyVal h2
      match op with
      | .add => some (.flt f (rkey f ((A + C : Int) : Rat)) (rkey f ((B + D : Int) : Rat)))
      | .sub => some (.flt f (rkey f ((A - D : Int) : Rat)) (rkey f ((B - C : Int) : Rat)))
      | .mul =>
          let ps := [A * C, A * D, B * C, B * D]
          some (.flt f (rkey f ((ps.foldl min (A * C) : Int) / (unitScale : Rat)))
            (rkey f ((ps.foldl max (A * C) : Int) / (unitScale : Rat))))
      | .quot =>
          -- the divisor has one sign: the extremes are at the corners (`IeeeSound.div_box_pos`)
          if 0 < l2 then
            some (.flt f (rkey f (if 0 ≤ A then qdiv A D else qdiv A C))
              (rkey f (if 0 ≤ B then qdiv B C else qdiv B D)))
          else if h2 < 0 then
            some (.flt f (rkey f (if B ≤ 0 then qdiv B C else qdiv B D))
              (rkey f (if A ≤ 0 then qdiv A D else qdiv A C)))
          else none
      | _ => none
    else none
  | _, _ => none

/-- A float operand: its result interval, or nothing known. -/
def AVal.isFlt : AVal → Bool
  | .flt .. => true
  | _ => false

/-- Binary arithmetic: floats by `fltArith`, other numbers by `int`. -/
def arith (op : Prim) (a b : AVal) (int : Itv) : AVal :=
  match fltArith op a b with
  | some r => r
  | none => if a.isFlt || b.isFlt then .num .top else .num int

/-- Negation: a float negation flips the sign bit, so its keys are negated exactly. -/
def negA : AVal → AVal
  | .flt f l h => .flt f (-h) (-l)
  | a => .num a.itv.neg

/-! ## Expressions, with their obligations -/

/-- `x ** n` for a float base known by its keys `l..h` (R-00-REALPOW-1). A float power
is `Math.power` with an `Integral` exponent: `0.0 ** 0` is outside its domain
(R-17-MATH-4); the exact power's bounds are rounded as `fltPow` rounds
(`IeeeSound.rkey_mono`). -/
def apowF (n : Nat) (f : Fmt) (l h : Int) : P AVal :=
  if n = 0 ∧ ¬(0 < l ∨ h < 0) then
    unproven s!"power: the base {fmtKey l}..{fmtKey h} may be 0 with the exponent 0 (R-17-MATH-4)"
  else if fltFin l h then
    let A := keyVal l
    let B := keyVal h
    pure (.flt f (rkey f ((Itv.powLo n A B * unitScale : Int) / ((unitScale ^ n : Nat) : Rat)))
      (rkey f ((Itv.powHi n A B * unitScale : Int) / ((unitScale ^ n : Nat) : Rat))))
  else pure (.num .top)

/-- Is the interval's lower bound known and positive? -/
def Itv.posLo (i : Itv) : Bool :=
  match i.lo with
  | some m => decide (0 < m)
  | none => false

/-- `x ** k` for every exponent `k ∈ n..n+w`: the join of the powers `apowF`. -/
def apowHull (f : Fmt) (l h : Int) : Nat → Nat → P AVal
  | n, 0 => apowF n f l h
  | n, w + 1 =>
      match apowF n f l h, apowHull f l h (n + 1) w with
      | .ok r, .ok q => .ok (r.join q)
      | .error e, _ => .error e
      | .ok _, .error e => .error e

/-- What a slice's source abstraction says of its length: a collection's interval, otherwise
`0..MAX_LENGTH`. -/
def sliceLen : AVal → Itv
  | .coll l _ => l
  | _ => Itv.len

/-- A slice's bounds by the intervals: `1 <= a`, `b <= count(xs)`, `a <= b + 1`. -/
def sliceItvOk (xs a b : AVal) : Bool :=
  match a.itv.lo, a.itv.hi, b.itv.lo, b.itv.hi, (sliceLen xs).lo with
  | some alo, some ahi, some blo, some bhi, some n =>
      decide (1 ≤ alo) && decide (bhi ≤ n) && decide (ahi ≤ blo + 1)
  | _, _, _, _, _ => false

/-- After insertion into a definitely empty map, only the new entry is present. -/
def insertMapA (l : Itv) (ka va k v : AVal) : AVal :=
  if l.hi = some 0 then .dict (.pt 1) k v []
  else .dict (l.add (.range 0 1)) (ka.join k) (va.join v) []

/-- `cpList` (proof mode, finding #1520): a text's length, its elements every `CodePoint`. -/
def cpListA (a : AVal) : AVal :=
  match a with
  | .coll l _ => .coll l (.ofTy codePointTy)
  | .top => .coll Itv.len (.ofTy codePointTy)
  | _ => .top

/-- `x.value_or(d)` (proof mode, finding #910): what `x` may hold, or `d`. -/
def valueOrA (a d : AVal) : AVal :=
  match a with
  | .opt e => e.join d
  | .present e => e
  | .bot => d
  | _ => .top

/-- Obligations 2 and 3, and the abstraction of each primitive's result.
`positioned`: the index operand is a live `Position` of the list operand
(R51), so the subscript is discharged by its type, not by the analysis. -/
def aprim (op : Prim) (args : List AVal) (positioned : Bool := false) : P AVal :=
  match op, args with
  | .add, [a, b] => pure (arith .add a b (a.itv.add b.itv))
  | .sub, [a, b] => pure (arith .sub a b (a.itv.sub b.itv))
  | .mul, [a, b] => pure (arith .mul a b (a.itv.mul b.itv))
  | .neg, [a] => pure (negA a)
  -- `a ** n` (R-00-REALPOW-1). A float power is `Math.power` with an `Integral`
  -- exponent: `0.0 ** 0` is outside its domain (R-17-MATH-4); the exact power's
  -- bounds are rounded as `fltPow` rounds (`IeeeSound.rkey_mono`)
  | .pow n, [a] =>
      match a with
      | .flt f l h => apowF n f l h
      | _ => pure (.num (a.itv.powN n))
  -- `x ** k`, `k` an `Integral` known at run time (R-00-REALPOW-1). The domain
  -- `x <> 0.0 or k > 0` (R-17-MATH-4) is proven by the keys or by the exponent's
  -- interval. An exponent in `m..M` with `0 ≤ m` and `M ≤ m + 16` gives the join of the
  -- powers `m..M` (`apowHull`); any other exponent leaves the result unbounded, so a use
  -- is rejected by the float ceiling (`fceil`, R-02-FLOAT-CEILING)
  | .powI, [a, e] =>
      match a with
      | .flt f l h =>
          if !e.itv.posLo && !(decide (0 < l) || decide (h < 0)) then
            unproven s!"power: the base {fmtKey l}..{fmtKey h} may be 0 with an exponent that may not be positive (R-17-MATH-4)"
          else
            match e.itv.lo, e.itv.hi with
            | some m, some M =>
                if 0 ≤ m ∧ M ≤ m + 16 then apowHull f l h m.toNat (M - m).toNat else pure (.num .top)
            | _, _ => pure (.num .top)
      | _ => pure (.num .top)
  -- `a ** k` on integers, `k` known at run time (R-00-SEM_ARITH-1, finding #996): the exact
  -- power, bounded from the operands' intervals (`Itv.ipow`); a negative exponent would be a
  -- `RangeOverflow`, so the exponent is proven non-negative (R-00-REALPOW-1)
  -- Binary64 storage already represents both formats, so conversion to Double keeps the keys.
  | .fconv .double, [.flt _ lo hi] => pure (.flt .double lo hi)
  | .fconv _, [_] => pure .top
  | .decInt places _, [a] =>
      match a.itv.lo, a.itv.hi with
      | some lo, some hi => pure (.num (Itv.roundDiv lo hi (10 ^ places) (10 ^ places)))
      | _, _ => pure (.num .top)
  | .ipow, [a, e] =>
      match e.itv.lo with
      | some m =>
          if 0 ≤ m then pure (.num (a.itv.ipow m e.itv.hi))
          else unproven s!"RangeOverflow: the exponent {e.itv.fmt} of an integer power may be negative (R-00-REALPOW-1)"
      | none => unproven s!"RangeOverflow: the exponent {e.itv.fmt} of an integer power may be negative (R-00-REALPOW-1)"
  -- `x ** y`, `y` of the base's type (R-00-REALPOW-1). The domain
  -- `x > 0.0 or (x >= 0.0 and y > 0.0)` (R-17-MATH-4) is proven by the keys of both
  -- operands. The exact power is transcendental and its kernel (`fltPowR`) opaque, so
  -- the result is unbounded (a use is rejected by the float ceiling, `fceil`,
  -- R-02-FLOAT-CEILING) except where IEEE fixes it: an exponent `±0.0` gives `1.0`
  | .powR, [a, e] =>
      match a, e with
      | .flt f l h, .flt _ el eh =>
          if decide (0 < l) || (decide (0 ≤ l) && decide (0 < el)) then
            if el = 0 ∧ eh = 0 then pure (.flt f (fltKey fltOneBits) (fltKey fltOneBits))
            else pure (.num .top)
          else
            unproven s!"power: the base {fmtKey l}..{fmtKey h} may be negative, or 0.0 with an exponent {fmtKey el}..{fmtKey eh} that may not be positive (R-17-MATH-4)"
      | _, _ => unproven "power: the base and the exponent of a real power are not known as floats (R-17-MATH-4)"
  | .quot, [a, b] =>
      match b with
      -- a float divisor: non-zero when its bounds exclude zero (R-09-DIV-7);
      -- the quotient itself is not tracked
      -- a float divisor known by its keys: non-zero when they exclude 0 (R-09-DIV-7);
      -- the quotient by `fltArith`
      | .flt _ l h =>
          if 0 < l ∨ h < 0 then pure ((fltArith .quot a b).getD (.num .top))
          else unproven s!"DivisionByZero: float divisor {fmtKey l}..{fmtKey h} may be 0"
      | .ofTy (.float _ _ lo hi _) =>
          if 0 < fltKey lo ∨ fltKey hi < 0 then pure (.num .top)
          else unproven s!"DivisionByZero: float divisor {fmtFlt lo}..{fmtFlt hi} may be 0"
      | _ =>
          if b.itv.has 0 then unproven s!"DivisionByZero: divisor {b.itv.fmt} may be 0"
          else
            match a.itv.lo, a.itv.hi, b.itv.lo, b.itv.hi with
            | some w, some x, some y, some z =>
                -- the divisor has one sign, so the Euclidean quotient is
                -- monotone in each operand and its extremes are at the corners
                let qs := [w.ediv y, w.ediv z, x.ediv y, x.ediv z]
                pure (.num (.range (qs.foldl min (w.ediv y)) (qs.foldl max (w.ediv y))))
            | _, _, _, _ =>
                -- by a non-zero integer, a quotient is at most |a| in size
                pure (.num (match a.itv.mag with
                  | some m => .range (-(m : Int)) m
                  | none => .top))
  -- `round(a / b, to = T, mode = m)` (R-09-DIV-6): the divisor is proven
  -- non-zero; the operands' unit intervals are scaled as `evalPrim` scales them
  | .roundDiv pa pb r _, [a, b] =>
      if b.itv.has 0 then unproven s!"DivisionByZero: divisor {b.itv.fmt} may be 0"
      else
        match a.itv.lo, a.itv.hi, b.itv.lo, b.itv.hi with
        | some w, some x, some y, some z =>
            pure (.num (Itv.roundDiv (w * 10 ^ (pb + r)) (x * 10 ^ (pb + r)) (y * 10 ^ pa) (z * 10 ^ pa)))
        | _, _, _, _ => pure (.num .top)
  | .rem, [_, b] =>
      if b.itv.has 0 then unproven s!"DivisionByZero: divisor {b.itv.fmt} may be 0"
      else pure (.num (match b.itv.mag with
        | some m => .range 0 ((m : Int) - 1)
        | none => { lo := some 0 }))
  | .count, [.coll l _] | .count, [.dict l _ _ _] => pure (.num l)
  | .count, [_] => pure (.num .len)
  | .index, [.coll l e, i] | .update, [.coll l e, i, _] | .remove, [.coll l e, i] => do
      let iv := i.itv
      let ok := positioned || match iv.lo, iv.hi, l.lo with
        | some lo, some hi, some n => decide (1 ≤ lo) && decide (hi ≤ n)
        | _, _, _ => false
      unless ok do
        unproven s!"IndexOutOfRange: index {iv.fmt} against a length {l.fmt} (a `Position` of the list needs no proof, R51)"
      match op, args with
      | .update, [_, _, v] => pure (.coll l (e.join v))
      | .remove, _ => pure (.coll ((l.sub (.pt 1)).meet .len) e)
      | _, _ => pure e
  | .index, _ | .update, _ | .remove, _ =>
      if positioned then pure .top
      else unproven "IndexOutOfRange: nothing is known of the list's length"
  -- a slice's bounds (R-17-LIST-13): `1 <= a`, `b <= count(xs)`, `a <= b + 1`, by the facts
  -- in scope (`relSlice`, passed as `positioned`) or by the intervals
  | .sliceCheck, [xs, a, b] =>
      if positioned || sliceItvOk xs a b then pure .top
      else unproven s!"IndexOutOfRange: slice {a.itv.fmt}..{b.itv.fmt} against a length {(sliceLen xs).fmt}"
  -- positions (R51): total by construction
  | .firstPos, _ | .lastPos, _ | .tryPos, _ | .nextPos, _ | .prevPos, _ =>
      pure (.opt (.num (.range 1 Itv.maxLength)))
  | .midpoint, [a, b] => pure (.num (a.itv.join b.itv))
  | .first, [.coll l e] | .last, [.coll l e] =>
      if (match l.lo with | some n => decide (1 ≤ n) | none => false) then pure e
      else unproven s!"AssertError: require count(s) >= 1 of first/last: length {l.fmt} may be 0"
  | .first, _ | .last, _ => unproven "AssertError: require count(s) >= 1 of first/last: nothing is known of the length"
  -- a list grows past MAX_LENGTH only by AllocationFailure (R-07-COLL-6): the result's length is in `len`
  | .append, [.coll l e, v] => pure (.coll ((l.add (.pt 1)).meet .len) (e.join v))
  | .insert, [.coll l e, v] => pure (.coll (l.add (.range 0 1)) (e.join v))
  | .insert, [.dict l ka va _, k, v] => pure (insertMapA l ka va k v)
  | .concat, [.coll a e, .coll b f] => pure (.coll (a.add b) (e.join f))
  | .get, [.dict _ _ va _, _] => pure (.opt va)
  -- a subscript `m[k]` is proven only at a key the map certainly holds (`aprimK`)
  | .mapAt, _ => unproven "IndexOutOfRange: m[k] needs k proven to be a key of m: a literal key of a map literal or of a put/insert on the path (R-07-COLL-3); read with get(m, k)"
  -- iterators (R-10-LOOP-4): what a collection's iterator yields is what it holds
  | .iterOf, [.coll _ e] => pure (.coll .top e)
  | .iterOf, [.dict _ k v _] => pure (.coll .top (.record [("key", k), ("value", v)]))
  | .iterNext, [.coll _ e] => pure (.opt e)
  | .iterAdvance, [.coll l e] => pure (.coll l e)
  -- a promotion is present, with the promoted value (R-08-PROMOTE-1)
  | .some, [a] => pure (.present a)
  -- `x.value_or(d)`: what `x` holds, or `d` (proof mode, finding #910)
  | .valueOr, [a, d] => pure (valueOrA a d)
  | .cpList, [a] => pure (cpListA a)
  | .text, [_] | .textCp, [_] => pure (.coll .len (.ofTy codePointTy))
  -- a computed `step` is not zero (R-00-VERIFY-4 item 3; proof mode, finding #910)
  | .stepCheck, [a] =>
      if a.itv.has 0 then unproven s!"StepZero: step {a.itv.fmt} may be 0" else pure .top
  | _, _ => pure .top

mutual
/-- Proof mode (finding #910): the expression holds a proof-mode `opaque` term, which `Check`
does not type. -/
def _root_.Core.Expr.hasOpaque : Expr → Bool
  | .val _ | .var _ => false
  -- the proof-mode primitives too, which `Check` does not type
  | .prim op args => op == .valueOr || op == .stepCheck || op == .cpList || Core.Expr.hasOpaqueL args
  | .call _ args | .gateway _ args => Core.Expr.hasOpaqueL args
  | .record _ fs => Core.Expr.hasOpaqueF fs
  | .field e _ | .inject _ e => e.hasOpaque
  | .callValue fe args _ _ => fe.hasOpaque || Core.Expr.hasOpaqueL args
  | .opaque .. => true
def _root_.Core.Expr.hasOpaqueL : List Expr → Bool
  | [] => false
  | e :: es => e.hasOpaque || Core.Expr.hasOpaqueL es
def _root_.Core.Expr.hasOpaqueF : List (String × Expr) → Bool
  | [] => false
  | (_, e) :: fs => e.hasOpaque || Core.Expr.hasOpaqueF fs
end

mutual
/-- Proof mode (finding #910): the static type of an expression holding an `opaque` term, which
`Check`'s `infer` does not type, read structurally off the declared types of variables, fields,
callees and opaque terms (bravac's `exprTy`). -/
def exprTyS (prog : Program) (st : AState) : Expr → Option Ty
  | .val (.int _) => some .integral
  | .val (.bool _) => some .boolean
  | .val (.list vs) => if vs.all codePointLit then some stringTy else none
  | .val (.flt f _) => some (.float "#literal" (if f = .single then 7 else 15) 0 0 [])
  | .val _ => none
  | .var x => st.tyOf x
  | .field r f => match exprTyS prog st r with
    | some (.record _ fts) => fts.lookup f
    | some t@(.named ..) => match t.unfold with
      | some (.record _ fts) => fts.lookup f
      | _ => none
    | _ => none
  | .call f _ => (prog.fns.find? (·.name == f)).bind (·.result)
  | .gateway g _ => (prog.gateways.find? (·.name == g)).map (·.result)
  | .callValue fe _ _ _ => match exprTyS prog st fe with
    | some (.fn _ r _ _) => some r
    | _ => none
  | .opaque ty .. => ty
  | .prim op args =>
      if [Prim.add, .sub, .mul, .quot, .neg, .rem].contains op then arithTyS prog st none args
      else if [Prim.eq, .ne, .lt, .le, .and, .or, .not, .contains].contains op then some .boolean
      else match op, args with
        | .count, _ => some .integral
        | .cpList, _ => some stringTy
        | .index, a :: _ | .first, a :: _ | .last, a :: _ => match exprTyS prog st a with
          | some (.list t) | some (.set t) => some t
          | _ => none
        | .get, a :: _ => match exprTyS prog st a with
          | some (.map _ v) => some (.opt v)
          | _ => none
        | .mapAt, a :: _ => match exprTyS prog st a with
          | some (.map _ v) => some v
          | _ => none
        | .iterNext, a :: _ => match exprTyS prog st a with
          | some (.iter t) => some (.opt t)
          | _ => none
        | .append, a :: _ | .insert, a :: _ | .update, a :: _ | .remove, a :: _
        | .concat, a :: _ => exprTyS prog st a
        | _, _ => none
  | _ => none
/-- An arithmetic result's type: the first float operand's, else the first typed operand's. -/
def arithTyS (prog : Program) (st : AState) (first : Option Ty) : List Expr → Option Ty
  | [] => first
  | a :: as => match exprTyS prog st a with
    | some t@(.float ..) => some t
    | t => arithTyS prog st (if first.isSome then first else t) as
end

/-- The static type of an expression in an analysed state (the program has
passed `Check`). -/
def exprTy (prog : Program) (fn : Fn) (st : AState) (e : Expr) : Option Ty :=
  let env : Env := st.map fun (x, t, _) => (x, ⟨t, .plain, false⟩)
  match infer { prog := prog, fn := fn } env false e with
  | .ok t => some t
  | .error _ => none

/-- Is this a subscript (`[]`, element update, `remove`) whose index has the
type `Position(xs)` of its own list `xs` (R51)? `Check` has made sure such
a position is not stale. -/
def positionedSubscript (prog : Program) (fn : Fn) (st : AState) : Prim → List Expr → Bool
  | .index, [.var xs, i] | .remove, [.var xs, i] | .update, [.var xs, i, _] =>
      exprTy prog fn st i == some (.position xs)
  | _, _ => false

/-! ## Map keys (finding #878)

An abstract map lists keys it certainly holds (`AVal.dict`'s `has`): the keys of a map
literal, and the literal key of an `insert`. A subscript `m[k]` (`mapAt`, R-07-COLL-3) at a
literal key the map holds raises no `IndexOutOfRange`, and `get` there is present. -/

/-- `k0` orders strictly before or after `k`, so `insertEntry k` keeps the entry of key `k0`
(it replaces only an entry whose key compares equal). -/
def keyApart (k k0 : Val) : Bool :=
  match cmpVal k k0 with
  | some .lt | some .gt => true
  | _ => false

/-- The keys a map certainly holds after an `insert` at key `lit`, given those it held
before; `none` is a key that is not a literal, which may replace any entry. -/
def insKeys : Option Val → List Val → List Val
  | some k, hs => k :: hs.filter (keyApart k)
  | none, _ => []

/-- The literal second operand of a map operation or a concatenation. -/
def litKey : List Expr → Option Val
  | [_, .val k] | [_, .val k, _] => some k
  -- a string literal key, marked as the text it is (`cpList`)
  | [_, .prim .cpList [.val k]] | [_, .prim .cpList [.val k], _] => some k
  | _ => none

/-- The literal prefix of a concatenation. -/
def litPrefix : Prim → List Expr → Option Val
  | .concat, [.val (.list xs), _] => some (.list xs)
  | _, _ => none

/-- A literal list has only integers in the range, outside its exclusions. -/
def literalRangeList (lo hi : Int) (ex : List (Int × Int)) (xs : List Val) : Bool :=
  xs.all fun
    | .int i => decide (lo ≤ i ∧ i ≤ hi ∧ inExcept ex i = false)
    | _ => false

/-- A subscript at a literal key the map certainly holds: what is known of its value. -/
def keyedAt : Prim → List AVal → Option Val → Option AVal
  | .mapAt, [.dict _ _ va hs, _], some k => if hs.contains k then some va else none
  | _, _, _ => none

/-- Refine a primitive's result using its literal operands. An insertion tracks its
keys, a lookup at a known key is present, and concatenation keeps a range type that includes
every element of its literal operand. -/
def literalResult : Prim → List AVal → Option Val → Option Val → AVal → AVal
  | .insert, [.dict _ _ _ hs, _, _], lit, _, .dict l k v _ => .dict l k v (insKeys lit hs)
  | .get, [.dict _ _ va hs, _], some k, _, r => if hs.contains k then .present va else r
  | .concat, [.coll _ (.ofTy (t@(.range _ lo hi _ ex))), _], some (.list xs), _, r@(.coll n _) =>
      if literalRangeList lo hi ex xs then .coll n (.ofTy t) else r
  | .concat, [_, .coll _ (.ofTy (t@(.range _ lo hi _ ex)))], _, some (.list xs), r@(.coll n _) =>
      if literalRangeList lo hi ex xs then .coll n (.ofTy t) else r
  | _, _, _, _, r => r

/-- `aprim` with information about its literal operands. -/
def aprimK (op : Prim) (args : List AVal) (pos : Bool) (lit : Option Val)
    (leading : Option Val := none) : P AVal :=
  match keyedAt op args lit with
  | some r => pure r
  | none => do pure (literalResult op args lit leading (← aprim op args pos))

/-! ## `Math.abs` of a float (finding #1045)

`Math.abs(x)` of a float is the proof-mode term `.opaque _ [x] libAbsWhy …` (bravac writes it for
a call of `Math`'s `abs` on a float operand). The magnitude of a float flips no value but the
sign: its keys are those of `|x|`, so the interval `l..h` of `x` gives `l..h` when `x` is not
negative, `-h..-l` when it is not positive, else `0..max(-l, h)` (a float negation negates the keys
exactly, `negA`). Like every opaque term it is no core term: T1–T7 say nothing of it. -/

/-- The construct name (`Expr.opaque`'s `why`) of `Math.abs(x)` of a float (finding #1045). -/
def libAbsWhy : String := "libabs"

/-- The keys of `|x|` for a float `x` with keys `l..h`. -/
def absF (f : Fmt) (l h : Int) : AVal :=
  if 0 ≤ l then .flt f l h
  else if h ≤ 0 then .flt f (-h) (-l)
  else .flt f 0 (max (-l) h)

/-! ## The margin of `Math.power` (R-17-MATH-11, R-17-MATH-15)

A real power `x ** y` whose bound rests on the trusted base is the proof-mode term
`.opaque _ [.var x, .var y] libPowWhy …` (bravac writes it for a power in a function whose
`require` calls a trusted `ln`). It is bounded when its function requires `x > 0.0` (the base's
interval) and the clause of R-17-MATH-11 over `x`, `y` and a call of the trusted `ln`
(`libKernel = some "ln"`) on `x`, in exactly the form the margin theorem reads (`powGuardOf`,
`MathAxioms.PowGuard`), and the body assigns neither `x` nor `y` (so the clause still holds, as
at the binding of a call's `ensure`, `assignedIn`). Then the binary64 power is finite and not
negative (`MathAxioms.pow_margin`, from the axioms `ln_correctly_rounded` and
`power_within_bound`): its value is `0 .. 1.7976931348623157e308`. The term is not a core term
(`Check` rejects it, the interpreter is stuck on it), so T1–T7 say nothing of it: an obligation it
discharges rests on the trusted base, which a program may refuse (R-14-NOAXIOM-1). -/

/-- The function a guard of `x`, `y` calls for `ln(x)`, when `c` is exactly the clause of
`Math.power` (R-17-MATH-11, S4i/S4k) over `x` and `y` with the constants `-1.0e305`, `1.0e305`
and `709.78271289338` (`MathAxioms.gA`, `gB`, `gC`). -/
def powGuardOf (x y : String) : Expr → Option String
  | .prim .or [.prim .or [
        .prim .and [.prim .and [.prim .not [.prim .lt [.var y1, .val (.flt .double a1)]],
                                .prim .le [.var y2, .val (.flt .double b1)]],
                    .prim .le [.prim .mul [.var y3, .call g1 [.var x1]], .val (.flt .double c1)]],
        .prim .and [.prim .not [.prim .le [.var y4, .val (.flt .double b2)]],
                    .prim .le [.call g2 [.var x2], .prim .quot [.val (.flt .double c2), .var y5]]]],
      .prim .and [.prim .lt [.var y6, .val (.flt .double a2)],
                  .prim .not [.prim .lt [.call g3 [.var x3], .prim .quot [.val (.flt .double c3), .var y7]]]]] =>
      if [y1, y2, y3, y4, y5, y6, y7].all (· == y) && [x1, x2, x3].all (· == x) && g1 == g2 && g2 == g3 &&
          a1 == MathAxioms.gA && a2 == MathAxioms.gA && b1 == MathAxioms.gB && b2 == MathAxioms.gB &&
          c1 == MathAxioms.gC && c2 == MathAxioms.gC && c3 == MathAxioms.gC then some g1 else none
  | _ => none

/-- The function `g` is the trusted `ln` (R-17-MATH-15). -/
def isTrustedLn (p : Program) (g : String) : Bool :=
  match p.fns.find? (·.name == g) with
  | some fn => fn.libKernel == some "ln"
  | none => false

/-- The trusted-base power `x ** y` (`MathAxioms.pow_margin`). -/
def libPowA (fc : PCx) (st : AState) : List Expr → P AVal
  | [.var x, .var y] =>
      match st.get x, st.get y with
      | .flt .double l _, .flt .double _ _ =>
          if !decide (0 < l) then
            unproven s!"power: the base {fmtKey l} may not be positive (R-17-MATH-4)"
          else if !(fc.fn.params.any fun q => q.name == x && !q.isMutable) ||
              !(fc.fn.params.any fun q => q.name == y && !q.isMutable) ||
              (assignedIn fc.fn.body).contains x || (assignedIn fc.fn.body).contains y then
            unproven "power: the trusted-base margin needs the base and the exponent to be parameters the body does not assign (R-17-MATH-15)"
          else if fc.fn.require.any (fun c => match powGuardOf x y c with
              | some g => isTrustedLn fc.prog g
              | none => false) then
            pure (.flt .double 0 (fltKey (fltMaxBits .double)))
          else
            unproven "power: x ** y is bounded only under the clause of R-17-MATH-11 over a trusted ln (R-17-MATH-15)"
      | _, _ => unproven "power: the trusted-base margin is stated for binary64 operands (R-17-MATH-15)"
  | _ => unproven "power: the trusted-base margin needs variable operands (R-17-MATH-15)"

/-! ## `Math.fma` (finding #2287)

`Math.fma(x, y, z)` is the proof-mode term `.opaque _ [x, y, z] libFmaWhy …` (bravac writes it for
a call of `Math`'s `fma` on float operands, inside the conversion to the call's result type,
R-17-MATH-1). Its value is `x * y + z` rounded once to binary64 (the host's `llvm.fma.f64`, on
operands of either format, which widen exactly). The exact `x * y + z` over the operands' box is
least and greatest at a corner (a product is, `fltArith`'s `.mul`; `z` adds its own ends), and
rounding is monotone, so the keys `rkey` gives those two extremes hold every result. Its float
ceiling (R-02-FLOAT-CEILING) is that interval's: a result that may round to ±∞ is rejected with
`E_FLOAT_CEILING`, as a product or a sum is. Like every opaque term it is no core term: T1–T7 say
nothing of it. -/

/-- The construct name (`Expr.opaque`'s `why`) of `Math.fma(x, y, z)` (finding #2287). -/
def libFmaWhy : String := "libfma"

/-- The binary64 keys of `x * y + z` rounded once, for finite floats known by their keys. -/
def fmaF : List AVal → Option AVal
  | [.flt _ l1 h1, .flt _ l2 h2, .flt _ l3 h3] =>
    if fltFin l1 h1 = true ∧ fltFin l2 h2 = true ∧ fltFin l3 h3 = true then
      let A := keyVal l1
      let B := keyVal h1
      let C := keyVal l2
      let D := keyVal h2
      let ps := [A * C, A * D, B * C, B * D]
      some (.flt .double
        (rkey .double ((ps.foldl min (A * C) + keyVal l3 * unitScale : Int) / (unitScale : Rat)))
        (rkey .double ((ps.foldl max (A * C) + keyVal h3 * unitScale : Int) / (unitScale : Rat))))
    else none
  | _ => none

/-- `Math.fma`'s interval, or `E_FLOAT_CEILING` when it may reach ±∞ or its operands' magnitudes
are unknown. -/
def libFmaOf (avs : List AVal) : P AVal :=
  match fmaF avs with
  | some (.flt f l h) =>
      if fltFin l h then pure (.flt f l h)
      else throw s!"E_FLOAT_CEILING: fma on floats may reach ±∞ (worst case {fmtKey l}..{fmtKey h})"
  | _ => throw "E_FLOAT_CEILING: fma on floats of unknown magnitude"

/-! ## Reductions on a circle (R-02-MOD-3, finding #2635 item 3)

`+` on a point of a circle (the point type of a modular scale) is not monotone: `d > 0` does not make
`p + d` larger than `p`, and the range of the sum is not the sum of the ranges. Bravac's proof
translation (`core/modular.go`) therefore hides the plain sum inside the proof-mode term
`.opaque (some residues) [exact] modReduceWhy …` (`scale` = 1 when the operand is in the units of the
type), whose one operand is the exact value (an integer or `delta` quantity) and whose type is the
circle's residues `lo..hi`; no linear form is read through it (`opaqueSees`). The reduction is read
as follows (bounded analysis, not omniscient): an operand known by an interval inside the residues
is its own reduction (the identity, so `m: Morning = h + 1 * Hour` is proven from `h` in `6..10`);
an interval inside one period of the cut (every value shifted by the same number of periods) is
that interval shifted back; any other operand reduces to the residues, whole. What the analysis
does not know is how the reduced value relates to its operands; the run-time outcome is the
reduction, so the result is always a residue and a binding to a narrower arc is proven or reported
as `E_UNPROVEN`. The differences `modAheadWhy` / `modNearestWhy` and the arc test `modWithinWhy`
are typed opaque terms (`topOf` their declared type) like any other. Like every opaque term none is
a core term: T1–T7 say nothing of them. -/

/-- The least and the greatest value of a range or decimal type: the residues of a circle. -/
def _root_.Core.Ty.residues : Ty → Option (Int × Int)
  | .range _ lo hi _ _ => some (lo, hi)
  | .decimal _ _ lo hi _ => some (lo, hi)
  | _ => none

/-- The interval of the reduction of a value in `a` into the residues `lo..hi`
(`prove/modular.go`'s `reduceItv`): `a` itself inside the residues, `a` shifted back by whole periods
when both its ends lie in one period (`⌊(x - lo) / n⌋`, `n` the number of residues), else the
residues whole; a value of no known bound reduces to the residues. -/
def reduceItv (a : Itv) (lo hi : Int) : Itv :=
  match a.lo, a.hi with
  | some l, some h =>
      if a.subset (Itv.range lo hi) then a
      else
        let n := hi - lo + 1
        let kl := Int.ediv (l - lo) n
        let kh := Int.ediv (h - lo) n
        if kl == kh then Itv.range (l - kl * n) (h - kl * n) else Itv.range lo hi
  | _, _ => Itv.range lo hi

/-- The value of a `modReduceWhy` term of type `ty` and `scale` whose operand is known as `vs`: an
operand known by an interval (or by its declared range or decimal type) is reduced (`reduceItv`),
anything else is a residue of no known value (`topOf` the circle's type). -/
def modReduceOf (ty : Option Ty) (scale : Int) (vs : List AVal) : AVal :=
  let fallback : AVal := match ty with | some t => topOf t | none => .top
  match ty.bind (·.residues), vs with
  | some (lo, hi), [v] =>
      if scale == 1 then
        match v with
        | .num i => .num (reduceItv i lo hi)
        | .ofTy t' => match t'.residues with
            | some (l', h') => .num (reduceItv (Itv.range l' h') lo hi)
            | none => fallback
        | _ => fallback
      else fallback
  | _, _ => fallback

/-! ## The float ceiling (R-02-FLOAT-CEILING)

A float `+`, `-`, `*`, `/` is rejected with `E_FLOAT_CEILING` unless its result is
known finite: an interval (`fltArith`) whose keys lie strictly between those of `-∞`
and `+∞` in the operation's format. Since rounding is monotone, the interval holds
every result the operands' intervals allow (`IeeeSound`), so in an accepted program
no float intermediate reaches ±∞, and none is NaN (its operands are finite, its
divisor non-zero). T7 does not need the rule (an intermediate ±∞ is not a panic in
the core); it is an acceptance rule of the spec, here exact for the analysis's own
intervals. -/

/-- The static type the float ceiling reads: `exprTy`, or `exprTyS` for an expression that holds
a proof-mode term (finding #910), which `Check` does not type — so a float operation on a
conversion's result is bounded too. -/
def exprTyF (prog : Program) (fn : Fn) (st : AState) (e : Expr) : Option Ty :=
  if e.hasOpaque then exprTyS prog st e else exprTy prog fn st e

/-- `E_FLOAT_CEILING`: a float `+`, `-`, `*`, `/` or `**` whose result `r` is not known to
stay finite. -/
def fceil (fc : PCx) (st : AState) (op : Prim) (args : List Expr) (r : AVal) : P Unit :=
  let e := Expr.prim op args
  -- a power has its base's type (R-00-REALPOW-1)
  let t := match op, args with
    | .pow _, [a] => exprTyF fc.prog fc.fn st a
    | .powI, [a, _] => exprTyF fc.prog fc.fn st a
    | .powR, [a, _] => exprTyF fc.prog fc.fn st a
    | _, _ => if [Prim.add, .sub, .mul, .quot].contains op then exprTyF fc.prog fc.fn st e else none
  match t with
  | some (.float ..) =>
    match r with
    | .flt _ l h =>
        if fltFin l h then pure ()
        else throw s!"E_FLOAT_CEILING: {repr op} on floats may reach ±∞ (worst case {fmtKey l}..{fmtKey h})"
    | _ => throw s!"E_FLOAT_CEILING: {repr op} on floats of unknown magnitude"
  | _ => pure ()

/-- Proof mode (finding #910): what an explicit conversion to `t` makes of its operand before
the binding: an integer to a float is rounded to the format at both ends, a float to the other
format re-rounded, a decimal scaled to more places by `10^scale` (R-02-CONV-2), a decimal's
units to a whole number by `10^-scale` (`round`). -/
def convertTo (t : Ty) (v : AVal) (scale : Int) : AVal :=
  match t, v with
  | .float _ d _ _ _, .num ⟨some lo, some hi⟩ =>
      let f := Fmt.ofDigits d
      .flt f (rkey f ((lo * unitScale : Int) : Rat)) (rkey f ((hi * unitScale : Int) : Rat))
  | .float .., .num _ => .top
  | .float _ d _ _ _, .flt g l h =>
      if g = Fmt.ofDigits d then v
      else
        let f := Fmt.ofDigits d
        .flt f (rkey f ((keyVal l : Int) : Rat)) (rkey f ((keyVal h : Int) : Rat))
  | .decimal .., .num i =>
      if 0 < scale then
        .num { lo := i.lo.map (· * 10 ^ scale.toNat), hi := i.hi.map (· * 10 ^ scale.toNat) }
      else v
  -- a decimal's units to a whole number (`round(x, mode)`, R-02-CONV-4): between the floor and
  -- the ceiling of units / 10^-scale, whatever the rounding mode
  | .integral, .num i =>
      if scale < 0 then
        let d : Int := 10 ^ (-scale).toNat
        .num { lo := i.lo.map (· / d), hi := i.hi.map (fun b => -((-b) / d)) }
      else v
  -- a finite float to a whole number (`round(x, mode)`): between the floor of its least and the
  -- ceiling of its greatest value (a key's value is its count of `2^-1074` units)
  | .integral, .flt _ l h =>
      if fltFin l h then
        .num { lo := some (keyVal l / (unitScale : Int)), hi := some (-((-(keyVal h)) / (unitScale : Int))) }
      else .top
  | _, _ => v

mutual
def aexpr (fc : PCx) (st : AState) : Expr → P AVal
  | .val v => do
      -- a closure literal creates a function value (`literalFits`: only at the top)
      if let .closure f env := v then proveClosure fc.prog f env
      pure (avalOf v)
  | .var x => pure (st.get x)
  -- R-09-SHORT-1: the right operand is evaluated only where the left one
  -- allows it, and is analysed under that path condition, with its facts (finding #756)
  | .prim .and [a, b] => do
      let _ ← aexpr fc st a
      if let some st' := refine st a true then
        let _ ← aexpr (fc.withF (fc.fs ++ condFactsC fc st a true)) st' b
      pure .top
  | .prim .or [a, b] => do
      let _ ← aexpr fc st a
      if let some st' := refine st a false then
        let _ ← aexpr (fc.withF (fc.fs ++ condFactsC fc st a false)) st' b
      pure .top

  | .prim op args => do
      let r ← aprimK op (← aargs fc st args) (positionedSubscript fc.prog fc.fn st op args || relSubscript fc st op args || relSlice fc st op args)
        (litKey args) (litPrefix op args)
      fceil fc st op args r
      -- an integer result is met with what the facts in scope bound it to (finding #701)
      pure (relMeetC fc fc.fs st (.prim op args) r)
  | .record _ fs => do pure (.record (← afields fc st fs))
  | .field r f => do
      match ← aexpr fc st r with
      | .record fvs => pure ((fvs.lookup f).getD .top)
      -- a member of a recursive group known by its type (#897): the field's declared type
      | .ofTy t => match t.unfold with
        | some (.record _ fts) => pure ((fts.lookup f).elim .top topOf)
        | _ => pure .top
      | _ => pure .top
  | .inject tag p => do pure (.tagged tag (← aexpr fc st p))
  | .call f args => do
      let callee ← findFnP fc.prog f
      let frame ← calleeFrame callee (← aargs fc st args)
      proveRequiresAt fc st (argRen callee (args.map exprVar)) callee frame
      pure (relMeetC fc (callFs fc.prog fc.fs (.call f args)) st (.call f args) (callResult fc.prog callee frame))
  | .callValue fe args _ _ => do
      let _ ← aexpr fc st fe
      let avs ← aargs fc st args
      match exprTy fc.prog fc.fn st fe with
      | some (.fn ps r _ _) =>
          for (t, v) in ps.zip avs do
            let _ ← bindTo fnValueParam t v
          pure (topOf r)
      | _ => unproven "a call through a value whose function type is not known"
  | .gateway g args => do
      let avs ← aargs fc st args
      match fc.prog.gateways.find? (·.name == g) with
      | some gw =>
          for (t, v) in gw.params.zip avs do
            let _ ← bindTo s!"argument of gateway {g}" t v
          pure (topOf gw.result)
      | none => unproven s!"no gateway {g}"
  -- proof mode (finding #910, `llvm_compiler/specs/prover.md`): a construct the core does not
  -- model. A constant read: its initialiser's obligations belong where it is declared, so its
  -- value is what the initialiser gives within the constant's type, else that type's range; an
  -- explicit conversion: the binding of its operand to the type (R-02-CONV-2); any other: its
  -- operands' obligations, then its own (`ob`), its value its declared range when `typed`
  | .opaque ty args why typed ob conv scale inl _ => do
      if why == libPowWhy then libPowA fc st args else
      if why == libFmaWhy then do libFmaOf (← aargs fc st args) else
      if why == modReduceWhy then do pure (modReduceOf ty scale (← aargs fc st args)) else
      let rest : P AVal := do
        let _ ← aargs fc st args
        match ob with
        | some m => unproven m
        | none => pure (if typed then (match ty with | some t => topOf t | none => .top) else .top)
      match args with
      | [a] =>
          if inl then
            let fallback : AVal := match ty with | some t => topOf t | none => .top
            match aexpr fc st a with
            | .error _ => pure fallback
            | .ok v => match ty with
              | none => pure v
              | some t => match bindTo "" t v with
                | .ok r => pure r
                | .error _ => pure fallback
          else if conv then do
            let v ← aexpr fc st a
            match ty with
            | some t => bindTo s!"conversion to {repr t}" t (convertTo t v scale)
            | none => pure v
          else if why == libAbsWhy then do
            -- `Math.abs(x)` of a float (finding #1045): the interval of `|x|`
            match ← aexpr fc st a with
            | .flt f l h => pure (absF f l h)
            | _ => rest
          else rest
      | _ => rest

def aargs (fc : PCx) (st : AState) : List Expr → P (List AVal)
  | [] => pure []
  | e :: es => do pure ((← aexpr fc st e) :: (← aargs fc st es))

def afields (fc : PCx) (st : AState) : List (String × Expr) → P (List (String × AVal))
  | [] => pure []
  | (f, e) :: fs => do pure ((f, ← aexpr fc st e) :: (← afields fc st fs))
end

/-- Conditions evaluated in order, each only once the earlier ones have held
(`require`, `ensure`, loop invariants): obligations 2 and 3 inside each, in
the state that assumes the earlier ones. The result is what `assumeAll`
gives; `none` when they cannot all hold. -/
def acheckAll (fc : PCx) (st : AState) : List Expr → P (Option AState)
  | [] => pure (some st)
  | c :: cs => do
      let _ ← aexpr (fc.withF []) st c
      match refine st (expandC fc.prog c) true with
      | some st' => acheckAll fc st' cs
      | none => pure none

/-! ## Statements -/

/-- Where control goes out of a statement: on to the next one, or to the
enclosing loop's next iteration or exit. -/
structure Flow where
  fall : Option AFState := none
  next : List AFState := []
  exits : List AFState := []
  deriving Inhabited

def Flow.stop : Flow := {}

/-- The join of two optional states: the bindings joined, the facts dropped (finding #701
stage (b): no facts are produced yet). -/
def joinOptF (a b : Option AFState) : Option AFState :=
  (joinOpt (a.map (·.b)) (b.map (·.b))).map AFState.ofB

/-- Merge two flows at the same depth. -/
def Flow.merge (a b : Flow) : Flow :=
  { fall := joinOptF a.fall b.fall, next := a.next ++ b.next, exits := a.exits ++ b.exits }

/-- A state with only its outer `n` bindings; the facts are dropped. -/
def AFState.outer (s : AFState) (n : Nat) : AFState := .ofB (s.b.outer n)

/-- A loop body's state once its scope is left, back to the outer `n` bindings, with the facts
over those bindings (finding #777): what an invariant after an iteration is proven from. -/
def AFState.outerF (s : AFState) (n : Nat) : AFState :=
  { b := s.b.outer n, f := RelDom.keepIn ((s.b.outer n).map (·.1)) s.f }

/-- A branch's state once its scope is left, back to the bindings of `st`: the facts over
`st`'s variables stay, and each fact over the branch's own declarations is eliminated
(`RelDom.popFacts`, Fourier-Motzkin) into the facts it implies over `st`'s variables (findings #701,
#1332). -/
def AFState.outerIn (s : AFState) (st : AState) : AFState :=
  { b := s.b.outer st.length, f := RelDom.popFacts s.f s.b st }

/-- The facts of `a` that `b` also holds, compared by their constant and terms. -/
def RelDom.factsMeet (a b : RelDom.Facts) : RelDom.Facts :=
  a.filter fun g => b.any fun h => decide (g.c = h.c ∧ g.ts = h.ts)

theorem RelDom.factsMeet_left {a b : RelDom.Facts} {g : RelDom.Lin} (h : g ∈ RelDom.factsMeet a b) :
    g ∈ a := (List.mem_filter.mp h).1

theorem RelDom.factsMeet_right {a b : RelDom.Facts} {g : RelDom.Lin} (h : g ∈ RelDom.factsMeet a b) :
    g ∈ b := by
  obtain ⟨k, hk, hd⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
  obtain ⟨h1, h2⟩ := of_decide_eq_true hd
  cases g; cases k; simp only at h1 h2; subst h1; subst h2; exact hk

/-- The join of the two branches' fall states of an `if`: where only one branch falls
through (the other ends in `exit`, `return`, a panic), its facts stay; where both do, the
bindings are joined and the facts of one that the other entails stay (`RelDom.factsJoin`): the
fall state comes from one of the branches, whose facts it satisfies (finding #1332). -/
def joinFall : Option AFState → Option AFState → Option AFState
  | none, b => b
  | some a, none => some a
  | some a, some b => some { b := a.b.join b.b, f := RelDom.factsJoin a.f b.f }

/-- Keep only the outer `n` bindings in every state of a flow. -/
def Flow.outer (f : Flow) (n : Nat) : Flow :=
  { fall := f.fall.map (·.outer n), next := f.next.map (·.outer n),
    exits := f.exits.map (·.outer n) }

/-- Every state of a flow seen from the enclosing state `st` (`AFState.outerIn`): its bindings back to
`st`'s, its facts over the popped bindings eliminated and those over `st`'s variables kept
(finding #1332). -/
def Flow.outerK (f : Flow) (st : AState) : Flow :=
  { fall := f.fall.map (·.outerIn st), next := f.next.map (·.outerIn st),
    exits := f.exits.map (·.outerIn st) }

/-- Merge two flows at the same depth, the fall states joined with their facts (`joinFall`): where
only one falls through its facts stay, where both do the facts one holds that the other entails. -/
def Flow.mergeK (a b : Flow) : Flow :=
  { fall := joinFall a.fall b.fall, next := a.next ++ b.next, exits := a.exits ++ b.exits }

/-- The flow of an `if` from its branches' flows, at the depth of `st`: each branch seen from `st`
(`Flow.outerK`), merged with the fall states' facts joined (`Flow.mergeK`, findings #701, #1332). -/
def Flow.condJoin (st : AState) (ft ff : Flow) : Flow :=
  (ft.outerK st).mergeK (ff.outerK st)


/-! ## The trip-count rule (R-10-INVARIANT-1, findings #451, #483)

The translation of `for i in a..b [step k]` (`forRange` in `llvm_compiler/core/translate.go`)
is a `while TRUE` whose body ends `if b - k < i exit; i = i + k`, or, for a negative step
(R-10-STEP-2: it counts down from `b`), `if i < a + k exit; i = i - k`; `i` is assigned nowhere
else (`next` in a `for` is not translated). Counting in the loop's direction (`tripDir`: the
values negated going down), such a loop runs at most `J` iterations past the exit test, where
`J` follows from `i`'s entry range, the step and the largest value of the exit bound. An
additive update `acc = acc + e` or `acc = acc - e` at the top of the body, the only assignment
of `acc`, then leaves `acc` in `init + j * E` after `j` iterations, with `init` its entry range
and `E` the range of the increment (`e`, or `-e`) where the update runs. So at the head of every
iteration `acc` lies in `init + J * (E ∪ 0)`, and the head is narrowed to it (`tripHead`). `E` is
computed from what the head knows, forgetting every variable the statements before the update
(and the update itself) assign; `J` from the head with everything the body assigns before the
test forgotten. A loop recognised as counted but left by `next` is analysed by the ordinary rule.

For the counted loop the translation of `for x in c` emits (`forEach`), R-10-INVARIANT-1 takes
`n` and `m` from the enclosing function's `require count(c) <= N` / `>= M` alone, else
`MAX_LENGTH` / 0 (R-00-VERIFY-7: the specified analysis alone defines acceptance). So the exit
bound `count(c) - 1` is widened to that (`forEachSpec`, `tripWiden`): a literal's tracked length
does not shorten the loop.

The least count (finding #484): when the statements before the test have no `exit` of this loop
(`exitFreeB`), the loop is left by its exit test only, after `u` updates with `m <= u <= J + 1`,
`m` from the smallest exit bound and the largest entry value of `i` (`tripMin`). Each exit is
then narrowed to `init + u * E` over those `u` (`tripLeave`): `init + m * lo` when the increment's
`lo >= 0`, else `init + (J + 1) * lo`, and `init + (J + 1) * hi` when `hi >= 0`, else
`init + m * hi`. So `for i in 1..10` adding `1` leaves `0 + 10 * 1 .. 0 + 10 * 1`.

Finding #876. `E` also knows the typed declarations among the statements before the update
(`declTops`): a declaration binds a value of its type, kept while nothing assigns it, so
`for x in xs` (whose translation declares `x` in its element type at the top of the element arm)
adding `x` steps by `x`'s range. An update at the top of a branch of an `if`, the variable
assigned nowhere else in the body (`condTop`, `condAccs`), adds an increment or 0 per pass: the
head narrows it to the same `init + J * (E ∪ 0)` and the exit to `init + (J + 1) * (E ∪ 0)`
(R-10-INVARIANT-1: such an update's least count is 0). -/

/-- Forget everything known of `xs` (`top`: not even the declared range). -/
def AState.forget (st : AState) (xs : List String) : AState :=
  st.map fun (y, t, v) => if xs.contains y then (y, t, .top) else (y, t, v)

/-- The sum of `j` values of an interval: `j * lo .. j * hi`. -/
def Itv.scale (i : Itv) (j : Nat) : Itv :=
  { lo := i.lo.map ((j : Int) * ·), hi := i.hi.map ((j : Int) * ·) }

/-- The sum of `u` values of an interval, over `m <= u <= n` (R-10-INVARIANT-1): each end at
the count that makes it extreme. -/
def Itv.scaleRange (i : Itv) (m n : Nat) : Itv :=
  { lo := i.lo.map fun l => if 0 ≤ l then (m : Int) * l else (n : Int) * l,
    hi := i.hi.map fun h => if 0 ≤ h then (n : Int) * h else (m : Int) * h }

/-- An interval in the direction of counting: as it is ascending, negated descending. -/
def tripDir (down : Bool) (i : Itv) : Itv := if down then i.neg else i

/-- The step of a counted loop's counter: `k` ascending, `-k` descending. -/
def tripStep (k : Int) (down : Bool) : Int := if down then -k else k

/-- A counted loop body: `pre`, then the exit test and the step (`if h < i exit; i = i + k`, or
`down`, `if i < h exit; i = i - k`) with `k > 0`, `i` assigned nowhere in `pre`. -/
def countedLoop (body : List Stmt) : Option (List Stmt × Expr × String × Int × Bool) :=
  match body.reverse with
  | .assign i (.prim .add [.var i', .val (.int k)]) :: .cond (.prim .lt [h, .var i'']) [.exit] [] :: rpre =>
      if i' == i && i'' == i && decide (0 < k) && !(assignedIn rpre.reverse).contains i then
        some (rpre.reverse, h, i, k, false)
      else none
  | .assign i (.prim .sub [.var i', .val (.int k)]) :: .cond (.prim .lt [.var i'', h]) [.exit] [] :: rpre =>
      if i' == i && i'' == i && decide (0 < k) && !(assignedIn rpre.reverse).contains i then
        some (rpre.reverse, h, i, k, true)
      else none
  | _ => none

/-- The additive updates `acc = acc + e` (`false`) and `acc = acc - e` (`true`) among a block's
statements, each its variable's only assignment there: `(acc, e, subtracted, the statements
before it)`. -/
def accTop : List Stmt → List Stmt → List (String × Expr × Bool × List Stmt)
  | _, [] => []
  | before, s :: after =>
      (match s with
        | .assign a (.prim .add [.var a', e]) =>
            if a' == a && !(assignedIn before).contains a && !(assignedIn after).contains a
            then [(a, e, false, before)] else []
        | .assign a (.prim .sub [.var a', e]) =>
            if a' == a && !(assignedIn before).contains a && !(assignedIn after).contains a
            then [(a, e, true, before)] else []
        | _ => []) ++ accTop (before ++ [s]) after

/-- The additive updates of a counted loop's body before its test: those of `accTop`, and those
at the top of the element arm of `case item [NONE => panic, x => arm]`, the shape the translation
of `for x in c` emits (`forEach`): its other arm never completes, so the element arm runs on every
completed iteration. Each is its variable's only assignment, and not the element's binder; the
statements before an arm's update are those before the `case` and those of the arm before it. -/
def accumulators : List Stmt → List Stmt → List (String × Expr × Bool × List Stmt)
  | _, [] => []
  | before, s :: after =>
      (match s with
        | .case _ [(.none, [.panic _ _ _]), (.some x, arm)] =>
            (accTop [] arm).filterMap fun q =>
              if !(assignedIn before).contains q.1 && !(assignedIn after).contains q.1 && q.1 != x
              then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none
        | _ => accTop before [s] |>.filter fun q => !(assignedIn after).contains q.1)
        ++ accumulators (before ++ [s]) after

/-- The additive updates at the top of a branch of an `if` among a block's statements, or
(recursively) the conditional updates of such a branch (finding #880: an `if` nested in an `if`),
the variable assigned nowhere else in the block (in particular not in the other branch): on each
pass the update runs or the variable is unchanged, so each pass adds an increment or 0 (finding
#876, R-10-INVARIANT-1: the least count is then 0). `(acc, e, subtracted, the statements before
the `if` and those of the branch before the update)`. The two arms of an optional `case`
(`[some x => t, none => f]` or `[none => t, some x => f]`, the translation of a narrowing `if x?`)
are two such branches (finding #2249): the `case` runs exactly one of them when it completes. -/
def condTop : List Stmt → List Stmt → List (String × Expr × Bool × List Stmt)
  | _, [] => []
  | before, .cond c t f :: after =>
      ((accTop [] t ++ condTop [] t).filterMap fun q =>
        if !(assignedIn f).contains q.1 && !(assignedIn before).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none) ++
      ((accTop [] f ++ condTop [] f).filterMap fun q =>
        if !(assignedIn t).contains q.1 && !(assignedIn before).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none) ++
      condTop (before ++ [.cond c t f]) after
  | before, .case scr [(.some x, t), (.none, f)] :: after =>
      ((accTop [] t ++ condTop [] t).filterMap fun q =>
        if !(assignedIn f).contains q.1 && !(assignedIn before).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none) ++
      ((accTop [] f ++ condTop [] f).filterMap fun q =>
        if !(assignedIn t).contains q.1 && !(assignedIn before).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none) ++
      condTop (before ++ [.case scr [(.some x, t), (.none, f)]]) after
  | before, .case scr [(.none, t), (.some x, f)] :: after =>
      ((accTop [] t ++ condTop [] t).filterMap fun q =>
        if !(assignedIn f).contains q.1 && !(assignedIn before).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none) ++
      ((accTop [] f ++ condTop [] f).filterMap fun q =>
        if !(assignedIn t).contains q.1 && !(assignedIn before).contains q.1 &&
          !(assignedIn after).contains q.1 then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none) ++
      condTop (before ++ [.case scr [(.none, t), (.some x, f)]]) after
  | before, s :: after => condTop (before ++ [s]) after
termination_by _ l => sizeOf l
decreasing_by all_goals (simp_wf; omega)

/-- The conditional updates of a counted loop's body before its test, as `accumulators` finds
the unconditional ones: those of `condTop`, at the body's top or at the top of the element arm of
the translation of `for x in c`. -/
def condAccs : List Stmt → List Stmt → List (String × Expr × Bool × List Stmt)
  | _, [] => []
  | before, s :: after =>
      (match s with
        | .case _ [(.none, [.panic _ _ _]), (.some x, arm)] =>
            (condTop [] arm).filterMap fun q =>
              if !(assignedIn before).contains q.1 && !(assignedIn after).contains q.1 && q.1 != x
              then some (q.1, q.2.1, q.2.2.1, before ++ q.2.2.2) else none
        | _ => condTop before [s] |>.filter fun q => !(assignedIn after).contains q.1)
        ++ condAccs (before ++ [s]) after

/-- The names the statements before an update declare, each known by its declared range where the
update runs (finding #876): a declaration `x: T = e` binds a value of `T` (`conform`,
R-02-ARITH-4), which it keeps while nothing assigns `x`. So the typed declarations among `ss`
(the top level of the statements `all` before the update) of names `all` never assigns, of types
with no position, are pushed with `topOf T`. The element of `for x in c` is such a declaration
(`forEach` declares the loop variable at the top of the element arm), so `t = t + x` steps by
`x`'s range. -/
def declTops (all : List Stmt) : List Stmt → AState → AState
  | [], st => st
  | .decl x t _ :: ss, st =>
      declTops all ss (if !(assignedIn all).contains x && !t.hasPosition then (x, t, topOf t) :: st else st)
  | _ :: ss, st => declTops all ss st

/-- What an increment may be where its update runs, from what the loop head knows and what the
statements before the update declare (`declTops`): the range of `e`, negated for a subtraction. -/
def accStep (head0 : AState) (a : String) (e : Expr) (g : Bool) (before : List Stmt) : Itv :=
  tripDir g (peval (declTops before before (head0.forget (a :: assignedIn before))) e).itv

/-- The length R-10-INVARIANT-1 gives a collection `c` iterated by `for x in c`: for a parameter,
what the enclosing function's `require` alone says of `count(c)` (R-11-REQUIRE-6: a
`require count(c) <= N` and `>= M`), from its parameters anywhere in their declared types;
otherwise `0..MAX_LENGTH` (R-07-COLL-6). Nothing the analysis tracks at the loop (a literal's
length, a path condition) enters it. -/
def specLen (fn : Fn) (c : String) : Itv :=
  if fn.params.any (·.name == c) then
    let st : AState := fn.params.map fun q => (q.name, q.ty, topOf q.ty)
    match ((assumeAll st fn.require).getD st).get c with
    | .coll l _ | .dict l _ _ _ => l
    | _ => Itv.len
  else Itv.len

/-- The statements between the element `case` and the counted test in the translation of
`for x in c` over a bounded source of capacity `N` (`forEach`, R-17-BOUNDED-2, finding #880): the
count test `if count(c) - 1 < k exit`, the loop's normal end, then `if b < k panic`, `b` the
counted test's bound `N - 1`. The source holds at most `N` elements (every growth of a bounded
value is checked against its capacity, R-17-BOUNDED-3), so the count test leaves first and the
panic never runs; the counted test `N - 1 < k` after it is then never true, and the loop is
counted by `N` (R-10-INVARIANT-1). -/
def boundedForm : List Stmt → Int → Bool
  | [.cond (.prim .lt [.prim .sub [.prim .count [.var _], .val (.int 1)], .var k]) [.exit] [],
     .cond (.prim .lt [.val (.int b'), .var k']) [.panic _ _ _] []], b => b' == b && k' == k
  | _, _ => false

/-- The exit bound R-10-INVARIANT-1 specifies for the counted loop the translation of `for x in c`
emits (`forEach`: the body starts with the iterator's `next` and `case item [NONE => panic, …]`,
the test is `count(c) - 1 < k`): `count(c) - 1` over `specLen`. Over a bounded source
(`BoundedList(T, N)`, `BoundedSet`, `BoundedMap`, `BoundedString`; R-17-BOUNDED-2, finding #880)
the translation counts by the capacity (`boundedForm`): the test is `N - 1 < k`, specified as
itself. `none` for any other loop (a range `for`, whose bounds are the analysis's ranges of `a`
and `b`, as specified). -/
def forEachSpec (fn : Fn) (pre : List Stmt) (h : Expr) : Option Itv :=
  match pre with
  | .loanCall _ _ :: .case _ [(.none, [.panic _ _ _]), (.some _, _)] :: rest =>
      match h with
      | .prim .sub [.prim .count [.var c], .val (.int 1)] => some ((specLen fn c).sub (.pt 1))
      | .val (.int b) => if boundedForm rest b then some (.pt b) else some Itv.top
      | _ => some Itv.top
  | _ => none

/-- The exit bound's range: for a `for` over a collection, the specified one (`forEachSpec`)
joined with what the analysis knows, so it is never narrower than the specification
(R-00-VERIFY-7) and always holds (if a `mutable` collection changed before the loop, the
analysis's range covers it). -/
def tripWiden (fn : Fn) (pre : List Stmt) (h : Expr) (t : Itv) : Itv :=
  match forEachSpec fn pre h with
  | some s => t.join s
  | none => t

/-- The range of the exit bound, from the head with what `pre` assigns forgotten (widened by
`tripWiden`), in the direction of counting. -/
def tripBound (fn : Fn) (head0 : AState) (pre : List Stmt) (h : Expr) (down : Bool) : Itv :=
  tripDir down (tripWiden fn pre h (peval (head0.forget (assignedIn pre)) h).itv)

/-- The most iterations a counted loop completes. -/
def tripMax (fn : Fn) (st0 head0 : AState) (pre : List Stmt) (h : Expr) (i : String) (k : Int)
    (down : Bool) : Option Nat :=
  match st0.get i with
  | .num I => match (tripDir down I).lo, (tripBound fn head0 pre h down).hi with
    | some lo, some hi => some ((hi - lo) / k + 1).toNat
    | _, _ => none
  | _ => none

/-- The fewest updates before a counted loop with no other `exit` is left by its test. -/
def tripMin (fn : Fn) (st0 head0 : AState) (pre : List Stmt) (h : Expr) (i : String) (k : Int)
    (down : Bool) : Option Nat :=
  match st0.get i with
  | .num I => match (tripDir down I).hi, (tripBound fn head0 pre h down).lo with
    | some hi, some lo => some ((lo - hi) / k + 2).toNat
    | _, _ => none
  | _ => none

/-- An accumulator's range at every head: `init + J * (E ∪ 0)`. -/
def tripRange (st0 head0 : AState) (J : Nat) (a : String) (e : Expr) (g : Bool) (before : List Stmt) : Itv :=
  (st0.get a).itv.add (((accStep head0 a e g before).join (.pt 0)).scale J)

/-- Narrow one accumulator at the head. -/
def tripNarrow (st0 head0 : AState) (J : Nat) (hd : AState) (q : String × Expr × Bool × List Stmt) : AState :=
  match head0.get q.1, st0.get q.1 with
  | .num cur, .num _ => hd.set q.1 (.num (cur.meet (tripRange st0 head0 J q.1 q.2.1 q.2.2.1 q.2.2.2)))
  | _, _ => hd

/-- The head of a counted loop: the ordinary head with each accumulator narrowed by the
trip-count rule. -/
def tripHead (fn : Fn) (st0 head0 : AState) (body : List Stmt) : Option AState := do
  let (pre, h, i, k, down) ← countedLoop body
  let J ← tripMax fn st0 head0 pre h i k down
  let accs := accumulators [] pre
  let cds := condAccs [] pre
  if accs.isEmpty && cds.isEmpty then none
  -- a conditional update adds an increment or 0 per pass: `init + J * (E ∪ 0)` too
  pure (cds.foldl (tripNarrow st0 head0 J) (accs.foldl (tripNarrow st0 head0 J) head0))

mutual
/-- No `exit` of the enclosing loop: none outside a nested `while`, which catches its own. -/
def stmtExitFree : Stmt → Bool
  | .exit => false
  | .cond _ t f => exitFreeB t && exitFreeB f
  | .case _ arms => exitFreeArms arms
  | .try body hs => exitFreeB body && exitFreeH hs
  | .with _ _ _ body => exitFreeB body
  | .withMatch _ _ t _ f => exitFreeB t && exitFreeB f
  | .mapTake _ _ _ body => exitFreeB body
  | .opaqueBlock body => exitFreeB body
  | _ => true

def exitFreeB : List Stmt → Bool
  | [] => true
  | s :: ss => stmtExitFree s && exitFreeB ss

def exitFreeArms : List (Pat × List Stmt) → Bool
  | [] => true
  | (_, b) :: as => exitFreeB b && exitFreeArms as

def exitFreeH : List (Catch × String × List Stmt) → Bool
  | [] => true
  | (_, _, b) :: hs => exitFreeB b && exitFreeH hs
end

/-- Narrow one accumulator where the loop is left: `init + u * E` over `m <= u <= J + 1`. -/
def tripExitNarrow (st0 head0 : AState) (J m : Nat) (hd : AState) (q : String × Expr × Bool × List Stmt) :
    AState :=
  match hd.get q.1, st0.get q.1 with
  | .num cur, .num init =>
      hd.set q.1 (.num (cur.meet (init.add ((accStep head0 q.1 q.2.1 q.2.2.1 q.2.2.2).scaleRange m (J + 1)))))
  | _, _ => hd

/-- Narrow one conditional accumulator where the loop is left: `init + (J + 1) * (E ∪ 0)` (each of
the at most `J + 1` passes adds an increment or 0, so the least count is 0). -/
def tripExitNarrowC (st0 head0 : AState) (J : Nat) (hd : AState) (q : String × Expr × Bool × List Stmt) :
    AState :=
  match hd.get q.1, st0.get q.1 with
  | .num cur, .num init =>
      hd.set q.1 (.num (cur.meet (init.add (((accStep head0 q.1 q.2.1 q.2.2.1 q.2.2.2).join (.pt 0)).scale (J + 1)))))
  | _, _ => hd

/-- Where a counted loop is left by an `exit`: each accumulator narrowed by the least and the
greatest number of updates, when the exit test is the loop's only `exit` (R-10-INVARIANT-1);
otherwise nothing is narrowed. -/
def tripLeave (fn : Fn) (st0 head0 : AState) (body : List Stmt) (s : AState) : AState :=
  match countedLoop body with
  | some (pre, h, i, k, down) =>
      match tripMax fn st0 head0 pre h i k down, tripMin fn st0 head0 pre h i k down with
      | some J, some m =>
          if exitFreeB pre then
            (condAccs [] pre).foldl (tripExitNarrowC st0 head0 J)
              ((accumulators [] pre).foldl (tripExitNarrow st0 head0 J m) s)
          else s
      | _, _ => s
  | none => s

/-- Does the body change `x` only element by element (`x[i] = v`, `keepsLength`)? -/
def lenKept (x : String) (body : List Stmt) : Bool :=
  (flattenBlock body).all fun
    | .assign y e => y != x || keepsLength x e
    | .loanCall _ args => !args.any (fun | .loan y => y == x | _ => false)
    | .withMatch src _ _ _ _ => src != x
    | .mapRelease m _ | .mapClear m | .mapPut m _ _ | .mapTake _ m _ _ => m != x
    | .mapMerge a b _ => a != x && b != x
    | .opaque _ as _ => !as.contains x
    | _ => true

/-- The facts before a loop that mention nothing its body assigns, or a list it changes element
by element only through its length (`lenKept`, finding #996): carried to every head, where each
iteration must have kept them (`carryKept`). -/
def loopCarry (fs : RelDom.Facts) (body : List Stmt) : RelDom.Facts :=
  (assignedIn body).foldl (fun f x => if lenKept x body then f.filter (RelDom.onlyCount x) else RelDom.kill x f) fs

/-- Every carried fact is kept by the facts an iteration ends with: one with the same terms and a
constant at least the carried fact's (`Σ + h.c ≤ 0` gives `Σ + g.c ≤ 0` for `g.c ≤ h.c`; finding
#1332, stage C). -/
def carryKept (carry fs : RelDom.Facts) : Bool :=
  carry.all fun g => fs.any fun h => decide (g.ts = h.ts ∧ g.c ≤ h.c)

/-- The sum of the coefficients of the atom `a` in a form (finding #1332, stage C). -/
def RelDom.coefOf (f : RelDom.Lin) (a : RelDom.Atom) : Int :=
  (f.ts.filter fun p => p.1 == a).foldl (fun s p => s + p.2) 0

/-- The candidate fact of one accumulator `q = (a, e, subtracted, before)` of a counted `for x in c`
(hidden counter `i`; `cond`: a conditional update): from the entry facts `fs`, the sum of a fact
`a - A ≤ 0` and `s` times one on the counter `L - i ≤ 0`, so `a - s·i + C ≤ 0` where each pass
adds at most `s` (`s < 0`: `i - U ≤ 0`, `-s` times it; a conditional update's `s` is at least `0`;
`s = 0`: the entry fact itself). `none` where the increment has no upper bound or no such facts
exist. -/
def accCand (head0 : AState) (fs : RelDom.Facts) (i : String) (cond : Bool)
    (q : String × Expr × Bool × List Stmt) : Option RelDom.Lin :=
  match (accStep head0 q.1 q.2.1 q.2.2.1 q.2.2.2).hi with
  | none => none
  | some hi =>
    let s : Int := if cond && hi < 0 then 0 else hi
    let a : RelDom.Atom := (q.1, [])
    let ia : RelDom.Atom := (i, [])
    let fn := fs.map RelDom.Lin.norm
    let want : Int := if s < 0 then 1 else -1
    match fn.find? (fun f => RelDom.coefOf f a == 1 && !f.ts.any (·.1 == ia) && RelDom.onlyBare q.1 f) with
    | none => none
    | some fa =>
      if s = 0 then some fa else
        match fn.find? (fun f => RelDom.coefOf f ia == want && !f.ts.any (·.1 == a) && RelDom.onlyBare i f) with
        | some fb => some ((fa.add (fb.scale (s.natAbs : Int))).norm)
        | none => none

/-- The facts a counted `for x in c` or `for i in a..count(c)` (the translation's `while TRUE` with
the counter `i`, its test `count(c) - 1 < i` and step `i = i + 1`) adds to its heads, from the entry
facts `fs` (findings #1332 stage C, #1358): the counter stays within the count, `i - count(c) ≤ 0`, and each
accumulator stays within its entry bound plus its step per completed pass (`accCand`). Only what
`fs` entails is kept, so each holds at the first head; an iteration must keep them
(`carryKept`) or the loop is analysed without them. -/
def loopCands (fn : Fn) (head0 : AState) (fs : RelDom.Facts) (body : List Stmt) : RelDom.Facts :=
  (match countedLoop body with
    | some (pre, .prim .sub [.prim .count [.var cv], .val (.int 1)], i, 1, false) =>
        let g := (RelDom.Lin.atom (i, [])).sub (RelDom.Lin.atom (cv, [RelDom.countF]))
        if RelDom.entails fs g then
          g :: ((accumulators [] pre).filterMap (accCand head0 fs i false) ++
                (condAccs [] pre).filterMap (accCand head0 fs i true))
        else []
    | _ => []).filter (RelDom.entails fs)

/-- The body of a `while`, analysed where the condition holds at the head. -/
def aloopBody (fc : PCx) (invs : List Expr) (carry : RelDom.Facts) (blk : AFState → P Flow) (head : AFState) (c : Expr) : P Flow :=
  match refine head.b c true with
  -- the body knows the carried facts and the invariants' (they hold at every head,
  -- R-10-INVARIANT-1, finding #996) and the condition's (finding #701)
  | some s => blk { b := s, f := carry ++ reqFacts fc head.b invs ++ condFactsC fc head.b c true }
  | none => pure Flow.stop

/-- The state a loop is left in: where the condition fails at a head, joined with the states
left by an `exit` (narrowed by `leave`). A loop left by its condition alone knows the
invariants' facts and the failed condition's there (finding #701); an `exit` state arrives with its
facts over the loop's variables (`AFState.outerF`), joined with them by `RelDom.factsJoin`
(finding #1332). `loopLeaveStep`: the state so far joined with one more `exit`'s. -/
def loopLeaveStep (n : Nat) (leave : AState → AState) (acc : Option AFState) (s : AFState) : Option AFState :=
  let y := leave (s.outerF n).b
  match acc with
  | none => some { b := y, f := (s.outerF n).f }
  | some a => some { b := a.b.join y, f := RelDom.factsJoin a.f (s.outerF n).f }

/-- The state a loop is left in (`loopLeaveStep` over the `exit`s, from the condition's failing). -/
def loopLeave (fc : PCx) (invs : List Expr) (carry : RelDom.Facts) (head : AState) (c : Expr) (fb : Flow) (n : Nat)
    (leave : AState → AState) : Option AFState :=
  fb.exits.foldl (loopLeaveStep n leave)
    ((refine head c false).map fun y => { b := y, f := carry ++ reqFacts fc head invs ++ condFactsC fc head c false })

/-- After the body: the invariants preserved by every iteration, including those left by
`next`, proven from the facts of the state the iteration ends in (`provenF` on `outerF`,
finding #777), and the state the loop is left in. `counted`: the head assumes the trip-count rule,
which counts every iteration through the exit test, so none may be left by `next`. -/
def aloopTail (fc : PCx) (invs : List Expr) (carry : RelDom.Facts) (n : Nat) (counted : Bool) (leave : AState → AState) (head : AFState)
    (c : Expr) (fb : Flow) : P Flow :=
  if counted && !(fb.outer n).next.isEmpty then unproven "a counted loop left by `next`"
  else if !(fb.fall.toList ++ fb.next).all (fun s => carryKept carry (s.outerF n).f) then
    unproven "a loop's entry facts not kept by an iteration"
  else do
    for s in fb.fall.toList ++ fb.next do
      for inv in invs do
        unless provenF fc (s.outerF n).f (s.outerF n).b inv do
          unproven s!"AssertError: invariant {repr inv} after an iteration"
    pure { fall := loopLeave fc invs carry head.b c fb n leave }

/-- A `while` from a head: the condition and the body analysed there, then `aloopTail`; `leave`
narrows the states the loop is left in by an `exit`. -/
def aloop (fc : PCx) (c : Expr) (invs : List Expr) (carry : RelDom.Facts) (n : Nat) (blk : AFState → P Flow) (head : AFState)
    (counted : Bool) (leave : AState → AState) : P Flow := do
  let _ ← aexpr (fc.withF []) head.b c
  aloopTail fc invs carry n counted leave head c (← aloopBody fc invs carry blk head c)

/-- A `while` from its first head with the carried facts `carry`: a counted loop's head
(R-10-INVARIANT-1) where that proves it, else the ordinary head. -/
def aloopRun (fc : PCx) (c : Expr) (invs : List Expr) (n : Nat) (blk : AFState → P Flow) (st0 head0 : AState)
    (body : List Stmt) (carry : RelDom.Facts) : P Flow :=
  match tripHead fc.fn st0 head0 body with
  | some head => match aloop fc c invs carry n blk (.ofB head) true (tripLeave fc.fn st0 head0 body) with
    | .ok f => pure f
    | .error _ => aloop fc c invs carry n blk (.ofB head0) false id
  | none => aloop fc c invs carry n blk (.ofB head0) false id

/-- The names a function's frame keeps unchanged from any return point to its `ensure`: its
parameters and their `'old` copies (R-11-PARAM, R-11-ENSURE-1). -/
def ensNames (fn : Fn) : List String := fn.params.flatMap fun q => [q.name, q.name ++ "'old"]

/-- The known value of `result` at a return (`retKnown`), as a valuation of call-atom arguments. -/
def ensSigma (fn : Fn) (kv : Option Val) : List (String × Val) :=
  match fn.result, kv with
  | some _, some w => [("result", w)]
  | _, _ => []

/-- The facts `result = e` at `return e` (finding #814 (c)(3)(ii), R-11-ENSURE-1): for a result
type whose binding keeps the returned number (`Ty.numRen`) and an `e` linear over atoms known
to be numbers (`guarded`) that do not mention `result`, `result - e ≤ 0` and `e - result ≤ 0`. -/
def retFactsNum (p : Program) (st : AState) (t : Ty) (e : Expr) : RelDom.Facts :=
  if t.numRen then
    match RelDom.linOf p e with
    | some l =>
        if RelDom.guarded st l && !l.mentions "result" then
          [(RelDom.Lin.atom ("result", [])).sub l, l.sub (RelDom.Lin.atom ("result", []))]
        else []
    | none => []
  else []

/-- The facts of `return quotient(y, c)` of a linear `y` by a positive literal `c` (finding #756):
for a result type whose binding keeps the returned number (`Ty.numRen`), `quotFacts` at `result`,
`c·result ≤ y ≤ c·result + c - 1` (Euclidean division, as for a declaration `x = quotient(y, c)`,
finding #909). -/
def retFactsQuot (p : Program) (t : Ty) (e : Expr) : RelDom.Facts :=
  if t.numRen then RelDom.quotFacts p "result" e else []

/-- The facts `count(result) = count(y)` at `return y` of a list or string variable the state
knows of (finding #996): binding the returned value keeps its length (`lenEqFacts`); at
`return append(y, w)` of a list or string, `count(result) = count(y) + 1` (finding #1357:
`append` returns `y`'s list one element longer, and binding keeps the length). -/
def retFactsLen (st : AState) (t : Ty) : Expr → RelDom.Facts
  | .var y => match st.get y with
    | .top => []
    | _ => RelDom.lenEqFacts "result" t (.var y)
  | .prim .append [.var y, _] => match st.get y with
    | .top => []
    | _ => if t.lenRen && y != "result" then
        [((RelDom.Lin.atom ("result", [RelDom.countF])).sub (RelDom.Lin.atom (y, [RelDom.countF]))).add (RelDom.Lin.const (-1)),
         (((RelDom.Lin.atom ("result", [RelDom.countF])).sub (RelDom.Lin.atom (y, [RelDom.countF]))).scale (-1)).add (RelDom.Lin.const 1)]
      else []
  | _ => []

/-- The expressions of a constructed record's fields, including the fields of
constructed result components. Depth bounds the traversal and its fact budget. -/
def retFieldsAt : Nat → Ty → Expr → List (List String × Ty × Expr)
  | depth + 1, .record _ fts, .record _ fes => fts.flatMap fun ft =>
      if !okStep ft.1 then [] else
        match fts.lookup ft.1, fes.lookup ft.1 with
        | some tf, some e => ([ft.1], tf, e) ::
            (retFieldsAt depth tf e).map fun a => (ft.1 :: a.1, a.2)
        | _, _ => []
  | _, _, _ => []

def retFactsRec (p : Program) (st : AState) (t : Ty) (e : Expr) : RelDom.Facts :=
  (retFieldsAt 2 t e).flatMap fun a =>
    match RelDom.linOf p a.2.2 with
    | some l =>
        if a.2.1.confId && RelDom.guarded st l && !l.mentions "result" then
          [(RelDom.Lin.atom ("result", a.1)).sub l, l.sub (RelDom.Lin.atom ("result", a.1))]
        else []
    | none => []

/-- The field paths of a record type that end at a field of a non-record type, to depth `n`. -/
def leafPaths : Nat → Ty → List (List String)
  | 0, _ => []
  | n + 1, .record _ fts => fts.flatMap fun ft => match fts.lookup ft.1 with
      | some (.record nm gs) => (leafPaths n (.record nm gs)).map (ft.1 :: ·)
      | some _ => [[ft.1]]
      | none => []
  | _, _ => []

/-- The variable and field path an expression reads, if it is one. -/
def pathOf : Expr → Option (String × List String)
  | .var x => some (x, [])
  | .field e f => (pathOf e).map fun xq => (xq.1, xq.2 ++ [f])
  | _ => none

/-- `result.f.P = x.Q.P` (finding #1337) at `return T(…, f = x.Q, …)` where field `f` is a group, for each numeric
leaf path `P` of `f`'s type the binding keeps. -/
def retFactsNest (st : AState) (t : Ty) : Expr → RelDom.Facts
  | .record _ fes => match t with
    | .record _ fts => fts.flatMap fun ft =>
        match fts.lookup ft.1, fes.lookup ft.1 with
        | some (.record nm gs), some src => match pathOf src with
            | some (x, Q) => (leafPaths 4 (.record nm gs)).flatMap fun P =>
                match (Ty.record nm gs).atPath P with
                | some t' =>
                    if x != "result" && okStep ft.1 && t'.confId && P.all okStep && Q.all okStep &&
                        RelDom.numA st (x, Q ++ P) then
                      [(RelDom.Lin.atom ("result", ft.1 :: P)).sub (RelDom.Lin.atom (x, Q ++ P)),
                       (RelDom.Lin.atom (x, Q ++ P)).sub (RelDom.Lin.atom ("result", ft.1 :: P))]
                    else []
                | none => []
            | none => []
        | _, _ => []
    | _ => []
  | _ => []

/-- The facts at `return e`: those of a number (`retFactsNum`), of a list's length
(`retFactsLen`), of a record's fields (`retFactsRec`), of the fields of a group a record
copies whole (`retFactsNest`, finding #1337), and, at `return f(…)`, the callee's `ensure` over
its result (`lenCallFacts` at `result`, finding #1353: the invariant of a returned group). -/
def retFacts (p : Program) (st : AState) (t : Ty) (e : Expr) : RelDom.Facts :=
  retFactsNum p st t e ++ retFactsQuot p t e ++ retFactsLen st t e ++ retFactsRec p st t e ++ retFactsNest st t e ++
    lenCallFacts p "result" t e

/-- Rename one variable argument of a call atom after copying its whole value. -/
def RelDom.copyArgKey (src dst y : String) : String :=
  match argPathDec y with
  | some (base, fs) => if base == src then (argPath dst fs).getD y else y
  | none => if y == src then dst else y

def RelDom.copyCallArg (src dst : String) (a : RelDom.Atom) : RelDom.Atom :=
  if RelDom.isCallA a then
    (a.1, RelDom.callF :: a.2.tail.map (RelDom.copyArgKey src dst))
  else a

/-- A conforming return of a variable preserves call conditions over that value.
Only whole-call facts are transported here; their arguments are matched by value. -/
def retIdentityFacts (t : Ty) (e : Expr) (fs : RelDom.Facts) : RelDom.Facts :=
  match e with
  | .var src =>
      if t.confId && src != "result" && !RelDom.isKey src then
        (fs.filter fun f => !(f.mentions "result") && f.mentions src &&
          f.ts.all (fun a => RelDom.isCallA a.1)).map fun l =>
            ⟨l.c, l.ts.map (fun a => (RelDom.copyCallArg src "result" a.1, a.2))⟩
      else []
  | _ => []

/-- Call facts transported from a record source to the result through copied fields. -/
def retSourceFacts (src : String) (fields : List String) (fs : RelDom.Facts) : RelDom.Facts :=
  if src == "result" then [] else
  (fs.filter fun f => !f.mentions "result" && f.mentions src && f.ts.all (fun a =>
    RelDom.isCallA a.1 && a.1.2.tail.all (RelDom.keepCallArg src fields))).map fun l =>
      ⟨l.c, l.ts.map (fun a => (RelDom.copyCallArg src "result" a.1, a.2))⟩

def retCopiedFacts (t : Ty) (e : Expr) (fs : RelDom.Facts) : RelDom.Facts :=
  match e with
  | .record _ fes =>
      let sources := (fes.filterMap fun (_, v) => match v with
        | .field (.var x) _ => some x
        | _ => none).eraseDups
      sources.flatMap fun src => retSourceFacts src (copiedFields src t e) fs
  | _ => []

def retFactsWith (p : Program) (st : AState) (t : Ty) (e : Expr) (fs : RelDom.Facts) : RelDom.Facts :=
  retFacts p st t e ++ retIdentityFacts t e fs ++ retCopiedFacts t e fs

/-- The most facts `ensProj` keeps (finding #1354): the sums of all pairs of `n` facts are `n²`
facts, and every one of them is a premise of each infeasibility check of the `ensure` (itself
quadratic), once per alternative of the return; the first `maxProj` (the facts, then the sums in
order) are kept. Dropping facts keeps what is proven sound. -/
def maxProj : Nat := 64

/-- The facts at a return with one local eliminated (finding #996): the sums of two facts
(`combos`) of the return point — those of the body, any over `result` dropped, and those of
`result = e` — normalised, that read the variables `names` alone. A bound computed through a
local (`v <= f(w)`, `result = v`) reaches an `ensure` over `result` and the parameters. -/
def ensProj (names : List String) (fs rf : RelDom.Facts) : RelDom.Facts :=
  (RelDom.keepIn names ((RelDom.combos (RelDom.kill "result" fs ++ rf)).map RelDom.Lin.norm ++
    RelDom.elimStep1 (RelDom.kill "result" fs ++ rf) (RelDom.kill "result" fs ++ rf))).take maxProj

/-- `ensProj` of facts already gathered (`result` dropped from the body's facts, those of
`result = e` added): the sums of two, normalised, over `names` alone, at most `maxProj`. -/
def ensProjU (names : List String) (u : RelDom.Facts) : RelDom.Facts :=
  (RelDom.keepIn names ((RelDom.combos u).map RelDom.Lin.norm ++ RelDom.elimStep1 u u)).take maxProj

/-- The atoms of `ts` not in `s`, consed on `s`. -/
def addAtoms (s : List RelDom.Atom) (ts : RelDom.Terms) : List RelDom.Atom :=
  ts.foldl (fun acc p => if acc.contains p.1 then acc else p.1 :: acc) s

/-- One pass over the facts: each fact that shares an atom with `s` adds its atoms. -/
def coneStep (fs : RelDom.Facts) (s : List RelDom.Atom) : List RelDom.Atom :=
  fs.foldl (fun acc f => if f.ts.any (fun p => acc.contains p.1) then addAtoms acc f.ts else acc) s

/-- The atoms connected to `s` through the facts `fs` (a pass per fact reaches every one). -/
def coneAtoms (fs : RelDom.Facts) : Nat → List RelDom.Atom → List RelDom.Atom
  | 0, s => s
  | n + 1, s => coneAtoms fs n (coneStep fs s)

/-- The facts of `fs` connected to the atoms of the facts `goal` through shared atoms (a fact with
no atom included) (finding #1357): the part of `fs` that a derivation of the contradiction of
`goal` can use. A sublist of `fs`, so every fact of it holds where those of `fs` do. -/
def coneOf (goal fs : RelDom.Facts) : RelDom.Facts :=
  let s := coneAtoms fs (fs.length + 1) (addAtoms [] (goal.flatMap fun f => f.ts))
  fs.filter fun f => f.ts.isEmpty || f.ts.any fun p => s.contains p.1

/-- The names an `ensure` reads at a return: the parameters and their `'old` copies, and
`result` when the return binds it. -/
def ensProjNames (fn : Fn) (result : Option AVal) : List String :=
  match fn.result, result with
  | some _, some _ => "result" :: ensNames fn
  | _, _ => ensNames fn

/-- The facts the operand `c` of the `ensure` `e` is tested with at a return (finding #1357): of
the facts `keepIn` the names and `ensProjU` of the return point's facts, those of the cone of `c`
(`coneOf`: connected to the atoms of `c`'s facts, taken true or false), and the facts of the call
atoms of `e`. A sublist of the facts the whole return point gives (`ensProj` of all of them was
cut at `maxProj`, dropping the sums a chain through several facts needs). -/
def ensFactsAt (fc : PCx) (fs : RelDom.Facts) (kv : Option Val) (rf : RelDom.Facts) (result : Option AVal)
    (st : AState) (e c : Expr) : RelDom.Facts :=
  let seed := RelDom.condFacts fc.prog st c false ++ RelDom.condFacts fc.prog st c true
  coneOf seed (RelDom.keepIn (ensNames fc.fn) fs ++ RelDom.keepIn ("result" :: ensNames fc.fn) rf) ++
    ensProjU (ensProjNames fc.fn result) (coneOf seed (RelDom.kill "result" fs ++ rf)) ++
    callVals fc.prog (ensSigma fc.fn kv) (RelDom.condFacts fc.prog st e false)

/-- Obligation 4 at a normal return: every `ensure` holds, with `result` (if
any) bound to the returned value. An `ensure` is proven from the box (`proven` on its
expansion) or from the facts `fs` of the return point (finding #814): those over the
parameters and their `'old` copies (`keepIn (ensNames fn)`) still hold where the `ensure` is
evaluated, since leaving the body's scopes leaves the parameters' bindings alone. The facts
`rf` over `result` and the parameters (`retFacts`, `keepIn ("result" :: ensNames fn)`) hold
with `result` bound to the returned value; and `ensProj` of both, a local eliminated. -/
def proveEnsuresFor (fc : PCx) (checks : List Expr) (fs : RelDom.Facts) (kv : Option Val)
    (st : AState) (result : Option AVal) (rf : RelDom.Facts) : P Unit := do
  let st := match fc.fn.result, result with
    | some t, some v => ("result", t, v) :: st
    | _, _ => st
  let _ ← acheckAll fc st fc.fn.ensure
  for e in checks do
    unless proven st (expandC fc.prog e) || provenFPm fc (ensFactsAt fc fs kv rf result st e) st e do
      unproven s!"AssertError: ensure {repr e} of {fc.fn.name} at this return"

def proveEnsures (fc : PCx) (fs : RelDom.Facts) (kv : Option Val) (st : AState) (result : Option AVal)
    (rf : RelDom.Facts := []) : P Unit :=
  proveEnsuresFor fc fc.fn.ensure fs kv st result rf

/-- The formal field names a call-free predicate can read. -/
def clauseReads : Expr → List String
  | .var x => [x]
  | .field e _ => clauseReads e
  | .prim _ [a] => clauseReads a
  | .prim _ [a, b] => clauseReads a ++ clauseReads b
  | _ => []

def clauseFieldShape (root : String) (fields : List String) : List (String × Expr) :=
  fields.map fun f => (f, .field (.var root) f)

/-- Positive top-level conjuncts in source order. -/
def flattenConjuncts : Expr → List Expr
  | .prim .and [left, right] => flattenConjuncts left ++ flattenConjuncts right
  | condition => [condition]

def forwardedFields (receiver : String) : List Expr → Option (List String)
  | [] => some []
  | .field (.var x) f :: rest =>
      if x == receiver then (forwardedFields receiver rest).map (f :: ·) else none
  | _ => none

def isInvariantCall (wrapper source : String) : Expr → Bool
  | .call name [.var x] => name == wrapper && x == source
  | _ => false

/-- Only a generated group wrapper forwarding its fields unchanged, in order,
    to an eligible predicate supplies the body of a retained return clause. -/
def invariantFieldBody (p : Program) (wrapper : String) (t : Ty) (fields : List String) : Option Expr := do
  guard (wrapper.startsWith "group_invariant_of_")
  let definition ← p.fns.find? (·.name == wrapper)
  let [receiver] := definition.params | none
  guard (receiver.ty == t && !receiver.isMutable)
  let .call inner args ← predHdr definition false | none
  let helper ← p.fns.find? (·.name == inner)
  guard (helper.params.map (·.name) == fields && !helper.params.any (·.isMutable))
  guard (forwardedFields receiver.name args == some fields)
  let raw ← predHdr helper true
  let body ← flatX (callK p (predDepth - 2) true) fields raw
  guard (predOk fields body)
  pure body

structure ReturnInvariantPlan where
  wrapper : String
  param : Param
  fields : List String
  copied : List String
  body : Expr
  others : List Expr

def ReturnInvariantPlan.affected (plan : ReturnInvariantPlan) : List Expr :=
  ((flattenConjuncts plan.body).filter fun leaf => !(clauseReads leaf).all plan.copied.contains).map
    (substE (clauseFieldShape "result" plan.fields))

/-- Witness only direct conforming copies from an immutable, untouched group
    parameter whose checked require has the same generated wrapper. -/
def returnInvariantPlan (fc : PCx) (t : Ty) (returned : Expr) : Option ReturnInvariantPlan := do
  let .record _ typedFields := t | none
  let .call wrapper [.var "result"] :: others := fc.fn.ensure | none
  let fields := typedFields.map (·.1)
  let body ← invariantFieldBody fc.prog wrapper t fields
  let (param, copied) ← fc.fn.params.findSome? fun q => do
    guard (!q.isMutable && !q.ty.hasHandle && q.ty == t && !(assignedIn fc.fn.body).contains q.name)
    guard (fc.fn.require.any (isInvariantCall wrapper q.name))
    let copied := copiedFields q.name t returned
    guard (!copied.isEmpty)
    guard ((flattenConjuncts body).any fun leaf =>
      let reads := clauseReads leaf
      !reads.isEmpty && reads.all copied.contains)
    pure (q, copied)
  pure {wrapper, param, fields, copied, body, others}

/-- At a copied group return, first prove only the affected invariant clauses
    and the other ensures. The original check remains the fallback. -/
def proveReturnEnsures (fc : PCx) (fs : RelDom.Facts) (kv : Option Val) (st : AState) (result : AVal)
    (rf : RelDom.Facts) (t : Ty) (returned : Expr) : P Unit :=
  match returnInvariantPlan fc t returned with
  | none => proveEnsures fc fs kv st (some result) rf
  | some plan =>
      match proveEnsuresFor fc (plan.affected ++ plan.others) fs kv st (some result) rf with
      | .ok () => .ok ()
      | .error _ => proveEnsures fc fs kv st (some result) rf

/-- A `return e` of a Boolean result whose `e` is a computed condition (a primitive: a
comparison, `not`, `and`, `or`, ...) is analysed as `if e return TRUE end if; return FALSE`
(finding #1328, R-00-VERIFY-5): the result is then known exactly on each side. -/
def retSplit (t : Ty) : Expr → Bool
  | .prim _ _ => match t with
    | .boolean => true
    | _ => false
  -- a call of a Boolean result (finding #1361: a quantifier is the call atom of a pure Boolean
  -- function): `return f(…)` is `if f(…) return TRUE end if; return FALSE`, so the result is
  -- known on each side and the call's own condition facts hold there
  | .call _ _ => match t with
    | .boolean => true
    | _ => false
  | _ => false

/-- One side of a split return (`retSplit`): where the condition `e` can be `b` (`refineF`), the
returned value is exactly `b`, and every `ensure` is proven from the state and the facts the
condition narrows (`condFactsC`). A side the condition cannot take is not a return. -/
def retAlts (fc : PCx) (fs : RelDom.Facts) (t : Ty) (b : Bool) : List AState → P Unit
  | [] => pure ()
  | s' :: rest => do
      match fc.rel && RelDom.infeasible fs (RelDom.boxOf s') with
      | true => pure ()
      | false => do
          let w ← bindTo "return" t (.bool b)
          proveEnsures fc fs none s' (some w)
      retAlts fc fs t b rest

def retBranch (fc : PCx) (s : AFState) (t : Ty) (e : Expr) (b : Bool) : P Unit :=
  retAlts fc (s.f ++ condFactsC fc s.b e b) t b (refineAlts fc.prog s.b e b)

/-- A value `return` may copy into a `Boolean` or enumeration field: a variable, or a field of one. -/
def isPathE : Expr → Bool
  | .var _ => true
  | .field (.var _) _ => true
  | _ => false

/-- The atoms `return T(f = x, …)` copies into `Boolean` or enumeration fields of its record type
(finding #1329): for each field of the type, in order, whose type (the first of that name) is
`Boolean`, an enumeration or a subset of one and whose expression (the first of that name) is a path (`isPathE`),
that type and path. -/
def copyAtoms : Ty → Expr → List (Ty × Expr)
  | .record _ fts, .record _ fes => fts.filterMap fun ft =>
      match fts.lookup ft.1, fes.lookup ft.1 with
      | some tf, some a => match tf with
          | .boolean | .enum .. | .enumSub .. => if isPathE a then some (tf, a) else none
          | _ => none
      | _, _ => none
  | _, _ => []

/-- The states one per value a copied atom of type `t` can take (finding #1329): the two values of
a `Boolean` (`refine` of the atom as a condition), each literal of an enumeration (`refineBoolEq`
of the atom and the literal); other types are not split. A value the state excludes gives no
state. -/
def atomAlts (t : Ty) (a : Expr) (st : AState) : List AState :=
  match t with
  | .boolean => (refine st a true).toList ++ (refine st a false).toList
  | .enum nm lits => (List.range lits.length).flatMap fun k =>
      (refineBoolEq st a (.val (.lit nm k)) true).toList
  -- a subset of an enumeration: each position of its window (finding #2780)
  | .enumSub nm lits w => ((List.range lits.length).filter (subHas lits w)).flatMap fun k =>
      (refineBoolEq st a (.val (.lit nm k)) true).toList
  | _ => [st]

/-- The most states a record return is split into. -/
def maxRetAlts : Nat := 64

/-- One copied atom's split of each state; left unsplit if it would pass `maxRetAlts` states. -/
def recStep (sts : List AState) (ca : Ty × Expr) : List AState :=
  if (sts.flatMap (atomAlts ca.1 ca.2)).length ≤ maxRetAlts then sts.flatMap (atomAlts ca.1 ca.2) else sts

/-- The states a `return T(f = x, …)` is split into by the values of the atoms it copies
(finding #1329), one atom after another. -/
def recAlts (st : AState) (t : Ty) (e : Expr) : List AState :=
  (copyAtoms t e).foldl recStep [st]

/-- A `return` of a record that copies a `Boolean` or enumeration field. -/
def recSplit (t : Ty) (e : Expr) : Bool := !(copyAtoms t e).isEmpty

/-- Each state of a split record return (`recAlts`) the facts do not exclude: the value is built
there, so each copied field is known exactly, and every `ensure` is proven from it. -/
def retRecAlts (fc : PCx) (s : AFState) (t : Ty) (e : Expr) : List AState → P Unit
  | [] => pure ()
  | s' :: rest => do
      match fc.rel && RelDom.infeasible s.f (RelDom.boxOf s') with
      | true => pure ()
      | false => do
          let a ← aexpr (fc.withF s.f) s' e
          let w ← bindTo "return" t (relMeetC fc s.f s' e a)
          proveReturnEnsures fc s.f (retKnown fc.prog t e) s' w (retFactsWith fc.prog s' t e s.f) t e
      retRecAlts fc s t e rest

/-- The type of a scrutinee, for `case` binders. -/
def scrutTy (fc : PCx) (st : AState) (e : Expr) : Ty :=
  let env : Env := st.map fun (x, t, _) => (x, ⟨t, .plain, false⟩)
  match infer { prog := fc.prog, fn := fc.fn } env (scrArg e) e with
  | .ok t => t
  | .error _ => .integral

/-- The binder a `case` pattern introduces: its type, and what is known of
its value. The payload is known only from what is known of the scrutinee:
a union value bound to its type (`ofTy`) has a payload in the member's
declared range, but one built inside an expression (an injection passed to
`insert`, say) has never been range-checked, so its static type says
nothing of its range (finding #402). -/
def binderVal (scr : Ty) (v : AVal) : Pat → Option (String × Ty × AVal)
  | .some x => match scr with
    | .opt t => some (x, t, match v with
        | .opt e => e
        | .present e => e
        | .bot => .bot
        | _ => .top)
    | _ => none
  | .tag tag x => match scr with
    | .union _ mems => match mems.lookup tag with
      | some t => some (x, t, match v with
          | .tagged tag' p => if tag == tag' then p else .bot
          | .tags ms => tagsAt tag ms
          | .ofTy (.union _ ms) => match ms.lookup tag with
            | some t' => topOf t'
            | none => .bot
          | .bot => .bot
          | _ => .top)
      | none => none
    -- a recursive group's union member (#993): a member of its definition closed with the
    -- group; a value known only by a member's type has a payload of that member's type
    | .named n g => match (Ty.named n g).unfold with
      | some (.union _ mems) => match mems.lookup tag with
        | some t => some (x, t, match v with
            | .tagged tag' p => if tag == tag' then p else .bot
            | .tags ms => tagsAt tag ms
            | .ofTy (.named m h) => match (Ty.named m h).unfold with
              | some (.union _ ms) => match ms.lookup tag with
                | some t' => topOf t'
                | none => .bot
              | _ => .top
            | .bot => .bot
            | _ => .top)
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- The variables an argument list lends. -/
def loanVars (args : List Arg) : List String :=
  args.filterMap fun | .loan x => some x | _ => none

/-- A loan: arguments are bound to the parameters (copy-in), the callee's
`require` is proven, and each lent variable receives the parameter's final
value — anything its type and the callee's `ensure` allow — bound to the
variable's own type (copy-back). -/
def aloan (fc : PCx) (st : AState) (f : String) (args : List Arg) : P AState := do
  let callee ← findFnP fc.prog f
  let mut avs : List AVal := []
  for a in args do
    match a with
    | .value e => avs := avs ++ [← aexpr fc st e]
    | .loan x => avs := avs ++ [st.get x]
  let frame ← calleeFrame callee avs
  proveRequiresAt fc st (argRen callee (args.map argVar)) callee frame
  -- the callee's view after it returns: mutable parameters anywhere in their
  -- types, narrowed by `ensure`
  let after := frame.map fun (y, t, v) =>
    if callee.params.any (fun p => p.isMutable && p.name == y) then (y, t, topOf t) else (y, t, v)
  let after := (assumeAll after callee.ensure).getD after
  let mut st := st
  for (p, a) in callee.params.zip args do
    if let .loan x := a then
      let some t := st.tyOf x | unproven s!"{x} is not declared"
      let v ← bindTo s!"copy-back of {x} from {f}" t (after.get p.name)
      st := st.set x v
  pure st

/-! ### The alternatives of a call's `ensure` (finding #1359)

After `x = f(args)` the facts about `x` are what `callResult` and the facts of the `ensure` give; an
`ensure` clause that is a disjunction (`inv(result)`, a predicate whose condition has `or`s) is
joined there, which forgets which alternative holds. When the rest of the block is not proven so,
it is analysed from each alternative of the clauses of the form `g(result)`, read at `x`
(`entryAlts`, the alternatives of a `require`), and the alternatives are carried statement by
statement and joined where the next call's `ensure` is split again (`ablockL`). -/

/-- The `ensure` clauses of `fn` that are a call of one function on `result`, read at `x`. -/
def resEnsCalls (fn : Fn) (x : String) : List Expr :=
  fn.ensure.filterMap fun c =>
    match c with
    | .call g [.var r] => if r == "result" then some (.call g [.var x]) else none
    | _ => none

/-- The clauses the binding `x: tx = f(...)` adds: the callee's result and `x`'s type both bind
identically (`Ty.confId`), so `x` holds the value the callee returned. -/
def callEnsOf (p : Program) (x : String) (tx : Option Ty) (f : String) : List Expr :=
  match p.fns.find? (·.name == f), tx with
  | some fn, some tx =>
      match fn.result with
      | some t => if t.confId && tx.confId then resEnsCalls fn x else []
      | none => []
  | _, _ => []

/-- The clauses statement `stm` adds in state `s`: those of a call bound to a variable. -/
def stmEns (p : Program) (s : AState) : Stmt → List Expr
  | .assign x (.call f _) => callEnsOf p x (s.tyOf x) f
  | .decl x t (.call f _) => callEnsOf p x (some t) f
  | _ => []

/-- The join of two states with their facts (`factsJoin`). -/
def joinS (a b : AFState) : AFState := { b := a.b.join b.b, f := RelDom.factsJoin a.f b.f }

/-- The names and types of a state's bindings (`AState.shape`, `RefineSound.lean`, is this by `rfl`). -/
def AState.shp (st : AState) : List (String × Ty) := st.map fun (x, t, _) => (x, t)

/-- Do all of `ys` have the shape of `y`? -/
def sameShape (y : AFState) (ys : List AFState) : Bool :=
  ys.all fun z => AState.shp z.b == AState.shp y.b

/-- The join of a list of states of one shape. -/
def joinAll (y : AFState) (ys : List AFState) : AFState := ys.foldl joinS y

/-- The rest of a block after a call bound to a variable: `plain`, its analysis from the state `s'`,
and, when that fails and the call's `ensure` has clauses (`cs`), `go` from the alternatives of the
clauses (`entryAlts`, the larger cap). -/
def splitRest (fc : PCx) (s' : AFState) (cs : List Expr) (plain : P Flow) (go : List AFState → P Flow) : P Flow :=
  match plain with
  | .ok r => pure r
  | .error e =>
      if cs.isEmpty then throw e
      else go (entryAlts fc maxEntryAltsHigh { s' with f := s'.f ++ reqFacts fc s'.b cs } cs)

mutual
def astmt (fc : PCx) (s : AFState) : Stmt → P Flow
  | .decl x t e => do
      let a ← aexpr (fc.withF s.f) s.b e
      let v ← bindTo s!"declaration of {x}" t (relMeetC fc s.f s.b e a)
      -- a fresh name: the facts stay (`kill` drops any over the name, which none can be),
      -- and `x = e` is added (finding #701)
      pure { fall := some { b := (x, t, v) :: s.b, f := bindFacts fc x t e a s.f } }
  | .assign x e => do
      let some t := s.b.tyOf x | unproven s!"{x} is not declared"
      let a ← aexpr (fc.withF s.f) s.b e
      let v ← bindTo s!"assignment to {x}" t (relMeetC fc s.f s.b e a)
      -- the facts over `x` are dropped and `x = e` is added (finding #701); a list grown by
      -- `append` keeps its facts over `count(x)`, shifted by one (finding #756)
      pure { fall := some { b := s.b.set x v, f := assignF fc s.b x t e a s.f } }
  -- the facts over what the call did not lend stay (finding #1332)
  | .loanCall f args => do
      pure { fall := some { b := ← aloan (fc.withF s.f) s.b f args, f := RelDom.killAll (loanVars args) s.f } }
  | .cond c t f => do
      let _ ← aexpr (fc.withF s.f) s.b c
      let n := s.b.length
      -- each branch knows the condition's facts (finding #701)
      let ft ← match refineF fc s.f s.b c true with
        | some s' => ablock fc { b := s', f := s.f ++ condFactsC fc s.b c true } t
        | none => pure Flow.stop
      let ff ← match refineF fc s.f s.b c false with
        | some s' => ablock fc { b := s', f := s.f ++ condFactsC fc s.b c false } f
        | none => pure Flow.stop
      pure (Flow.condJoin s.b ft ff)
  | .case scr arms => do
      let v ← aexpr (fc.withF s.f) s.b scr
      let t := scrutTy fc s.b scr
      let flows ← aarms fc s t v arms
      pure (flows.foldl (fun acc f => acc.mergeK (f.outerK s.b)) Flow.stop)
  | .while c invs body => do
      let n := s.b.length
      for inv in invs do
        unless provenF fc s.f s.b inv do unproven s!"AssertError: invariant {repr inv} on loop entry"
      -- the head of every iteration: what the body changes is anywhere in its
      -- declared range, narrowed by the invariants
      -- every evaluation of the invariants happens in a state the head covers
      -- before it assumes them, so obligations 2 and 3 inside them are proven
      -- there
      match ← acheckAll fc (loopHead0 s.b body) invs with
      | none => pure Flow.stop
      | some head0 =>
          -- the facts before the loop over what the body does not assign, carried to every
          -- head the body keeps them to (finding #996); where that fails, none are
          -- a counted `for x in c` first with the candidate facts relating its counter and
          -- accumulators to `count(c)` (finding #1332, stage C), each entailed by the facts
          -- before the loop and kept by every iteration, else without them
          match aloopRun fc c invs n (fun s' => ablock fc s' body) s.b head0 body
              (loopCarry s.f body ++ loopCands fc.fn head0 s.f body) with
          | .ok f => pure f
          | .error _ =>
              if (loopCands fc.fn head0 s.f body).isEmpty then
                aloopRun fc c invs n (fun s' => ablock fc s' body) s.b head0 body []
              else match aloopRun fc c invs n (fun s' => ablock fc s' body) s.b head0 body (loopCarry s.f body) with
                | .ok f => pure f
                | .error _ => aloopRun fc c invs n (fun s' => ablock fc s' body) s.b head0 body []
  | .exit => pure { exits := [s] }
  | .next => pure { next := [s] }
  | .ret e => do
      let v := relMeetC fc s.f s.b e (← aexpr (fc.withF s.f) s.b e)
      match fc.fn.result with
      | some t =>
          if retSplit t e then
            -- `return e` of a computed Boolean is `if e return TRUE end if; return FALSE`
            -- (finding #1328): each side the condition can take is proven from the state and
            -- facts it narrows
            retBranch fc s t e true
            retBranch fc s t e false
          else if recSplit t e then
            -- `return T(f = x, …)` copying `Boolean` or enumeration fields (finding #1329): the
            -- unsplit value is bound to the result type, then each alternative of the values the
            -- copies take is proven
            let _ ← bindTo "return" t v
            retRecAlts fc s t e (recAlts s.b t e)
          else
            let v ← bindTo "return" t v
            proveReturnEnsures fc s.f (retKnown fc.prog t e) s.b v (retFactsWith fc.prog s.b t e s.f) t e
      -- an early return from a procedure proves its `ensure` too (R-11-ENSURE-5)
      | none => proveEnsures fc s.f none s.b none
      pure Flow.stop
  | .panic e _ _ => do
      let _ ← aexpr (fc.withF s.f) s.b e
      pure Flow.stop
  -- a catalogue panic: a resource group is an effect (R-15-CAT-2), a logic group is a defect the
  -- proof has to show unreachable, and a `raise` does not, so the program is not proven
  | .raise g =>
      if g.cls == .logic then unproven s!"raise of the logic group {g.name} (R-00-VERIFY-5)"
      else pure Flow.stop
  | .try body handlers => do
      let n := s.b.length
      let fb ← ablock fc s body
      -- a catchable panic may come from anywhere in the body
      let hst := s.b.havoc (assignedIn body)
      let fh ← ahandlers fc (.ofB hst) handlers
      pure (fh.foldl (fun acc f => acc.merge (f.outer n)) (fb.outer n))
  | .with h t e body => do
      -- the initialiser's value is bound to the owner's type (obligation 1)
      let v ← bindTo s!"with {h}" t (← aexpr (fc.withF s.f) s.b e)
      let fb ← ablock fc (.ofB ((h, t, v) :: s.b)) body
      pure (fb.outer s.b.length)
  | .move _ _ | .release _ => pure { fall := some (.ofB s.b) }
  -- `put(m, k, x)`: the key's obligations and its binding to the key type (R-17-MAP-2); the map
  -- owner is havocked (it holds an unknown entry more or a value replaced); `x` is moved out
  | .mapPut m k _ => do
      let a ← aexpr (fc.withF s.f) s.b k
      match s.b.tyOf m with
      | some (.map kt _) =>
          let _ ← bindTo s!"put key into {m}" kt a
          pure { fall := some (.ofB (s.b.havoc [m])) }
      | _ => unproven s!"put into {m}, which is not a map"
  -- `a = merge(a, b, resolve = f)`: the resolver is called on every shared key, with arguments of
  -- its parameter types only (the analysis does not track the entries), so its `require` must hold
  -- for every argument of those types, from their declared ranges alone (`stInit`, as where a
  -- function becomes a value); both map owners are havocked and the facts dropped
  | .mapMerge a b f => do
      let callee ← findFnP fc.prog f
      let _ ← calleeFrame callee (callee.params.map fun q => topOf q.ty)
      if callee.require.all (proven (stInit callee)) then
        pure { fall := some (.ofB (s.b.havoc [a, b])) }
      else
        unproven s!"AssertError: a require of {f}, which resolves a merge (it must hold for every argument of the parameter types)"
  | .mapRelease m k => do
      let _ ← aexpr (fc.withF s.f) s.b k
      pure { fall := some (.ofB (s.b.havoc [m])) }
  -- `m = clear(m)`: no obligation of its own; the map owner havocked
  | .mapClear m => pure { fall := some (.ofB (s.b.havoc [m])) }
  -- `with x: @V = take(mutable m, k)`: the key's obligations; the map owner havocked, and the body
  -- analysed with `x` anything of type `@V` (the taken value or `NONE`)
  | .withMatch src x success error failure => do
      let some t := s.b.tyOf src | unproven s!"{src} has no type"
      let some (a, et) := fallibleOwner t | unproven s!"{src} is not a fallible owner"
      let base := s.b
      let ft ← ablock fc (.ofB ((x, a, topOf a) :: base)) success
      let errEnv := match error, et with
        | some name, some e => (name, e, topOf e) :: base
        | _, _ => base
      let ff ← ablock fc (.ofB errEnv) failure
      pure ((ft.outer s.b.length).merge (ff.outer s.b.length))
  | .mapTake x m k body => do
      let _ ← aexpr (fc.withF s.f) s.b k
      match s.b.tyOf m with
      | some (.map _ vt) =>
          let fb ← ablock fc (.ofB ((x, .opt vt, topOf (.opt vt)) :: s.b.havoc [m])) body
          pure (fb.outer s.b.length)
      | _ => unproven s!"take from {m}, which is not a map"
  -- proof mode (finding #910): a statement the core does not model. Its expressions are
  -- analysed, then what it assigns is forgotten (back to the declared ranges, the facts over it
  -- dropped); the facts over the rest stay
  | .opaque es as _ => do
      let _ ← aargs (fc.withF s.f) s.b es
      pure { fall := some { b := s.b.havoc as, f := as.foldl (fun f x => RelDom.kill x f) s.f } }
  -- a block an opaque statement runs: analysed from here, what it assigns forgotten, as a loop
  -- body is; its `next` and `exit` go to the enclosing loop, and the state after it is this one
  -- with the facts over what it assigns dropped
  | .opaqueBlock body => do
      let fb ← ablock fc (.ofB (s.b.havoc (assignedIn body))) body
      let fo := fb.outer s.b.length
      pure { fall := some { b := s.b, f := (assignedIn body).foldl (fun f x => RelDom.kill x f) s.f },
             next := fo.next, exits := fo.exits }

def ablock (fc : PCx) (s : AFState) : List Stmt → P Flow
  -- the end of a block keeps its facts (an `if` may pass them on, `Flow.condJoin`)
  | [] => pure { fall := some s }
  -- Check accepts a move only as the transfer of a live owner into the terminal return.
  | .move dst src :: .ret (.var rv) :: rest => do
      unless rest.isEmpty && dst == rv do unproven "a move must return its destination at once"
      let some t := fc.fn.result | unproven "an owner must be moved into a function result"
      let v ← bindTo "return" t (s.b.get src)
      proveEnsures fc [] none s.b (some v)
      pure Flow.stop
  | stm :: ss => do
      let f ← astmt fc s stm
      match f.fall with
      | none => pure f
      | some s' =>
          let rest ← splitRest fc s' (stmEns fc.prog s.b stm) (ablock fc s' ss)
            (fun alts => ablockL fc alts ss)
          pure { rest with next := f.next ++ rest.next, exits := f.exits ++ rest.exits }

/-- A block from several states, one of which the run is in (finding #1359): each statement is
analysed from each state; the states it falls through to are carried on, and joined where the
statement is a call bound to a variable (its clauses split the joined state again, `splitRest`) and
at the end. States of different shapes are not joined. -/
def ablockL (fc : PCx) (as : List AFState) : List Stmt → P Flow
  | [] =>
      match as with
      | [] => pure Flow.stop
      | y :: ys => do
          unless sameShape y ys do unproven "the alternatives of a call's ensure end in different states"
          pure { fall := some (joinAll y ys) }
  | stm :: ss =>
      match stm with
      | .move _ _ => unproven "a move after the alternatives of a call's ensure"
      | _ => do
          let fs ← as.mapM (fun a => astmt fc a stm)
          let nxt := fs.flatMap (·.next)
          let exs := fs.flatMap (·.exits)
          match fs.filterMap (·.fall) with
          | [] => pure { next := nxt, exits := exs }
          | y :: ys => do
              unless sameShape y ys do unproven "the alternatives of a call's ensure end in different states"
              let cs := match as with
                | a :: _ => stmEns fc.prog a.b stm
                | [] => []
              let rest ← if cs.isEmpty then ablockL fc (y :: ys) ss
                else splitRest fc (joinAll y ys) cs (ablock fc (joinAll y ys) ss) (fun alts => ablockL fc alts ss)
              pure { rest with next := nxt ++ rest.next, exits := exs ++ rest.exits }

def aarms (fc : PCx) (s : AFState) (t : Ty) (v : AVal) : List (Pat × List Stmt) → P (List Flow)
  | [] => pure []
  | (p, body) :: arms => do
      -- an arm knows the facts before the `case` (its binder is a fresh name, finding #1332)
      let s' : AFState := match binderVal t v p with
        | some b => { b := b :: s.b, f := s.f }
        | none => s
      pure ((← ablock fc s' body) :: (← aarms fc s t v arms))

def ahandlers (fc : PCx) (s : AFState) : List (Catch × String × List Stmt) → P (List Flow)
  | [] => pure []
  | (c, x, body) :: hs => do
      let bt := c.binderTy
      -- The handler's payload can be any value of its view type.
      pure ((← ablock fc (.ofB ((x, bt, handlerAV c) :: s.b)) body) :: (← ahandlers fc s hs))
end

/-! ## Functions and programs -/

/-- The body of a function from each entry alternative (`entryAlts`): the entry values `p'old` are
the alternative's parameters, and a procedure's normal end proves the `ensure`s. -/
def proveAlts (fc : PCx) (fn : Fn) : List AFState → P Unit
  | [] => pure ()
  | a :: rest => do
      let f ← ablock fc { b := fn.params.foldl (fun s q => s.set (q.name ++ "'old") (a.b.get q.name)) a.b, f := a.f } fn.body
      -- a procedure's normal end is a return without a value
      if let some s := f.fall then
        if fn.result.isNone then proveEnsures fc s.f none s.b none
      proveAlts fc fn rest

/-- A function is proven from its own `require` (R-00-VERIFY-5): parameters
start anywhere in their declared types, narrowed by `require`; `p'old` is
the entry value. -/
def proveFnPlain (p : Program) (fn : Fn) : P Unit := do
  let mut st : AState := []
  for q in fn.params do
    st := (q.name, q.ty, topOf q.ty) :: st
    st := (q.name ++ "'old", q.ty, topOf q.ty) :: st
  let fc : PCx := { prog := p, fn := fn }
  -- obligations 2 and 3 inside `require` itself, for every caller
  match ← acheckAll fc st fn.require with
  | none => pure ()   -- never callable: nothing to prove
  | some st0 =>
      -- the body knows the facts of `require` (finding #701)
      let base : AFState := { b := st0, f := reqFacts fc st fn.require ++ nonnegCounts fn }
      -- from the joined entry state first; when that does not prove the body, once per
      -- alternative of the `require`s (finding #1341)
      match proveAlts fc fn [base] with
      | .ok () => pure ()
      | .error _ =>
          -- then from the alternatives with the first cap, then with the second (finding #1357)
          match proveAlts fc fn (entryAlts fc maxEntryAlts base fn.require) with
          | .ok () => pure ()
          | .error _ => proveAlts fc fn (entryAlts fc maxEntryAltsHigh base fn.require)

/-- A function's obligations: a `release` function's body from its parameters' declared types
(`stRel`; no `require` to assume, no `ensure` to prove), any other function's by `proveFnPlain`,
a function with a lent handle-carrying parameter included: T7's call rule (`callOK_succ`) states
the frame over `FnCheckedL`, whose lent parameters are owners (#811). -/
def proveFn (p : Program) (fn : Fn) : P Unit :=
  if fn.releases.isSome then do
    let _ ← ablock { prog := p, fn := fn } (.ofB (stRel fn)) fn.body
    pure ()
  else proveFnPlain p fn

def proveProgram (p : Program) : P Unit := do
  -- an external function (proof mode, finding #910) is a signature and contract: not proven here
  for fn in p.fns.filter (!·.external) do
    match proveFn p fn with
    | .ok () => pure ()
    | .error m => throw s!"{fn.name}: {m}"

/-- Accepted by both layers: `Check` (§6) and the proof of absence of logic
panics. Theorem T7 is about these programs. -/
def provenProgram (p : Program) : Bool :=
  accepts p && match proveProgram p with | .ok () => true | .error _ => false

end Core.Proof
