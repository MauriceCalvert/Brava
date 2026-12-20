/-
Featherweight Brava — random core programs (rationale 27 §8, plan stage 2).

The generator is type-directed, so most programs it makes pass `Check`.
It is not trusted: whatever it makes is filtered by `accepts`, and only
accepted programs are run. On each accepted program the runner asserts

* T1 — the run is not stuck;
* T2 — a run that ended left no live handle;
* T3 — running again with the same oracle gives the same outcome.

The programs deliberately reach every outcome: normal return, logic panics
(`RangeOverflow`, `DivisionByZero`, `IndexOutOfRange`, `AssertError`), user
payloads caught or escaping, `ForeignFault`, and running out of fuel.
T7 needs the proof layer, which does not exist yet; the runner counts the
logic panics so that, once it does, the check becomes "none in a program
the proof layer accepts".
-/
import Featherweight.Proof
import Featherweight.Deloan
import Featherweight.CleanCheck
import Featherweight.RelDom
import Featherweight.Guard

namespace Core.Gen

open Core

/-! ## Randomness -/

structure GS where
  rng : StdGen
  next : Nat := 0

abbrev G := StateM GS

/-- A number in `0 .. n-1` (`n ≥ 1`). -/
def rand (n : Nat) : G Nat := do
  let s ← get
  let (x, g) := randNat s.rng 0 (n - 1)
  set { s with rng := g }
  pure x

def chance (percent : Nat) : G Bool := do pure ((← rand 100) < percent)

def pick [Inhabited α] (xs : List α) : G α := do
  pure (xs[← rand xs.length]!)

def freshName (pre : String) : G String := do
  let s ← get
  set { s with next := s.next + 1 }
  pure s!"{pre}{s.next}"

/-! ## Types and helper functions every program has -/

def tSmall : Ty := .range "Small" 0 100 [] []
def tInt : Ty := .integral
def tBool : Ty := .boolean
def tOpt : Ty := .opt .integral
def tList : Ty := .list .integral
/-- A record holding a list (`first_bag`, finding #814 (c)). -/
def tBag : Ty := .record "Bag" [("xs", tList)]
/-- A record of one checked field (`cell_v`, finding #856 option (b)). -/
def tCell : Ty := .record "Cell" [("v", tSmall)]
def tSet : Ty := .set .integral
def tFile : Ty := .handle "File"
/-- A translated `Releasable` class: two files and a plain field (R-15-WITH-7). The field is an
`Integral`: the proof layer does not carry an owner's abstract value through `move; return`, so a
`pair_maker` returning a checked field would not be proven (and no program with it would be). -/
def tPair : Ty := .record "Pair" [("a", tFile), ("b", tFile), ("n", .integral)]
/-- A `Releasable` collection (R-15-WITH-10). -/
def tFiles : Ty := .list tFile
/-- A `delta 0.01` type, for `round(a / b, to = Cur, mode = m)` (R-09-DIV-6). -/
def tCur : Ty := .decimal "Cur" 2 (-99999) 99999 []
/-- A `delta 0.0001` type, for the square of a `Cur` (`c ** 2` has 4 places, R-00-REALPOW-1). -/
def tSq : Ty := .decimal "Sq" 4 (-1000000) 1000000 []
def roundModes : List RoundMode := [.halfEven, .halfUp, .halfDown, .floor, .ceiling, .towardZero, .awayFromZero]
def oops : Expr := .record "Oops" []
/-- A record ordered by the core's record order (`cmpVal`, lexicographic over its fields;
finding #477), and a set of it. -/
def tPt : Ty := .record "Pt" [("a", .integral), ("b", .integral)]
def tPtSet : Ty := .set tPt

/-- Bounded float types (R-02-FLOAT-1): binary32 ones, nested (`Unit` ⊂ `Pixel`), and one
that excludes zero (`Scale`, a provable divisor); binary64 ones, a wide one (`Wide`, whose
products can reach the binary64 ceiling) and one that excludes zero (`Ratio`). -/
def tPixel : Ty := .float "Pixel" 4 (-8192.0 : Float).toBits (8192.0 : Float).toBits []
def tUnit : Ty := .float "Unit" 6 (0.0 : Float).toBits (1.0 : Float).toBits []
def tScale : Ty := .float "Scale" 6 (1.0 : Float).toBits (10.0 : Float).toBits []
def tWide : Ty := .float "Wide" 15 (-1.0e200 : Float).toBits (1.0e200 : Float).toBits []
def tRatio : Ty := .float "Ratio" 15 (0.5 : Float).toBits (2.0 : Float).toBits []

/-- A function value over `Small` (finding #450), and the record a closure of one captures. -/
def tFn : Ty := .fn [tSmall] tInt false {}
/-- A function value that may raise the payload `Oops` (R-11-FNTYPE-1): `panics Oops`. -/
def tFnOops : Ty := .fn [tSmall] tInt false { names := ["Oops"] }
def tKEnv : Ty := .record "KEnv" [("k", tSmall)]

/-- Nominal ranges (R-02-COUNT-8): `Tiny`, a subtype of `Small` that widens to it implicitly
(R-02-SUBTYPE_ASSIGN-1), and `Twin`, `Small`'s bounds under another name, which fits neither. -/
def tTiny : Ty := .range "Tiny" 0 50 ["Small"] []
def tTwin : Ty := .range "Twin" 0 100 [] []
/-- A range with an excluded interval (R-02-EXCEPT-1), like a glyph subset with holes; and
`CodePoint`, which excludes the surrogates (R-02-CODE-2). -/
def tHoled : Ty := .range "Holed" 0 100 [] [(40, 59)]

def valueTys : List Ty := [tSmall, tInt, tBool, tOpt, tList, tSet, tPt, tPtSet, tPixel, tUnit, tScale,
  tWide, tRatio, tTiny, tTwin, tHoled, codePointTy]

/-- Is a float type binary32? -/
def _root_.Core.Ty.single : Ty → Bool
  | .float _ d .. => Fmt.ofDigits d == .single
  | _ => false

def Ty.isInt : Ty → Bool
  | .range .. | .integral => true
  | _ => false

def gateways : List Gateway := [
  { name := "open", params := [], result := tFile },
  { name := "write", params := [tFile], result := tBool }]

def helpers : List Fn := [
  -- a loan target; its `require` keeps `c + 1` in `Small`, so callers must
  -- prove `c < 100` (or the program is not proven)
  { name := "inc"
    params := [{ name := "c", ty := tSmall, isMutable := true }]
    result := none
    require := [.prim .lt [.var "c", .val (.int 100)]]
    body := [.assign "c" (.prim .add [.var "c", .val (.int 1)])] },
  -- a loan target that raises a catchable user payload half-way through
  { name := "risky"
    params := [{ name := "c", ty := tSmall, isMutable := true }]
    result := none
    require := [.prim .lt [.var "c", .val (.int 100)]]
    body := [
      .assign "c" (.prim .add [.var "c", .val (.int 1)]),
      .cond (.prim .lt [.val (.int 40), .var "c"]) [.panic oops] []] },
  -- a `require` that call sites may violate (AssertError)
  { name := "twice"
    params := [{ name := "x", ty := tSmall }]
    result := some tInt
    require := [.prim .lt [.var "x", .val (.int 60)]]
    ensure := [.prim .le [.var "result", .val (.int 118)]]
    body := [.ret (.prim .add [.var "x", .var "x"])] },
  -- borrows a handle
  -- borrows a `with` owner's handle as a lent `mutable` parameter and hands it back (#811,
  -- R-00-MUTABLE-20): the owner releases it, the unwind releases it on a panic
  { name := "lend_file"
    params := [{ name := "f", ty := tFile, isMutable := true }]
    result := none
    body := [.decl "ok" tBool (.gateway "write" [.var "f"])] },
  { name := "use_file"
    params := [{ name := "f", ty := tFile }]
    result := none
    body := [.decl "ok" tBool (.gateway "write" [.var "f"])] },
  -- resolves a merge of two `Small` to `File` maps (R-17-MAP-4): the two values borrowed, a freshly
  -- opened file returned for the shared key
  { name := "merge_pick", params := [{ name := "k", ty := tSmall }, { name := "x", ty := tFile },
      { name := "y", ty := tFile }], result := some tFile
    body := [.with "f" tFile (.gateway "open" []) [.move "r" "f", .ret (.var "r")]] },
  -- hands a handle to its caller (R-15-WITH-4)
  { name := "opener", params := [], result := some tFile
    body := [.with "f" tFile (.gateway "open" []) [.move "r" "f", .ret (.var "r")]] },
  -- borrows a `Releasable` record and uses the handles in its fields (R-15-WITH-17)
  { name := "use_pair"
    params := [{ name := "q", ty := tPair }]
    result := none
    body := [.decl "ok" tBool (.gateway "write" [.field (.var "q") "a"]),
      .decl "ok2" tBool (.gateway "write" [.field (.var "q") "b"])] },
  -- builds a pair by moving two owners in and hands it to its caller (R-15-WITH-3, R-15-WITH-4)
  { name := "pair_maker", params := [], result := some tPair
    body := [.with "f" tFile (.gateway "open" []) [
      .with "g" tFile (.gateway "open" []) [
        .with "p" tPair (.record "Pair" [("a", .var "f"), ("b", .var "g"), ("n", .val (.int 0))]) [
          .move "r" "p", .ret (.var "r")]]]] },
  -- closure targets (closure conversion: the captured record first). `addk` needs nothing of its
  -- arguments; `halfk`'s `require` does not hold for every `Small`, so creating a value of it is
  -- unproven (a function type carries no `require`, #450)
  { name := "addk", params := [{ name := "env", ty := tKEnv }, { name := "x", ty := tSmall }]
    result := some tInt
    body := [.ret (.prim .add [.field (.var "env") "k", .var "x"])] },
  -- raises `Oops` for an argument of 50 or more: its closures fit `panics Oops`, not `panics none`
  -- (R-11-FNTYPE-2)
  { name := "oopsk", params := [{ name := "env", ty := tKEnv }, { name := "x", ty := tSmall }]
    result := some tInt
    body := [.cond (.prim .lt [.var "x", .val (.int 50)])
      [.ret (.prim .add [.field (.var "env") "k", .var "x"])] [.panic oops]] },
  { name := "halfk", params := [{ name := "env", ty := tKEnv }, { name := "x", ty := tSmall }]
    result := some tInt
    require := [.prim .lt [.var "x", .val (.int 50)]]
    body := [.ret (.prim .add [.field (.var "env") "k", .prim .add [.var "x", .var "x"]])] },
  -- owns a file while it holds a loan, and returns from inside the `with`: a release panic
  -- there abandons the result (R-15-WITH-20), which the loan copy returns with the final of `c`
  -- (finding #481)
  { name := "reset_with"
    params := [{ name := "c", ty := tSmall, isMutable := true }]
    result := some tInt
    body := [.with "f" tFile (.gateway "open" []) [
      .loanCall "use_file" [.value (.var "f")],
      .assign "c" (.val (.int 0)),
      .ret (.val (.int 1))]] },
  -- owns a file beside a `mutable` function value and a `mutable` iterator: the finals its loan
  -- copy returns are a closure and an iterator, which hold no handle (`conform`, R-15-WITH-3)
  { name := "fn_with"
    params := [{ name := "k", ty := tFn, isMutable := true }]
    result := some tInt
    body := [.with "f" tFile (.gateway "open" []) [
      .loanCall "use_file" [.value (.var "f")],
      .assign "k" (.val (.closure "addk" (.record "KEnv" [("k", .int 3)]))),
      .ret (.val (.int 1))]] },
  { name := "iter_with"
    params := [{ name := "it", ty := .iter tInt, isMutable := true }]
    result := some tInt
    body := [.with "f" tFile (.gateway "open" []) [
      .loanCall "use_file" [.value (.var "f")],
      .assign "it" (.prim .iterAdvance [.var "it"]),
      .ret (.val (.int 1))]] },
  -- the loaned `next` of a `for` over Integral elements (R-10-LOOP-4, finding #482)
  { name := "next_int"
    params := [{ name := "it", ty := .iter tInt, isMutable := true },
      { name := "item", ty := .opt tInt, isMutable := true }]
    result := none
    body := [.assign "item" (.prim .iterNext [.var "it"]), .assign "it" (.prim .iterAdvance [.var "it"])] },
  -- `for x in xs` over a parameter, counted (finding #483): the trip count is its `require`'s
  -- (R-10-INVARIANT-1), so the tally stays in `Small`; callers prove `count(xs) <= 100`
  { name := "tally_int"
    params := [{ name := "xs", ty := tList }]
    result := some tSmall
    require := [.prim .le [.prim .count [.var "xs"], .val (.int 100)]]
    body := [
      .decl "n" tSmall (.val (.int 0)),
      .decl "it" (.iter tInt) (.prim .iterOf [.var "xs"]),
      .decl "item" (.opt tInt) (.val .none),
      .cond (.prim .le [.val (.int 1), .prim .count [.var "xs"]]) [
        .decl "k" (.range "" 1 4294967296 [] []) (.val (.int 1)),
        .while (.val (.bool true)) [] [
          .loanCall "next_int" [.loan "it", .loan "item"],
          .case (.var "item") [(.none, [.panic (.val (.str "unreachable"))]),
            (.some "x", [.assign "n" (.prim .add [.var "n", .val (.int 1)])])],
          .cond (.prim .lt [.prim .sub [.prim .count [.var "xs"], .val (.int 1)], .var "k"]) [.exit] [],
          .assign "k" (.prim .add [.var "k", .val (.int 1)])]] [],
      .ret (.var "n")] },
  -- the length of a field path is an atom (finding #814 (c)): the `require` over
  -- `count(b.xs)` proves the subscript `b.xs[1]`
  { name := "first_bag"
    params := [{ name := "b", ty := tBag }]
    result := some tInt
    require := [.prim .le [.val (.int 1), .prim .count [.field (.var "b") "xs"]]]
    body := [.ret (.prim .index [.field (.var "b") "xs", .val (.int 1)])] },
  -- a pure body `return c.v` is the fact `cell_v(c) = c.v` at its call atom (finding #856
  -- option (b), `bodyFacts`): a guard over `cell.v` bounds the divisor `cell_v(cell)`
  { name := "cell_v"
    params := [{ name := "c", ty := tCell }]
    result := some tSmall
    body := [.ret (.field (.var "c") "v")] },
  -- an unbounded recursion: it ends in `StackExhausted` (R-15-CAT-8), never by fuel,
  -- since each level takes a few units of fuel and one call of headroom
  { name := "dive", params := [{ name := "k", ty := tInt }], result := some tInt
    body := [.ret (.call "dive" [.prim .add [.var "k", .val (.int 1)]])] }]

/-! ## Generation environment -/

inductive Kind where
  /-- A local the generator may assign and lend. -/
  | local
  /-- A loop counter: read, never assigned by generated code. -/
  | counter
  /-- A read-only binder (`case`). -/
  | binder
  /-- A `with` handle. -/
  | handle
  /-- A `with` owner of a `Releasable` record or list. -/
  | owner
  deriving DecidableEq, Inhabited

structure GVar where
  name : String
  ty : Ty
  kind : Kind
  deriving Inhabited

structure Scope where
  vars : List GVar := []
  loopDepth : Nat := 0
  /-- The program declares a `release` function: no `fn_with` (a `mutable` function value beside a
  `with` is then unclean for the T5 rewrite, `Ty.relFree`). -/
  hasRel : Bool := false

def Scope.readable (sc : Scope) (t : Ty) : List GVar :=
  sc.vars.filter fun v => v.kind != .handle && v.kind != .owner && fits v.ty t &&
    -- a declared range also reads its subtypes (R-02-SUBTYPE_ASSIGN-1)
    (fits t v.ty || match v.ty, t with | .range .., .range .. => true | _, _ => false)

def Scope.handles (sc : Scope) : List GVar := sc.vars.filter (·.kind == .handle)

/-- Owners of `Releasable` records and lists. -/
def Scope.owners (sc : Scope) : List GVar := sc.vars.filter (·.kind == .owner)

/-- The scope without the owners a construction moved. -/
def Scope.without (sc : Scope) (moved : List String) : Scope :=
  { sc with vars := sc.vars.filter fun v => !moved.contains v.name }

/-- Position binders in scope, with the list each belongs to (R51). -/
def Scope.positions (sc : Scope) : List (String × String) :=
  sc.vars.filterMap fun v => match v.ty with
    | .position xs => some (v.name, xs)
    | _ => none

/-- List locals (the generator may assign them). -/
def Scope.lists (sc : Scope) : List GVar :=
  sc.vars.filter fun v => v.kind == .local && match v.ty with | .list _ => true | _ => false

/-! ## Expressions, typed by construction -/

def intLit : G Expr := do
  -- mostly small, sometimes past `Small'last` or negative
  let k ← rand 130
  pure (.val (.int (if (← chance 10) then -(Int.ofNat k) else Int.ofNat k)))

/-- A float literal: mostly inside the generated types, sometimes outside
them (`RangeOverflow` at binding), sometimes `-0.0` (bound as `+0.0`). -/
def fltLit (t : Ty) : G Expr := do
  -- binary32 values all (a literal is rounded to its type's format, R-02-NAMEDNUM-5)
  let x ← pick [0.0, -0.0, 0.25, 0.5, 1.0, 2.5, 7.0, 10.0, -3.0, 100.5, 8192.0, 9000.0, -1.0e9, 0.1]
  let f := if t.single then Fmt.single else Fmt.double
  -- `0.1` as the binary32 value nearest it, or the binary64 one
  let b := if x == 0.1 && f == .single then (Float32.ofBits 0x3DCCCCCD).toFloat.toBits else (x : Float).toBits
  pure (.val (.flt f b))

def leaf (sc : Scope) (t : Ty) : G Expr := do
  let vs := sc.readable t
  let collection := match t with | .list _ | .set _ | .opt _ => true | _ => false
  -- a collection literal takes its type from context, so where an operand
  -- is inferred a variable is used (`main` declares one of each)
  if !vs.isEmpty && (collection || (← chance 60)) then return .var (← pick vs).name
  match t with
  -- a range with holes: often a value at an edge of one (inside it: `RangeOverflow`)
  | .range _ _ _ _ ex@(_ :: _) =>
      if ← chance 40 then
        let (a, b) ← pick ex
        pure (.val (.int (← pick [a - 1, a, (a + b) / 2, b, b + 1])))
      else intLit
  | .range .. | .integral => intLit
  | .float .. => fltLit t
  | .boolean => pure (.val (.bool (← chance 50)))
  | .opt _ =>
      if ← chance 50 then pure (.val .none) else pure (.val (.some (.int (← rand 100))))
  | .list _ => pure (.val (.list []))
  | .set _ => pure (.val (.set []))
  | .record n fs => do pure (.record n (← fs.mapM fun (f, _) => do pure (f, ← intLit)))
  -- a closure: usually of a function whose effects fit the type (`addk`, or `oopsk` at
  -- `panics Oops`), sometimes of `halfk`, or of `oopsk` at `panics none` (rejected,
  -- R-11-FNTYPE-2), capturing a `k` that may be out of range
  | .fn _ _ _ c => do
      let r ← rand 100
      let f := if c.names.isEmpty then (if r < 84 then "addk" else if r < 92 then "halfk" else "oopsk")
        else (if r < 80 then "oopsk" else if r < 92 then "addk" else "halfk")
      let r ← rand 101
      let k : Int := if ← chance 95 then r else 150
      pure (.val (.closure f (.record "KEnv" [("k", .int k)])))
  | _ => pure (.val (.int 0))

def genExpr (sc : Scope) : Nat → Ty → G Expr
  | 0, t => leaf sc t
  | d + 1, t => do
      if ← chance 35 then return ← leaf sc t
      match t with
      | .range .. | .integral =>
          match ← rand 7 with
          | 0 => pure (.prim .add [← genExpr sc d tInt, ← genExpr sc d tInt])
          | 1 => pure (.prim .sub [← genExpr sc d tInt, ← genExpr sc d tInt])
          | 2 => pure (.prim .mul [← genExpr sc d tInt, ← genExpr sc d tInt])
          | 3 => if ← chance 25 then pure (.prim (.pow (← rand 4)) [← genExpr sc d tInt])
                 else pure (.prim (← pick [.quot, .rem]) [← genExpr sc d tInt, ← genExpr sc d tInt])
          | 4 => pure (.prim .count [← genExpr sc d (← pick [tList, tSet, tPtSet])])
          | 5 =>
              -- a call through a function value (#450)
              let fs := sc.readable tFn ++ sc.readable tFnOops
              if !fs.isEmpty && (← chance 50) then
                let g ← pick fs
                pure (Expr.callThrough g.ty (.var g.name) [← genExpr sc d tSmall])
              else pure (.call "twice" [← genExpr sc d tSmall])
          | _ =>
              -- an index by a position of its own list is proven by its type
              let ps := sc.positions
              if !ps.isEmpty && (← chance 70) then
                let (p, xs) ← pick ps
                -- sometimes a position of one list indexes another: only
                -- intervals can prove that, never the position's type
                let others := (sc.vars.filter fun v => v.kind != .handle && v.kind != .owner && v.name != xs &&
                  match v.ty with | .list _ => true | _ => false).map (·.name)
                let target ← if !others.isEmpty && (← chance 25) then pick others else pure xs
                pure (.prim .index [.var target, .var p])
              else pure (.prim .index [← genExpr sc d tList, ← genExpr sc d tInt])
      | .float .. =>
          -- float arithmetic within one format: tracked by key intervals (#480), a
          -- divisor proven non-zero only by keys that exclude zero, and subject to the
          -- float ceiling (`Wide * Wide` may reach it)
          match ← rand 5 with
          | 0 => if t.single then pure (.prim .add [← genExpr sc d tPixel, ← genExpr sc d tPixel])
                 else pure (.prim .add [← genExpr sc d tWide, ← genExpr sc d tRatio])
          | 1 => if t.single then pure (.prim .sub [← genExpr sc d tPixel, ← genExpr sc d tUnit])
                 else pure (.prim .sub [← genExpr sc d tRatio, ← genExpr sc d tRatio])
          | 2 => if t.single then pure (.prim .mul [← genExpr sc d tUnit, ← genExpr sc d tPixel])
                 else pure (.prim .mul [← genExpr sc d tWide, ← genExpr sc d (← pick [tWide, tRatio])])
          | 3 => if t.single then pure (.prim .quot [← genExpr sc d tPixel, ← genExpr sc d (← pick [tScale, tUnit])])
                 else pure (.prim .quot [← genExpr sc d tWide, ← genExpr sc d tRatio])
          -- `x ** n` (R-00-REALPOW-1): one rounding; `n = 0` needs a base proven non-zero
          | 4 => if ← chance 50 then pure (.prim (.pow (← rand 4)) [← genExpr sc d (if t.single then tPixel else tRatio)])
                 -- `x ** k`, an `Integral` exponent known at run time: mostly `k % c + o`
                 -- (bounded), sometimes unbounded (then the ceiling rejects it)
                 else if ← chance 50 then do
                   let k ← genExpr sc d tInt
                   let c := Int.ofNat (← rand 4) + 1
                   let o := Int.ofNat (← rand 2)
                   let k := if ← chance 80 then Expr.prim .add [.prim .rem [k, .val (.int c)], .val (.int o)] else k
                   pure (.prim .powI [← genExpr sc d (if t.single then tPixel else tRatio), k])
                 -- `x ** y`, an exponent of the base's format (`Prim.powR`): mostly a base
                 -- proven positive, sometimes one that may be 0 or negative (outside the
                 -- domain unless the exponent is positive); an exponent `0.0` gives `1.0`
                 else if ← chance 50 then do
                   let fm := if t.single then Fmt.single else Fmt.double
                   let bt ← if t.single then pick [tScale, tScale, tUnit, tPixel] else pick [tRatio, tRatio, tWide]
                   let b ← genExpr sc d bt
                   let yt ← if t.single then pick [tScale, tUnit] else pure tRatio
                   let y ← if ← chance 30 then pure (Expr.val (.flt fm (0.0 : Float).toBits))
                     else genExpr sc d yt
                   pure (.prim .powR [b, y])
                 else pure (.prim .neg [← genExpr sc d t])
          | _ => pure (.prim .neg [← genExpr sc d t])
      | .boolean =>
          let hs := sc.handles
          match ← rand 9 with
          | 8 => if ← chance 70 then pure (.prim (← pick [.lt, .le]) [← genExpr sc d tPixel, ← genExpr sc d tUnit])
                 else pure (.prim (← pick [.lt, .le]) [← genExpr sc d tWide, ← genExpr sc d tRatio])
          | 0 => pure (.prim (← pick [.lt, .le, .eq, .ne]) [← genExpr sc d tInt, ← genExpr sc d tInt])
          -- the core's record order (finding #477)
          | 6 => pure (.prim (← pick [.lt, .le, .eq, .ne]) [← genExpr sc d tPt, ← genExpr sc d tPt])
          | 7 => if ← chance 20 then
                   -- a slice's bounds (R-17-LIST-13): proven by intervals, or rejected
                   pure (.prim .sliceCheck [← genExpr sc d tList, ← genExpr sc d tInt, ← genExpr sc d tInt])
                 else pure (.prim .contains [← genExpr sc d tPtSet, ← genExpr sc d tPt])
          | 1 => pure (.prim (← pick [.and, .or]) [← genExpr sc d tBool, ← genExpr sc d tBool])
          | 2 => pure (.prim .not [← genExpr sc d tBool])
          | 3 => pure (.prim .contains [← genExpr sc d tSet, ← genExpr sc d tInt])
          | 4 => if hs.isEmpty then leaf sc t
                 else pure (.gateway "write" [.var (← pick hs).name])
          -- `x?` (R-08-CHECK-1): the core's `x <> NONE`, either way round, or `x == NONE`
          | 5 =>
              let os := sc.vars.filter (fun v => v.kind != .handle && match v.ty with | .opt _ => true | _ => false)
              if os.isEmpty then leaf sc t else
                let x := (← pick os).name
                let op ← pick [.eq, .ne]
                if ← chance 50 then pure (.prim op [.var x, .val .none]) else pure (.prim op [.val .none, .var x])
          | _ => leaf sc t
      | .list _ =>
          match ← rand 3 with
          | 0 => pure (.prim .append [← genExpr sc d tList, ← genExpr sc d tInt])
          | 1 => pure (.prim .update [← genExpr sc d tList, ← genExpr sc d tInt, ← genExpr sc d tInt])
          | _ => leaf sc t
      | .set et =>
          if et == tPt then pure (.prim .insert [← genExpr sc d tPtSet, ← genExpr sc d tPt])
          else pure (.prim .insert [← genExpr sc d tSet, ← genExpr sc d tInt])
      | .record n fs =>
          -- a construction (`first` / `last` are declared on lists only, #478, so a set
          -- of records yields no element here)
          pure (.record n (← fs.mapM fun (f, ft) => do pure (f, ← genExpr sc d ft)))
      | _ => leaf sc t

/-! ## Statements -/


/-- The core form of `clear(mutable m)` on a `with` owner `m` of a handle-valued map, followed by
the rest `rest` of `m`'s block (R-15-WITH-8, R-17-MAP-*; finding #680): `release m` releases every
value of the map, in ascending key order (the map's stored order, R-07-COLL-4, R-15-WITH-12), and the
emptied map is a fresh `with` owner `m'` of an empty map for the rest of the block, in which the
translation renames `m` to `m'`. A panic of a release propagates once every value is released, and
`m` is dead either way (R-15-WITH-13). The form uses only `release` and `with`, so `Check` and the
T1-T7 proofs cover it unchanged: no new core step, no new proof case. -/
def clearThen (m m' : String) (kt vt : Ty) (rest : List Stmt) : List Stmt :=
  [.release m, .with m' (.map kt vt) (.val (.map [])) rest]

/-- A block holds the core form of a clear (`clearThen`): a `release` directly followed by a `with`
of an empty map. -/
def hasClear : List Stmt → Bool
  | .release _ :: .with _ (.map ..) (.val (.map [])) _ :: _ => true
  | _ :: ss => hasClear ss
  | [] => false

mutual
/-- Can control continue after this statement? Mirrors `checkStmt`: `while`
always may continue; a compound statement cannot when none of its paths can. -/
def stmtAbrupt : Stmt → Bool
  | .panic _ _ _ | .raise _ | .ret _ | .exit | .next => true
  | .cond _ t f => blockAbrupt t && blockAbrupt f
  | .with _ _ _ b => blockAbrupt b
  | .try b hs => blockAbrupt b && handlersAbrupt hs
  | .case _ arms => armsAbrupt arms
  | _ => false

def blockAbrupt : List Stmt → Bool
  | [] => false
  | [s] => stmtAbrupt s
  | _ :: ss => blockAbrupt ss

def handlersAbrupt : List (Catch × String × List Stmt) → Bool
  | [] => true
  | (_, _, b) :: hs => blockAbrupt b && handlersAbrupt hs

def armsAbrupt : List (Pat × List Stmt) → Bool
  | [] => true
  | (_, b) :: as => blockAbrupt b && armsAbrupt as
end

/-- Statement `s`, then the rest of the block unless `s` cannot continue
(the checker rejects unreachable code). -/
def thenRest (s : Stmt) (rest : G (List Stmt)) : G (List Stmt) := do
  if stmtAbrupt s then pure [s] else pure (s :: (← rest))

/-- Generate a block of about `len` statements at nesting depth `d`.
A block stops after a statement that cannot continue (the checker rejects
unreachable code). -/
def genBlock (sc : Scope) : Nat → Nat → G (List Stmt)
  | 0, _ => pure []
  | _, 0 => pure []
  | d + 1, len + 1 => do
      let ed := 2
      let locals := sc.vars.filter (·.kind == .local)
      let smalls := locals.filter (fun v => v.ty == tSmall)
      let opts := sc.vars.filter (fun v => v.kind != .handle && match v.ty with | .opt _ => true | _ => false)
      match ← rand 25 with
      | 0 | 1 | 2 => do
          let t ← pick valueTys
          let x ← freshName "v"
          let s := Stmt.decl x t (← genExpr sc ed t)
          let rest ← genBlock { sc with vars := ⟨x, t, .local⟩ :: sc.vars } (d + 1) len
          pure (s :: rest)
      | 3 | 4 => do
          if locals.isEmpty then return ← genBlock sc (d + 1) len
          let v ← pick locals
          pure (.assign v.name (← genExpr sc ed v.ty) :: (← genBlock sc (d + 1) len))
      | 5 => do
          if smalls.isEmpty then return ← genBlock sc (d + 1) len
          let target ← pick ["inc", "risky", "reset_with", "fn_with", "iter_with"]
          if target == "fn_with" then
            if !sc.hasRel && sc.vars.any (fun v => v.name == "fn0" && v.kind == .local) then
              return (.loanCall "fn_with" [.loan "fn0"] :: (← genBlock sc (d + 1) len))
            else return ← genBlock sc (d + 1) len
          if target == "iter_with" then
            let it ← freshName "it"
            return ([Stmt.decl it (.iter tInt) (.prim .iterOf [.val (.list [.int 1, .int 2])]),
              .loanCall "iter_with" [.loan it]] ++ (← genBlock sc (d + 1) len))
          let x := (← pick smalls).name
          let call := Stmt.loanCall target [.loan x]
          -- usually guarded, so that the callee's `require` can be proven
          let s ← if ← chance 70 then pure (.cond (.prim .lt [.var x, .val (.int 100)]) [call] [])
                  else pure call
          pure (s :: (← genBlock sc (d + 1) len))
      | 6 => do
          let c ← genExpr sc ed tBool
          let t ← genBlock sc d (← rand 3)
          let f ← genBlock sc d (← rand 3)
          thenRest (.cond c t f) (genBlock sc (d + 1) len)
      | 7 => do
          let i ← freshName "i"
          let k ← rand 5
          let inner := { sc with vars := ⟨i, tInt, .counter⟩ :: sc.vars,
                                 loopDepth := sc.loopDepth + 1 }
          let body ← genBlock inner d (1 + (← rand 3))
          let loop := [
            Stmt.decl i tInt (.val (.int 0)),
            .while (.prim .lt [.var i, .val (.int k)]) []
              (.assign i (.prim .add [.var i, .val (.int 1)]) :: body)]
          let rest ← genBlock { sc with vars := ⟨i, tInt, .counter⟩ :: sc.vars } (d + 1) len
          pure (loop ++ rest)
      | 23 | 24 => do
          -- `for x in xs` over a list or set local (R-10-LOOP-4, #448): the hidden
          -- iterator, `while`, `next` (the spec's loan `next(mutable it)`, #482, or its
          -- de-loaned form), a `case` that exits on `NONE`
          if ← chance 15 then
            -- `for c in s` over a string: its code points (R-03-STRING-1)
            let it ← freshName "it"
            let item ← freshName "item"
            let x ← freshName "x"
            let s ← pick ["", "a", "héllo", "€uro", "ab😀"]
            let inner := { sc with vars := ⟨x, tInt, .counter⟩ :: sc.vars, loopDepth := sc.loopDepth + 1 }
            let body ← genBlock inner d (1 + (← rand 3))
            let loop := [Stmt.decl it (.iter codePointTy) (.prim .iterOf [.val (.str s)]),
               .while (.val (.bool true)) [] [
                 .decl item (.opt codePointTy) (.prim .iterNext [.var it]),
                 .assign it (.prim .iterAdvance [.var it]),
                 .case (.var item) [(.none, [.exit]), (.some x, body)]]]
            return loop ++ (← genBlock sc (d + 1) len)
          let colls := sc.vars.filter fun v => v.kind == .local && (v.ty == tList || v.ty == tSet)
          if colls.isEmpty then return ← genBlock sc (d + 1) len
          let c ← pick colls
          let it ← freshName "it"
          let item ← freshName "item"
          let x ← freshName "x"
          let inner := { sc with vars := ⟨x, tInt, .counter⟩ :: sc.vars, loopDepth := sc.loopDepth + 1 }
          let body ← genBlock inner d (1 + (← rand 3))
          if ← chance 34 then
            -- the counted form the translation emits (finding #483): a copy of the collection, a
            -- hidden counter whose test leaves after `count` iterations, an unreachable `NONE`
            -- arm, and a tally `t = t + 1`; over a local the trip count is `MAX_LENGTH`
            -- (R-10-INVARIANT-1 takes it from a `require` only), so the tally is proven only
            -- by the ordinary analysis. `tally_int` counts a parameter, bounded by its `require`
            if c.ty == tList && (← chance 15) then
              -- a divisor read through a pure body (`cell_v`, finding #856): the guard over
              -- `cell.v` bounds `cell_v(cell)` (`selfEns`, `callFs`)
              let cl ← freshName "cell"
              let t ← freshName "t"
              let k ← rand 101
              return [Stmt.decl cl tCell (.record "Cell" [("v", .val (.int k))]),
                Stmt.cond (.prim .le [.val (.int 1), .field (.var cl) "v"])
                [.decl t tInt (.prim .quot [.val (.int 100), .call "cell_v" [.var cl]])] []] ++
                (← genBlock sc (d + 1) len)
            if c.ty == tList && (← chance 20) then
              -- a record holding the list, read by `first_bag` when its field is not empty: the
              -- guard over `count(bag.xs)` meets the callee's `require` over `count(b.xs)`
              -- renamed to the argument (`renAtom` at a field path, #814 (c)(2))
              let b ← freshName "bag"
              let t ← freshName "t"
              return [Stmt.decl b tBag (.record "Bag" [("xs", .var c.name)]),
                Stmt.cond (.prim .le [.val (.int 1), .prim .count [.field (.var b) "xs"]])
                [.decl t tInt (.call "first_bag" [.var b])] []] ++ (← genBlock sc (d + 1) len)
            if c.ty == tList && (← chance 50) then
              let t ← freshName "t"
              return [Stmt.decl t tSmall (.call "tally_int" [.var c.name])] ++
                (← genBlock { sc with vars := ⟨t, tSmall, .local⟩ :: sc.vars } (d + 1) len)
            let src ← freshName "src"
            let k ← freshName "k"
            let t ← freshName "t"
            let cnt := Expr.prim .count [.var src]
            -- sometimes the bounded form (finding #880, R-17-BOUNDED-2): counted by a capacity
            -- `cap`, with the capacity panic after the count test; a list longer than `cap`
            -- reaches that panic, which the analysis treats as any panic (it stops the path)
            let tail ← if ← chance 30 then do
                let cap : Int := 1 + (← rand 120)
                pure [Stmt.cond (.prim .lt [.prim .sub [cnt, .val (.int 1)], .var k]) [.exit] [],
                  .cond (.prim .lt [.val (.int (cap - 1)), .var k]) [.panic (.val (.str "capacity"))] [],
                  .cond (.prim .lt [.val (.int (cap - 1)), .var k]) [.exit] []]
              else pure [Stmt.cond (.prim .lt [.prim .sub [cnt, .val (.int 1)], .var k]) [.exit] []]
            let loop := [
              Stmt.decl t tSmall (.val (.int 0)),
              .decl src c.ty (.var c.name),
              .decl it (.iter tInt) (.prim .iterOf [.var src]),
              .decl item (.opt tInt) (.val .none),
              .cond (.prim .le [.val (.int 1), cnt]) [
                .decl k (.range "" 1 4294967296 [] []) (.val (.int 1)),
                .while (.val (.bool true)) [] ([
                  Stmt.loanCall "next_int" [.loan it, .loan item],
                  .case (.var item) [(.none, [.panic (.val (.str "unreachable"))]),
                    (.some x, (.assign t (.prim .add [.var t, .val (.int 1)])) :: body)]] ++
                  tail ++ [Stmt.assign k (.prim .add [.var k, .val (.int 1)])])] []]
            return loop ++ (← genBlock { sc with vars := ⟨t, tSmall, .local⟩ :: sc.vars } (d + 1) len)
          let loop := if ← chance 50 then
              [Stmt.decl it (.iter tInt) (.prim .iterOf [.var c.name]),
               .decl item (.opt tInt) (.val .none),
               .while (.val (.bool true)) [] [
                 .loanCall "next_int" [.loan it, .loan item],
                 .case (.var item) [(.none, [.exit]), (.some x, body)]]]
            else
              [Stmt.decl it (.iter tInt) (.prim .iterOf [.var c.name]),
               .while (.val (.bool true)) [] [
                 .decl item (.opt tInt) (.prim .iterNext [.var it]),
                 .assign it (.prim .iterAdvance [.var it]),
                 .case (.var item) [(.none, [.exit]), (.some x, body)]]]
          pure (loop ++ (← genBlock sc (d + 1) len))
      | 8 | 9 => do
          let f ← freshName "f"
          let init ← if ← chance 25 then pure (Expr.call "opener" [])
                     else pure (.gateway "open" [])
          let inner := { sc with vars := ⟨f, tFile, .handle⟩ :: sc.vars }
          let mut body ← genBlock inner d (← rand 3)
          if ← chance 30 then body := body ++ [.loanCall "use_file" [.value (.var f)]]
          if ← chance 20 then body := body ++ [.loanCall "lend_file" [.loan f]]
          thenRest (.with f tFile init body) (genBlock sc (d + 1) len)
      | 10 | 11 => do
          let body ← genBlock sc d (1 + (← rand 3))
          let e ← freshName "e"
          let h1 := (Catch.payload "Oops", e, ← genBlock sc d (← rand 2))
          -- handlers must cover the body's panics (R-15-TRY-3): `when others`, or
          -- the resource groups named; sometimes neither, which `Check` rejects
          -- when the body calls or grows a collection
          let hs ← match ← rand 10 with
            | 0 | 1 | 2 | 3 | 4 => do
                let e2 ← freshName "e"
                pure [h1, (Catch.others, e2, ← genBlock sc d (← rand 2))]
            | 5 | 6 | 7 | 8 => do
                let e2 ← freshName "e"
                let e3 ← freshName "e"
                pure [h1, (Catch.group .stackExhausted, e2, ← genBlock sc d (← rand 2)),
                  (Catch.group .allocationFailure, e3, [])]
            | _ => pure [h1]
          -- in a loop, often revive what the body lends before the next loop-back, so the loop's
          -- head takes it live (R-00-MUTABLE-20, `loopHead`)
          let revive := if sc.loopDepth > 0 && (← chance 50) then
              (loanedIn body).eraseDups.filter (fun x => smalls.any (·.name == x)) |>.map
                fun x => Stmt.assign x (.val (.int 0))
            else []
          if revive.isEmpty then thenRest (.try body hs) (genBlock sc (d + 1) len)
          else pure ((.try body hs :: revive) ++ (← genBlock sc (d + 1) len))
      | 12 => do
          if opts.isEmpty then return ← genBlock sc (d + 1) len
          let o ← pick opts
          let x ← freshName "x"
          let someB ← genBlock { sc with vars := ⟨x, tInt, .binder⟩ :: sc.vars } d (← rand 3)
          let noneB ← genBlock sc d (← rand 3)
          thenRest (.case (.var o.name) [(.some x, someB), (.none, noneB)]) (genBlock sc (d + 1) len)
      | 13 => do
          if sc.handles.isEmpty then return ← genBlock sc (d + 1) len
          pure (.loanCall "use_file" [.value (.var (← pick sc.handles).name)] :: (← genBlock sc (d + 1) len))
      | 16 | 17 => do
          -- a position of a list (R51), used, sometimes after the list changed
          if sc.lists.isEmpty then return ← genBlock sc (d + 1) len
          let xs := (← pick sc.lists).name
          let p ← freshName "p"
          let src ← match ← rand 3 with
            | 0 => pure (Expr.prim .firstPos [.var xs])
            | 1 => pure (.prim .lastPos [.var xs])
            | _ => pure (.prim .tryPos [.var xs, ← genExpr sc 1 tInt])
          let inner := { sc with vars := ⟨p, .position xs, .binder⟩ :: sc.vars }
          let mut body : List Stmt := []
          for _ in [0:1 + (← rand 3)] do
            let s ← match ← rand 5 with
              | 0 => do pure (Stmt.decl (← freshName "v") tInt (.prim .index [.var xs, .var p]))
              | 1 => do pure (.assign xs (.prim .update [.var xs, .var p, ← genExpr inner 1 tInt]))
              -- these change the length: a later use of `p` is stale
              | 2 => do pure (.assign xs (.prim .append [.var xs, ← genExpr inner 1 tInt]))
              | 3 => pure (.assign xs (.prim .remove [.var xs, .var p]))
              | _ => do pure (Stmt.decl (← freshName "v") tInt (.var p))
            body := body ++ [s]
          pure (.case src [(.some p, body), (.none, [])] :: (← genBlock sc (d + 1) len))
      | 15 => do
          -- release a handle or a composite owner in scope; later statements may still use it,
          -- which the checker must reject
          let rs := sc.handles ++ sc.owners
          if ← chance 30 then do
            -- an owner of a handle map releasing the value at a key (D-B2, #713): an absent key is a
            -- no-op; rarely the step names a non-owner, or follows the owner's release, which the
            -- checker must reject
            let mp ← freshName "mp"
            let key := Expr.val (.int (← rand 3))
            let tgt ← if !rs.isEmpty && (← chance 10) then pure (← pick rs).name else pure mp
            let step ← match ← rand 6 with
              | 0 => pure (Stmt.mapTake (← freshName "tk") tgt key [])
              | 5 => do
                  -- `m = clear(m)` in place (R-15-WITH-28, #811): a put, then the clear releases
                  -- every value in ascending key order and leaves the owner live and empty
                  let f ← freshName "pf"
                  pure (Stmt.with f tFile (.gateway "open" []) [.mapPut tgt key f, .mapClear tgt])
              | 4 => do
                  -- `a = merge(a, b, resolve = merge_pick)` (R-17-MAP-4): `b` holds key 1 (shared
                  -- with `a`: resolved, both inputs released) and possibly key 0 or 2 (moved in);
                  -- `b` is consumed
                  let mb ← freshName "mb"
                  let f ← freshName "pf"
                  let g ← freshName "pf"
                  let h ← freshName "pf"
                  pure (Stmt.with mb (.map tSmall tFile) (.val (.map [])) [
                    .with f tFile (.gateway "open" []) [.mapPut mp (.val (.int 1)) f],
                    .with g tFile (.gateway "open" []) [.mapPut mb (.val (.int 1)) g],
                    .with h tFile (.gateway "open" []) [.mapPut mb key h],
                    .mapMerge tgt mb "merge_pick"])
              | 3 => do
                  -- `clear(mutable m)` (R-15-WITH-8): two puts, then the core form of the clear
                  -- (`clearThen`), every value released in ascending key order, and a put into the
                  -- emptied map that its own exit releases
                  let f ← freshName "pf"
                  let g ← freshName "pf"
                  let h ← freshName "pf"
                  let mc ← freshName "mc"
                  pure (Stmt.with f tFile (.gateway "open" []) [.mapPut mp (.val (.int 2)) f,
                    .with g tFile (.gateway "open" []) ([.mapPut mp (.val (.int 1)) g] ++
                      clearThen tgt mc tSmall tFile
                        [.with h tFile (.gateway "open" []) [.mapPut mc key h]])])
              | 1 => pure (Stmt.mapRelease tgt key)
              | _ => do
                  -- a put of a freshly opened file (R-17-MAP-2): over an absent or a present key
                  -- (the replaced value is released); rarely a key outside the key type, whose
                  -- binding raises `RangeOverflow` before anything moves
                  let f ← freshName "pf"
                  let pk := if ← chance 10 then Expr.val (.int 1000) else key
                  pure (Stmt.with f tFile (.gateway "open" []) [.mapPut tgt pk f])
            let body := [step] ++
              (if ← chance 8 then [Stmt.release mp, Stmt.mapRelease mp key] else [])
            return .with mp (.map tSmall tFile) (.val (.map [])) body :: (← genBlock sc (d + 1) len)
          if rs.isEmpty then return ← genBlock sc (d + 1) len
          pure (.release (← pick rs).name :: (← genBlock sc (d + 1) len))
      | 18 | 19 => do
          -- an owner of a `Releasable` record or list (finding #447): a construction that moves
          -- file owners in (R-15-WITH-3, R-15-WITH-4), or a pair a call hands over
          let files := sc.handles
          let p ← freshName "p"
          let (ty, init, moved, isPair) ← match ← rand 3 with
            | 0 =>
                if files.length < 2 then pure (tPair, Expr.call "pair_maker" [], [], true)
                else do
                  let f1 ← pick files
                  let f2 ← pick (files.filter (·.name != f1.name))
                  let n ← genExpr sc 1 tInt
                  pure (tPair, .record "Pair" [("a", .var f1.name), ("b", .var f2.name), ("n", n)],
                    [f1.name, f2.name], true)
            | 1 => pure (tPair, Expr.call "pair_maker" [], [], true)
            | _ =>
                -- a list: empty, or a list owner and a file owner moved in by `append`
                let ls := sc.owners.filter (·.ty matches .list _)
                if !ls.isEmpty && !files.isEmpty && (← chance 50) then do
                  let l ← pick ls
                  let f ← pick files
                  pure (tFiles, .prim .append [.var l.name, .var f.name], [l.name, f.name], false)
                else pure (tFiles, .val (.list []), [], false)
          -- sometimes a moved owner stays usable here: the checker must reject its later use
          let moved := if ← chance 8 then [] else moved
          let inner := { (sc.without moved) with vars := ⟨p, ty, .owner⟩ :: (sc.without moved).vars }
          let uses ← if isPair then do
              match ← rand 4 with
              | 0 => pure [Stmt.decl (← freshName "ok") tBool (.gateway "write" [.field (.var p) "a"])]
              | 1 => pure [Stmt.loanCall "use_pair" [.value (.var p)]]
              | 2 => pure [Stmt.decl (← freshName "k") tSmall (.field (.var p) "n")]
              | _ => pure []
            else do
              if ← chance 50 then
                pure [Stmt.decl (← freshName "ok") tBool
                  (.gateway "write" [.prim .index [.var p, .val (.int (1 + (← rand 2)))]])]
              else if ← chance 50 then do
                -- iterate the list: the iterator borrows its files (#520, R-15-WITH-17); rarely the
                -- owner is released while lent, which the checker must reject
                let it ← freshName "it"
                let adv := Stmt.assign it (.prim .iterAdvance [.var it])
                let tail ← if ← chance 10 then pure [Stmt.release p] else pure []
                -- sometimes the next element is bound by `case`: the binder borrows it too
                let g ← freshName "g"
                let cs := Stmt.case (.prim .iterNext [.var it])
                  [(.none, []), (.some g, [.loanCall "use_file" [.value (.var g)]])]
                pure ([Stmt.decl it (.iter tFile) (.prim .iterOf [.var p])] ++
                  (if ← chance 50 then [adv] else []) ++ (if ← chance 50 then [cs] else []) ++ tail)
              else pure []
          let body ← genBlock inner d (← rand 3)
          let body := uses ++ body
          let body ← if !blockAbrupt body && (← chance 20) then pure (body ++ [.release p]) else pure body
          thenRest (.with p ty init body) (genBlock (sc.without moved) (d + 1) len)
      | 20 => do
          -- `round(a / b, to = Cur, mode = m)` (R-09-DIV-6): of literals and `Cur` values
          -- declared earlier; the divisor may be 0 (DivisionByZero) and the quotient
          -- may leave `Cur` (RangeOverflow), so some are proven and some not
          let decs := (sc.vars.filter fun v => v.kind == .counter && v.ty == tCur).map (·.name)
          let operand : G Expr := do
            if !decs.isEmpty && (← chance 50) then pure (.var (← pick decs))
            else pure (.val (.dec (Int.ofNat (← rand 2000) - 500) 2))
          let x ← freshName "c"
          -- or `c ** 2` (R-00-REALPOW-1), exact at 4 places, which may leave `Sq`
          let (ty, e) ← if ← chance 25 then pure (tSq, Expr.prim (.pow 2) [← operand])
            else pure (tCur, Expr.prim (.roundDiv 2 2 2 (← pick roundModes)) [← operand, ← operand])
          -- read-only (`counter`): the generator never assigns a decimal
          pure (.decl x ty e :: (← genBlock { sc with vars := ⟨x, ty, .counter⟩ :: sc.vars } (d + 1) len))
      | 21 => do
          -- a recursion that exhausts the stack, caught by `when others` or by
          -- `when StackExhausted`, or (rarely) escaping as a resource panic
          let x ← freshName "d"
          let e ← freshName "e"
          let dive := Stmt.decl x tInt (.call "dive" [← intLit])
          let s ← match ← rand 5 with
            | 0 => pure (Stmt.try [dive] [(.group .stackExhausted, e, [])])
            | 1 => pure dive
            | _ => pure (Stmt.try [dive] [(.others, e, [])])
          thenRest s (genBlock sc (d + 1) len)
      | 14 =>
          -- a statement that ends the block
          if sc.loopDepth > 0 && (← chance 50) then pure [← pick [Stmt.exit, .next]]
          else if ← chance 30 then
            match ← rand 4 with
            | 0 | 1 => pure [.panic oops]
            | k => do
              -- a payload held in a variable, its `panic` naming its record type (caught by
              -- `when Oops`), or a record type it does not have (rejected)
              let x ← freshName "p"
              let e ← freshName "e"
              let nm := if (← rand 5) == 0 then "Nope" else "Oops"
              let raise := [Stmt.decl x (.record "Oops" []) oops, .panic (.var x) (some nm)]
              if k == 2 then pure [.try raise [(.payload "Oops", e, [])]] else pure raise
          else genBlock sc (d + 1) len
      | 22 => do
          -- the translation of `for i in 1..n [step -1]` accumulating into a fresh `Small`, adding
          -- from 0 or subtracting from 100 (findings #451, #483): the trip-count rule proves `t`
          -- stays in range when `n * step <= 100`, and, when the body has no `exit` of the loop,
          -- that it ends exactly at `n * step` (or `100 - n * step`), bound to a one-value range
          let i ← freshName "i"
          let t ← freshName "t"
          let n := 1 + (← rand 12)
          let step := (← rand 12 : Nat)
          let down ← chance 50
          let sub ← chance 50
          let inner := { sc with vars := ⟨i, tInt, .counter⟩ :: sc.vars, loopDepth := sc.loopDepth + 1 }
          let body ← genBlock inner d (← rand 2)
          let idx : Ty := .range "Idx" 1 12 [] []
          let init : Int := if sub then 100 else 0
          let upd0 := Stmt.assign t (.prim (if sub then .sub else .add) [.var t, .val (.int step)])
          -- a conditional update nested in an `if` (finding #880): an increment or 0 per pass, so
          -- `t` stays in range but does not end exactly at `n * step`
          let nest ← chance 25
          let cut : Int := 1 + (← rand n)
          let upd := if nest then
              Stmt.cond (.prim .lt [.val (.int 0), .var i])
                [.cond (.prim .lt [.var i, .val (.int cut)]) [upd0] []] []
            else upd0
          let (start, test, incr) :=
            if down then
              ((n : Int), Stmt.cond (.prim .lt [.var i, .prim .add [.val (.int 1), .val (.int 1)]]) [.exit] [],
                Stmt.assign i (.prim .sub [.var i, .val (.int 1)]))
            else
              ((1 : Int), Stmt.cond (.prim .lt [.prim .sub [.val (.int n), .val (.int 1)], .var i]) [.exit] [],
                Stmt.assign i (.prim .add [.var i, .val (.int 1)]))
          let loop := [
            Stmt.decl t tSmall (.val (.int init)),
            .cond (.prim .le [.val (.int 1), .val (.int n)]) [
              .decl i idx (.val (.int start)),
              .while (.val (.bool true)) [] (body ++ [upd, test, incr])] []]
          let total : Int := if sub then 100 - n * step else n * step
          let exact ← if !nest && (← chance 50) then do
              let x ← freshName "x"
              -- `Exact_x(t)`: a conversion is the binding of an integer intermediate (R-02-COUNT-8)
              pure [Stmt.decl x (.range s!"Exact_{x}" total total [] []) (.prim .add [.var t, .val (.int 0)])]
            else pure []
          let rest ← genBlock { sc with vars := ⟨t, tSmall, .local⟩ :: sc.vars } (d + 1) len
          pure (loop ++ exact ++ rest)
      | _ => genBlock sc (d + 1) len

def pt (a b : Int) : Val := .record "Pt" [("a", .int a), ("b", .int b)]

/-- `Pair`'s declared `release` (R-15-WITH-7, R-15-WITH-8), with the given body: its parameters
are the record's fields. -/
def pairRelease (body : List Stmt) : Fn :=
  { name := "pair_release", releases := some "Pair"
    params := [{ name := "a", ty := tFile }, { name := "b", ty := tFile }, { name := "n", ty := .integral }]
    result := none, body := body }

/-- Relational helpers (finding #701), proven only with the relational facts: `rel_gap`
returns `j - i` in `Gap` (`0..99`) under an `if` condition (`i <= j` and its equivalent forms
prove it; `j <= i` does not), `rel_plus` returns `a.us + b.us` in `Span` under
`require a.us + b.us <= 100` (`Duration."+"`). -/
def tGap : Ty := .range "Gap" 0 99 [] []
def tIdx : Ty := .range "Idx" 1 100 [] []
def tSpan : Ty := .range "Span" 0 100 [] []
def tDur : Ty := .record "Dur" [("us", tSpan)]
def relI : Expr := .var "i"
def relJ : Expr := .var "j"
def relGapConds : List Expr := [.prim .le [relI, relJ], .prim .lt [relI, relJ],
  .prim .not [.prim .lt [relJ, relI]], .prim .and [.prim .le [relI, relJ], .val (.bool true)],
  .prim .le [relJ, relI]]
def relGapFn (c : Expr) : Fn :=
  { name := "rel_gap", params := [{ name := "i", ty := tIdx }, { name := "j", ty := tIdx }],
    result := some tGap
    body := [.cond c [.ret (.prim .sub [relJ, relI])] [.ret (.val (.int 0))]] }
def relUs (x : String) : Expr := .field (.var x) "us"
def relPlusFn : Fn :=
  { name := "rel_plus", params := [{ name := "a", ty := tDur }, { name := "b", ty := tDur }],
    result := some tSpan
    require := [.prim .le [.prim .add [relUs "a", relUs "b"], .val (.int 100)]]
    body := [.ret (.prim .add [relUs "a", relUs "b"])] }

/-- More relational helpers: a sum nested in a record literal (`rel_nest`), a branch
infeasible under the `require` (`rel_inf`), the failed condition after a loop (`rel_after`),
an invariant's fact in the loop body (`rel_inv`), an invariant on loop entry proven from the
facts (`rel_entry`, finding #774), an invariant after an iteration from the facts shifted
through `k = k + 1` (`rel_step`, finding #777), a list a loop only grows keeping its entry
length at the head (`rel_loop_grow`, finding #820), a callee's `require` from the caller's facts
(`rel_reqat`, finding #779). -/
def relSum : Expr := .prim .add [relUs "a", relUs "b"]
/-- A Boolean predicate over a record's field (finding #803): `rel_half(a)` is `a.us <= 50`. A
`require` through it (`rel_pred`), a branch condition through it whose call needs it again
(`rel_callp`), a `require` with it nested in `and` / `not` (`rel_predn`, #802), and an `ensure` through it assumed of a call's result (`rel_mkp`, `rel_usep`). -/
def relHalfFn : Fn :=
  { name := "rel_half", params := [{ name := "a", ty := tDur }], result := some .boolean
    body := [.ret (.prim .le [relUs "a", .val (.int 50)])] }
def relHalf (x : String) : Expr := .call "rel_half" [.var x]
def relReq : List Expr := [.prim .le [relSum, .val (.int 100)]]
/-- `rel_low(a)` ensures `result <= a` (finding #804, `rel_ensat`). -/
def relLowFn : Fn :=
  { name := "rel_low", params := [{ name := "a", ty := tIdx }], result := some tIdx
    ensure := [.prim .le [.var "result", .var "a"]], body := [.ret (.val (.int 1))] }
def relJ' : Expr := .var "j"
def relMoreFns : List Fn :=
  [{ name := "rel_nest", params := [{ name := "a", ty := tDur }, { name := "b", ty := tDur }],
     result := some tDur, require := relReq, body := [.ret (.record "Dur" [("us", relSum)])] },
   { name := "rel_inf", params := [{ name := "a", ty := tDur }, { name := "b", ty := tDur }],
     result := some tSpan, require := relReq
     body := [.cond (.prim .lt [.val (.int 100), relSum]) [.ret (.prim .sub [relUs "a", relUs "b"])] [],
       .ret (.val (.int 0))] },
   { name := "rel_after", params := [{ name := "i", ty := tIdx }, { name := "j", ty := tIdx }],
     result := some tGap
     body := [.decl "k" tIdx relI, .while (.prim .lt [.var "k", relJ]) []
       [.assign "k" (.prim .add [.var "k", .val (.int 1)])], .ret (.prim .sub [.var "k", relJ])] },
   { name := "rel_inv", params := [{ name := "n", ty := .range "Mid" 50 99 [] [] }],
     result := some tGap
     body := [.decl "c" tGap (.val (.int 0)), .decl "k" tGap (.val (.int 0)),
       .while (.prim .lt [.var "c", .val (.int 40)]) [.prim .le [.var "k", .var "n"]]
         [.decl "d" tGap (.prim .sub [.var "n", .var "k"]), .assign "k" (.var "c"),
          .assign "c" (.prim .add [.var "c", .val (.int 1)])], .ret (.val (.int 0))] },
   -- finding #756: a subscript bounded by a length fact, in an `if` or an `and`
   { name := "rel_at", params := [{ name := "xs", ty := .list tIdx }, { name := "k", ty := tIdx }],
     result := some tIdx
     body := [.cond (.prim .le [.var "k", .prim .count [.var "xs"]])
       [.ret (.prim .index [.var "xs", .var "k"])] [], .ret (.val (.int 1))] },
   { name := "rel_and", params := [{ name := "xs", ty := .list tIdx }, { name := "k", ty := tIdx }],
     result := some tIdx
     body := [.cond (.prim .and [.prim .le [.var "k", .prim .count [.var "xs"]],
         .prim .eq [.prim .index [.var "xs", .var "k"], .val (.int 1)]])
       [.ret (.val (.int 2))] [], .ret (.val (.int 1))] },
   -- a slice's bounds from a length fact (`relSlice`)
   { name := "rel_slice", params := [{ name := "xs", ty := .list tIdx }, { name := "k", ty := tIdx }],
     result := some tIdx
     body := [.cond (.prim .le [.var "k", .prim .count [.var "xs"]])
       [.cond (.prim .sliceCheck [.var "xs", .val (.int 1), .var "k"]) [.ret (.val (.int 2))] []] [],
       .ret (.val (.int 1))] },
   -- an append keeps the length fact, shifted by one (`growFacts`)
   { name := "rel_grow", params := [{ name := "xs", ty := .list tIdx }, { name := "k", ty := tIdx }],
     result := some tIdx
     body := [.decl "ys" (.list tIdx) (.var "xs"),
       .cond (.prim .le [.var "k", .prim .count [.var "ys"]])
         [.assign "ys" (.prim .append [.var "ys", .val (.int 1)]),
          .ret (.prim .index [.var "ys", .prim .add [.var "k", .val (.int 1)]])] [],
       .ret (.val (.int 1))] },
   -- a list a loop only grows keeps its entry length at the head (`loopHead0`, #820)
   { name := "rel_loop_grow", params := [{ name := "k", ty := tIdx }, { name := "n", ty := tIdx }],
     result := some tIdx
     body := [.decl "cs" (.list tIdx) (.val (.list [.int 1])),
       .while (.prim .lt [.var "k", .var "n"]) []
         [.cond (.prim .lt [.var "n", .val (.int 50)])
           [.assign "cs" (.prim .append [.var "cs", .val (.int 1)])] []],
       .ret (.prim .index [.var "cs", .val (.int 1)])] },
   -- an invariant on loop entry proven from the facts (`provenF`, finding #774)
   { name := "rel_entry", params := [{ name := "i", ty := tIdx }], result := some tIdx
     body := [.decl "k" tIdx relI,
       .while (.prim .lt [.var "k", .val (.int 50)]) [.prim .le [relI, .var "k"]] [.exit],
       .ret (.var "k")] },
   -- an invariant after an iteration, from the facts shifted through `k = k + 1` (#777)
   { name := "rel_step", params := [{ name := "i", ty := tIdx }], result := some tIdx
     body := [.decl "k" tIdx relI,
       .while (.prim .lt [.var "k", .val (.int 50)]) [.prim .le [relI, .var "k"]]
         [.assign "k" (.prim .add [.var "k", .val (.int 1)])],
       .ret (.var "k")] },
   -- a callee's require from the caller's facts, renamed through the arguments (#779)
   { name := "rel_need", params := [{ name := "a", ty := tIdx }, { name := "b", ty := tIdx }],
     result := some tIdx, require := [.prim .le [.var "a", .var "b"]], body := [.ret (.var "b")] },
   { name := "rel_reqat", params := [{ name := "i", ty := tIdx }, { name := "j", ty := tIdx }],
     result := some tIdx
     body := [.cond (.prim .le [relI, relJ]) [.ret (.call "rel_need" [relI, relJ])] [],
       .ret (.val (.int 1))] },
   -- a contract through a predicate, read as its body over the arguments (#803)
   { name := "rel_pred", params := [{ name := "a", ty := tDur }, { name := "b", ty := tDur }],
     result := some tSpan, require := [relHalf "a", relHalf "b"], body := [.ret relSum] },
   -- predicate calls nested in `and` / `not` (#802)
   { name := "rel_predn", params := [{ name := "a", ty := tDur }, { name := "b", ty := tDur }],
     result := some tSpan, require := [.prim .and [relHalf "a", .prim .not [.prim .not [relHalf "b"]]]]
     body := [.ret relSum] },
   { name := "rel_callp", params := [{ name := "a", ty := tDur }, { name := "b", ty := tDur }],
     result := some tSpan
     body := [.cond (relHalf "a") [.cond (relHalf "b") [.ret relSum] []] [], .ret (.val (.int 0))] },
   { name := "rel_mkp", params := [{ name := "a", ty := tDur }], result := some tDur
     ensure := [relHalf "result"]
     body := [.cond (relHalf "a") [.ret (.var "a")] [], .ret (.record "Dur" [("us", .val (.int 0))])] },
   { name := "rel_usep", params := [{ name := "a", ty := tDur }], result := some tSpan
     body := [.decl "m" tDur (.call "rel_mkp" [.var "a"]), .ret (.prim .add [relUs "m", relUs "m"])] },
   -- a call's ensure at the binding of its result (`callFacts`, #804)
   { name := "rel_ensat", params := [{ name := "i", ty := tIdx }], result := some tGap
     body := [.decl "k" tIdx (.call "rel_low" [relI]), .ret (.prim .sub [relI, .var "k"])] },
   -- a call atom's ensure over its parameter, renamed to the argument (`atomEns`, #814 (c)(2))
   { name := "rel_ensp", params := [{ name := "i", ty := tIdx }], result := some tGap
     body := [.cond (.prim .le [.val (.int 0), .call "rel_low" [relI]])
       [.ret (.prim .sub [relI, .call "rel_low" [relI]])] [], .ret (.val (.int 0))] },
   -- `==` in an ensure: proven at `return e` from `result = e` (`retFacts`, `eqSplit`) and taken
   -- true at the call atom (`condF` `.eq`, #814 (c)(3))
   { name := "rel_eqid", params := [{ name := "a", ty := tIdx }], result := some tIdx
     ensure := [.prim .eq [.var "result", .var "a"]], body := [.ret (.var "a")] },
   { name := "rel_eqat", params := [{ name := "i", ty := tIdx }], result := some tGap
     body := [.cond (.prim .le [.val (.int 0), .call "rel_eqid" [relI]])
       [.ret (.prim .sub [relI, .call "rel_eqid" [relI]])] [], .ret (.val (.int 0))] },
   -- a pure call as an atom of the facts: its guard bounds its use (`callAtom`, #814)
   { name := "rel_atom", params := [{ name := "i", ty := tIdx }], result := some tIdx
     body := [.cond (.prim .lt [.call "rel_low" [relI], .val (.int 100)])
       [.ret (.prim .add [.call "rel_low" [relI], .val (.int 1)])] [], .ret (.val (.int 1))] },
   -- a call atom in a callee's require, renamed to the caller's argument (`renAtom`, #814)
   { name := "rel_needs", params := [{ name := "j", ty := tIdx }], result := some tIdx
     require := [.prim .lt [.call "rel_low" [relJ'], .val (.int 100)]]
     body := [.ret (.prim .add [.call "rel_low" [relJ'], .val (.int 1)])] },
   { name := "rel_atomr", params := [{ name := "i", ty := tIdx }], result := some tIdx
     body := [.cond (.prim .lt [.call "rel_low" [relI], .val (.int 100)])
       [.ret (.call "rel_needs" [relI])] [], .ret (.val (.int 1))] },
   -- a Boolean call atom: its guard discharges a require over it (`callAtomB`, #819)
   { name := "rel_small", params := [{ name := "a", ty := tIdx }], result := some .boolean
     body := [.cond (.prim .le [.var "a", .val (.int 50)]) [.ret (.val (.bool true))] [],
       .ret (.val (.bool false))] },
   { name := "rel_needb", params := [{ name := "j", ty := tIdx }], result := some tIdx
     require := [.call "rel_small" [relJ']], body := [.ret relJ'] },
   { name := "rel_atomb", params := [{ name := "i", ty := tIdx }], result := some tIdx
     body := [.cond (.call "rel_small" [relI]) [.ret (.call "rel_needb" [relI])] [],
       .ret (.val (.int 1))] },
   -- a product by a literal on the right
   { name := "rel_mulr", params := [{ name := "a", ty := tDur }], result := some tSpan
     require := [.prim .le [.prim .mul [relUs "a", .val (.int 2)], .val (.int 100)]]
     body := [.ret (.prim .mul [relUs "a", .val (.int 2)])] },
   -- a product of two atoms (finding #875): the require bounds the body's product
   { name := "rel_prod", params := [{ name := "a", ty := tDur }, { name := "n", ty := tIdx }],
     result := some tSpan
     require := [.prim .le [.prim .mul [relUs "a", .var "n"], .val (.int 100)]]
     body := [.ret (.prim .mul [relUs "a", .var "n"])] },
   -- the fact is over `a.us * n`, not over the product of other atoms: unproven
   { name := "rel_prodx", params := [{ name := "a", ty := tDur }, { name := "n", ty := tIdx }],
     result := some tSpan
     require := [.prim .le [.prim .mul [relUs "a", .var "n"], .val (.int 100)]]
     body := [.decl "m" tIdx (.val (.int 100)),
       .ret (.prim .mul [relUs "a", .var "m"])] }]

/-- The analysis without the relational facts (`PCx.rel := false`), to count the programs
proven thanks to them. -/
def proveFnNoRel (p : Program) (fn : Fn) : Proof.P Unit := do
  let fc : Proof.PCx := { prog := p, fn := fn, rel := false }
  if fn.releases.isSome then do
    let _ ← Proof.ablock fc (.ofB (Proof.stRel fn)) fn.body
    pure ()
  else
    let st := Proof.stInit fn
    match ← Proof.acheckAll fc st fn.require with
    | none => pure ()
    | some st0 =>
        let st1 := fn.params.foldl (fun s q => s.set (q.name ++ "'old") (st0.get q.name)) st0
        let f ← Proof.ablock fc (.ofB st1) fn.body
        if let some s := f.fall then
          if fn.result.isNone then Proof.proveEnsures fc s.f none s.b none

def provenNoRel (p : Program) : Bool :=
  p.fns.all fun fn => match proveFnNoRel p fn with | .ok () => true | .error _ => false

/-- A whole program: the helpers (sometimes with `Pair`'s declared `release`: releasing both members
in either order, or panicking with a payload after releasing one) plus a `main` returning an
`Integral`. -/
def genProgram (seed : Nat) : Program :=
  let g : G Program := do
    -- one variable of each collection type, for inferred operands
    let prelude := [
      Stmt.decl "l0" tList (.val (.list [.int 1, .int 2, .int 3])),
      .decl "l1" tList (.val (.list [.int 4])),
      .decl "s0" tSet (.val (.set [.int 2, .int 5])),
      .decl "o0" tOpt (.val (.some (.int 7))),
      .decl "r0" tPtSet (.val (.set [pt 1 2, pt 1 5, pt 3 0])),
      .decl "fn0" tFn (← leaf {} tFn),
      .decl "fn1" tFnOops (← leaf {} tFnOops)]
    let sc : Scope := { vars := [⟨"l0", tList, .local⟩, ⟨"l1", tList, .local⟩,
                                 ⟨"s0", tSet, .local⟩, ⟨"o0", tOpt, .local⟩, ⟨"r0", tPtSet, .local⟩,
                                 ⟨"fn0", tFn, .local⟩, ⟨"fn1", tFnOops, .local⟩] }
    let rel := match ← rand 4 with
      | 0 => [pairRelease [.release "a", .release "b"]]
      | 1 => [pairRelease [.release "b", .release "a"]]
      | 2 => [pairRelease [.release "a", .panic oops]]
      | _ => []
    -- `fn_with` only without a `release` function, so release-function programs stay clean
    let sc := { sc with hasRel := !rel.isEmpty }
    let hs := if rel.isEmpty then helpers else helpers.filter (·.name != "fn_with")
    let rh ← match ← rand 3 with
      | 0 => pure []
      | _ => do pure [relGapFn (← pick relGapConds), relPlusFn, relHalfFn, relLowFn, ← pick relMoreFns]
    let body ← genBlock sc 5 (3 + (← rand 8))
    let body ← if blockAbrupt body then pure body
      else do pure (body ++ [.ret (← genExpr sc 2 tInt)])
    let body := prelude ++ body
    -- `lend_file` only in a program that lends a handle: the prover reports it unproven (#811)
    let hs := if (flattenBlock body).any (fun | .loanCall "lend_file" _ => true | _ => false) then hs
      else hs.filter (·.name != "lend_file")
    pure { fns := rel ++ hs ++ rh ++ [{ name := "main", params := [], result := some tInt, body := body }]
           gateways := gateways, main := "main" }
  (g.run { rng := mkStdGen seed }).1

/-- The oracle: `open` yields a handle (and, if `faults`, occasionally a
foreign fault); `write` succeeds or fails depending on the call index; a release step
(`releaseGw`) returns, or, if `raises`, sometimes panics with a group a release can raise
(R-15-WITH-13, R-15-WITH-14, finding #474). -/
def oracle (faults : Bool) (raises : Bool := false) : Oracle := fun g _ i =>
  match g with
  | "open" => if faults && i % 7 == 6 then .foreignFault else .newHandle
  | "write" => .value (.bool (i % 3 != 0))
  | "'release" =>
      if raises && i % 3 == 1 then .raise (if i % 2 == 0 then .stackExhausted else .allocationFailure)
      else .value .none
  | _ => .foreignFault

/-! ## The runner -/

structure Stats where
  generated : Nat := 0
  accepted : Nat := 0
  returned : Nat := 0
  logicPanic : Nat := 0
  otherPanic : Nat := 0
  foreign : Nat := 0
  outOfFuel : Nat := 0
  /-- Accepted programs the proof layer also proves (T7 applies to them). -/
  proven : Nat := 0
  /-- Proven programs the analysis does not prove without the relational facts (#701). -/
  relProven : Nat := 0
  /-- Proven programs whose helpers use a predicate in a contract or a condition (#803). -/
  predProven : Nat := 0
  /-- Proven programs with a loop that only grows a list (`rel_loop_grow`, #820). -/
  growProven : Nat := 0
  /-- Proven programs whose runs returned normally. -/
  provenReturned : Nat := 0
  /-- Accepted runs that released at least one handle. -/
  usedHandles : Nat := 0
  /-- Accepted programs whose `main` owns a `Releasable` record or list (finding #447). -/
  composite : Nat := 0
  /-- Their runs that released at least one handle. -/
  compositeReleased : Nat := 0
  /-- Accepted runs in which a release panicked (finding #474). -/
  releasePanics : Nat := 0
  /-- Accepted programs with a map release step (`mapRelease`, D-B2). -/
  mapRelease : Nat := 0
  /-- Accepted programs with a map move step (`mapTake`, D-B2/#713). -/
  mapTake : Nat := 0
  /-- Accepted programs with a map put step (`mapPut`, D-B2/#713). -/
  mapPut : Nat := 0
  /-- Accepted programs with a map merge step (`mapMerge`, R-17-MAP-4). -/
  mapMerge : Nat := 0
  /-- Accepted programs with the core form of a map clear (`clearThen`, #680). -/
  mapClear : Nat := 0
  /-- Accepted programs declaring `Pair`'s `release` function, those of them whose runs released
  handles, and those proven (LEAN-RELEASE-BODY). -/
  relFn : Nat := 0
  relFnReleased : Nat := 0
  relFnProven : Nat := 0
  /-- Of them, the clean ones (`Deloan.cleanB`) whose runs were checked against the T5 rewrite. -/
  relFnT5 : Nat := 0
  /-- Accepted programs with a `for` over a collection (an `iterOf`, finding #448). -/
  forEach : Nat := 0
  /-- Accepted programs iterating a string by its code points (R-03-STRING-1). -/
  strEach : Nat := 0
  /-- Accepted programs iterating a `Releasable` list: the iterator borrows its elements (#520). -/
  borrowEach : Nat := 0
  /-- Accepted programs binding an iterator's element that borrows handles (`case iterNext`). -/
  borrowCase : Nat := 0
  /-- Of the programs iterating a `Releasable` list: those proven (T7 applies), and the clean ones
  (`Deloan.cleanB`) whose runs were checked against the T5 rewrite. -/
  borrowProven : Nat := 0
  borrowT5 : Nat := 0
  /-- Proven programs whose `main` declares an iterator over checked (range) elements: the proof
  layer knows what an iterator yields (LEAN-ITER-ELEM). -/
  iterChecked : Nat := 0
  /-- Accepted programs with a loan inside a loop body (finding #482). -/
  loopLoans : Nat := 0
  /-- Accepted programs with a loan inside a `try` in a loop body, which the loop's head may take
  live (R-00-MUTABLE-20, `loopHead`). -/
  loopTryLoans : Nat := 0
  /-- Accepted programs that lend to a function owning a `with` (finding #481). -/
  withLoans : Nat := 0
  handleLoans : Nat := 0
  /-- Of them, the clean ones (`Deloan.cleanB`), whose kept loans were checked against the T5 rewrite. -/
  handleLoansClean : Nat := 0
  /-- Of all programs, those lending a function value or an iterator to a function owning a `with`. -/
  fnIterWithLoans : Nat := 0
  /-- Accepted programs with a `panic` naming its payload's record type (R-15-TRY-3). -/
  typedPayload : Nat := 0
  /-- Accepted programs with a power `a ** n` (R-00-REALPOW-1), and those of them proven. -/
  powAccepted : Nat := 0
  powProven : Nat := 0
  /-- Of those, the ones with a run-time exponent `x ** k` (`Prim.powI`), and those proven. -/
  powIAccepted : Nat := 0
  powIProven : Nat := 0
  /-- Of those, the ones with an exponent of the base's type `x ** y` (`Prim.powR`), and
  those proven. -/
  powRAccepted : Nat := 0
  powRProven : Nat := 0
  /-- Accepted programs that declare a float (a parameter, result or declaration of a type
  containing one), and those of them that are proven. -/
  floatAccepted : Nat := 0
  floatProven : Nat := 0
  /-- Accepted programs that declare a range with excluded intervals (`Holed`, `CodePoint`,
  R-02-EXCEPT-1), those of them proven, and those whose run panicked `RangeOverflow`. -/
  holeAccepted : Nat := 0
  holeProven : Nat := 0
  holeOverflow : Nat := 0
  presAccepted : Nat := 0
  presProven : Nat := 0
  /-- Proven programs with a counted loop (the translation of a range `for`, findings #451,
  #483), and those of them with a descending one, with a subtracting accumulator, and with a
  binding that needs the least update count (a one-value `Exact_` range after the loop). -/
  countedProven : Nat := 0
  downProven : Nat := 0
  subProven : Nat := 0
  exactProven : Nat := 0
  /-- Proven programs with a counted `for` over a collection (its element `case`, #483). -/
  elemProven : Nat := 0
  /-- Proven programs whose `main` calls `tally_int` (a counted `for` over a parameter whose
  trip count is its `require`'s, R-10-INVARIANT-1). -/
  tallyProven : Nat := 0
  /-- Accepted programs whose `main` calls `first_bag` (a field path's length, its `require` renamed
to the argument's, #814 (c)). -/
  bagAccepted : Nat := 0
  /-- Proven programs whose `main` divides by `cell_v` (a pure body's fact, #856). -/
  cellProven : Nat := 0
  /-- Accepted programs whose `main` creates a closure of `oopsk` at `panics Oops`, and those
  that call through it inside a `try` (R-11-FNTYPE-3, R-15-TRY-3). -/
  fxAccepted : Nat := 0
  fxTry : Nat := 0
  /-- Programs that create a closure at a type its function's effects do not fit, all rejected
  (`E_FUNCTION_EFFECTS`, R-11-FNTYPE-2). -/
  fxRejected : Nat := 0
  /-- Rejected programs that do get stuck or leak when run anyway: evidence
  that the checker rejects for a reason. -/
  rejectedBad : Nat := 0
  /-- Counterchecks step 3: accepted programs that are clean (`Deloan.cleanB`), and those also proven. -/
  clean : Nat := 0
  cleanProven : Nat := 0
  /-- Per construct of `censusNames`: occurrences among the accepted programs, and among the proven ones. -/
  cenAcc : List Nat := []
  cenProv : List Nat := []
  /-- Seeds that broke a theorem, with what broke. -/
  failures : List (Nat × String) := []
  /-- A few rejection reasons, to tune the generator. -/
  rejections : List String := []
  deriving Inhabited

/-- The constructs whose coverage `featherweight` reports for the proven programs (step 3 of
`counterchecks.md`). -/
def censusNames : List String :=
  ["loan (`loanCall`)", "`try`", "`with` (owner released at exit)", "`release`", "closure value",
   "call through a function value", "map owner step (put/take/release/merge/clear)",
   "`while` with an invariant", "subscript (`xs[i]`, `m[k]`)", "`case`", "`panic`",
   "gateway call", "iterator (`iterOf`)"]

/-- Which constructs occur in a program, in the order of `censusNames`. -/
def census (p : Program) : List Bool :=
  -- `main` only: every generated program carries the same fixed helper functions, which would
  -- make a construct look covered in all of them
  let ms := p.fns.filter (·.name == p.main)
  let ss := ms.flatMap fun fn => flattenBlock fn.body
  let rs := reprStr ms
  [ss.any fun | .loanCall .. => true | _ => false,
   ss.any fun | .try .. => true | _ => false,
   ss.any fun | .with .. => true | _ => false,
   ss.any fun | .release .. => true | _ => false,
   rs.contains "Val.closure",
   rs.contains "Expr.callValue",
   ss.any fun | .mapPut .. | .mapTake .. | .mapRelease .. | .mapMerge .. | .mapClear .. => true | _ => false,
   -- invariant loops live in the helper functions `main` calls, so this one counts every function
   (p.fns.flatMap fun fn => flattenBlock fn.body).any fun | .while _ (_ :: _) _ => true | _ => false,
   rs.contains "Prim.index" || rs.contains "Prim.mapAt",
   ss.any fun | .case .. => true | _ => false,
   ss.any fun | .panic .. => true | _ => false,
   rs.contains "Expr.gateway",
   rs.contains "Prim.iterOf"]

def bumpAll (acc : List Nat) (hits : List Bool) : List Nat :=
  let acc := if acc.isEmpty then hits.map fun _ => 0 else acc
  (acc.zip hits).map fun (n, b) => if b then n + 1 else n

def outcomeKey : Outcome → String
  | .returned v => s!"returned {repr v}"
  | .panicked p => s!"panicked {repr p}"
  | .foreignFault => "foreignFault"
  | .stuck m => s!"stuck {m}"
  | .outOfFuel => "outOfFuel"

/-- The stack headroom of every generated run: small, so that `dive` reaches `StackExhausted`
long before the fuel runs out. -/
def genStack : Nat := 64

/-- Does a program declare a float anywhere (a parameter, a result, a declaration)? -/
def declaresFloat (p : Program) : Bool :=
  p.fns.any fun fn =>
    fn.params.any (·.ty.hasFloat) || (fn.result.map Ty.hasFloat).getD false ||
    (flattenBlock fn.body).any fun | .decl _ t _ => t.hasFloat | _ => false

/-- Does `main` declare a range with excluded intervals (R-02-EXCEPT-1)? -/
def declaresHoled (p : Program) : Bool :=
  (p.fns.filter (·.name == p.main)).any fun fn => (flattenBlock fn.body).any fun
    | .decl _ (.range _ _ _ _ (_ :: _)) _ => true | _ => false

/-- Does `main` test `x?` (`x <> NONE` / `x == NONE`) in a condition (R-08-CHECK-1)? -/
def testsPresence (p : Program) : Bool :=
  let isTest : Expr → Bool
    | .prim .eq [.var _, .val .none] | .prim .ne [.var _, .val .none]
    | .prim .eq [.val .none, .var _] | .prim .ne [.val .none, .var _] => true
    | _ => false
  (p.fns.filter (·.name == p.main)).any fun fn => (flattenBlock fn.body).any fun
    | .cond c _ _ | .while c _ _ => isTest c | _ => false

/-- Does a program have a counted loop, a descending one, one with a subtracting accumulator, a
binding to an `Exact_` range, one over a collection? (In `main`: the helpers are in every program.) -/
def countedShapes (p : Program) : Bool × Bool × Bool × Bool × Bool :=
  let ss := (p.fns.filter (·.name == p.main)).flatMap fun fn => flattenBlock fn.body
  let ws := ss.filterMap fun | .while _ _ b => Core.Proof.countedLoop b | _ => none
  (!ws.isEmpty, ws.any (·.2.2.2.2), ws.any (fun q => (Core.Proof.accumulators [] q.1).any (·.2.2.1)),
    ss.any (fun | .decl _ (.range n _ _ _ _) _ => n.startsWith "Exact_" | _ => false),
    ws.any fun q => q.1.any fun | .case _ [(.none, [.panic _ _ _]), _] => true | _ => false)

/-- Does `main` create a closure at a type its function's effects do not fit (R-11-FNTYPE-2)? -/
def fxMismatch (p : Program) : Bool :=
  let S := p.fxTable
  (p.fns.filter (·.name == p.main)).any fun fn => (flattenBlock fn.body).any fun
    | .decl _ (.fn _ _ i c) (.val (.closure f _)) => !(S.get f).fitsFx i c
    | _ => false

/-- Does `main` create a closure of `oopsk`, and call through `fn1` inside a `try`? -/
def fxShapes (p : Program) : Bool × Bool :=
  let ss := (p.fns.filter (·.name == p.main)).flatMap fun fn => flattenBlock fn.body
  (ss.any (fun | .decl _ _ (.val (.closure "oopsk" _)) => true | _ => false),
    ss.any fun | .try b _ => ((toString (repr b)).splitOn "\"fn1\"").length > 1 | _ => false)

def testSeed (st : Stats) (seed : Nat) (fuel : Nat) : Stats :=
  let p := genProgram seed
  let st := { st with generated := st.generated + 1,
                      fxRejected := st.fxRejected + (if fxMismatch p then 1 else 0) }
  let st := if fxMismatch p && accepts p then
      { st with failures := st.failures ++ [(seed, "a closure whose effects do not fit its type accepted")] }
    else st
  match checkAll p with
  | .error m =>
      let r := run p (oracle := guardOracle p (oracle (seed % 4 == 0) (seed % 4 == 1))) (fuel := fuel) (stack := genStack)
      { st with
        rejections := if st.rejections.length < 8 then m :: st.rejections else st.rejections
        rejectedBad := st.rejectedBad + (if r.notStuck && r.allReleased then 0 else 1) }
  | .ok () =>
      -- every answer passes the guard (#2043): the checks hold of every oracle, `guardOracle_sound`
      let o := guardOracle p (oracle (seed % 4 == 0) (seed % 4 == 1))
      let r := run p (oracle := o) (fuel := fuel) (stack := genStack)
      let r2 := run p (oracle := o) (fuel := fuel) (stack := genStack)
      let hasComposite := p.fns.any fun fn => fn.name == "main" &&
        (flattenBlock fn.body).any fun | .with _ t _ _ => !(t matches .handle _) | _ => false
      let (fxc, fxt) := fxShapes p
      let st := { st with accepted := st.accepted + 1,
                          fxAccepted := st.fxAccepted + (if fxc then 1 else 0),
                          fxTry := st.fxTry + (if fxc && fxt then 1 else 0),
                          usedHandles := st.usedHandles + (if r.final.released.isEmpty then 0 else 1),
                          composite := st.composite + (if hasComposite then 1 else 0),
                          compositeReleased := st.compositeReleased +
                            (if hasComposite && !r.final.released.isEmpty then 1 else 0),
                          forEach := st.forEach + (if p.fns.any (fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
                              | .decl _ (.iter _) _ => true | _ => false) then 1 else 0),
                          strEach := st.strEach + (if p.fns.any (fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
                              | .decl _ (.iter _) (.prim .iterOf [.val (.list _)]) => true | _ => false) then 1 else 0),
                          borrowEach := st.borrowEach + (if p.fns.any (fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
                              | .decl _ (.iter t) (.prim .iterOf [.var _]) => t.hasHandle | _ => false) then 1 else 0),
                          borrowCase := st.borrowCase + (if p.fns.any (fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
                              | .case (.prim .iterNext [.var _]) ((_, (.loanCall "use_file" _ :: _)) :: _) => true
                              | .case (.prim .iterNext [.var _]) (_ :: (_, (.loanCall "use_file" _ :: _)) :: _) => true
                              | _ => false) then 1 else 0),
                          loopLoans := st.loopLoans + (if p.fns.any (fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
                              | .while _ _ b => !(loanedIn b).isEmpty | _ => false) then 1 else 0),
                          loopTryLoans := st.loopTryLoans + (if p.fns.any (fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
                              | .while _ _ b => !(tryLoanedIn b).isEmpty | _ => false) then 1 else 0),
                          handleLoans := st.handleLoans + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .loanCall "lend_file" _ => true | _ => false) then 1 else 0),
                          handleLoansClean := st.handleLoansClean + (if Core.Deloan.cleanB p && p.fns.any (fun fn =>
                              (flattenBlock fn.body).any fun | .loanCall "lend_file" _ => true | _ => false) then 1 else 0),
                          withLoans := st.withLoans + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .loanCall "reset_with" _ => true | _ => false) then 1 else 0),
                          fnIterWithLoans := st.fnIterWithLoans + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .loanCall "fn_with" _ | .loanCall "iter_with" _ => true | _ => false) then 1 else 0),
                          typedPayload := st.typedPayload + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .panic _ (some _) _ => true | _ => false) then 1 else 0),
                          relFn := st.relFn + (if p.fns.any (·.releases.isSome) then 1 else 0),
                          relFnReleased := st.relFnReleased +
                            (if p.fns.any (·.releases.isSome) && !r.final.released.isEmpty then 1 else 0),
                          mapRelease := st.mapRelease + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .mapRelease .. => true | _ => false) then 1 else 0),
                          mapTake := st.mapTake + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .mapTake .. => true | _ => false) then 1 else 0),
                          mapPut := st.mapPut + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .mapPut .. => true | _ => false) then 1 else 0),
                          mapMerge := st.mapMerge + (if p.fns.any (fun fn => (flattenBlock fn.body).any fun
                              | .mapMerge .. => true | _ => false) then 1 else 0),
                          mapClear := st.mapClear + (if p.fns.any (fun fn => hasClear (flattenBlock fn.body))
                              then 1 else 0),
                          releasePanics := st.releasePanics +
                            (if r.final.gwLog.any (fun q => q.1 == releaseGw &&
                              (o q.1 q.2.1 q.2.2 matches .raise _)) then 1 else 0) }
      let st := match r.outcome with
        | .returned _ => { st with returned := st.returned + 1 }
        | .panicked p => if p.cls == PanicClass.logic then { st with logicPanic := st.logicPanic + 1 }
                         else { st with otherPanic := st.otherPanic + 1 }
        | .foreignFault => { st with foreign := st.foreign + 1 }
        | .outOfFuel => { st with outOfFuel := st.outOfFuel + 1 }
        | .stuck _ => st
      let isProven := match Core.Proof.proveProgram p with | .ok () => true | .error _ => false
      let st := { st with iterChecked := st.iterChecked + (if isProven && p.fns.any (fun fn => fn.name == p.main &&
          (flattenBlock fn.body).any fun | .decl _ (.iter t) _ => t.checked | _ => false) then 1 else 0) }
      let flt := declaresFloat p
      let st := { st with floatAccepted := st.floatAccepted + (if flt then 1 else 0),
                          floatProven := st.floatProven + (if flt && isProven then 1 else 0) }
      let pw := (reprStr p).contains "Prim.pow"
      let st := { st with powAccepted := st.powAccepted + (if pw then 1 else 0),
                          powProven := st.powProven + (if pw && isProven then 1 else 0) }
      let pwi := (reprStr p).contains "Prim.powI"
      let st := { st with powIAccepted := st.powIAccepted + (if pwi then 1 else 0),
                          powIProven := st.powIProven + (if pwi && isProven then 1 else 0) }
      let pwr := (reprStr p).contains "Prim.powR"
      let st := { st with powRAccepted := st.powRAccepted + (if pwr then 1 else 0),
                          powRProven := st.powRProven + (if pwr && isProven then 1 else 0) }
      let hol := declaresHoled p
      let ovf := match r.outcome with | .panicked (.runtime .rangeOverflow) => true | _ => false
      let st := { st with holeAccepted := st.holeAccepted + (if hol then 1 else 0),
                          holeProven := st.holeProven + (if hol && isProven then 1 else 0),
                          holeOverflow := st.holeOverflow + (if hol && ovf then 1 else 0) }
      let pres := testsPresence p
      let st := { st with presAccepted := st.presAccepted + (if pres then 1 else 0),
                          presProven := st.presProven + (if pres && isProven then 1 else 0) }
      let (hc, hd, hs, he, hf) := countedShapes p
      let b2n (b : Bool) : Nat := if b && isProven then 1 else 0
      let st := { st with countedProven := st.countedProven + b2n hc, downProven := st.downProven + b2n hd,
                          subProven := st.subProven + b2n hs, exactProven := st.exactProven + b2n he,
                          elemProven := st.elemProven + b2n hf,
                          tallyProven := st.tallyProven + b2n (p.fns.any fun fn => fn.name == p.main &&
                            (flattenBlock fn.body).any fun | .decl _ _ (.call "tally_int" _) => true | _ => false) }
      let st := { st with bagAccepted := st.bagAccepted + (if p.fns.any (fun fn => fn.name == p.main &&
          (flattenBlock fn.body).any fun | .decl _ _ (.call "first_bag" _) => true | _ => false) then 1 else 0) }
      let st := { st with cellProven := st.cellProven + (if isProven && p.fns.any (fun fn => fn.name == p.main &&
          (flattenBlock fn.body).any fun | .decl _ _ (.prim .quot [_, .call "cell_v" _]) => true | _ => false) then 1 else 0) }
      let cl := Core.Deloan.cleanB p
      let cen := census p
      let st := { st with clean := st.clean + (if cl then 1 else 0),
                          cleanProven := st.cleanProven + (if cl && isProven then 1 else 0),
                          cenAcc := bumpAll st.cenAcc cen,
                          cenProv := if isProven then bumpAll st.cenProv cen else
                            (if st.cenProv.isEmpty then cen.map fun _ => 0 else st.cenProv) }
      let st := if isProven then
          { st with proven := st.proven + 1,
                    relProven := st.relProven + (if provenNoRel p then 0 else 1),
                    predProven := st.predProven + (if p.fns.any (·.name == "rel_half") &&
                      p.fns.any (fun fn => ["rel_pred", "rel_predn", "rel_callp", "rel_usep"].contains fn.name) then 1 else 0),
                    growProven := st.growProven + (if p.fns.any (·.name == "rel_loop_grow") then 1 else 0),
                    relFnProven := st.relFnProven + (if p.fns.any (·.releases.isSome) then 1 else 0),
                    provenReturned := st.provenReturned + (match r.outcome with | .returned _ => 1 | _ => 0) }
        else st
      let broke :=
        (if isProven && !r.noLogicPanic then [s!"T7 {outcomeKey r.outcome}"] else []) ++
        (if r.notStuck then [] else [s!"T1 {outcomeKey r.outcome}"]) ++
        (if r.allReleased then [] else [s!"T2 live handles {repr r.final.live}"]) ++
        (if outcomeKey r.outcome == outcomeKey r2.outcome then [] else ["T3 outcomes differ"]) ++
        (match r.outcome with
          | .stuck _ | .outOfFuel => []
          | _ => if !Core.Deloan.cleanB p then [] else
            let p' := Core.Deloan.deloan p
            let r5 := run p' (oracle := o) (fuel := Core.Deloan.fuelC p * (fuel + 1)) (stack := genStack)
            if outcomeKey r5.outcome == outcomeKey r.outcome && r5.final.live == r.final.live then []
            else [s!"T5 rewritten program: {outcomeKey r5.outcome}"])
      let borrows := p.fns.any fun fn => fn.name == p.main && (flattenBlock fn.body).any fun
        | .decl _ (.iter t) (.prim .iterOf [.var _]) => t.hasHandle | _ => false
      let t5ran := Core.Deloan.cleanB p && (match r.outcome with | .stuck _ | .outOfFuel => false | _ => true)
      let st := { st with borrowProven := st.borrowProven + (if borrows && isProven then 1 else 0),
                          borrowT5 := st.borrowT5 + (if borrows && t5ran then 1 else 0) }
      let st := if p.fns.any (·.releases.isSome) && Core.Deloan.cleanB p &&
          (match r.outcome with | .stuck _ | .outOfFuel => false | _ => true) then
          { st with relFnT5 := st.relFnT5 + 1 } else st
      if broke.isEmpty then st
      else { st with failures := st.failures ++ [(seed, ", ".intercalate broke)] }

/-! ## The relational domain (`RelDom`, finding #701)

Random linear conditions over the atoms `i`, `j`, `n`, `a.us`, `b.us`, `count(xs)`, under a random
valuation; each condition that holds there is assumed (`factsOf`), some atoms are
re-assigned (`assignFacts`), and the relational interval (`relItv`) of a random linear
expression must contain its value (`relItv_sound` checked by testing). The count of
checks whose relational interval is strictly tighter than the plain interval shows the
facts are used. -/

def relAtoms : List Expr := [.var "i", .var "j", .var "n", .field (.var "a") "us", .field (.var "b") "us",
  .prim .count [.var "xs"]]

def relAtomName (e : Expr) : Proof.RelDom.Atom := (Proof.RelDom.atomOf e).getD ("", [])

def genLin : Nat → G Expr
  | 0 => do
      if ← chance 25 then pure (.val (.int ((← rand 21 : Nat) - 10 : Int))) else pick relAtoms
  | d + 1 => do
      match ← rand 5 with
      | 0 => pure (.prim .add [← genLin d, ← genLin d])
      | 1 => pure (.prim .sub [← genLin d, ← genLin d])
      | 2 => do
          let k : Int := (← rand 5 : Nat) - 2
          let a ← genLin d
          if (← chance 50) then pure (.prim .mul [.val (.int k), a]) else pure (.prim .mul [a, .val (.int k)])
      | 3 => pure (.prim .neg [← genLin d])
      | _ => genLin 0

def genCond : G Expr := do
  let l ← genLin 1
  let r ← genLin 1
  match ← rand 6 with
  | 0 => pure (.prim .lt [l, r])
  | 1 => pure (.prim .eq [l, r])
  | 2 => pure (.prim .not [.prim .lt [l, r]])
  | 3 => pure (.prim .not [.prim .le [l, r]])
  | 4 => pure (.prim .and [.prim .le [l, r], .prim .le [← genLin 0, ← genLin 0]])
  | _ => pure (.prim .le [l, r])

/-- One relational check: `(sound, tighter)`. -/
def relCase : G (Bool × Bool) := do
  let mut ρv : List (Proof.RelDom.Atom × Int) := []
  for a in relAtoms do ρv := (relAtomName a, ((← rand 41 : Nat) : Int) - 20) :: ρv
  let mut fs : Proof.RelDom.Facts := []
  for _ in [0:4] do
    let c ← genCond
    let ρ := fun x => (ρv.lookup x).getD 0
    if Proof.RelDom.cval ρ c == some true then fs := fs ++ Proof.RelDom.factsOf default c
  -- an assignment `x = e`, the valuation updated as the run would
  if ← chance 50 then
    let x := (relAtomName (← pick [Expr.var "i", .var "j", .var "n"])).1
    let e ← genLin 1
    let ρ := fun y => (ρv.lookup y).getD 0
    if let some v := Proof.RelDom.ival ρ e then
      fs := Proof.RelDom.assignFacts default x e fs
      ρv := ρv.map fun (y, w) => if y == (x, []) then (y, v) else (y, w)
  let ρ := fun x => (ρv.lookup x).getD 0
  -- each atom known by an interval around its value
  let mut bx : List (Proof.RelDom.Atom × Proof.Itv) := []
  for (y, w) in ρv do
    let lo : Int := w - ((← rand 30 : Nat) : Int)
    let hi : Int := w + ((← rand 30 : Nat) : Int)
    bx := (y, Proof.Itv.range lo hi) :: bx
  let box : Proof.RelDom.Box := fun x => (bx.lookup x).getD .top
  let t ← genLin 2
  match Proof.RelDom.ival ρ t with
  | none => pure (true, false)
  | some v =>
      let r := Proof.RelDom.relItv default fs box t
      let ok := (match r.lo with | some l => decide (l ≤ v) | none => true) &&
        (match r.hi with | some h => decide (v ≤ h) | none => true)
      let plain := Proof.RelDom.relItv default [] box t
      pure (ok, r != plain)

/-- `n` relational checks from `seed`: `(checked, tighter, failures)`. -/
def relCheck (seed n : Nat) : Nat × Nat × Nat :=
  let (r, _) := ((List.range n).foldlM (fun (acc : Nat × Nat × Nat) _ => do
      let (ok, tight) ← relCase
      pure (acc.1 + 1, acc.2.1 + (if tight then 1 else 0), acc.2.2 + (if ok then 0 else 1)))
    (0, 0, 0)).run { rng := mkStdGen seed }
  r

def testRange (first count fuel : Nat) : Stats :=
  (List.range count).foldl (fun st i => testSeed st (first + i) fuel) {}

/-! ## The IEEE arithmetic against the hardware

`Ieee` defines the core's float arithmetic on bits; the hardware's `double` and `float`
(Lean's `Float` / `Float32`, compiled to C) must agree with it bit for bit (NaNs as a class).
Operands are random bit patterns biased towards the interesting exponents: subnormals, the
top binades, numbers near 1, and close exponents (cancellation). -/

def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def rnd64 (s : UInt64) : UInt64 × UInt64 :=
  let s1 := lcg s; let s2 := lcg s1; let s3 := lcg s2
  let sign := (s1 >>> 63) <<< 63
  let sel := s2 >>> 60
  let r := (s2 >>> 20)
  let e : UInt64 := if sel < 3 then r % 2048
    else if sel < 6 then (1023 : UInt64) + r % 64 - 32
    else if sel < 8 then r % 64
    else if sel < 10 then (2047 : UInt64) - r % 64
    else if sel == 10 then 0 else (1000 : UInt64) + r % 48
  let m := if (s2 >>> 10) % 8 == 0 then (s3 >>> 12) % 16 else s3 >>> 12
  (sign ||| (e <<< 52) ||| m, s3)

def rnd32 (s : UInt64) : UInt32 × UInt64 :=
  let s1 := lcg s; let s2 := lcg s1; let s3 := lcg s2
  let sign : UInt32 := (s1 >>> 63).toUInt32 <<< 31
  let sel := s2 >>> 60
  let r := (s2 >>> 20)
  let e : UInt32 := (if sel < 4 then r % 256
    else if sel < 8 then (127 : UInt64) + r % 32 - 16
    else if sel < 10 then r % 32
    else if sel < 12 then (255 : UInt64) - r % 32 else 0).toUInt32
  let m : UInt32 := if (s2 >>> 10) % 8 == 0 then ((s3 >>> 12) % 16).toUInt32 else (s3 >>> 12).toUInt32 % (2 ^ 23)
  (sign ||| (e <<< 23) ||| m, s3)

def sameBits (x y : UInt64) : Bool := x == y || (fnan? x && fnan? y)

/-- `n` rounds of `+ - * /` in both formats: the number of operations, and the first
disagreements. -/
def ieeeCheck (n : Nat) (seed : UInt64 := 12345) : Nat × List String := Id.run do
  let mut s := seed
  let mut cnt := 0
  let mut bad : List String := []
  for _ in [0:n] do
    let (a, s1) := rnd64 s; let (b, s2) := rnd64 s1; s := s2
    let fa := Float.ofBits a; let fb := Float.ofBits b
    for (nm, mine, hw) in [("+", fltAdd .double a b, (fa + fb).toBits), ("-", fltSub .double a b, (fa - fb).toBits),
        ("*", fltMul .double a b, (fa * fb).toBits), ("/", fltDiv .double a b, (fa / fb).toBits),
        ("neg", fltNeg a, (-fa).toBits)] do
      cnt := cnt + 1
      unless sameBits mine hw do bad := bad ++ [s!"binary64 {a} {nm} {b}: core {mine}, hardware {hw}"]
    let (x, s3) := rnd32 s; let (y, s4) := rnd32 s3; s := s4
    let gx := Float32.ofBits x; let gy := Float32.ofBits y
    let ex := gx.toFloat.toBits; let ey := gy.toFloat.toBits
    for (nm, mine, hw) in [("+", fltAdd .single ex ey, (gx + gy).toFloat.toBits),
        ("-", fltSub .single ex ey, (gx - gy).toFloat.toBits),
        ("*", fltMul .single ex ey, (gx * gy).toFloat.toBits), ("/", fltDiv .single ex ey, (gx / gy).toFloat.toBits)] do
      cnt := cnt + 1
      unless sameBits mine hw do bad := bad ++ [s!"binary32 {x} {nm} {y}: core {mine}, hardware {hw}"]
  return (cnt, bad)

end Core.Gen
