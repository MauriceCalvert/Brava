/-
Featherweight Brava — the loan rewrite of T5 (R-00-MUTABLE-17).

T5 says `mutable` changes only speed: rewrite every loan of a handle-free value as an
ordinary parameter returned and rebound, delete every other `mutable`, and the program
has the same outcome. This file is the rewrite. A loan of a function whose `mutable`
parameters carry handles (`keeps`) stays a loan, and its plain copy keeps those parameters
`mutable` (#811): the callee releases the lent handles when it panics (`unwindMut`), which
a by-value copy cannot do.

* Every function `f` keeps a **plain copy** (same name): its parameters lose
  `mutable` (unless `f` keeps its loans) and its body is rewritten. Expression calls and function values reach
  this copy.
* Every function also gets a **loan copy** `#f`: ordinary parameters too, and a
  result that is a record `#L` of the original result (`#v`; `TRUE` when there is
  none) and the final values of the formerly `mutable` parameters (`#f`, a chain of
  `#C` records). Its `return e` returns that record; a fall-off end returns it with
  `#v = TRUE`; its `ensure` reads the original result as `result.#v`.
* A **loan call** `call f(a₁, …, mutable x, …)` becomes: evaluate the value
  arguments, in order, into a chain bound to `#a`; call `#f` with them and the
  current values of the loaned variables; bind the record to `#t`; rebind each
  loaned variable to its final value (`x = …`). On a panic nothing is rebound.

Names that start with `#` are the rewrite's own; the premises (`Clean`) say the
program uses none, nor `result` or `'` in its own names — all true of a
translated Brava program, whose identifiers have neither character (the
translator names its own bindings `…__k` and renames a user's `result` to
`result_`). `CleanCheck.cleanB` decides `Clean`, and the fixture sweep
checks it on every translated fixture (#475).
-/
import Featherweight.T6
import Featherweight.T3

namespace Core
namespace Deloan

/-! ## The pieces of the rewrite -/

/-- The loan copy of `f`. -/
def lname (f : String) : String := "#" ++ f

/-- A chain of values as nested records: `#C {#h, #n}` cells ending in `#N`. -/
def chainE : List Expr → Expr
  | [] => .record "#N" []
  | e :: es => .record "#C" [("#h", e), ("#n", chainE es)]

def chainV : List Val → Val
  | [] => .record "#N" []
  | v :: vs => .record "#C" [("#h", v), ("#n", chainV vs)]

def chainTy : List Ty → Ty
  | [] => .record "#N" []
  | t :: ts => .record "#C" [("#h", t), ("#n", chainTy ts)]

/-- The `i`-th element of a chain (from 0). -/
def nextN : Nat → Expr → Expr
  | 0, b => b
  | i + 1, b => .field (nextN i b) "#n"

def access (i : Nat) (b : Expr) : Expr := .field (nextN i b) "#h"

/-- A function whose `mutable` parameters carry handles (#811): its loans are kept loans in the
rewrite (the callee releases the lent handles on a panic, `unwindMut`, so a loan of a handle has no
by-value form), and its plain copy keeps those parameters `mutable`. -/
def keeps (fn : Fn) : Bool := fn.params.any (fun q => q.isMutable && q.ty.hasHandle)

/-- The names of the functions whose loans the rewrite keeps: a name whose function (the first
declared, as `findFn` finds it) keeps. -/
def keepNames (p : Program) : List String :=
  (p.fns.filter fun fn => (p.fns.find? (·.name == fn.name)).any keeps).map (·.name)

/-- The `mutable` parameters the loan copy returns: none for a function whose loans are kept (its
loan copy is never called). -/
def muts (fn : Fn) : List Param := if keeps fn then [] else fn.params.filter (·.isMutable)

/-- The loan copy's result: the original result and the finals. -/
def recE (v : Expr) (ps : List Param) : Expr :=
  .record "#L" [("#v", v), ("#f", chainE (ps.map fun q => .var q.name))]

def recV (v : Val) (fins : List Val) : Val := .record "#L" [("#v", v), ("#f", chainV fins)]

def recTy (fn : Fn) : Ty := .record "#L" [("#v", fn.result.getD .boolean), ("#f", chainTy ((muts fn).map (·.ty)))]

def valueArgs : List Arg → List Expr
  | [] => []
  | .value e :: as => e :: valueArgs as
  | .loan _ :: as => valueArgs as

def loansOf : List Arg → List String
  | [] => []
  | .value _ :: as => loansOf as
  | .loan x :: as => x :: loansOf as

/-- The loan copy's arguments: the `i`-th value argument from the chain `#a`, a
loaned variable read directly. -/
def convArgs : Nat → List Arg → List Expr
  | _, [] => []
  | i, .value _ :: as => access i (.var "#a") :: convArgs (i + 1) as
  | i, .loan x :: as => .var x :: convArgs i as

/-- Rebind the `j`-th loaned variable to the `j`-th final. -/
def rebinds : Nat → List String → List Stmt
  | _, [] => []
  | j, x :: xs => .assign x (access j (.field (.var "#t") "#f")) :: rebinds (j + 1) xs

/-- The rewrite of `call f(args)`. -/
def loanStmt (f : String) (args : List Arg) : Stmt :=
  .case (.inject "#r" (chainE (valueArgs args)))
    [(.tag "#r" "#a",
      [.case (.inject "#r" (.call (lname f) (convArgs 0 args)))
        [(.tag "#r" "#t", rebinds 0 (loansOf args))]])]

/-! ## Statements and functions -/

mutual
/-- Rewrite a statement; `L = some ps` inside the loan copy of a function whose
`mutable` parameters are `ps` (its `return`s return the record). A loan of a function named in
`K` (`keepNames`) stays a loan. -/
def rwS (K : List String) (L : Option (List Param)) : Stmt → Stmt
  | .loanCall f args => if f ∈ K then .loanCall f args else loanStmt f args
  | .cond c t e => .cond c (rwB K L t) (rwB K L e)
  | .case s arms => .case s (rwArms K L arms)
  | .while c invs b => .while c invs (rwB K L b)
  | .ret e => match L with
    | none => .ret e
    | some ps => .ret (recE e ps)
  | .try b hs => .try (rwB K L b) (rwHs K L hs)
  | .with h t e b => .with h t e (rwB K L b)
  | .decl x t e => .decl x t e
  | .assign x e => .assign x e
  | .exit => .exit
  | .next => .next
  | .panic e r site => .panic e r site
  | .raise g => .raise g
  | .move d s => .move d s
  | .release h => .release h
  | .mapRelease m k => .mapRelease m k
  | .mapClear m => .mapClear m
  | .mapPut m k x => .mapPut m k x
  | .mapMerge a b f => .mapMerge a b f
  | .withMatch src x t error f => .withMatch src x (rwB K L t) error (rwB K L f)
  | .mapTake x m k b => .mapTake x m k (rwB K L b)
  -- proof-mode statements (finding #910), which `Check` rejects, are kept
  | .opaque es as w => .opaque es as w
  | .opaqueBlock b => .opaqueBlock (rwB K L b)

def rwB (K : List String) (L : Option (List Param)) : List Stmt → List Stmt
  | [] => []
  | s :: ss => rwS K L s :: rwB K L ss

def rwArms (K : List String) (L : Option (List Param)) : List (Pat × List Stmt) → List (Pat × List Stmt)
  | [] => []
  | (p, b) :: as => (p, rwB K L b) :: rwArms K L as

def rwHs (K : List String) (L : Option (List Param)) : List (Catch × String × List Stmt) → List (Catch × String × List Stmt)
  | [] => []
  | (c, x, b) :: hs => (c, x, rwB K L b) :: rwHs K L hs
end

mutual
/-- `ensure` of the loan copy: `result` is the record, the original result its `#v`. -/
def substR : Expr → Expr
  | .var x => if x = "result" then .field (.var "result") "#v" else .var x
  | .val v => .val v
  | .prim op args => .prim op (substRs args)
  | .record n fs => .record n (substRf fs)
  | .field e f => .field (substR e) f
  | .inject t e => .inject t (substR e)
  | .call f args => .call f (substRs args)
  | .callValue fe args i c => .callValue (substR fe) (substRs args) i c
  | .gateway g args => .gateway g (substRs args)
  | .opaque ty args w t o c sc i cv => .opaque ty (substRs args) w t o c sc i cv

def substRs : List Expr → List Expr
  | [] => []
  | e :: es => substR e :: substRs es

def substRf : List (String × Expr) → List (String × Expr)
  | [] => []
  | (f, e) :: fs => (f, substR e) :: substRf fs
end

def plainParams (ps : List Param) : List Param := ps.map fun q => { q with isMutable := false }

/-- The plain copy: a function whose loans are kept (`keeps`) keeps its parameters. -/
def plainFn (K : List String) (fn : Fn) : Fn :=
  { fn with params := if keeps fn then fn.params else plainParams fn.params, body := rwB K none fn.body }

/-- The loan copy. -/
def loanFn (K : List String) (fn : Fn) : Fn where
  name := lname fn.name
  params := plainParams fn.params
  result := some (recTy fn)
  require := fn.require
  ensure := fn.ensure.map substR
  body := rwB K (some (muts fn)) fn.body ++ [.ret (recE (.val (.bool true)) (muts fn))]

/-- **The rewritten program**: no loan or `mutable` beyond the kept ones (`keepNames`). It keeps the original's effect table
(`Program.fxTable`), which a call through a function value consults (`Eval.checkFx`). -/
def deloan (p : Program) : Program :=
  { p with fns := p.fns.map (plainFn (keepNames p)) ++ p.fns.map (loanFn (keepNames p)), fx := some p.fxTable }

/-- The rewrite's effect table is the original's. -/
theorem deloan_fxTable (p : Program) : (deloan p).fxTable = p.fxTable := by
  -- by rewriting: a kernel `rfl` here compares `summaries (deloan p)` with `summaries p`
  have h : (deloan p).fx = some p.fxTable := rfl
  rw [Program.fxTable.eq_1 (deloan p), h, Option.getD_some]


/-! ## The premises -/

/-- A name the program may use: none of the rewrite's (`#…`), no `'` (so `p'old`
is never a program name), and not `result`. -/
def NameOK (x : String) : Prop := '#' ∉ x.toList ∧ '\'' ∉ x.toList ∧ x ≠ "result"

/-- Every variable lent anywhere in the program by a loan the rewrite turns into a copy-back: a
loan of a function whose loans are kept (`keepNames`) lends nothing here. -/
def loanedNames (p : Program) : List String := p.fns.flatMap fun fn =>
  (flattenBlock fn.body).flatMap fun
    | .loanCall f args => if f ∈ keepNames p then [] else loansOf args
    | _ => []

/-- A type a lent variable may have: no handle and no position, so rebinding it is
the copy-back exactly (`assign` checks both, the copy-back neither), and it is never
released or moved (`release` and a `with` initialiser consume only a `Releasable`
value). `Check` lends only such types (`checkLoanCall`, `paramRole`). -/
def LoanTy (t : Ty) : Prop := t.hasPosition = false ∧ t.hasHandle = false

mutual
/-- A type no value of which holds a handle anywhere: no handle type inside it. T5 is untyped, so
a value it knows only by its declared type (`HasTy`) is handle-free when the type is inert. A
function type is inert: `conform` binds a closure only when its environment holds no handle
(R-15-WITH-3: a capture owns no `Releasable` value), and `HasTy` records it. An iterator type is
inert when its element type is: `HasTy` gives an iterator a source of its element type. -/
def _root_.Core.Ty.inert : Ty → Bool
  | .handle _ => false
  | .iter t => t.inert
  | .record _ fts => fieldsInert fts
  | .union _ mems => fieldsInert mems
  -- a member of a recursive group (#897): read over the group's definitions
  | .named _ g => fieldsInert g
  | .opt t | .list t | .set t => t.inert
  | .map k v => k.inert && v.inert
  | _ => true

def fieldsInert : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => t.inert && fieldsInert fs
end


/-! ### `inert` and `relFree` of a recursive group's closed definitions (#897)

Read over the group's definitions like the other type predicates (`Ty.hasPosition_closeRefs`):
closing a definition with a group the predicate holds of keeps its value. -/

mutual
theorem _root_.Core.Ty.inert_closeRefs {g : List (String × Ty)} (hg : fieldsInert g = true) :
    ∀ t : Ty, (t.closeRefs g).inert = t.inert
  | .named _ [] => by simp [Ty.closeRefs, Ty.inert, fieldsInert, hg]
  | .record _ fs | .union _ fs => by
      simp only [Ty.closeRefs, Ty.inert]; exact fieldsInert_closeFields hg fs
  | .opt t | .list t | .set t | .iter t => by
      simp only [Ty.closeRefs, Ty.inert]; exact Ty.inert_closeRefs hg t
  | .map k v => by
      simp only [Ty.closeRefs, Ty.inert, Ty.inert_closeRefs hg k, Ty.inert_closeRefs hg v]
  | .fn .. => by simp [Ty.closeRefs, Ty.inert]
  | .named _ (_ :: _) | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .handle _ | .position _ | .opaque .. | .enumSub .. => by simp [Ty.closeRefs]
theorem fieldsInert_closeFields {g : List (String × Ty)} (hg : fieldsInert g = true) :
    ∀ fs : List (String × Ty), fieldsInert (Ty.closeFields g fs) = fieldsInert fs
  | [] => by simp [Ty.closeFields]
  | (_, t) :: fs => by
      simp only [Ty.closeFields, fieldsInert, Ty.inert_closeRefs hg t, fieldsInert_closeFields hg fs]
end


theorem fieldsInert_lookup_true {n : String} {d : Ty} : ∀ {g : List (String × Ty)},
    fieldsInert g = true → g.lookup n = some d → d.inert = true
  | [], _, h => by simp at h
  | (m, t) :: g, hp, h => by
      simp only [fieldsInert, Bool.and_eq_true] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsInert_lookup_true hp.2 h

/-- What `Pat` binds. -/
def Pat.binder : Pat → Option String
  | .tag _ x | .some x => some x
  | .none | .lit .. | .other => none

/-- One statement of function `fn` in program `p`. -/
def OkS (p : Program) (fn : Fn) : Stmt → Prop
  | .decl x t _ => NameOK x ∧ x ∉ fn.params.map (·.name) ∧ (x ∈ loanedNames p → LoanTy t)
  | .with h _ _ _ => NameOK h ∧ h ∉ fn.params.map (·.name) ∧ h ∉ loanedNames p ∧
      (∀ q ∈ muts fn, q.ty.inert = true) ∧ (∀ q ∈ muts fn, q.ty.relFree p = true)
  | .move d src => NameOK d ∧ d ∉ fn.params.map (·.name) ∧ d ∉ loanedNames p ∧ src ∉ fn.params.map (·.name)
  | .case _ arms => ∀ a ∈ arms, ∀ x, Pat.binder a.1 = some x → NameOK x ∧ x ∉ fn.params.map (·.name)
  | .try _ hs => ∀ h ∈ hs, NameOK h.2.1 ∧ h.2.1 ∉ fn.params.map (·.name)
  -- `with x: @V = take(mutable m, k)` binds `x` as a `with` does
  | .withMatch src x _ error _ => NameOK x ∧ x ∉ fn.params.map (·.name) ∧ x ∉ loanedNames p ∧
      (∀ q ∈ muts fn, q.ty.inert = true) ∧ (∀ q ∈ muts fn, q.ty.relFree p = true) ∧
      src ∉ fn.params.map (·.name) ∧ src ∉ loanedNames p ∧
      (∀ name, error = some name → NameOK name ∧ name ∉ fn.params.map (·.name))
  | .mapTake x _ _ _ => NameOK x ∧ x ∉ fn.params.map (·.name) ∧ x ∉ loanedNames p ∧
      (∀ q ∈ muts fn, q.ty.inert = true) ∧ (∀ q ∈ muts fn, q.ty.relFree p = true)
  -- the map put step: the map owner is not lent by a copied-back loan, and is no parameter or a
  -- parameter of a function whose loans are kept (#811: the rewrite then asks no type of its new
  -- value), and the moved owner is not a parameter
  | .mapPut m _ x => m ∉ loanedNames p ∧ (m ∉ fn.params.map (·.name) ∨ keeps fn = true) ∧
      x ∉ fn.params.map (·.name)
  -- a kept loan (#811) lends no parameter the loan copy returns
  | .loanCall f args => f ∈ keepNames p → ∀ x ∈ loansOf args, x ∉ (muts fn).map (·.name)
  -- the map merge step: as for the map put step, neither map owner is lent nor a parameter (the
  -- rewrite then asks no type of their new values)
  | .mapMerge a b _ => a ∉ loanedNames p ∧ a ∉ fn.params.map (·.name) ∧ b ∉ loanedNames p ∧
      b ∉ fn.params.map (·.name)
  | _ => True

/-- A release function (`Fn.releases`): the record type it releases is not one of the rewrite's
(`#…`), and its parameters are neither lent anywhere nor `mutable` (they are bound to the record's
fields with no `conform`, so `Inv` does not type them). `Check` gives the second part for
`mutable` (D6); a translated program declares no release function. -/
def RelFnClean (p : Program) (fn : Fn) : Prop :=
  ∀ r, fn.releases = some r → '#' ∉ r.toList ∧ ∀ q ∈ fn.params, q.name ∉ loanedNames p ∧ q.isMutable = false

/-- One function: its name is not the rewrite's; its parameters have distinct program
names, a lent one a `LoanTy` type, a `mutable` one a `LoanTy` type or, in a function whose loans
are kept (`keeps`, #811), a name no copied-back loan lends (its value is the same in both runs, so
both release the same units when the call panics). -/
def OkFn (p : Program) (fn : Fn) : Prop :=
  '#' ∉ fn.name.toList ∧
  (∀ q ∈ fn.params, NameOK q.name ∧ (q.name ∈ loanedNames p → LoanTy q.ty) ∧
    (q.isMutable → LoanTy q.ty ∨ (keeps fn = true ∧ q.name ∉ loanedNames p))) ∧
  (fn.params.map (·.name)).Nodup ∧
  (∀ s ∈ flattenBlock fn.body, OkS p fn s) ∧ RelFnClean p fn

/-- **The premises of T5**, all syntactic. -/
def Clean (p : Program) : Prop := ∀ fn ∈ p.fns, OkFn p fn

/-! ## How big a step the rewrite takes

The rewritten program needs more fuel: a call's chains are as long as its
argument list. `width p` bounds every argument list and parameter list. -/

mutual
def stmtWidth : Stmt → Nat
  | .loanCall _ args => args.length
  | .cond _ t e => max (blockWidth t) (blockWidth e)
  | .case _ arms => armsWidth arms
  | .while _ _ b => blockWidth b
  | .try b hs => max (blockWidth b) (hsWidth hs)
  | .with _ _ _ b => blockWidth b
  | .withMatch _ _ t _ f => max (blockWidth t) (blockWidth f)
  | .mapTake _ _ _ b => blockWidth b
  | _ => 0

def blockWidth : List Stmt → Nat
  | [] => 0
  | s :: ss => max (stmtWidth s) (blockWidth ss)

def armsWidth : List (Pat × List Stmt) → Nat
  | [] => 0
  | (_, b) :: as => max (blockWidth b) (armsWidth as)

def hsWidth : List (Catch × String × List Stmt) → Nat
  | [] => 0
  | (_, _, b) :: hs => max (blockWidth b) (hsWidth hs)
end

def width (p : Program) : Nat :=
  p.fns.foldr (fun fn w => max w (max fn.params.length (blockWidth fn.body))) 0

/-- The fuel constant: the rewritten program runs in `φ p n` fuel where the original
runs in `n`. -/
def fuelC (p : Program) : Nat := 4 * width p + 16

def φ (p : Program) (n : Nat) : Nat := fuelC p * (n + 1)

end Deloan
end Core
