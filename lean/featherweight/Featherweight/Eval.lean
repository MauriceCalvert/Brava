/-
Featherweight Brava — evaluation (rationale 27 §5).

An executable reference interpreter over `Core`. It is written as a
definitional interpreter: one function per kind of construct, each case
reading like the rule in rationale 27 §5 and citing the spec rule it
follows.

Three things are explicit so that the theorems can be tested on runs:

* `Signal.stuck` is an undefined state — a type error at run time, a read
  of a dead binding, a double release. T1 says an accepted program never
  reaches one.
* The owner table (`St.live`, `St.released`) records every handle, so T2
  (exactly-once release) is a check on the final state.
* Gateway results come from an `Oracle`; T3 (determinism) is relative to it.

`fuel` bounds the run, because the core does not claim termination
(§8). Running out of fuel is reported as `outOfFuel`, never as a Brava
outcome. Fuel bounds the interpreter's nesting, not the program: the program's
own limit is the stack headroom `St.stack`, an input of `run` like the oracle.
A call with no headroom left raises `StackExhausted` (R-15-CAT-8), a catchable
resource panic, so an unbounded recursion ends as compiled code ends.
-/
import Featherweight.Fx
import Featherweight.Text

namespace Core

/-! ## Machine state -/

/-- What one oracle step yields. A gateway step (§7) yields a value of the declared type, a fresh
handle registered in the owner table, or the end of the program. A release step (`releaseId`) is
the call of the released value's `release` operation, whose body the core does not model
(rationale 27 §8): it returns (`value`, or any answer but the two below), ends the program
(`foreignFault`, a fault in foreign code it called), or panics with a catalogue group (`raise`,
R-15-WITH-13, R-15-WITH-14). A gateway never answers `raise` (§7): `gatewayStep` is stuck if one
does, which the trust premise excludes. -/
inductive GwResult where
  | value (v : Val)
  | newHandle
  | foreignFault
  | raise (g : Catalogue)
  deriving Repr, Inhabited

/-- The gateway oracle: gateway name, arguments, and the index of this gateway
call in the run. T3 is relative to the oracle. -/
abbrev Oracle := String → List Val → Nat → GwResult

/-- What a run is evaluated against: the program and its oracle. -/
structure Ctx where
  prog : Program
  oracle : Oracle

/-- A local binding. `ty = none` marks a read-only binder (a `case` or `when`
binder, a parameter's entry value `p'old`, `result` in `ensure`).
`val = none` marks a dead binding: moved, released, or loaned across a
panic (R-00-MUTABLE-20). -/
structure Binding where
  ty : Option Ty
  val : Option Val
  deriving Repr, Inhabited

structure St where
  /-- The current frame's bindings, innermost first. -/
  env : List (String × Binding) := []
  /-- The owner table: handles created and not yet released. -/
  live : List HandleId := []
  /-- Handles released, in release order (newest first). -/
  released : List HandleId := []
  nextHandle : HandleId := 0
  /-- Number of gateway calls so far (the oracle's third argument). -/
  gwCalls : Nat := 0
  /-- The gateway calls made so far, newest first: name, arguments, call number (for T3). -/
  gwLog : List (String × List Val × Nat) := []
  /-- Stack headroom: how many more calls may be active at once. A call with no
  headroom left raises `StackExhausted` in the caller (R-15-CAT-8). `run` takes
  the initial headroom as an input, and the theorems hold for every value of it:
  R-15-CAT-4 lets `StackExhausted` occur at any call, and the headroom is the
  model of that freedom, as the oracle is of a gateway's. -/
  stack : Nat := 0
  deriving Repr, Inhabited

/-- Abrupt completion. `panic`, `ret`, `exit` and `next` are Brava control
flow; `fatal` is `ForeignFault` (R-15-CAT-7: no unwinding, no release);
`stuck` and `fuel` are the interpreter's own. -/
inductive Signal where
  | panic (p : Panic)
  | ret (v : Val)
  | exit
  | next
  | fatal
  | stuck (msg : String)
  | fuel
  deriving Repr, Inhabited

/-- The machine monad. The state survives a signal, so unwinding can still
release handles (`ExceptT` over `StateM`, not the other way round). -/
abbrev M := ExceptT Signal (StateM St)

def stuck (msg : String) : M α := throw (.stuck msg)


/-- A payload fits the record type a `panic` names (`Stmt.panic`): a record of that name. -/
def payloadOk : Option String → Val → Bool
  | none, _ => true
  | some r, .record n _ => n == r
  | some _, _ => false

/-- What a `panic` with payload `v` signals: the payload, when it fits the named record type;
else a stuck state, which T1 proves unreachable (`Check` names a record type only for a
payload of that static type). -/
def payloadSig (r : Option String) (v : Val) : Signal :=
  if r == some endedNm then .panic (.runtime .allocationFailure)
  else if payloadOk r v then .panic (.user v) else .stuck "a panic payload is not of the record type it names"

theorem payloadSig_cases (r : Option String) (v : Val) :
    payloadSig r v = .panic (.user v) ∨ (∃ m, payloadSig r v = .stuck m) ∨
      (r = some endedNm ∧ payloadSig r v = .panic (.runtime .allocationFailure)) := by
  unfold payloadSig; split
  · rename_i h; exact .inr (.inr ⟨by simpa using h, rfl⟩)
  · split
    · exact .inl rfl
    · exact .inr (.inl ⟨_, rfl⟩)

/-- The saved word is nonzero for a non-null pointer or a nonzero scalar.
The native backend reserves a payload address for a wide scalar. -/
def Val.savedPayloadPresent (v : Val) (boxed : Bool) : Bool :=
  boxed || match v with
  | .int n => n != 0
  | .dec n _ => n != 0
  | .flt _ bits => bits != 0
  | .bool b => b
  | .lit _ ordinal => ordinal != 0
  | .none => false
  | _ => true

def payloadAt (r : Option String) (site : Option PanicSite) (v : Val) : Signal :=
  match payloadSig r v with
  | .panic p => .panic (p.atSite site (v.savedPayloadPresent (site.any (·.boxed))))
  | e => e

def raise (g : Catalogue) : M α := throw (.panic (.runtime g))

/-- Run `x` and return its completion without propagating it. -/
def attempt (x : M α) : M (Except Signal α) := ExceptT.lift x.run

def liftExcept : Except Signal α → M α
  | .ok a => pure a
  | .error e => throw e

/-! ## Bindings -/

def lookup (x : String) : M Binding := do
  match (← get).env.lookup x with
  | some b => pure b
  | none => stuck s!"unbound name {x}"

def readVar (x : String) : M Val := do
  match (← lookup x).val with
  | some v => pure v
  | none => stuck s!"read of dead binding {x} (moved, released or loaned across a panic)"

def updateEnv (x : String) (f : Binding → Binding) :
    List (String × Binding) → List (String × Binding)
  | [] => []
  | (y, b) :: rest => if y == x then (y, f b) :: rest else (y, b) :: updateEnv x f rest

def setVal (x : String) (v : Option Val) : M Unit :=
  modify fun s => { s with env := updateEnv x (fun b => { b with val := v }) s.env }

/-- Declare a binding. No name is declared twice in one frame (no shadowing,
R-11-SHADOW-1). -/
def declare (x : String) (ty : Option Ty) (v : Val) : M Unit := do
  if ((← get).env.lookup x).isSome then
    stuck s!"{x} declared twice (R-11-SHADOW-1)"
  modify fun s => { s with env := (x, ⟨ty, some v⟩) :: s.env }

/-- Run a block in its own scope: bindings it declares are dropped on every
exit, normal or abrupt; changes to outer bindings persist. -/
def withScope (x : M α) : M α := do
  let depth := (← get).env.length
  let r ← attempt x
  modify fun s => { s with env := s.env.drop (s.env.length - depth) }
  liftExcept r

/-! ## The owner table -/

mutual
/-- Every handle a value contains, anywhere inside it. -/
def Val.handles : Val → List HandleId
  | .handle h => [h]
  | .record _ fvs => Val.handlesFields fvs
  | .tagged _ p | .some p | .closure _ p | .iter p _ => p.handles
  | .list vs | .set vs => Val.handlesList vs
  | .map es => Val.handlesPairs es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => []

def Val.handlesFields : List (String × Val) → List HandleId
  | [] => []
  | (_, v) :: fs => v.handles ++ Val.handlesFields fs

def Val.handlesList : List Val → List HandleId
  | [] => []
  | v :: vs => v.handles ++ Val.handlesList vs

def Val.handlesPairs : List (Val × Val) → List HandleId
  | [] => []
  | (k, v) :: es => k.handles ++ v.handles ++ Val.handlesPairs es
end

/-- A present owning optional is constructed only from a direct owner in
    a `with` initializer. Ordinary value promotion keeps its existing shape. -/
def withSomeOwner : Ty → Expr → Option (String × Ty)
  | .opt payload, .prim .some [.var src] =>
      if payload.hasHandle then some (src, payload) else none
  | _, _ => none

mutual
/-- R-15-WITH-3, R-15-WITH-4: the variables in transit position of a `with` initialiser that builds a
composite: the whole initialiser, a field of a record construction (a translated `Releasable`
class constructor), a union payload, or an operand of `append` (adding an element to a
`Releasable` collection).
An owner named there is moved into the new owner. -/
def Expr.transit : Expr → List String
  | .var x => [x]
  | .record _ fs => transitFields fs
  | .inject _ p => p.transit
  | .prim .append args => transitArgs args
  | _ => []

def transitArgs : List Expr → List String
  | [] => []
  | a :: as => a.transit ++ transitArgs as

def transitFields : List (String × Expr) → List String
  | [] => []
  | (_, e) :: fs => e.transit ++ transitFields fs
end

def withTransit (t : Ty) (e : Expr) : List String :=
  match withSomeOwner t e with
  | some (src, _) => [src]
  | none => e.transit

/-- A binding named in transit position moves if it holds a `Releasable` value (its declared
type carries a handle): it is dead from here (R-15-WITH-4). Other bindings named there are
copied, as any value is. -/
def moveOne (x : String) : M Unit := do
  if (← lookup x).ty.any Ty.hasHandle then setVal x none

def moveAll : List String → M Unit
  | [] => pure ()
  | x :: xs => do moveOne x; moveAll xs


/-- The two forms of a fallible owner, with their payload types. Result members are the
universe's single-field variants, so projection preserves the entire payload. -/
def fallibleOwner (t : Ty) : Option (Ty × Option Ty) :=
  match t with
  | .opt a => some (a, none)
  | .union _ [("Ok", .record "Ok" [("value", a)]),
      ("Err", .record "Err" [("error", e)])] => some (a, some e)
  | _ => none

/-- Split a fallible owner without retaining a copy of its payload. The caller owns the
wrapper until the split succeeds. -/
def splitOwner (t : Ty) (v : Val) : Option ((Ty × Val) ⊕ Option Val) := do
  let (a, e) ← fallibleOwner t
  match e, v with
  | none, .some w => some (.inl (a, w))
  | none, .none => some (.inr none)
  | some _, .tagged "Ok" (.record "Ok" [("value", w)]) => some (.inl (a, w))
  | some _, .tagged "Err" (.record "Err" [("error", w)]) => some (.inr (some w))
  | _, _ => none

theorem fallibleOwner_shape {t a : Ty} {e : Option Ty} (h : fallibleOwner t = some (a, e)) :
    (t = .opt a ∧ e = none) ∨
    ∃ nm et, t = .union nm [("Ok", .record "Ok" [("value", a)]),
      ("Err", .record "Err" [("error", et)])] ∧ e = some et := by
  unfold fallibleOwner at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · cases h; exact .inr ⟨_, _, rfl, rfl⟩
  · cases h

theorem splitOwner_handles {t : Ty} {v : Val} {arm : (Ty × Val) ⊕ Option Val}
    (h : splitOwner t v = some arm) :
    v.handles = match arm with
      | .inl (_, w) => w.handles
      | .inr e => (e.map Val.handles).getD [] := by
  unfold splitOwner at h
  cases hf : fallibleOwner t with
  | none => simp [hf] at h
  | some pair =>
      obtain ⟨a, e⟩ := pair
      simp only [hf, bind, Option.bind] at h
      split at h <;> cases h <;> simp [Val.handles, Val.handlesFields]

def newHandle : M Val := do
  let s ← get
  set { s with live := s.nextHandle :: s.live, nextHandle := s.nextHandle + 1 }
  pure (.handle s.nextHandle)

/-- The state after releasing the live handle `h`: it leaves the owner table, joins the released
handles, and the release step is logged as an oracle call. -/
def St.releasing (s : St) (h : HandleId) : St :=
  { s with live := s.live.erase h, released := h :: s.released,
           gwCalls := s.gwCalls + 1, gwLog := (releaseGw, [.handle h], s.gwCalls) :: s.gwLog }

/-- Release a handle: it must be live (no double release, no release after release — T2). The
handle leaves the owner table whatever the release does next. Releasing runs the value's `release`
operation (R-15-WITH-1): one step answered by the oracle like a gateway call, and logged with
them (T3). It returns (`none`), panics (`some p`, R-15-WITH-13, R-15-WITH-14) or faults
(R-15-CAT-7). -/
def releaseId (cx : Ctx) (h : HandleId) : M (Option Panic) := do
  let s ← get
  unless s.live.contains h do
    stuck s!"release of handle {h}, which is not live"
  set (s.releasing h)
  match cx.oracle releaseGw [.handle h] s.gwCalls with
  | .raise g => pure (some (.runtime g))
  | .foreignFault => throw .fatal
  | _ => pure none

/-- One release step as a run: stuck on a handle that is not live; otherwise the handle is
released and the step logged (`St.releasing`), whatever the oracle answers. -/
theorem releaseId_run (cx : Ctx) (h : HandleId) (s : St) : (ExceptT.run (releaseId cx h)).run s =
    if s.live.contains h then
      match cx.oracle releaseGw [.handle h] s.gwCalls with
      | .raise g => (.ok (some (.runtime g)), s.releasing h)
      | .foreignFault => (.error .fatal, s.releasing h)
      | _ => (.ok none, s.releasing h)
    else (.error (.stuck s!"release of handle {h}, which is not live"), s) := by
  rw [releaseId, show ∀ {β} (f : St → M β), (ExceptT.run ((get : M St) >>= f)).run s =
    (ExceptT.run (f s)).run s from fun _ => rfl]
  cases hc : s.live.contains h <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rfl
  · cases cx.oracle releaseGw [.handle h] s.gwCalls <;> rfl

/-- The groups a release step may raise: it is a call (`StackExhausted`, R-15-CAT-8) that may
allocate (`AllocationFailure`), the two groups that occur spontaneously (R-15-CAT-4). Both are
resource panics. -/
def ReleaseRaise (g : Catalogue) : Prop := g = .stackExhausted ∨ g = .allocationFailure

theorem ReleaseRaise.cls {g : Catalogue} (h : ReleaseRaise g) : g.cls = .resource := by
  rcases h with rfl | rfl <;> rfl

/-- What a release step answers: a return, or a panic of the group the oracle chose. -/
def ReleaseAns (cx : Ctx) (s : St) (h : HandleId) (q : Option Panic) : Prop :=
  q = none ∨ ∃ g, cx.oracle releaseGw [.handle h] s.gwCalls = .raise g ∧ q = some (.runtime g)

/-- Release units while the panic `p` unwinds (R-15-WITH-14): every one is still released, in
order, by the release step `step`, and the panics their releases raise are suppressed by `p`,
which propagates. -/
def releaseUnwind (step : α → M (Option Panic)) (p : Panic) : List α → M Panic
  | [] => pure p
  | i :: is => do
      match ← step i with
      | some q => releaseUnwind step (p.suppress q) is
      | none => releaseUnwind step p is

/-- Release units in order with the release step `step` (a `Releasable` value's `release`: each
member exactly once, R-15-WITH-8; a collection's elements in element order, R-15-WITH-12), with no
panic in flight. The first release that panics begins a panic (R-15-WITH-13); the remaining handles are
released during its unwind (`releaseUnwind`: R-15-WITH-14, and R-15-WITH-20 for a consumed value),
and that panic is the result. -/
def releaseAll (step : α → M (Option Panic)) : List α → M (Option Panic)
  | [] => pure none
  | i :: is => do
      match ← step i with
      | some q => some <$> releaseUnwind step q is
      | none => releaseAll step is

/-! ## Release units (LEAN-RELEASE-BODY, README, "Release functions" D2, D3)

A release (`with` exit, `release` statement) releases units in order: a handle
by one oracle step, a record whose type declares a `release` function (`Fn.releases`,
R-15-WITH-7) by one call of it. -/

/-- The declared `release` function of the record type `r`, if any. -/
def Program.releaseFn (p : Program) (r : String) : Option Fn := p.fns.find? (·.releases == some r)

/-- One release: a handle's oracle step, or a call of a record's declared `release` function
with the record's field values. -/
inductive RelUnit where
  | handle (h : HandleId)
  | call (fn : Fn) (args : List Val)
  deriving Repr, Inhabited

/-- The field values of a record, in field order. -/
def fieldVals : List (String × Val) → List Val
  | [] => []
  | (_, v) :: fs => v :: fieldVals fs

mutual
/-- The units that release a value, in field and element order (R-15-WITH-8, R-15-WITH-12): a
handle is one unit; a record whose type declares a `release` function is one call of it; any other
value is released component by component (the release the compiler derives for a collection,
R-15-WITH-10, and for a record with no `release` of its own). -/
def Val.relUnits (p : Program) : Val → List RelUnit
  | .handle h => [.handle h]
  | .record r fvs => match p.releaseFn r with
      | Option.some fn => [.call fn (fieldVals fvs)]
      | Option.none => Val.relUnitsFields p fvs
  | .tagged _ v | .some v | .closure _ v | .iter v _ => Val.relUnits p v
  | .list vs | .set vs => Val.relUnitsList p vs
  | .map es => Val.relUnitsPairs p es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => []

def Val.relUnitsFields (p : Program) : List (String × Val) → List RelUnit
  | [] => []
  | (_, v) :: fs => Val.relUnits p v ++ Val.relUnitsFields p fs

def Val.relUnitsList (p : Program) : List Val → List RelUnit
  | [] => []
  | v :: vs => Val.relUnits p v ++ Val.relUnitsList p vs

def Val.relUnitsPairs (p : Program) : List (Val × Val) → List RelUnit
  | [] => []
  | (k, v) :: es => Val.relUnits p k ++ Val.relUnits p v ++ Val.relUnitsPairs p es
end

/-- The release step, given how a call unit runs (`callRelease` at the current fuel). -/
def relStepOf (cx : Ctx) (call : Fn → List Val → M (Option Panic)) : RelUnit → M (Option Panic)
  | .handle h => releaseId cx h
  | .call fn vs => call fn vs

/-- Bind a release function's parameters to the record's fields (plan D3): no `p'old` (a release
function has no `ensure`), no `conform` (the fields were bound at the field types, which are the
parameter types). -/
def bindRelease (fn : Fn) (vs : List Val) : M Unit := do
  for (p, v) in fn.params.zip vs do declare p.name (some p.ty) v

/-- The units of the consumed parameters (those whose type carries a handle) still live. -/
def liveOwnedUnits (prog : Program) : List Param → M (List RelUnit)
  | [] => pure []
  | q :: qs => do
      let b ← lookup q.name
      let us := if q.ty.hasHandle then ((b.val.map (Val.relUnits prog)).getD []) else []
      pure (us ++ (← liveOwnedUnits prog qs))

/-- The release units a panicking call still owns through its `mutable` parameters whose type
carries a handle (#811): a bound parameter's current value (the body's map steps changed it), a
parameter not bound yet (the panic came from binding an earlier one) its argument, so every lent
handle is released exactly once. -/
def lentUnitsOf (prog : Program) (env : List (String × Binding)) : List (Param × Val) → List RelUnit
  | [] => []
  | (q, v) :: qs => (if q.isMutable && q.ty.hasHandle then
      (match env.lookup q.name with
        | some ⟨_, some w⟩ => w.relUnits prog
        | some _ => []
        | none => v.relUnits prog) else []) ++ lentUnitsOf prog env qs

/-- `lentUnitsOf` of the current frame. -/
def lentUnits (prog : Program) (ps : List (Param × Val)) : M (List RelUnit) := do
  pure (lentUnitsOf prog (← get).env ps)

/-- A call's unwind of its `mutable` parameters (#811): when the callee panics, the handles its
`mutable` parameters still own are released during the unwind (R-15-WITH-14), before the caller's
`loanCall` marks the lent variables dead (R-00-MUTABLE-20), so each handle is released exactly once;
on a normal end the final values return to the lender (copy-back) and nothing is released here. A
function with no `mutable` parameter whose type carries a handle has nothing to release: the run is
`x` itself. -/
def unwindMut (cx : Ctx) (call : Fn → List Val → M (Option Panic)) (fn : Fn) (vs : List Val) (x : M α) : M α :=
  if fn.params.any (fun q => q.isMutable && q.ty.hasHandle) then do
    match ← attempt x with
    | .ok r => pure r
    | .error (.panic p) => do
        let us ← lentUnits cx.prog (fn.params.zip vs)
        throw (.panic (← releaseUnwind (relStepOf cx call) p us))
    | .error e => throw e
  else x

/-- A call's stack check of its `mutable` parameters (#811): with no stack headroom left the call
raises `StackExhausted` in the caller before the callee's frame is entered (R-15-CAT-8), and the
handles the function's `mutable` parameters were lent are released during that unwind
(R-15-WITH-14): the argument units (`lentUnitsOf` of an empty frame), so each lent handle is
released exactly once, before the caller's `loanCall` marks the lent variables dead
(R-00-MUTABLE-20). A function with no `mutable` parameter whose type carries a handle checks
nothing here: `frameCall` raises the panic. -/
def stackMut (cx : Ctx) (call : Fn → List Val → M (Option Panic)) (fn : Fn) (vs : List Val) : M Unit :=
  if fn.params.any (fun q => q.isMutable && q.ty.hasHandle) then do
    if (← get).stack = 0 then
      throw (.panic (← releaseUnwind (relStepOf cx call) (.runtime .stackExhausted)
        (lentUnitsOf cx.prog [] (fn.params.zip vs))))
  else pure ()

/-- A handle passed to a gateway is borrowed; it must still be live. -/
def checkLive : Val → M Unit
  | .handle h => do
      unless (← get).live.contains h do stuck s!"use of handle {h} after release"
  | _ => pure ()

/-! ## Binding checks (rationale 27 §5 "Binding and rebinding") -/

/- `normFloat` (finite, not NaN, one zero) and `fltKey` (the IEEE order on
the bits) are defined with the arithmetic, in `Ieee`. -/

theorem sizeOf_fst_lt_of_mem {p : Val × Val} {l : List (Val × Val)} (h : p ∈ l) :
    sizeOf p.1 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; cases p; simp only [Prod.mk.sizeOf_spec] at this ⊢; omega
theorem sizeOf_snd_lt_of_mem {p : Val × Val} {l : List (Val × Val)} (h : p ∈ l) :
    sizeOf p.2 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; cases p; simp only [Prod.mk.sizeOf_spec] at this ⊢; omega

/-- The measure of `conform` decreases (#897: the recursion is on the value). -/
macro "conform_dec" : tactic => `(tactic| (
  (try subst_vars)
  first
  | (apply Prod.Lex.right; simp only [List.length_cons]; omega)
  | (apply Prod.Lex.right; omega)
  | (apply Prod.Lex.left
     try simp only [Val.record.sizeOf_spec, Val.tagged.sizeOf_spec, Val.some.sizeOf_spec,
       Val.list.sizeOf_spec, Val.set.sizeOf_spec, Val.map.sizeOf_spec, Val.iter.sizeOf_spec,
       List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
     first
     | omega
     | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
     | (have := sizeOf_fst_lt_of_mem ‹_ ∈ _›; omega)
     | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega))))

mutual
/-- Check a value against the type it is bound to: ranges are checked
(`RangeOverflow`, R-02-ARITH-4), floats normalised, and the shape must match
(otherwise the state is stuck: a type error at run time). The check reaches
into records, unions, optionals and collections, since every field and
element is itself bound to its declared type. -/
def conform : Ty → Val → M Val
  -- R-02-EXCEPT-1: an excluded value fails like one outside the bounds
  | .range _ lo hi _ ex, .int n =>
      if lo ≤ n ∧ n ≤ hi ∧ inExcept ex n = false then pure (.int n) else raise .rangeOverflow
  | .integral, .int n => pure (.int n)
  | .decimal _ p lo hi _, .dec u q =>
      if p != q then stuck "decimal value with the wrong number of places"
      else if lo ≤ u ∧ u ≤ hi then pure (.dec u q) else raise .rangeOverflow
  -- R-02-FLOAT-INF / R-02-FLOAT-ZERO-1: ±∞ and NaN are outside every
  -- float type, `-0.0` becomes `+0.0`, then the declared range is checked;
  -- the format is the type's (R-02-FLOAT-1), a value of the other one is a
  -- type error (conversion is `T(x)` / `round`, R-02-FLOAT-CONV-2)
  | .float _ d lo hi _, .flt f b =>
      if f != Fmt.ofDigits d then stuck "float value of the other format"
      else match normFloat b with
      | some b' =>
          if fltKey lo ≤ fltKey b' ∧ fltKey b' ≤ fltKey hi then pure (.flt f b')
          else raise .rangeOverflow
      | none => raise .rangeOverflow
  | .boolean, .bool b => pure (.bool b)
  | .enum name lits, .lit e o =>
      if name == e ∧ o < lits.length then pure (.lit e o)
      else stuck s!"literal of {e} bound to {name}"
  | .record name fts, .record m fvs =>
      if name == m then .record name <$> conformFields fts fvs
      else stuck s!"record {m} bound to {name}"
  | .union _ mems, .tagged tag p => .tagged tag <$> conformMember tag p mems
  -- a member of a recursive group (#897): its closed definition, a record or a union, checked
  -- against the value; the recursion is on the value, which is a finite tree
  | .named n g, .record m fvs => match g.lookup n with
      | some (.record name fts) =>
          if name == m then .record name <$> conformFields (Ty.closeFields g fts) fvs
          else stuck s!"record {m} bound to {name}"
      | _ => stuck s!"record {m} bound to the group member {n}"
  | .named n g, .tagged tag p => match g.lookup n with
      | some (.union _ mems) => .tagged tag <$> conformMember tag p (Ty.closeFields g mems)
      | _ => stuck s!"union member {tag} bound to the group member {n}"
  | .opt _, .none => pure .none
  | .opt t, .some v => .some <$> conform t v
  | .list t, .list vs => .list <$> vs.mapM (conform t)
  | .set t, .set vs => .set <$> vs.mapM (conform t)
  | .map k v, .map kvs =>
      .map <$> kvs.mapM (fun kv => do pure ((← conform k kv.1), (← conform v kv.2)))
  | .position _, .int n => pure (.int n)
  -- a function value's environment holds no handle (R-15-WITH-3: a capture owns no `Releasable`
  -- value; `Check`'s `closureFits` gives its environment a handle-free type)
  | .fn .., .closure f env => if env.handles.isEmpty then pure (.closure f env)
      else stuck "a function value whose environment holds a handle"
  -- an iterator holds values of its element type: binding one checks the elements it goes
  -- through, as binding a list checks its elements
  | .iter t, .iter (.list xs) k => (fun ys => .iter (.list ys) k) <$> xs.mapM (conform t)
  | .handle _, v@(.handle _) => pure v
  | t, v => stuck s!"value {repr v} does not have type {repr t}"
termination_by _ v => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)

def conformFields : List (String × Ty) → List (String × Val) → M (List (String × Val))
  | [], [] => pure []
  | (f, t) :: fts, (g, v) :: fvs =>
      if f == g then do pure ((f, ← conform t v) :: (← conformFields fts fvs))
      else stuck s!"field {g} where {f} was expected"
  | _, _ => stuck "record with the wrong fields"
termination_by _ fvs => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)

def conformMember (tag : String) (p : Val) : List (String × Ty) → M Val
  | [] => stuck s!"union has no member {tag}"
  | (m, t) :: ms => if m == tag then conform t p else conformMember tag p ms
termination_by ms => (sizeOf p, ms.length + 1)
decreasing_by all_goals (simp_wf; first | omega | (apply Prod.Lex.right; omega))
end

/-! ### `conform` is stateless (#897)

`conform` neither reads nor changes the state: it is a pure check of a value against a type.
Proven once, by recursion on the value (the recursion `conform` itself makes), so that every
property of computations that follows from statelessness (`Rel.Const.Is`, `StPres`, …) is had
for `conform` without a second recursion. -/

/-- A computation that neither reads nor changes the state: one result `r` from every state. -/
def Stateless (x : M α) : Prop := ∃ r, ∀ s, (ExceptT.run x).run s = (r, s)

namespace Stateless
theorem pure' (a : α) : Stateless (pure a : M α) := ⟨.ok a, fun _ => rfl⟩
theorem throw' (e : Signal) : Stateless (throw e : M α) := ⟨.error e, fun _ => rfl⟩
theorem bind' {x : M α} {f : α → M β} (hx : Stateless x) (hf : ∀ a, Stateless (f a)) :
    Stateless (x >>= f) := by
  obtain ⟨r, hr⟩ := hx
  cases r with
  | ok a =>
      obtain ⟨r', hr'⟩ := hf a
      refine ⟨r', fun s => ?_⟩
      simp only [ExceptT.run_bind, StateT.run_bind]
      rw [hr s]; exact hr' s
  | error e =>
      refine ⟨.error e, fun s => ?_⟩
      simp only [ExceptT.run_bind, StateT.run_bind]
      rw [hr s]; rfl
theorem map' {x : M α} {f : α → β} (hx : Stateless x) : Stateless (f <$> x) := by
  rw [← bind_pure_comp]; exact bind' hx fun _ => pure' _
theorem mapM_mem {f : α → M β} : ∀ (l : List α), (∀ a ∈ l, Stateless (f a)) → Stateless (l.mapM f)
  | [], _ => pure' _
  | a :: l, h => by
      simp only [List.mapM_cons]
      exact bind' (h a (List.mem_cons_self ..)) fun _ =>
        bind' (mapM_mem l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => pure' _
theorem state {x : M α} (h : Stateless x) (s : St) : ((ExceptT.run x).run s).2 = s := by
  obtain ⟨r, hr⟩ := h; rw [hr s]
end Stateless

macro "slp" : tactic => `(tactic| repeat' (first
  | exact Stateless.pure' _
  | exact Stateless.throw' _
  | refine Stateless.bind' ?_ (fun _ => ?_)
  | apply Stateless.map'
  | (refine Stateless.mapM_mem _ ?_; intro _ _)
  | (dsimp only; done)
  | (unfold stuck)
  | (unfold raise)
  | split
  | (dsimp only)))

mutual
theorem conform_sl : (t : Ty) → (v : Val) → Stateless (conform t v)
  | t, v => by
    unfold conform
    split
    all_goals slp
    all_goals first
      | exact conform_sl _ _
      | exact conformFields_sl _ _
      | exact conformMember_sl _ _ _
termination_by t v => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)
theorem conformFields_sl : (fts : List (String × Ty)) → (fvs : List (String × Val)) →
    Stateless (conformFields fts fvs)
  | fts, fvs => by
    unfold conformFields
    split
    all_goals slp
    all_goals first
      | exact conform_sl _ _
      | exact conformFields_sl _ _
termination_by fts fvs => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)
theorem conformMember_sl (tag : String) (p : Val) : (ms : List (String × Ty)) →
    Stateless (conformMember tag p ms)
  | ms => by
    unfold conformMember
    split
    all_goals slp
    all_goals first
      | exact conform_sl _ _
      | exact conformMember_sl _ _ _
termination_by ms => (sizeOf p, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end

/-! ## Primitive operations

Each yields a value or begins a catalogue panic; nothing else can (§5).
Applying one to values of the wrong shape is stuck (a type error). -/

mutual
/-- The order on keys and on the operands of `<` (ruling R5): scalars and strings, and records,
lexicographically over their fields in their stored order. The translation lays out a group
with a derived `Comparable(f1, …, fn)` with `f1, …, fn` first, in that order (R-04-CONTRACT-6),
so for a key type, whose `Comparable` list covers every field (R-06-HASH-6), this order is the
derived one; a derived `<` on any group is a generated function (§4). -/
def cmpVal : Val → Val → Option Ordering
  | .int a, .int b => some (compare a b)
  | .dec a p, .dec b q => if p == q then some (compare a b) else none
  -- the IEEE order, on the bits: two values of one format compare by key
  -- (`-0.0` equals `+0.0`); a NaN is unordered, so `<` and `<=` are false
  | .flt f a, .flt g b =>
      if f != g then none
      else if fnan? a || fnan? b then some .gt
      else some (compare (fltKey a) (fltKey b))
  | .bool a, .bool b => some (compare a.toNat b.toNat)
  | .lit e a, .lit f b => if e == f then some (compare a b) else none
  | .list as, .list bs => cmpList as bs
  | .record n fs, .record m gs => if n == m then cmpFields fs gs else none
  | _, _ => none

/-- Lexicographic order on two lists, element by element, a prefix before its extensions
(R-17-LIST-9; on a string, code-point order, R-03-STRING-3). -/
def cmpList : List Val → List Val → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | a :: as, b :: bs =>
      match cmpVal a b with
      | some .eq => cmpList as bs
      | o => o

/-- Lexicographic order on two field lists with the same names. -/
def cmpFields : List (String × Val) → List (String × Val) → Option Ordering
  | [], [] => some .eq
  | (f, a) :: fs, (g, b) :: gs =>
      if f == g then
        match cmpVal a b with
        | some .eq => cmpFields fs gs
        | o => o
      else none
  | _, _ => none
end

/-- Insert into a strictly ascending list, keeping it so. -/
def insertSorted (v : Val) : List Val → Option (List Val)
  | [] => some [v]
  | w :: ws =>
      match cmpVal v w with
      | some .lt => some (v :: w :: ws)
      | some .eq => some (w :: ws)
      | some .gt => (w :: ·) <$> insertSorted v ws
      | none => none

/-- Insert or replace a map entry, keeping keys strictly ascending. -/
def insertEntry (k v : Val) : List (Val × Val) → Option (List (Val × Val))
  | [] => some [(k, v)]
  | (k', v') :: es =>
      match cmpVal k k' with
      | some .lt => some ((k, v) :: (k', v') :: es)
      | some .eq => some ((k, v) :: es)
      | some .gt => ((k', v') :: ·) <$> insertEntry k v es
      | none => none

/-- Remove the entry at key `k`: the removed value and the remaining entries, or `none` when the
key is absent (or incomparable). -/
def removeEntry (k : Val) : List (Val × Val) → Option (Val × List (Val × Val))
  | [] => none
  | (k', v') :: es =>
      match cmpVal k k' with
      | some .eq => some (v', es)
      | some .gt => (fun (v, r) => (v, (k', v') :: r)) <$> removeEntry k es
      | _ => none

/-- Replace the entry at key `k` by `(k, v)` in place (the key is equal to the entry's, and bound to
the key type as the put's key was); the entries are unchanged when the key is absent. It walks the
entries exactly as `removeEntry` does. -/
def replaceEntry (k v : Val) : List (Val × Val) → List (Val × Val)
  | [] => []
  | (k', v') :: es =>
      match cmpVal k k' with
      | some .eq => (k, v) :: es
      | some .gt => (k', v') :: replaceEntry k v es
      | _ => (k', v') :: es

/-- A literal that is a valid code point: the number of a `CodePoint` value (R-02-CODE-2). -/
def codePointLit : Val → Bool
  | .int n => decide (0 ≤ n ∧ n ≤ 0x10FFFF ∧ ¬(0xD800 ≤ n ∧ n ≤ 0xDFFF))
  | _ => false

/-- An operation that grows a collection or string to length `n` raises
`AllocationFailure` at the insertion site when `n` exceeds `MAX_LENGTH`
(R-07-COLL-6), so no longer value ever exists. -/
def grown (n : Nat) (v : Val) : M Val :=
  if n ≤ MAX_LENGTH then pure v else raise .allocationFailure

/-- A 1-based index into a sequence of length `n` (finding #106). -/
def index1 (i : Int) (n : Nat) : Option Nat :=
  if 1 ≤ i ∧ i ≤ n then some (i.toNat - 1) else none

def orderResult (want : Ordering → Bool) (a b : Val) : M Val :=
  match cmpVal a b with
  | some o => pure (.bool (want o))
  | none => stuck "comparison of values with no order"

/-- Numbers of different kinds, or decimals with different places, or an enumeration literal
and a number or a literal of another enumeration (the ordinal is the number the proof layer
reads, finding #995): comparing them is a type error, as for arithmetic and `<` (`cmpVal`). -/
def numKindsDiffer : Val → Val → Bool
  | .int _, .dec _ _ | .dec _ _, .int _ => true
  | .dec _ p, .dec _ q => p != q
  | .int _, .lit .. | .lit .., .int _ | .dec .., .lit .. | .lit .., .dec .. => true
  | .lit e _, .lit f _ => e != f
  | _, _ => false

/-- The exact rational `n / d`, `0 < d`, rounded to an integer with a named mode
(R-02-CONV-8, R-17-MATH-9). `q = n / d` is the floor (Euclidean division by a
positive divisor) and `r = n % d` the remainder, `0 ≤ r < d`; an exact
quotient is `q` in every mode, otherwise the result is `q` or `q + 1`. -/
def roundQ (m : RoundMode) (n d : Int) : Int :=
  let q := n / d
  let r := n % d
  if r = 0 then q else
  -- `tie`: the result for an exact half, `2 * r = d`
  let half (tie : Int) := if 2 * r < d then q else if d < 2 * r then q + 1 else tie
  match m with
  | .floor => q
  | .ceiling => q + 1
  | .towardZero => if n < 0 then q + 1 else q
  | .awayFromZero => if n < 0 then q else q + 1
  | .halfUp => half (if n < 0 then q else q + 1)
  | .halfDown => half (if n < 0 then q + 1 else q)
  | .halfEven => half (if q % 2 = 0 then q else q + 1)

/-- `n / d` rounded with mode `m`, for a divisor of either sign (`d ≠ 0`):
`n / d = (-n) / (-d)`. -/
def roundDivInt (m : RoundMode) (n d : Int) : Int :=
  if d < 0 then roundQ m (-n) (-d) else roundQ m n d

/-- The bits of `1.0`, in both formats. -/
def fltOneBits : UInt64 := 0x3FF0000000000000

/-- A float of format `f` as one of format `g` (`Prim.fconv`): binary32 values are held as their
binary64 bits, so every direction but binary64 to binary32 keeps the bits; that one rounds once
to nearest even, as the host's conversion does. A NaN stays the canonical NaN. -/
def fltConv (f g : Fmt) (a : UInt64) : UInt64 :=
  match f, g with
  | .double, .single => if Float.isNaN (Float.ofBits a) then nanBits else (Float.ofBits a).toFloat32.toFloat.toBits
  | _, _ => a

/-- The platform's `pow` (binary64) or `powf` (binary32), through Lean's opaque
`Float.pow`/`Float32.pow` (a binary32 operand converts to `Float32` exactly): how the interpreter
*runs* `powKernel`. It is not the Brava runtime's kernel and the logic never sees it. -/
def fltPowRHost (f : Fmt) (a b : UInt64) : UInt64 :=
  match f with
  | .double => (Float.pow (Float.ofBits a) (Float.ofBits b)).toBits
  | .single => (Float32.pow (Float.ofBits a).toFloat32 (Float.ofBits b).toFloat32).toFloat.toBits

/-- The `**` kernels of the Brava runtime (`llvm_compiler/Runtime/realpow.brava`,
`realpowslow.brava`, `realmath32.brava`; R-00-REALPOW-1, R-17-MATH-15): the exact power `x^y`
rounded once to the format, within the bound R-17-MATH-15 states. An opaque constant: the logic
knows it only through its axiom of the trusted base (`MathAxioms.power_within_bound`); the
interpreter runs it with the platform's `pow` (`fltPowRHost`), an approximation used only to run
programs. Opaque constants add no axiom. -/
@[implemented_by fltPowRHost] opaque powKernel (f : Fmt) (a b : UInt64) : UInt64

/-- `x ** y` for a float exponent (R-00-REALPOW-1, `Math.power` with a real exponent):
the exact power `x^y` rounded once to the format, by the runtime's kernel (`powKernel`). An
exponent `±0.0` gives exactly `1.0` (IEEE 754 `pow`, and the exact power), fixed here and used by
the analysis (`aprim .powR`); every other value is the kernel's, whose accuracy is the trusted
base's (`MathAxioms`). -/
def fltPowR (f : Fmt) (a b : UInt64) : UInt64 :=
  if b &&& 0x7FFFFFFFFFFFFFFF == 0 then fltOneBits else powKernel f a b

/-- The operands of a slice's bounds `sliceCheck(xs, a, b)`: `a`, `b` and the length of the list
or string `xs` (R-17-LIST-13). An empty range (`b < a`) gives an empty result and never panics
(R-09-IDX-12, finding #2293); a non-empty one needs `1 <= a` and `b <= count(xs)`. -/
def sliceBounds : List Val → Option (Int × Int × Nat)
  | [.list xs, .int a, .int b] => some (a, b, xs.length)
  | _ => none

def evalPrim : Prim → List Val → M Val
  -- exact arithmetic; the range check happens at binding (R-02-ARITH-4)
  | .add, [.int a, .int b] => pure (.int (a + b))
  | .add, [.dec a p, .dec b q] =>
      if p == q then pure (.dec (a + b) p) else stuck "mixed decimal places"
  -- IEEE arithmetic in the operands' format, one rounding (`Ieee`,
  -- R-02-FLOAT-STRICT); operands of two formats are a type error
  | .add, [.flt f a, .flt g b] =>
      if f != g then stuck "float operands of two formats" else pure (.flt f (fltAdd f a b))
  | .sub, [.int a, .int b] => pure (.int (a - b))
  | .sub, [.dec a p, .dec b q] =>
      if p == q then pure (.dec (a - b) p) else stuck "mixed decimal places"
  | .sub, [.flt f a, .flt g b] =>
      if f != g then stuck "float operands of two formats" else pure (.flt f (fltSub f a b))
  | .mul, [.int a, .int b] => pure (.int (a * b))
  -- the exact product has p + q places; rounding to a type is a named `round`
  | .mul, [.dec a p, .dec b q] => pure (.dec (a * b) (p + q))
  | .mul, [.flt f a, .flt g b] =>
      if f != g then stuck "float operands of two formats" else pure (.flt f (fltMul f a b))
  -- `a ** n` (R-00-REALPOW-1): exact on integers and decimals (`n·p` places),
  -- one rounding on floats
  | .pow n, [.int a] => pure (.int (a ^ n))
  | .pow n, [.dec u p] => pure (.dec (u ^ n) (p * n))
  | .pow n, [.flt f a] => pure (.flt f (fltPow f n a))
  -- `x ** k`, `k` an `Integral` known at run time (R-00-REALPOW-1): one rounding
  | .powI, [.flt f a, .int k] =>
      pure (.flt f (if 0 ≤ k then fltPow f k.toNat a else fltPowNeg f k.natAbs a))
  -- a float in another format (R-02-FLOAT-1)
  | .fconv g, [.flt f a] => pure (.flt g (fltConv f g a))
  | .decInt pl m, [.dec u p] =>
      if p != pl then stuck "decimal value with the wrong number of places"
      else pure (.int (roundDivInt m u (10 ^ p)))
  -- `a ** k` on integers, `k` known at run time (R-00-SEM_ARITH-1): the exact power; the
  -- exponent is a natural number, a negative one a `RangeOverflow` (R-00-REALPOW-1)
  | .ipow, [.int a, .int k] =>
      if 0 ≤ k then pure (.int (a ^ k.toNat)) else raise .rangeOverflow
  -- `x ** y`, `y` of the base's type (R-00-REALPOW-1): one rounding, `fltPowR`
  | .powR, [.flt f a, .flt g b] =>
      if f != g then stuck "float operands of two formats" else pure (.flt f (fltPowR f a b))
  | .neg, [.int a] => pure (.int (-a))
  | .neg, [.dec a p] => pure (.dec (-a) p)
  | .neg, [.flt f a] => pure (.flt f (fltNeg a))
  -- Euclidean quotient and remainder (§17.4 `Math.quotient`, `Math.remainder`)
  | .quot, [.int a, .int b] =>
      if b == 0 then raise .divisionByZero else pure (.int (a.ediv b))
  | .quot, [.flt f a, .flt g b] =>
      -- the divisor is `+0.0` or `-0.0` exactly when its magnitude bits are
      -- zero (the IEEE test `y == 0`, read off the bits)
      if f != g then stuck "float operands of two formats"
      else if b &&& 0x7FFFFFFFFFFFFFFF == 0 then raise .divisionByZero else pure (.flt f (fltDiv f a b))
  | .rem, [.int a, .int b] =>
      if b == 0 then raise .divisionByZero else pure (.int (a.emod b))
  -- `round(a / b, to = T, mode = m)` on decimals (R-09-DIV-6): with
  -- `a = u·10^-p`, `b = v·10^-q`, the quotient in units of `10^-r` is
  -- `u·10^(q+r) / (v·10^p)`, rounded with the named mode
  | .roundDiv pa pb r m, [.dec u p, .dec v q] =>
      if p != pa || q != pb then stuck "decimal value with the wrong number of places"
      else if v == 0 then raise .divisionByZero
      else pure (.dec (roundDivInt m (u * 10 ^ (q + r)) (v * 10 ^ p)) r)
  -- comparison
  | .eq, [a, b] =>
      if numKindsDiffer a b then stuck "comparison of numbers of different kinds"
      else pure (.bool (a == b))
  | .ne, [a, b] =>
      if numKindsDiffer a b then stuck "comparison of numbers of different kinds"
      else pure (.bool (a != b))
  | .lt, [a, b] => orderResult (· == .lt) a b
  | .le, [a, b] => orderResult (· != .gt) a b
  -- Boolean logic (`and` / `or` short-circuit in `evalExpr`, R-09-SHORT-1)
  | .and, [.bool a, .bool b] => pure (.bool (a && b))
  | .or, [.bool a, .bool b] => pure (.bool (a || b))
  | .not, [.bool a] => pure (.bool (!a))
  -- strings and lists
  | .concat, [.list a, .list b] => grown (a ++ b).length (.list (a ++ b))
  | .count, [.list xs] => pure (.int xs.length)
  | .count, [.set xs] => pure (.int xs.length)
  | .count, [.map es] => pure (.int es.length)
  | .index, [.list xs, .int i] =>
      match index1 i xs.length >>= (xs[·]?) with
      | some v => pure v
      | none => raise .indexOutOfRange
  | .update, [.list xs, .int i, v] =>
      match index1 i xs.length with
      | some k => pure (.list (xs.set k v))
      | none => raise .indexOutOfRange
  | .append, [.list xs, v] => grown (xs.length + 1) (.list (xs ++ [v]))
  -- `first` / `last` have `require count(s) >= 1` (R-17-LIST-2, finding #778): an empty list
  -- violates it, the `AssertError` a checked `require` raises (R-11-ENSURE-5)
  | .first, [.list xs] => match xs.head? with
      | some v => pure v
      | none => raise .assertError
  | .last, [.list xs] => match xs.getLast? with
      | some v => pure v
      | none => raise .assertError
  -- ordered collections (ruling R5)
  | .insert, [.set xs, v] => match insertSorted v xs with
      | some ys => grown ys.length (.set ys)
      | none => stuck "set element with no order"
  | .insert, [.map es, k, v] => match insertEntry k v es with
      | some es' => grown es'.length (.map es')
      | none => stuck "map key with no order"
  | .contains, [.set xs, v] => pure (.bool (xs.contains v))
  | .contains, [.map es, k] => pure (.bool (es.any (·.1 == k)))
  | .get, [.map es, k] => pure (match es.lookup k with
      | some v => .some v
      | none => .none)
  | .mapAt, [.map es, k] => match es.lookup k with
      | some v => pure v
      | none => raise .indexOutOfRange
  | .remove, [.list xs, .int i] =>
      match index1 i xs.length with
      | some k => pure (.list (xs.eraseIdx k))
      | none => raise .indexOutOfRange
  | .sliceCheck, vs => match sliceBounds vs with
      | some (a, b, n) => if b < a ∨ (1 ≤ a ∧ b ≤ (n : Int)) then pure (.bool true) else raise .indexOutOfRange
      | none => stuck "slice bounds of a non-list"
  -- positions (ruling R51): total by construction
  | .firstPos, [.list xs] => pure (if xs.isEmpty then .none else .some (.int 1))
  | .lastPos, [.list xs] => pure (if xs.isEmpty then .none else .some (.int xs.length))
  | .tryPos, [.list xs, .int n] =>
      pure (if 1 ≤ n ∧ n ≤ xs.length then .some (.int n) else .none)
  | .nextPos, [.list xs, .int p] =>
      pure (if p + 1 ≤ xs.length then .some (.int (p + 1)) else .none)
  | .prevPos, [.int p] => pure (if 2 ≤ p then .some (.int (p - 1)) else .none)
  | .midpoint, [.int a, .int b] => pure (.int ((a + b).ediv 2))
  -- iterators (R-10-LOOP-4): total; the source is a value, so iterating never changes it. An
  -- iterator goes through the list of what it yields: a set's elements in their stored, ascending
  -- order (R-07-COLL-4), a map's entries (R-17-MAP-9), a string's code points (R-03-STRING-1)
  | .iterOf, [.list xs] => pure (.iter (.list xs) 0)
  | .iterOf, [.set xs] => pure (.iter (.list xs) 0)
  | .iterOf, [.map es] => pure (.iter (.list (es.map fun kv => entryVal kv.1 kv.2)) 0)
  | .iterNext, [.iter (.list xs) k] => pure (match xs[k]? with | some v => .some v | none => .none)
  | .iterAdvance, [.iter src k] => pure (.iter src (k + 1))
  | .some, [v] => pure (.some v)
  | .text, [.dec u p] => grown (fmtDec u p).length (.str (fmtDec u p))
  | .text, [.flt f b] => grown (fmtFlt f b).length (.str (fmtFlt f b))
  | .textCp, [.int c] => grown (fmtCp c).length (.str (fmtCp c))
  | .cpList, [.list vs] =>
      if vs.all codePointLit && decide (vs.length ≤ MAX_LENGTH) then pure (.list vs)
      else stuck "cpList: not code points"
  | .valueOr, [.none, d] => pure d
  | .valueOr, [.some v, _] => pure v
  | op, args => stuck s!"primitive {repr op} applied to {repr args}"

/-- A position must be a valid position of the current value of its list
(R51). A violation is an undefined state: the checker's staleness rule must
make it impossible (T1). -/
def checkPos : Ty → Val → M Unit
  | .position xs, .int n => do
      match (← lookup xs).val with
      | some (.list vs) =>
          unless 1 ≤ n ∧ n ≤ vs.length do
            stuck s!"position {n} is not a position of {xs} (stale or foreign, R51)"
      | _ => stuck s!"position of {xs}, which is not a live list"
  | .opt t, .some v => checkPos t v
  | _, _ => pure ()

/-! ## Gateway step (rationale 27 §7) -/

/-- One opaque step. Handles passed in are borrowed and must be live; the
result is a value of the declared type (the trust premise, R-16-TRUST-1, is
checked here rather than assumed), a fresh handle, or `ForeignFault`. -/
def gatewayStep (cx : Ctx) (g : String) (vs : List Val) : M Val := do
  let some gw := cx.prog.gateways.find? (·.name == g)
    | stuck s!"no gateway {g}"
  if gw.params.length != vs.length then stuck s!"gateway {g}: wrong argument count"
  for v in vs do checkLive v
  let s ← get
  set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
  match cx.oracle g vs s.gwCalls with
  | .foreignFault => throw .fatal
  | .newHandle => newHandle
  | .value v => conform gw.result v
  | .raise _ => stuck s!"gateway {g} answered a panic (§7)"

/-! ## Patterns and handlers -/

/-- Match a `case` pattern; on success, the binder (if any) and its value. -/
def matchPat : Pat → Val → Option (Option (String × Val))
  | .tag t x, .tagged t' p => if t == t' then some (some (x, p)) else none
  | .none, .none => some none
  | .some x, .some v => some (some (x, v))
  | .lit e o, .lit e' o' => if e == e' && o == o' then some none else none
  | _, _ => none

/-- The payload a `when` binder sees: the user value, or the catalogue group
as an empty record of that name. -/
def Panic.payload : Panic → Val
  | .runtime g => .record g.name []
  | .user v => v
  | .located p _ _ | .suppressing p _ => p.payload

mutual
/-- Types whose values `cmpVal` orders: the keys of sets and maps, and the
operands of `<` (ruling R5): scalars, lists of ordered elements (lexicographically,
R-17-LIST-9; a string is a list of code points, R-03-STRING-3), and records of ordered fields
(lexicographically, in field order; finding #477). -/
def Ty.ordered : Ty → Bool
  | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum ..
  | .position _ => true
  | .list t => t.ordered
  | .record _ fts => fieldsOrdered fts
  | _ => false

def fieldsOrdered : List (String × Ty) → Bool
  | [] => true
  | (_, t) :: fs => t.ordered && fieldsOrdered fs
end

/-- Strictly ascending under `cmpVal` (the set and map invariant). -/
def ascending : List Val → Bool
  | a :: b :: rest => cmpVal a b == some .lt && ascending (b :: rest)
  | _ => true

mutual
/-- Does a literal value have this type? A shape check: an out-of-range
literal is accepted, since binding it raises `RangeOverflow`, a defined
outcome. Closures are checked separately (`closureFits`), at the top of a
literal only. `rec` reads a member of a recursive group (#897) over its definition, closed with
the group (`Ty.unfold`): a record or union definition, the value read one level down
(`valFitsN` spends one unit of fuel per unfolding). -/
def valFitsS (rec : Ty → Val → Bool) : Ty → Val → Bool
  | .range .., .int _ | .integral, .int _ => true
  | .decimal _ p _ _ _, .dec _ q => p == q
  -- a literal of the type's format, on that format's grid (a `single`
  -- literal is a binary32 value, R-02-NAMEDNUM-5)
  | .float _ d .., .flt f b => f == Fmt.ofDigits d && onGrid f b
  | .boolean, .bool _ => true
  | .enum name lits, .lit e o => name == e && o < lits.length
  | .record name fts, .record m fvs => name == m && fieldValsFitS rec fts fvs
  | .union _ mems, .tagged tag p => memberFitsS rec tag p mems
  | .opt _, .none => true
  | .opt t, .some v => valFitsS rec t v
  | .list t, .list vs => vs.all (valFitsS rec t)
  | .set t, .set vs => t.ordered && vs.all (valFitsS rec t) && ascending vs
  | .map k v, .map es =>
      k.ordered && es.all (fun e => valFitsS rec k e.1 && valFitsS rec v e.2)
        && ascending (es.map (·.1))
  -- a member of a recursive group: a value of its definition, closed with the group
  | .named n g, v => match Ty.unfold (.named n g) with
      | some (.record m fts) => rec (.record m fts) v
      | some (.union m ms) => rec (.union m ms) v
      | _ => false
  | _, _ => false

def fieldValsFitS (rec : Ty → Val → Bool) : List (String × Ty) → List (String × Val) → Bool
  | [], [] => true
  | (f, t) :: fts, (g, v) :: fvs => f == g && valFitsS rec t v && fieldValsFitS rec fts fvs
  | _, _ => false

def memberFitsS (rec : Ty → Val → Bool) (tag : String) (p : Val) : List (String × Ty) → Bool
  | [] => false
  | (m, t) :: ms => if m == tag then valFitsS rec t p else memberFitsS rec tag p ms
end

/-- `valFitsS` with `n` unfoldings of recursive-group members to spend. -/
def valFitsN : Nat → Ty → Val → Bool
  | 0, _, _ => false
  | n + 1, t, v => valFitsS (valFitsN n) t v

/-- What a member of a recursive group fits: a value of its definition, a record or a union. -/
theorem valFitsS_named {rec : Ty → Val → Bool} {n : String} {g : List (String × Ty)} {v : Val}
    (h : valFitsS rec (.named n g) v = true) :
    (∃ m fts, Ty.unfold (.named n g) = some (.record m fts) ∧ rec (.record m fts) v = true) ∨
    (∃ m ms, Ty.unfold (.named n g) = some (.union m ms) ∧ rec (.union m ms) v = true) := by
  unfold valFitsS at h
  split at h
  · rename_i m fts hu; exact .inl ⟨m, fts, hu, h⟩
  · rename_i m ms hu; exact .inr ⟨m, ms, hu, h⟩
  · cases h

mutual
/-- The number of nodes of a value. -/
def Val.size : Val → Nat
  | .record _ fs => Val.sizeFields fs + 1
  | .tagged _ p => p.size + 1
  | .some v => v.size + 1
  | .list vs | .set vs => Val.sizeList vs + 1
  | .map es => Val.sizePairs es + 1
  | .closure _ e => e.size + 1
  | .iter s _ => s.size + 1
  | _ => 1
def Val.sizeFields : List (String × Val) → Nat
  | [] => 0
  | (_, v) :: fs => v.size + Val.sizeFields fs
def Val.sizeList : List Val → Nat
  | [] => 0
  | v :: vs => v.size + Val.sizeList vs
def Val.sizePairs : List (Val × Val) → Nat
  | [] => 0
  | (k, v) :: es => k.size + v.size + Val.sizePairs es
end

/-- Does a literal value have this type (`valFitsS`; a member of a recursive group is read through
its definition)? One unit of fuel per unfolding suffices: the value is a finite tree and each
unfolding is followed by a record or union node of it. -/
def valFits (t : Ty) (v : Val) : Bool := valFitsN (v.size + 1) t v


/-- Does a `when` arm catch this panic? Only resource-class groups and user
payloads are ever caught (R-15-TRY-3, R-15-TRY-4). -/
def catchesFilter (arm : Catch) : Panic → Bool
  | .located p _ _ | .suppressing p _ => catchesFilter arm p
  | p =>
      match arm, p with
      | .group g, .runtime g' => g == g' && g.cls == .resource
      | .payload name, .user (.record name' _)
      | .typedPayload name _, .user (.record name' _) => name == name'
      | .others, p => p.cls == .resource || p.cls == .user
      | _, _ => false

def catches (c : Catch) (p : Panic) : Bool := catchesFilter c.filter p

def findHandler (p : Panic) : List (Catch × String × List Stmt) → Option (Catch × String × List Stmt)
  | [] => none
  | h :: hs => if catches h.1 p then some h else findHandler p hs

/-- Obtain a payload at the requested type without leaking validation failures into
the program. Conformance checks bounds and literal invariants; `valFits` checks
representation, including collection ordering and the absence of handle values. -/
def checkedPayload (t : Ty) (v : Val) : Option Val :=
  match (ExceptT.run (conform t v)).run {} with
  | (.ok w, _) => if valFits t w && w.fitsB then some w else none
  | (.error _, _) => none

theorem checkedPayload_some_full {t : Ty} {v w : Val} (h : checkedPayload t v = some w) :
    (∃ s, (ExceptT.run (conform t v)).run {} = (.ok w, s)) ∧
      valFits t w = true ∧ w.fitsB = true := by
  unfold checkedPayload at h
  split at h
  · rename_i u s hr
    split at h
    · rename_i hf
      cases h
      exact ⟨⟨s, hr⟩, by simpa only [Bool.and_eq_true] using hf⟩
    · cases h
  · cases h

theorem checkedPayload_some {t : Ty} {v w : Val} (h : checkedPayload t v = some w) :
    (∃ s, (ExceptT.run (conform t v)).run {} = (.ok w, s)) ∧ valFits t w = true :=
  ⟨(checkedPayload_some_full h).1, (checkedPayload_some_full h).2.1⟩

/-- The slot test observes the actual primary event, including after suppression. -/
def Panic.present : Panic → Bool
  | .located _ _ present => present
  | .suppressing p _ => p.present
  | .user v => v.savedPayloadPresent false
  -- Catalogue raises save their message pointer in the native payload slot.
  | .runtime _ => true

def Panic.viewValue (arm : Catch) (p : Panic) : Val :=
  let site := p.site
  let fields := [("source", Val.str (site.map (·.source) |>.getD "")),
    ("line", Val.int (site.map (·.line) |>.getD 0)), ("present", Val.bool p.present)]
  let extras := match arm.filter with
    | .group _ => [("payload", p.payload)]
    | .typedPayload name types => [("payload", match checkedPayload (.record name types) p.payload with
        | some v => .some v | none => .none)]
    | _ => []
  .record Catch.viewName (fields ++ extras)

/-- A nominal catch selects an arm. A typed view separately checks the value. -/
def handlerPayload (c : Catch) (p : Panic) : Val :=
  match c with
  | .typedPayload name fields =>
      match checkedPayload (.record name fields) p.payload with
      | some v => .some v
      | none => .none
  | .observed arm =>
      match checkedPayload (.record Catch.viewName arm.viewFields) (p.viewValue arm) with
      | some v => .some v
      | none => .none
  | _ => p.payload

/-- A call through a function value names the effects of the value's static type (R-11-FNTYPE-3):
the closure's function `f` must fit them (`PanicSet.fitsFx` of its entry in `Program.fxTable`).
Closures are created only at types their function's effects fit (R-11-FNTYPE-2), and `fits`
widens effects only, so in an accepted program this never fails (T1); the soundness of the effect
analysis (`Effects.lean`) needs nothing else of a call through a value. -/
def checkFx (cx : Ctx) (f : String) (i : Bool) (c : FnPanics) : M Unit :=
  if (cx.prog.fxTable.get f).fitsFx i c then pure ()
  else stuck s!"{f} does not fit the effects of the function type it is called at (R-11-FNTYPE-2)"

def findFn (cx : Ctx) (f : String) : M Fn := do
  match cx.prog.fns.find? (·.name == f) with
  | some fn => pure fn
  | none => stuck s!"no function {f}"

/-- The merge loop of `mapMerge a b f` (R-17-MAP-4) over `b`'s entries `es`, in ascending key order:
`resolve` runs the resolver on a shared key and its two borrowed values, `step` is the release step
and `units` a value's release units. Each entry is removed from `b` once it is merged (`b` is rebound
to the remaining entries), so on a panic every unmerged value is still owned by `b`. A key only in `b`
is inserted with its value; a key in both takes the resolver's result in place, then the replaced value
of `a` and the value of `b` are released, in that order (R-15-WITH-8); a release panic propagates once
both are released (R-15-WITH-13). This is one step, on `b`'s first entry `(k, vb)` with `es` the rest. -/
def mergeOne (a b : String) (resolve : Val → Val → Val → M Val) (step : RelUnit → M (Option Panic))
    (units : Val → List RelUnit) (k vb : Val) (es : List (Val × Val)) : M Unit := do
  let ba ← lookup a
  let some (.map esa) := ba.val | stuck s!"merge into {a}, which is not a live map"
  match removeEntry k esa with
  | none =>
      let mv ← evalPrim .insert [.map esa, k, vb]
      setVal b (some (.map es))
      setVal a (some mv)
  | some (va, _) =>
      let r ← resolve k va vb
      setVal b (some (.map es))
      setVal a (some (.map (replaceEntry k r esa)))
      let q ← releaseAll step (units va ++ units vb)
      if let some p := q then throw (.panic p)

/-- The merge loop: `mergeOne` for each of `b`'s entries in turn (`es` the entries still in `b`). -/
def mergeAll (a b : String) (resolve : Val → Val → Val → M Val) (step : RelUnit → M (Option Panic))
    (units : Val → List RelUnit) : List (Val × Val) → M Unit
  | [] => pure ()
  | (k, vb) :: es => do
      mergeOne a b resolve step units k vb es
      mergeAll a b resolve step units es

/-- The loans of a call must match the callee's `mutable` parameters one for
one, and no variable is loaned twice in one call (§6 rule 2). -/
def checkModes (fn : Fn) (args : List Arg) : M Unit := do
  if fn.params.length != args.length then stuck s!"{fn.name}: wrong argument count"
  for (p, a) in fn.params.zip args do
    match a with
    | .loan _ => unless p.isMutable do stuck s!"loan to ordinary parameter {p.name}"
    | .value _ => if p.isMutable then stuck s!"value to mutable parameter {p.name}"
  let loans := args.filterMap fun | .loan x => some x | _ => none
  if loans.eraseDups.length != loans.length then stuck "variable loaned twice in one call"

/-- Bind parameters in a fresh frame: each is range-checked at binding
(R-02-ARITH-4), and its entry value is kept read-only as `p'old` for
`ensure`. -/
def bindParams (fn : Fn) (vs : List Val) : M Unit := do
  for (p, v) in fn.params.zip vs do
    let v ← conform p.ty v
    checkPos p.ty v
    declare p.name (some p.ty) v
    declare (p.name ++ "'old") none v

/-- Enter a callee's frame (R-15-CAT-8): with no stack headroom left, raise
`StackExhausted` in the caller before the frame is entered; otherwise start an
empty frame with one call less of headroom, and return the caller's state, whose
frame and headroom the call restores on every completion. -/
def enterFrame : M St := do
  let saved ← get
  if saved.stack = 0 then raise .stackExhausted
  else do
    set { saved with env := [], stack := saved.stack - 1 }
    pure saved

/-- Entering a frame: `StackExhausted` with nothing changed, or the caller's
state returned and an empty frame with one call less of headroom. -/
theorem enterFrame_run (s : St) : (ExceptT.run enterFrame).run s =
    if s.stack = 0 then (.error (.panic (.runtime .stackExhausted)), s)
    else (.ok s, { s with env := [], stack := s.stack - 1 }) := by
  unfold enterFrame
  show (ExceptT.run (if s.stack = 0 then raise .stackExhausted else do
    set { s with env := [], stack := s.stack - 1 }; pure s : M St)).run s = _
  by_cases h : s.stack = 0 <;> simp only [h, ↓reduceIte] <;> rfl

/-- A call's frame: enter it (or raise `StackExhausted`), run the callee's part
`x` there, and restore the caller's frame and headroom on every completion. -/
def frameCall (x : M α) : M α := do
  let saved ← enterFrame
  let r ← attempt x
  modify fun s => { s with env := saved.env, stack := saved.stack }
  liftExcept r

/-- A call's frame as a run: `StackExhausted` with nothing changed, or `x` from
the callee's empty frame, whose completion is the call's, in the caller's frame. -/
theorem frameCall_run (x : M α) (s : St) : (ExceptT.run (frameCall x)).run s =
    if s.stack = 0 then (.error (.panic (.runtime .stackExhausted)), s)
    else (((ExceptT.run x).run { s with env := [], stack := s.stack - 1 }).1,
      { ((ExceptT.run x).run { s with env := [], stack := s.stack - 1 }).2 with
        env := s.env, stack := s.stack }) := by
  have hb : ∀ {β γ : Type} (y : M β) (f : β → M γ) (t : St), (ExceptT.run (y >>= f)).run t =
      (match (ExceptT.run y).run t with
        | (.ok a, t1) => (ExceptT.run (f a)).run t1
        | (.error e, t1) => (.error e, t1)) := by
    intro β γ y f t
    simp only [ExceptT.run_bind, StateT.run_bind]
    rcases (ExceptT.run y).run t with ⟨r, t1⟩
    cases r <;> rfl
  have ha : ∀ t, (ExceptT.run (attempt x)).run t =
      (.ok ((ExceptT.run x).run t).1, ((ExceptT.run x).run t).2) := by
    intro t
    show (Except.ok <$> ExceptT.run x).run t = _
    rw [StateT.run_map]
    rfl
  unfold frameCall
  rw [hb, enterFrame_run]
  by_cases h : s.stack = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    rw [hb, ha]
    dsimp only
    rw [hb]
    generalize (ExceptT.run x).run { s with env := [], stack := s.stack - 1 } = p
    obtain ⟨r, t⟩ := p
    cases r <;> rfl

/-- Leave a `with` block on the panic `p` (R-15-WITH-14): what the owner `h` still holds is
released while `p` unwinds; `p` propagates and suppresses the panics the releases raise. -/
def withUnwind (step : α → M (Option Panic)) (units : Val → List α) (h : String) (p : Panic) :
    M Unit := do
  let hs := ((← lookup h).val.map units).getD []
  throw (.panic (← releaseUnwind step p hs))

/-- Leave a `with` block on a normal exit `r` (falling through, `return`, `exit`, `next`): what the
owner `h` still holds is released and the block completes as `r` (R-15-WITH-13); a release panic
instead propagates, and a returned value it abandons is released during the unwind, as a consumed
value is (R-15-WITH-20). -/
def withNormal (step : α → M (Option Panic)) (units : Val → List α) (h : String)
    (r : Except Signal Unit) : M Unit := do
  let hs := ((← lookup h).val.map units).getD []
  match ← releaseAll step hs with
  | none => liftExcept r
  | some q => match r with
    | .error (.ret v) => throw (.panic (← releaseUnwind step q (units v)))
    | _ => throw (.panic q)

/-- Leave a `with` block whose body completed with `r`: release on every exit what the owner `h`
still holds, every handle inside its value in field and element order (R-15-WITH-8,
R-15-WITH-12). A ForeignFault ends the program with no release (R-15-CAT-7). -/
def withExit (step : α → M (Option Panic)) (units : Val → List α) (h : String)
    (r : Except Signal Unit) : M Unit :=
  match r with
  | .error .fatal | .error (.stuck _) | .error .fuel => liftExcept r
  | .error (.panic p) => withUnwind step units h p
  | _ => withNormal step units h r

/-- A release depends on the context only through its oracle. -/
theorem releaseId_oracle {cx cx' : Ctx} (h : cx.oracle = cx'.oracle) (i : HandleId) :
    releaseId cx i = releaseId cx' i := by
  unfold releaseId; rw [h]

theorem releaseId_oracle' {cx cx' : Ctx} (h : cx.oracle = cx'.oracle) :
    releaseId cx = releaseId cx' :=
  funext (releaseId_oracle h)

theorem releaseUnwind_oracle {cx cx' : Ctx} (h : cx.oracle = cx'.oracle) (p : Panic)
    (hs : List HandleId) : releaseUnwind (releaseId cx) p hs = releaseUnwind (releaseId cx') p hs := by
  rw [releaseId_oracle' h]

theorem releaseAll_oracle {cx cx' : Ctx} (h : cx.oracle = cx'.oracle) (hs : List HandleId) :
    releaseAll (releaseId cx) hs = releaseAll (releaseId cx') hs := by
  rw [releaseId_oracle' h]

theorem withExit_oracle {cx cx' : Ctx} (h : cx.oracle = cx'.oracle) (x : String) (r : Except Signal Unit) :
    withExit (releaseId cx) Val.handles x r = withExit (releaseId cx') Val.handles x r := by
  rw [releaseId_oracle' h]

/-- The three ways out of a `with`: an abort that releases nothing, a panic, a normal exit. -/
theorem withExit_cases (step : α → M (Option Panic)) (units : Val → List α) (h : String)
    (r : Except Signal Unit) :
    ((r = .error .fatal ∨ (∃ m, r = .error (.stuck m)) ∨ r = .error .fuel) ∧
        withExit step units h r = liftExcept r) ∨
      (∃ p, r = .error (.panic p) ∧ withExit step units h r = withUnwind step units h p) ∨
      ((r = .ok () ∨ (∃ v, r = .error (.ret v)) ∨ r = .error .exit ∨ r = .error .next) ∧
        withExit step units h r = withNormal step units h r) := by
  rcases r with e | u
  · cases e with
    | fatal => exact .inl ⟨.inl rfl, rfl⟩
    | stuck m => exact .inl ⟨.inr (.inl ⟨m, rfl⟩), rfl⟩
    | fuel => exact .inl ⟨.inr (.inr rfl), rfl⟩
    | panic p => exact .inr (.inl ⟨p, rfl, rfl⟩)
    | ret v => exact .inr (.inr ⟨.inr (.inl ⟨v, rfl⟩), rfl⟩)
    | exit => exact .inr (.inr ⟨.inr (.inr (.inl rfl)), rfl⟩)
    | next => exact .inr (.inr ⟨.inr (.inr (.inr rfl)), rfl⟩)
  · exact .inr (.inr ⟨.inl rfl, rfl⟩)

/-! ## Expressions, calls and statements -/

mutual
/-- Expressions (rationale 27 §4, six forms). -/
def evalExpr (cx : Ctx) : Nat → Expr → M Val
  | 0, _ => throw .fuel
  | n + 1, e => match e with
    -- a literal is a value, so it is no longer than `MAX_LENGTH` (R-07-COLL-6);
    -- one that is longer cannot be allocated
    | .val v => if v.fitsB then pure v else raise .allocationFailure
    | .var x => readVar x
    -- R-09-SHORT-1: `and` and `or` short-circuit, left to right
    | .prim .and [a, b] => do
        match ← evalExpr cx n a with
        | .bool false => pure (.bool false)
        | .bool true => evalExpr cx n b
        | _ => stuck "`and` on a non-Boolean"
    | .prim .or [a, b] => do
        match ← evalExpr cx n a with
        | .bool true => pure (.bool true)
        | .bool false => evalExpr cx n b
        | _ => stuck "`or` on a non-Boolean"
    | .prim op args => do evalPrim op (← evalArgs cx n args)
    | .record name fs => do pure (.record name (← evalFields cx n fs))
    | .field r f => do
        match ← evalExpr cx n r with
        | .record _ fvs => match fvs.lookup f with
          | some v => pure v
          | none => stuck s!"no field {f}"
        | _ => stuck "field read of a non-record"
    | .inject tag p => do pure (.tagged tag (← evalExpr cx n p))
    | .call f args => do
        let fn ← findFn cx f
        if fn.params.any (·.isMutable) then stuck s!"{f} takes a loan: call it as a statement"
        let (r, _) ← callFn cx n fn (← evalArgs cx n args)
        match r with
        | some v => pure v
        | none => stuck s!"{f} returns no value"
    | .callValue fe args i c => do
        match ← evalExpr cx n fe with
        -- closure conversion: the environment record is the first argument
        | .closure f env => do
            checkFx cx f i c
            let fn ← findFn cx f
            let (r, _) ← callFn cx n fn (env :: (← evalArgs cx n args))
            match r with
            | some v => pure v
            | none => stuck s!"{f} returns no value"
        | _ => stuck "call of a non-function"
    | .gateway g args => do gatewayStep cx g (← evalArgs cx n args)
    -- a proof-mode opaque expression (finding #910) is not a core program: `Check` rejects it
    | .opaque .. => stuck "a proof-mode opaque expression"

def evalArgs (cx : Ctx) : Nat → List Expr → M (List Val)
  | 0, _ => throw .fuel
  | _, [] => pure []
  | n + 1, a :: as => do
      let v ← evalExpr cx n a
      pure (v :: (← evalArgs cx n as))

def evalFields (cx : Ctx) : Nat → List (String × Expr) → M (List (String × Val))
  | 0, _ => throw .fuel
  | _, [] => pure []
  | n + 1, (f, e) :: fs => do
      let v ← evalExpr cx n e
      pure ((f, v) :: (← evalFields cx n fs))

/-- Arguments of a statement-level call: values, and the current values of
the loaned variables (copy in). -/
def evalCallArgs (cx : Ctx) : Nat → List Arg → M (List Val)
  | 0, _ => throw .fuel
  | _, [] => pure []
  | n + 1, a :: as => do
      let v ← match a with
        | .value e => evalExpr cx n e
        | .loan x => readVar x
      pure (v :: (← evalCallArgs cx n as))

/-- A call (§5 "A call"): bind the arguments in a fresh frame, check
`require`, run the body, check the result's type and `ensure`, restore the
caller's frame. Returns the result and the final values of the `mutable`
parameters, in parameter order (for copy-back). A violated `require` or
`ensure` is a logic panic (R-15-TRY-4); the catalogue names no group for it,
so `AssertError` stands in. A call with no stack headroom left raises
`StackExhausted`, a resource panic, in the caller before the callee's frame is
entered (R-15-CAT-8); the callee's frame has one call less of headroom, and
the caller's headroom is restored with its frame. On a panic of the callee the handles its
`mutable` parameters still own are released during the unwind (`unwindMut`, #811), and on
`StackExhausted` the handles they were lent (`stackMut`, #811). -/
def callFn (cx : Ctx) : Nat → Fn → List Val → M (Option Val × List Val)
  | 0, _, _ => throw .fuel
  | n + 1, fn, vs => do
      if fn.params.length != vs.length then stuck s!"{fn.name}: wrong argument count"
      stackMut cx (callRelease cx n) fn vs
      frameCall <| unwindMut cx (callRelease cx n) fn vs do
        bindParams fn vs
        for c in fn.require do
          match ← evalExpr cx n c with
          | .bool true => pure ()
          | .bool false => raise .assertError
          | _ => stuck "require is not Boolean"
        let result ← match ← attempt (execBlock cx n fn.body) with
          | .ok () => match fn.result with
            | none => pure none
            | some _ => stuck s!"{fn.name} ends without return"
          | .error (.ret v) => match fn.result with
            | some t => do
                let v ← conform t v
                checkPos t v
                pure (some v)
            | none => stuck s!"{fn.name} returns a value but declares none"
          | .error .exit => stuck "exit outside a loop"
          | .error .next => stuck "next outside a loop"
          | .error e => throw e
        if let some v := result then declare "result" none v
        for c in fn.ensure do
          match ← evalExpr cx n c with
          | .bool true => pure ()
          | .bool false => raise .assertError
          | _ => stuck "ensure is not Boolean"
        let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
        pure (result, finals)

/-- A release call (plan D3): run a record's declared `release` function `fn` on its field values
`vs`. With no stack headroom left, `StackExhausted` begins and every unit of the arguments is
released during its unwind (R-15-CAT-8, R-15-WITH-20). Otherwise the body runs in a frame whose
consumed parameters (those whose type carries a handle) it owns: on a normal end each must be dead
— released or moved, R-15-WITH-8 — or the state is stuck; on a panic the ones still live are
released during its unwind (R-15-WITH-20, R-15-WITH-14). The result is the panic it ends with, if
any. -/
def callRelease (cx : Ctx) : Nat → Fn → List Val → M (Option Panic)
  | 0, _, _ => throw .fuel
  | n + 1, fn, vs => do
      if fn.params.length != vs.length then stuck s!"{fn.name}: wrong argument count"
      if (← get).stack = 0 then
        some <$> releaseUnwind (relStepOf cx (callRelease cx n)) (.runtime .stackExhausted)
          (Val.relUnitsList cx.prog vs)
      else frameCall do
        bindRelease fn vs
        match ← attempt (execBlock cx n fn.body) with
        | .ok () => do
            for q in fn.params do
              if q.ty.hasHandle && ((← lookup q.name).val).isSome then
                stuck s!"{fn.name} ends owning {q.name} (R-15-WITH-8)"
            pure none
        | .error (.panic p) => do
            let us ← liveOwnedUnits cx.prog fn.params
            some <$> releaseUnwind (relStepOf cx (callRelease cx n)) p us
        | .error (.ret _) => stuck s!"{fn.name} returns a value"
        | .error .exit => stuck "exit outside a loop"
        | .error .next => stuck "next outside a loop"
        | .error e => throw e

def execBlock (cx : Ctx) : Nat → List Stmt → M Unit
  | 0, _ => throw .fuel
  | _, [] => pure ()
  | n + 1, s :: ss => do
      execStmt cx n s
      execBlock cx n ss

/-- `while` (§4): the invariants are checked at the head of every iteration
(R-10-INVARIANT-2, a logic panic when violated); `exit` leaves the loop,
`next` starts the next iteration. -/
def execWhile (cx : Ctx) : Nat → Expr → List Expr → List Stmt → M Unit
  | 0, _, _, _ => throw .fuel
  | n + 1, c, invs, body => do
      for inv in invs do
        match ← evalExpr cx n inv with
        | .bool true => pure ()
        | .bool false => raise .assertError
        | _ => stuck "invariant is not Boolean"
      match ← evalExpr cx n c with
      | .bool false => pure ()
      | .bool true =>
          match ← attempt (withScope (execBlock cx n body)) with
          | .ok () | .error .next => execWhile cx n c invs body
          | .error .exit => pure ()
          | .error e => throw e
      | _ => stuck "while condition is not Boolean"

/-- Statements (rationale 27 §4, eleven forms). -/
def execStmt (cx : Ctx) : Nat → Stmt → M Unit
  | 0, _ => throw .fuel
  | n + 1, st => match st with
    | .decl x t e => do
        let v ← conform t (← evalExpr cx n e)
        checkPos t v
        declare x (some t) v
    | .assign x e => do
        let b ← lookup x
        let some t := b.ty | stuck s!"{x} is read-only"
        if let some (.handle _) := b.val then
          stuck s!"rebinding {x} would drop the handle it owns"
        let v ← conform t (← evalExpr cx n e)
        checkPos t v
        -- reassignment also revives a binding dead after a panicked loan
        setVal x (some v)
    | .loanCall f args => do
        let fn ← findFn cx f
        checkModes fn args
        let vs ← evalCallArgs cx n args
        let loans := args.filterMap fun | .loan x => some x | _ => none
        match ← attempt (callFn cx n fn vs) with
        | .ok (_, finals) =>
            -- copy back, in order (§5 "A loan"); the value is bound to the
            -- variable's own type, so its range is checked again
            for (x, v) in loans.zip finals do
              let some t := (← lookup x).ty | stuck s!"{x} is read-only"
              setVal x (some (← conform t v))
        | .error (.panic p) =>
            -- nothing is copied back; the loaned variables are dead
            -- until reassigned (R-00-MUTABLE-20)
            for x in loans do setVal x none
            throw (.panic p)
        | .error e => throw e
    | .cond c t f => do
        match ← evalExpr cx n c with
        | .bool true => withScope (execBlock cx n t)
        | .bool false => withScope (execBlock cx n f)
        | _ => stuck "if condition is not Boolean"
    | .case scr arms => do
        let v ← evalExpr cx n scr
        match arms.findSome? (fun (p, body) => (matchPat p v).map (·, body)) with
        | some (bound, body) => withScope do
            if let some (x, pv) := bound then declare x none pv
            execBlock cx n body
        | none => stuck "case is not exhaustive"
    | .while c invs body => execWhile cx n c invs body
    | .exit => throw .exit
    | .next => throw .next
    | .ret e => do throw (.ret (← evalExpr cx n e))
    | .panic e r site => do throw (payloadAt r site (← evalExpr cx n e))
    | .raise g => raise g
    | .try body handlers => do
        match ← attempt (withScope (execBlock cx n body)) with
        | .ok () => pure ()
        | .error (.panic p) =>
            match findHandler p handlers with
            | some (c, x, hbody) => withScope do
                declare x none (handlerPayload c p)
                execBlock cx n hbody
            | none => throw (.panic p)
        | .error e => throw e
    | .with h t e body => do
        -- the value is bound to the owner's type (R-02-ARITH-4)
        let v ← conform t (← evalExpr cx n e)
        -- R-15-WITH-3, R-15-WITH-4: owners named in transit position move into the new owner
        moveAll (withTransit t e)
        withScope do
          declare h (some t) v
          let r ← attempt (execBlock cx n body)
          withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) h r
    | .move dst src => do
        let b ← lookup src
        let some v := b.val | stuck s!"move of dead binding {src}"
        declare dst b.ty v
        setVal src none
    | .release h => do
        let b ← lookup h
        let some w := b.val | stuck s!"release of dead binding {h}"
        -- release consumes a `Releasable` value (R-15-WITH-18): the binding's type carries a handle
        unless b.ty.any Ty.hasHandle do stuck s!"release of {h}, which holds no Releasable value"
        -- every release unit of the value, in field and element order (R-15-WITH-8,
        -- R-15-WITH-12): a handle's oracle step, or a call of a record's declared `release`;
        -- the binding is dead whether or not a release panics (R-15-WITH-13)
        let q ← releaseAll (relStepOf cx (callRelease cx n)) (w.relUnits cx.prog)
        setVal h none
        if let some p := q then throw (.panic p)
    | .mapRelease m k => do
        let kv ← evalExpr cx n k
        let b ← lookup m
        let some (.map es) := b.val | stuck s!"mapRelease of {m}, which is not a live map"
        match removeEntry kv es with
        | none => pure ()
        | some (w, rest) =>
            -- the entry is gone whether or not its release panics (R-15-WITH-13)
            setVal m (some (.map rest))
            let q ← releaseAll (relStepOf cx (callRelease cx n)) (w.relUnits cx.prog)
            if let some p := q then throw (.panic p)
    | .mapClear m => do
        let b ← lookup m
        let some (.map es) := b.val | stuck s!"mapClear of {m}, which is not a live map"
        -- the map is empty whether or not a release panics (R-15-WITH-13, R-15-WITH-28)
        setVal m (some (.map []))
        let q ← releaseAll (relStepOf cx (callRelease cx n)) ((Val.map es).relUnits cx.prog)
        if let some p := q then throw (.panic p)
    | .mapPut m k x => do
        let k0 ← evalExpr cx n k
        let b ← lookup m
        let some (.map es) := b.val | stuck s!"mapPut into {m}, which is not a live map"
        let some (.map kt _) := b.ty | stuck s!"mapPut into {m}, which is not map-typed"
        -- the key is bound to the map's key type exactly as any binding is (R-17-MAP-2,
        -- R-02-ARITH-4): an out-of-range key raises `RangeOverflow` before anything moves, a float
        -- key is canonicalised (`-0.0` becomes `+0.0`)
        let kv ← conform kt k0
        let bx ← lookup x
        let some v := bx.val | stuck s!"mapPut of dead binding {x}"
        match removeEntry kv es with
        | none =>
            let mv ← evalPrim .insert [.map es, kv, v]
            setVal x none
            setVal m (some mv)
        | some (w, _) =>
            -- the entry takes the new value, in place, before the replaced value's
            -- release (R-17-MAP-2, R-15-WITH-13)
            setVal x none
            setVal m (some (.map (replaceEntry kv v es)))
            let q ← releaseAll (relStepOf cx (callRelease cx n)) (w.relUnits cx.prog)
            if let some p := q then throw (.panic p)
    | .mapMerge a b f => do
        let ba ← lookup a
        let some (.map _) := ba.val | stuck s!"merge into {a}, which is not a live map"
        let bb ← lookup b
        let some (.map esb) := bb.val | stuck s!"merge of {b}, which is not a live map"
        let fn ← findFn cx f
        if fn.params.any (·.isMutable) then stuck s!"{f} takes a loan: it cannot resolve a merge"
        let resolve := fun k va vb => do
          let (r, _) ← callFn cx n fn [k, va, vb]
          match r with
          | some v => pure v
          | none => stuck s!"{f} returns no value"
        mergeAll a b resolve (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) esb
        -- `b` is consumed by the merge (R-15-WITH-3)
        setVal b none
    | .withMatch src x success error failure => do
        let b ← lookup src
        let some t := b.ty | stuck s!"withMatch of {src}, which is not typed"
        let some v := b.val | stuck s!"withMatch of dead binding {src}"
        let some arm := splitOwner t v | stuck s!"invalid fallible owner {src}"
        setVal src none
        match arm with
        | .inl (ty, w) => withScope do
            declare x (some ty) w
            let r ← attempt (execBlock cx n success)
            withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) x r
        | .inr w => withScope do
            match error, w with
            | some name, some v => declare name none v
            | none, none => pure ()
            | _, _ => stuck "wrong failure binder for a fallible owner"
            execBlock cx n failure
    | .mapTake x m k body => do
        let kv ← evalExpr cx n k
        let b ← lookup m
        let some (.map es) := b.val | stuck s!"mapTake of {m}, which is not a live map"
        let some (.map _ vt) := b.ty | stuck s!"mapTake of {m}, which is not map-typed"
        -- R-17-MAP-10: the entry leaves `m` and `x` holds its value; an absent key leaves `m`
        -- unchanged and `x` is `NONE`. `x : @V` owns what was taken for the body and releases it
        -- on exit, exactly as a `with` binding; a `NONE` releases nothing (R-15-WITH-30)
        match removeEntry kv es with
        | some (w, rest) => do
            setVal m (some (.map rest))
            withScope do
              declare x (some (.opt vt)) (.some w)
              let r ← attempt (execBlock cx n body)
              withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) x r
        | none =>
            withScope do
              declare x (some (.opt vt)) .none
              let r ← attempt (execBlock cx n body)
              withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) x r
    -- proof-mode statements (finding #910) are not core programs: `Check` rejects them
    | .opaque .. => stuck "a proof-mode opaque statement"
    | .opaqueBlock _ => stuck "a proof-mode opaque block"
end

/-! ## Programs that declare no release function

With no `release` function declared (`NoRelease`), a value's release units are its handles, each
one oracle step: the release machinery is the handle-level one (`releaseId`, `Val.handles`). -/

/-! ## Proof-mode terms (finding #910)

The interpreter is stuck on a proof-mode `opaque` expression, statement or block, which `Check`
rejects: no run of an accepted program meets one. -/

theorem evalExpr_opaque (cx : Ctx) (n : Nat) (ty : Option Ty) (args : List Expr) (w : String)
    (t : Bool) (o : Option String) (c : Bool) (sc : Int) (i cv : Bool) :
    evalExpr cx (n + 1) (.opaque ty args w t o c sc i cv) = stuck "a proof-mode opaque expression" := by
  rw [evalExpr]

theorem evalExpr_opaque_ok {cx : Ctx} {n : Nat} {ty : Option Ty} {args : List Expr} {w : String}
    {t : Bool} {o : Option String} {c : Bool} {sc : Int} {i cv : Bool} {s s' : St} {v : Val}
    (h : (ExceptT.run (evalExpr cx (n + 1) (.opaque ty args w t o c sc i cv))).run s = (.ok v, s')) :
    False := by
  rw [evalExpr_opaque] at h; cases h

theorem execStmt_opaque (cx : Ctx) (n : Nat) (es : List Expr) (as : List String) (w : String) :
    execStmt cx (n + 1) (.opaque es as w) = stuck "a proof-mode opaque statement" := by
  rw [execStmt]

theorem execStmt_opaqueBlock (cx : Ctx) (n : Nat) (b : List Stmt) :
    execStmt cx (n + 1) (.opaqueBlock b) = stuck "a proof-mode opaque block" := by
  rw [execStmt]

/-- The program declares no `release` function (`Fn.releases`). -/
def NoRelease (p : Program) : Prop := ∀ fn ∈ p.fns, fn.releases = none

theorem NoRelease.releaseFn {p : Program} (h : NoRelease p) (r : String) : p.releaseFn r = none := by
  unfold Program.releaseFn
  rw [List.find?_eq_none]
  intro fn hf
  rw [h fn hf]
  simp

mutual
theorem relUnits_noRel {p : Program} (h : NoRelease p) : ∀ v : Val,
    Val.relUnits p v = v.handles.map .handle
  | .handle _ => by rw [Val.relUnits, Val.handles]; rfl
  | .record r fvs => by rw [Val.relUnits, Val.handles, h.releaseFn r]; exact relUnitsFields_noRel h fvs
  | .tagged _ v => by rw [Val.relUnits, Val.handles]; exact relUnits_noRel h v
  | .some v => by rw [Val.relUnits, Val.handles]; exact relUnits_noRel h v
  | .closure _ v => by rw [Val.relUnits, Val.handles]; exact relUnits_noRel h v
  | .iter v _ => by rw [Val.relUnits, Val.handles]; exact relUnits_noRel h v
  | .list vs => by rw [Val.relUnits, Val.handles]; exact relUnitsList_noRel h vs
  | .set vs => by rw [Val.relUnits, Val.handles]; exact relUnitsList_noRel h vs
  | .map es => by rw [Val.relUnits, Val.handles]; exact relUnitsPairs_noRel h es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => by
      rw [Val.relUnits, Val.handles]; rfl

theorem relUnitsFields_noRel {p : Program} (h : NoRelease p) : ∀ fs : List (String × Val),
    Val.relUnitsFields p fs = (Val.handlesFields fs).map .handle
  | [] => rfl
  | (_, v) :: fs => by
      rw [Val.relUnitsFields, Val.handlesFields, List.map_append, relUnits_noRel h v,
        relUnitsFields_noRel h fs]

theorem relUnitsList_noRel {p : Program} (h : NoRelease p) : ∀ vs : List Val,
    Val.relUnitsList p vs = (Val.handlesList vs).map .handle
  | [] => rfl
  | v :: vs => by
      rw [Val.relUnitsList, Val.handlesList, List.map_append, relUnits_noRel h v,
        relUnitsList_noRel h vs]

theorem relUnitsPairs_noRel {p : Program} (h : NoRelease p) : ∀ es : List (Val × Val),
    Val.relUnitsPairs p es = (Val.handlesPairs es).map .handle
  | [] => rfl
  | (k, v) :: es => by
      rw [Val.relUnitsPairs, Val.handlesPairs, List.map_append, List.map_append, relUnits_noRel h k,
        relUnits_noRel h v, relUnitsPairs_noRel h es]
end

theorem releaseUnwind_map (step : β → M (Option Panic)) (f : α → β) :
    ∀ (p : Panic) (l : List α), releaseUnwind step p (l.map f) = releaseUnwind (fun i => step (f i)) p l
  | _, [] => rfl
  | p, i :: is => by
      rw [List.map_cons, releaseUnwind, releaseUnwind]
      congr 1; funext q; cases q <;> exact releaseUnwind_map step f _ is

theorem releaseAll_map (step : β → M (Option Panic)) (f : α → β) :
    ∀ l : List α, releaseAll step (l.map f) = releaseAll (fun i => step (f i)) l
  | [] => rfl
  | i :: is => by
      rw [List.map_cons, releaseAll, releaseAll]
      congr 1; funext q; cases q
      · exact releaseAll_map step f is
      · dsimp only; rw [releaseUnwind_map]

theorem withExit_map (step : β → M (Option Panic)) (f : α → β) (units : Val → List α) (h : String)
    (r : Except Signal Unit) :
    withExit step (fun v => (units v).map f) h r = withExit (fun i => step (f i)) units h r := by
  have ho : ∀ o : Option Val, (o.map (fun v => (units v).map f)).getD [] = ((o.map units).getD []).map f := by
    intro o; cases o <;> rfl
  unfold withExit withUnwind withNormal
  split
  · rfl
  · rfl
  · rfl
  · congr 1; funext b; simp only [ho, releaseUnwind_map]
  · congr 1; funext b; simp only [ho, releaseAll_map, releaseUnwind_map]

/-- With no release function declared, the release step on handle units is `releaseId`. -/
theorem relStepOf_handle (cx : Ctx) (c : Fn → List Val → M (Option Panic)) :
    (fun i => relStepOf cx c (RelUnit.handle i)) = releaseId cx := rfl

theorem withExit_noRel {cx : Ctx} (hn : NoRelease cx.prog) (c : Fn → List Val → M (Option Panic))
    (h : String) (r : Except Signal Unit) :
    withExit (relStepOf cx c) (Val.relUnits cx.prog) h r = withExit (releaseId cx) Val.handles h r := by
  rw [show Val.relUnits cx.prog = fun v => v.handles.map RelUnit.handle from funext (relUnits_noRel hn),
    withExit_map]; rfl

theorem releaseAll_noRel {cx : Ctx} (hn : NoRelease cx.prog) (c : Fn → List Val → M (Option Panic))
    (w : Val) : releaseAll (relStepOf cx c) (w.relUnits cx.prog) = releaseAll (releaseId cx) w.handles := by
  rw [relUnits_noRel hn, releaseAll_map]; rfl

/-! ## Running a program -/

inductive Outcome where
  | returned (v : Option Val)
  | panicked (p : Panic)
  | foreignFault
  | stuck (msg : String)
  | outOfFuel
  deriving Repr, Inhabited

structure Run where
  outcome : Outcome
  final : St
  deriving Repr

/-- An oracle for programs that call no gateway. -/
def noGateways : Oracle := fun _ _ _ => .foreignFault

/-- Run `prog.main` on `args`. `stack` is the stack headroom: how many calls,
`main`'s included, may be active at once before a call raises `StackExhausted`
(R-15-CAT-8). Fuel bounds the interpreter, not the program; with enough fuel an
unbounded recursion ends in `StackExhausted`, as compiled code does. -/
def run (prog : Program) (args : List Val := []) (oracle : Oracle := noGateways)
    (fuel : Nat := 100000) (stack : Nat := 10000) : Run :=
  let cx : Ctx := ⟨prog, oracle⟩
  let x : M (Option Val × List Val) := do callFn cx fuel (← findFn cx prog.main) args
  let (r, s) := (x.run.run { stack := stack } : Except Signal (Option Val × List Val) × St)
  let outcome := match r with
    | .ok (v, _) => .returned v
    | .error (.panic p) => .panicked p
    | .error .fatal => .foreignFault
    | .error (.stuck m) => .stuck m
    | .error .fuel => .outOfFuel
    | .error _ => .stuck "control signal escaped main"
  ⟨outcome, s⟩

/-! ## Checks on a run (what random testing asserts, §8 plan stage 2) -/

/-- T1 on one run: no undefined state was reached. -/
def Run.notStuck (r : Run) : Bool :=
  match r.outcome with | .stuck _ => false | _ => true

/-- T2 on one run: a run that ended (normally or by escaping panic) left no
live handle. `ForeignFault` is excluded: it ends the program without
release (R-15-CAT-7). -/
def Run.allReleased (r : Run) : Bool :=
  match r.outcome with
  | .returned _ | .panicked _ => r.final.live.isEmpty
  | _ => true

/-- T7 on one run: no logic panic escaped. (A caught one cannot exist: `try`
never catches a logic panic.) -/
def Run.noLogicPanic (r : Run) : Bool :=
  match r.outcome with
  | .panicked p => p.cls != .logic
  | _ => true

end Core
