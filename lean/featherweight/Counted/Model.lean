/-!
# Counted Featherweight: the counted heap and the ownership IR (docs/spec/design/rc_reliability.md §4.1)

The Store's run-time half (docs/spec/design/rc_reliability.md §2.1) as a heap of cells, each with the uniform
header of D-RC-1 (a descriptor and a count, or the immortal mark) and fields whose kinds the
descriptor gives (D-RC-2: scalar or reference slots). The Store's operations are the only ones on
the heap: `acquire` (a fresh cell of count 1), `dup` (`inc`), `drop` (a reference handed to the
release queue), the queue's drain (count down, free at zero, children handed to the queue) and
`isunique` (count 1, the test of the in-place rewrite, D-RC-4).

The programs are OIR functions (docs/implement/rc_migration_plan.md §1.3, full ANF, D-RC-5): blocks of
instructions over numbered variables, each block ending in a terminator. Every callable borrows
its arguments and returns its results owned (D-RC-12); a `mutable` argument is a loan, an owned
in/out cell; a panic propagates by return (D-RC-14): the callee returns with a payload and the
caller takes the call's panic edge.

The semantics is instrumented as Featherweight's owner table is (T123_PLAN.md): a variable's
binding records whether it holds a reference (`own`), borrows one (`bor`), holds a scalar or
nothing, and every violation of the ownership discipline is an explicit stuck state of `step`
(a use of a consumed variable, a drop of a borrowed one, a leak at a return, a read of a freed
cell). The counting invariant is then a property of every run of every program
(`Counted.InvA`), and the validator's job is to show that an accepted program is never stuck
(`Counted.validate_sound`).
-/

namespace Counted

/-- The kind of a slot, a variable or a result: a scalar, or a reference to a cell whose
descriptor is `d` (D-RC-2). A descriptor is the list of its slots' kinds. -/
inductive Kind where
  | raw
  | ref (d : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A run-time word: a scalar or the address of a cell. -/
inductive Word where
  | raw (n : Int)
  | ref (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The addresses a word refers to. -/
def Word.refs : Word → List Nat
  | .raw _ => []
  | .ref a => [a]

/-- The addresses a list of fields refers to, one entry per reference slot. -/
def refsOf (ws : List Word) : List Nat := ws.flatMap Word.refs

/-- A cell: the uniform header (descriptor, count, immortal mark) and the fields. The count of an
immortal cell is never read or changed (literals, D-RC-1). -/
structure Cell where
  desc : Nat
  count : Nat
  immortal : Bool
  fields : List Word
  deriving DecidableEq, Repr

/-- The heap: `none` at an address never acquired or already freed. Addresses are never reused. -/
abbrev Heap := Nat → Option Cell

/-- What a variable holds: nothing, a scalar, one counted reference (`own`) or a borrowed
reference (`bor`, a parameter: the caller keeps the cell alive for the call). -/
inductive Bind where
  | none
  | raw (n : Int)
  | own (a : Nat)
  | bor (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The references a binding holds: one for `own`, none otherwise. -/
def Bind.owned : Bind → List Nat
  | .own a => [a]
  | _ => []

def Bind.isOwn : Bind → Bool
  | .own _ => true
  | _ => false

/-- The binding a returned word becomes in the receiving variable. -/
def Word.toBind : Word → Bind
  | .raw n => .raw n
  | .ref a => .own a

/-- Scalar operations (enough to branch and count). -/
inductive Prim where
  | add | sub | mul | lt | eq
  deriving DecidableEq, Repr

def Prim.eval : Prim → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0

/-- A call argument: borrowed for the call (`val`; a scalar is passed by value) or lent
(`loan`, a `mutable` argument: the owned value moves into the callee and back). -/
inductive Arg where
  | val (v : Nat)
  | loan (v : Nat)
  deriving DecidableEq, Repr

/-- OIR instructions. `t` is the variable defined. -/
inductive Instr where
  /-- `t = n` -/
  | raw (t : Nat) (n : Int)
  /-- `t = op(x, y)` on scalars -/
  | prim (t : Nat) (op : Prim) (x y : Nat)
  /-- `t = literal k`: an immortal cell of the literal pool; `t` owns it (dup and drop of an
  immortal cell change nothing) -/
  | const (t : Nat) (k : Nat)
  /-- `t = dup x`: `t` owns a new reference to `x`'s cell (or copies `x`'s scalar) -/
  | copy (t x : Nat)
  /-- `bind t ← x`: `x`'s reference moves to `t` -/
  | move (t x : Nat)
  /-- `drop x`: `x`'s reference goes to the release queue -/
  | drop (x : Nat)
  /-- `t = ctor(d, xs)`: `acquire` a cell with descriptor `d`; the fields are consumed -/
  | new (t : Nat) (d : Nat) (xs : List Nat)
  /-- `t = x.i`: `x` borrowed; the result is owned (the operation takes its own reference,
  D-RC-12) -/
  | get (t x i : Nat)
  /-- `t = x with i := y`: `x` and `y` consumed; in place when `isunique(x)`, else a copy
  (D-RC-4, docs/spec/design/rc_reliability.md §2.2) -/
  | update (t x i y : Nat)
  /-- `ts = f(args)`; on a panic the payload goes to `pv` and control to block `pb` -/
  | call (ts : List Nat) (f : Nat) (args : List Arg) (pv pb : Nat)
  deriving Repr

/-- Terminators. -/
inductive Term where
  | goto (b : Nat)
  /-- branch on a scalar: non-zero to `b1`, zero to `b2` -/
  | cbr (x b1 b2 : Nat)
  /-- return `xs` (consumed) -/
  | ret (xs : List Nat)
  /-- raise `x` (consumed): return to the caller's panic edge (D-RC-14) -/
  | panic (x : Nat)
  deriving Repr

structure Block where
  instrs : List Instr
  term : Term
  deriving Repr

/-- A parameter: borrowed (`loan = false`) or lent (`loan = true`, of a reference kind). -/
structure Param where
  v : Nat
  kind : Kind
  loan : Bool
  deriving Repr

/-- A function: its variables are `0 .. nvars - 1`; block 0 is the entry. -/
structure Fn where
  params : List Param
  results : List Kind
  nvars : Nat
  blocks : List Block
  deriving Repr

/-- A literal: an immortal cell of the literal pool, at the address equal to its index; its
reference fields name earlier literals. -/
structure Lit where
  desc : Nat
  fields : List Word
  deriving Repr

structure Prog where
  descs : List (List Kind)
  lits : List Lit
  fns : List Fn
  main : Nat
  panicKind : Kind
  deriving Repr

def Prog.slots (p : Prog) (d : Nat) : List Kind := p.descs.getD d []

/-! ## Machine states -/

/-- A frame: the function, its variables, the rest of the current block and its terminator.
A caller suspended in a call keeps the `call` instruction at the head of `rest`. -/
structure Frame where
  fn : Nat
  env : List Bind
  rest : List Instr
  term : Term
  deriving Repr

inductive Outcome where
  | returned (ws : List Word)
  | panicked (w : Word)
  deriving Repr

structure St where
  heap : Heap
  next : Nat
  /-- the release queue: references handed back, not yet counted down (docs/implement/rc_migration_plan.md §2.4) -/
  queue : List Nat
  /-- top first -/
  stack : List Frame
  fin : Option Outcome

inductive Res where
  | next (s : St)
  | done (o : Option Outcome)
  | stuck (msg : String)

/-! ## The Store's operations -/

def upd (h : Heap) (a : Nat) (c : Option Cell) : Heap := fun z => if z = a then c else h z

/-- `dup`: the count rises by one; an immortal (or absent) cell is unchanged. -/
def inc (h : Heap) (a : Nat) : Heap :=
  match h a with
  | some c => if c.immortal then h else upd h a (some { c with count := c.count + 1 })
  | none => h

def incAll (h : Heap) : List Nat → Heap
  | [] => h
  | a :: l => incAll (inc h a) l

/-- One step of the release queue's drain: count down the head; at zero the cell is freed and
its children's references join the queue. Releasing an absent cell is stuck (double free). -/
def drain (s : St) (a : Nat) (q : List Nat) : Option St :=
  match s.heap a with
  | none => none
  | some c =>
    if c.immortal then some { s with queue := q }
    else if c.count ≤ 1 then some { s with heap := upd s.heap a none, queue := refsOf c.fields ++ q }
    else some { s with heap := upd s.heap a (some { c with count := c.count - 1 }), queue := q }

/-! ## Variables -/

/-- Define `t` as `b`; overwriting a variable that holds a reference is a leak (stuck). -/
def defv (env : List Bind) (t : Nat) (b : Bind) : Option (List Bind) :=
  match env[t]? with
  | some (.own _) => none
  | some _ => some (env.set t b)
  | none => none

/-- Consume `x`'s reference. -/
def takeOwn (env : List Bind) (x : Nat) : Option (Nat × List Bind) :=
  match env[x]? with
  | some (.own a) => some (a, env.set x .none)
  | _ => none

def readRaw (env : List Bind) (x : Nat) : Option Int :=
  match env[x]? with
  | some (.raw n) => some n
  | _ => none

/-- The cell a variable refers to, owned or borrowed. -/
def readRef (env : List Bind) (x : Nat) : Option Nat :=
  match env[x]? with
  | some (.own a) => some a
  | some (.bor a) => some a
  | _ => none

/-- Consume a list of values (fields of a new cell, results of a return): a scalar is read, a
reference is moved out. -/
def takeVals (env : List Bind) : List Nat → Option (List Word × List Bind)
  | [] => some ([], env)
  | x :: xs =>
    match env[x]? with
    | some (.raw n) => (takeVals env xs).map fun r => (.raw n :: r.1, r.2)
    | some (.own a) => (takeVals (env.set x .none) xs).map fun r => (.ref a :: r.1, r.2)
    | _ => none

/-- Consume one value. -/
def takeVal (env : List Bind) (x : Nat) : Option (Word × List Bind) :=
  match env[x]? with
  | some (.raw n) => some (.raw n, env)
  | some (.own a) => some (.ref a, env.set x .none)
  | _ => none

/-- Define each of `ts` with the corresponding word. -/
def defvs (env : List Bind) : List Nat → List Word → Option (List Bind)
  | [], [] => some env
  | t :: ts, w :: ws => (defv env t w.toBind).bind fun e => defvs e ts ws
  | _, _ => none

/-- The lent variables of a call, in argument order. -/
def loanVars : List Arg → List Nat
  | [] => []
  | .loan v :: as => v :: loanVars as
  | .val _ :: as => loanVars as

/-- Bind a callee's parameters from the caller's arguments: a borrowed argument becomes a `bor`
binding (a scalar is copied), a loan moves the caller's reference into the callee. -/
def bindParams (env : List Bind) : List Param → List Arg → List Bind → Option (List Bind × List Bind)
  | [], [], cenv => some (env, cenv)
  | q :: qs, a :: as, cenv =>
    match q.loan, a with
    | false, .val v =>
      match env[v]? with
      | some (.raw n) => (defv cenv q.v (.raw n)).bind fun c => bindParams env qs as c
      | some (.own x) => (defv cenv q.v (.bor x)).bind fun c => bindParams env qs as c
      | some (.bor x) => (defv cenv q.v (.bor x)).bind fun c => bindParams env qs as c
      | _ => none
    | true, .loan v =>
      match takeOwn env v with
      | some (x, env') => (defv cenv q.v (.own x)).bind fun c => bindParams env' qs as c
      | none => none
    | _, _ => none
  | _, _, _ => none

/-- At an exit, consume the lent parameters (in parameter order): they go back to the caller. -/
def takeLoans (env : List Bind) : List Param → Option (List Nat × List Bind)
  | [] => some ([], env)
  | q :: qs =>
    if q.loan then
      match takeOwn env q.v with
      | some (x, env') => (takeLoans env' qs).map fun r => (x :: r.1, r.2)
      | none => none
    else takeLoans env qs

/-- Give the lent references back to the caller's variables. -/
def restoreLoans (env : List Bind) : List Nat → List Nat → Option (List Bind)
  | [], [] => some env
  | v :: vs, x :: xs => (defv env v (.own x)).bind fun e => restoreLoans e vs xs
  | _, _ => none

/-- No variable still holds a reference (else the exit leaks). -/
def noOwn (env : List Bind) : Bool := env.all fun b => !b.isOwn

/-! ## Steps -/

def setTop (s : St) (fr : Frame) (frs : List Frame) : St := { s with stack := fr :: frs }

/-- Go to block `b` of the frame's function. -/
def jump (p : Prog) (fr : Frame) (b : Nat) : Option Frame :=
  match p.fns[fr.fn]? with
  | some F =>
    match F.blocks[b]? with
    | some blk => some { fr with rest := blk.instrs, term := blk.term }
    | none => none
  | none => none

/-- One instruction of the top frame `fr` (whose `rest` is `i :: rest`). -/
def execInstr (p : Prog) (s : St) (fr : Frame) (frs : List Frame) (i : Instr) (rest : List Instr) :
    Option St :=
  let env := fr.env
  let cont (e : List Bind) : Frame := { fr with env := e, rest := rest }
  match i with
  | .raw t n => (defv env t (.raw n)).map fun e => setTop s (cont e) frs
  | .prim t op x y =>
    match readRaw env x, readRaw env y with
    | some m, some n => (defv env t (.raw (op.eval m n))).map fun e => setTop s (cont e) frs
    | _, _ => none
  | .const t k =>
    match s.heap k with
    | some c => if c.immortal then (defv env t (.own k)).map fun e => setTop s (cont e) frs else none
    | none => none
  | .copy t x =>
    match env[x]? with
    | some (.raw n) => (defv env t (.raw n)).map fun e => setTop s (cont e) frs
    | some (.own a) | some (.bor a) =>
      match s.heap a with
      | some _ => (defv env t (.own a)).map fun e => { setTop s (cont e) frs with heap := inc s.heap a }
      | none => none
    | _ => none
  | .move t x =>
    match takeOwn env x with
    | some (a, e1) => (defv e1 t (.own a)).map fun e => setTop s (cont e) frs
    | none => none
  | .drop x =>
    match takeOwn env x with
    | some (a, e1) => some { setTop s (cont e1) frs with queue := a :: s.queue }
    | none => none
  | .new t d xs =>
    match takeVals env xs with
    | some (ws, e1) =>
      (defv e1 t (.own s.next)).map fun e =>
        { setTop s (cont e) frs with
          heap := upd s.heap s.next (some ⟨d, 1, false, ws⟩), next := s.next + 1 }
    | none => none
  | .get t x i =>
    match readRef env x with
    | some a =>
      match s.heap a with
      | some c =>
        match c.fields[i]? with
        | some (.raw n) => (defv env t (.raw n)).map fun e => setTop s (cont e) frs
        | some (.ref b) =>
          match s.heap b with
          | some _ => (defv env t (.own b)).map fun e => { setTop s (cont e) frs with heap := inc s.heap b }
          | none => none
        | none => none
      | none => none
    | none => none
  | .update t x i y =>
    match takeOwn env x with
    | some (a, e1) =>
      match s.heap a with
      | some c =>
        match takeVal e1 y, c.fields[i]? with
        | some (w, e2), some old =>
          if c.immortal = false ∧ c.count = 1 then
            -- isunique: in place; the old field's reference goes to the queue
            (defv e2 t (.own a)).map fun e =>
              { setTop s (cont e) frs with
                heap := upd s.heap a (some { c with fields := c.fields.set i w }),
                queue := old.refs ++ s.queue }
          else
            -- shared: copy (dup the other fields), then drop the original
            (defv e2 t (.own s.next)).map fun e =>
              { setTop s (cont e) frs with
                heap := upd (incAll s.heap (refsOf (c.fields.set i (.raw 0)))) s.next
                  (some ⟨c.desc, 1, false, c.fields.set i w⟩),
                next := s.next + 1, queue := a :: s.queue }
        | _, _ => none
      | none => none
    | none => none
  | .call _ f args _ _ =>
    match p.fns[f]? with
    | some G =>
      match G.blocks[0]? with
      | some blk =>
        match bindParams env G.params args (List.replicate G.nvars .none) with
        | some (e1, cenv) =>
          some { s with stack := ⟨f, cenv, blk.instrs, blk.term⟩ :: { fr with env := e1 } :: frs }
        | none => none
      | none => none
    | none => none

/-- The terminator of the top frame. -/
def execTerm (p : Prog) (s : St) (fr : Frame) (frs : List Frame) : Term → Option St
  | .goto b => (jump p fr b).map fun g => setTop s g frs
  | .cbr x b1 b2 =>
    match readRaw fr.env x with
    | some n => (jump p fr (if n ≠ 0 then b1 else b2)).map fun g => setTop s g frs
    | none => none
  | .ret xs =>
    match p.fns[fr.fn]?, takeVals fr.env xs with
    | some F, some (ws, e1) =>
      match takeLoans e1 F.params with
      | some (ls, e2) =>
        if noOwn e2 then
          match frs with
          | [] => some { s with stack := [], queue := refsOf ws ++ ls ++ s.queue, fin := some (.returned ws) }
          | g :: gs =>
            match g.rest with
            | .call ts _ args _ _ :: rest' =>
              match defvs g.env ts ws with
              | some e3 => (restoreLoans e3 (loanVars args) ls).map fun e4 =>
                  { s with stack := { g with env := e4, rest := rest' } :: gs }
              | none => none
            | _ => none
        else none
      | none => none
    | _, _ => none
  | .panic x =>
    match p.fns[fr.fn]?, takeVal fr.env x with
    | some F, some (w, e1) =>
      match takeLoans e1 F.params with
      | some (ls, e2) =>
        if noOwn e2 then
          match frs with
          | [] => some { s with stack := [], queue := w.refs ++ ls ++ s.queue, fin := some (.panicked w) }
          | g :: gs =>
            match g.rest with
            | .call _ _ args pv pb :: _ =>
              match defv g.env pv w.toBind with
              | some e3 =>
                match restoreLoans e3 (loanVars args) ls with
                | some e4 => (jump p { g with env := e4 } pb).map fun g' => { s with stack := g' :: gs }
                | none => none
              | none => none
            | _ => none
        else none
      | none => none
    | _, _ => none

/-- One step: the release queue is drained before the next instruction runs (the model drains
eagerly; the run-time Store drains a fixed `k` per `acquire` and fully at task end, which changes
when cells are freed, not which). With no frame and an empty queue the run is done. -/
def step (p : Prog) (s : St) : Res :=
  match s.queue with
  | a :: q =>
    match drain s a q with
    | some s' => .next s'
    | none => .stuck "release of a cell that is not live"
  | [] =>
    match s.stack with
    | [] => .done s.fin
    | fr :: frs =>
      match fr.rest with
      | i :: rest =>
        match execInstr p s fr frs i rest with
        | some s' => .next s'
        | none => .stuck s!"instruction {repr i}"
      | [] =>
        match execTerm p s fr frs fr.term with
        | some s' => .next s'
        | none => .stuck s!"terminator {repr fr.term}"

/-! ## The initial state -/

/-- Every reference field of a literal names an earlier literal. -/
def litsAcyclic : Nat → List Lit → Bool
  | _, [] => true
  | k, l :: ls => (refsOf l.fields).all (· < k) && litsAcyclic (k + 1) ls

def initHeap (lits : List Lit) : Heap := fun a =>
  match lits[a]? with
  | some l => some ⟨l.desc, 0, true, l.fields⟩
  | none => none

def init (p : Prog) : Option St :=
  match p.fns[p.main]? with
  | some F =>
    match F.blocks[0]? with
    | some blk =>
      if F.params.isEmpty && litsAcyclic 0 p.lits then
        some { heap := initHeap p.lits, next := p.lits.length, queue := [],
               stack := [⟨p.main, List.replicate F.nvars .none, blk.instrs, blk.term⟩], fin := none }
      else none
    | none => none
  | none => none

/-- Run for at most `fuel` steps. -/
def runFrom (p : Prog) : Nat → St → Res
  | 0, s => .next s
  | n + 1, s =>
    match step p s with
    | .next s' => runFrom p n s'
    | r => r

def run (p : Prog) (fuel : Nat) : Res :=
  match init p with
  | some s => runFrom p fuel s
  | none => .stuck "initial state"

/-- The cells still live: the addresses below `next` with a cell. -/
def liveCells (s : St) : List Nat := (List.range s.next).filter fun a => (s.heap a).isSome

/-- Reachability by steps. -/
inductive Reach (p : Prog) : St → Prop where
  | init {s} : init p = some s → Reach p s
  | step {s s'} : Reach p s → step p s = .next s' → Reach p s'

end Counted
