// Package oir is the ownership IR of phase P4 (docs/implement/rc_migration_plan.md 1.3,
// 3.3 P4; docs/spec/design/rc_decisions.md D-RC-5 full ANF, D-RC-12 one calling convention,
// D-RC-14 panics by return): a typed A-normal form of each Brava function
// over numbered variables and basic blocks, with every ownership operation
// explicit (copy = dup, drop, move) and every panic edge an ordinary edge to
// a block of the function.
//
// The shape is the counted OIR of the Lean model (lean/featherweight/
// Counted/Model.lean, COUNTED.md), extended with the forms the Lean
// fragment does not have yet (docs/spec/design/rc_reliability.md 4.3: concurrency, closures
// and function values are calls under the one convention; Releasable values
// are linear). The validator (validate.go) is a port of the proved Lean
// validator (Counted/Validate.lean, W4 of docs/spec/design/rc_reliability.md section 3) and
// the exporter (export.go) writes the Lean fragment of a unit in the JSON
// shape `counted check` reads, so the two can be compared on the corpus.
//
// Pipeline (P4, shadow mode): Build (build.go: checked AST to OIR, without
// copies or drops; a construct outside the builder is a refusal with a
// reason) -> Insert (insert.go: copies where a consumed value is still
// needed, drops where an owned value dies, landing blocks on panic edges)
// -> Validate (independent). Nothing here emits code: under -oir=shadow the
// lowerer's output is unchanged (lower/oir_shadow.go).
//
// The ownership model (D-RC-12): every callable borrows its arguments and
// returns its results owned. A value is consumed only by a fixed
// instruction: a binding (move), a construction (a group, a variant, a
// union injection, a collection literal), a functional update, a return
// and a panic. Projections (a field, an element) return owned results: the
// operation takes its own reference (docs/spec/design/rc_reliability.md 2.2).
package oir

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Kind is a variable's or a result's kind: a scalar (Raw: integers,
// reals, Boolean, enumerations, code points, function values, Hardware
// words) or a counted reference to a value of descriptor D (Ref). A
// descriptor marked Linear describes a Releasable value: it is never
// copied (R-00-RC-9); its drop is its release.
type Kind struct {
	Ref bool
	D   int // descriptor index in the unit's table, when Ref
}

// Raw is the scalar kind.
var Raw = Kind{}

// RefTo returns the reference kind of descriptor d.
func RefTo(d int) Kind { return Kind{Ref: true, D: d} }

// Desc is a static descriptor (D-RC-2). The P4 table names one descriptor
// per static type; its slots are opaque to the shadow OIR, which reaches a
// value's parts only through operations (D-RC-12).
type Desc struct {
	Name   string
	Linear bool // a Releasable value (Linear rep of docs/implement/rc_migration_plan.md 1.3)
}

// Mode is how an instruction uses an operand.
type Mode uint8

const (
	Val     Mode = iota // borrowed for the instruction (a scalar is read)
	Consume             // the instruction takes the operand's reference
	Loan                // a `mutable` argument: moved into the callee and back (an in/out owned cell)
)

func (m Mode) String() string { return [...]string{"val", "consume", "loan"}[m] }

// Arg is an operand.
type Arg struct {
	V int
	M Mode
}

// Opcode of an instruction.
type Opcode uint8

const (
	IConst Opcode = iota // T[0] = a literal: a scalar, or an immortal heap value (owned; dup and drop change nothing)
	ICopy                // T[0] = dup Args[0] (owned), or a scalar copy
	IMove                // T[0] <- Args[0]: the reference moves
	IDrop                // Args[0]'s reference goes back to the Store
	IOp                  // T = Class/What(Args): borrows Val args, takes Consume args, lends Loan args; results owned
)

var opNames = [...]string{"const", "copy", "move", "drop", "op"}

func (o Opcode) String() string { return opNames[o] }

// Class classifies an IOp for the statistics and the future emitter. The
// ownership meaning of an IOp is its operands' modes and its results'
// kinds alone, never its class or its name (W5, docs/spec/design/rc_reliability.md 3).
type Class uint8

const (
	CCall    Class = iota // a call of a declared function (user, library, external, constructor)
	CCallInd              // a call through a function value
	CNew                  // a construction: group, data variant, union injection, collection literal (fields consumed)
	CUpdate               // a functional update: copy-with-changes, an element or field store (the D-RC-4 rewrite)
	CGet                  // a projection: a field, an element, a payload (owned result)
	CPrim                 // an operator or a built-in operation on its operands
	CCheck                // a run-time check: require, ensure, assert, a range check at a binding
	CIter                 // the iteration protocol of a `for` (iterator, next)
	CRecv                 // a value the runtime hands over: a select's receive, a panic record's payload
)

var classNames = [...]string{"call", "callind", "new", "update", "get", "prim", "check", "iter", "recv"}

func (c Class) String() string { return classNames[c] }

// Instr is one instruction. An instruction that may raise (Raise) has a
// panic edge: on a panic nothing it would consume is consumed, its results
// are not defined, the panic record is bound to PV and control goes to
// block PB (D-RC-14: a panic edge is an ordinary edge).
type Instr struct {
	Op    Opcode
	T     []int // variables defined
	Args  []Arg
	Class Class
	What  string // the operation, for dumps and diagnostics only
	Raise bool
	PV    int
	PB    int
	// Takes: on the panic edge too, the instruction has taken its Consume
	// operands: an owned parameter is its callee's from the call, which
	// releases it if it panics before moving it on. A constructor's
	// Releasable parameter (R-15-WITH-22; R-15-WITH-20, R-07-CTOR-9) and a
	// counted parameter the callee takes by move (finding #1277, owned
	// parameters). The one exception to "a panic edge consumes nothing":
	// it is set only on an instruction all of whose Consume operands are
	// such parameters.
	Takes bool
	// Sole is, on a call `x = f(…, x, …)`, one plus the index of the
	// parameter that takes the rebound variable by move (oir/sole.go,
	// finding #2285): the emitter calls the callee's sole variant. 0 on
	// every other instruction.
	Sole int
	// Unique: a `store-element` inside a loop whose `make-unique` before
	// the loop made the list's holding sole, which nothing in the loop can
	// share (fbuild.hoistUnique, finding #2178): the store is in place,
	// with no count test and no copy path. On a `get` "index" it marks a
	// read of such a list: its length, data and width are the loop's
	// (the emitter's cached words, oirEmitter.pins)
	Unique bool
	// Pin: the loop's make-unique (its own number, on the make-unique and
	// on the loop's flagged accesses alike): the words the emitter keeps
	// for that list in that loop
	Pin       int
	Src       parse.Node
	Inline    *InlineCall
	ScopeCopy *ScopeCopy
	// Word, with HasWord, is an IConst's scalar value folded by the
	// compile-time evaluator (a constant computed through calls, finding
	// #1090): the emitter stores it where Src would be evaluated.
	Word     int64
	HasWord  bool
	WordType *check.TypeInfo
	// Static, with WordType, is an IConst's value of a type held in a
	// register as an aggregate, the compile-time evaluator's result as
	// static data: a range value (two bounds) or an optional of a scalar
	// (`{i1, T}`; findings #1475, #1476).
	Static *check.StaticValue
	// Pos is, for a call, the operand variable of each source argument
	// in order (-1 for an argument that is not a value: an element-bound
	// expression), before Args drops repeated reads: the emitter's map
	// from the call's parameters to its operands. Ownership reads Args
	// only.
	Pos []int
	// Res is, for `prim:ret-make` (a return's result made inside a `try`
	// or `with` body, #1067), the index of the function's result it makes.
	Res int
	// BindType is the destination type of a binding in a fused producer.
	BindType *check.TypeInfo
	// Rets is, for `check:ensure`, the function's result variables the
	// postcondition reads as `f'result`: the check runs at the return,
	// which may sit inside `with` or `try` bodies, where the terminator
	// that follows is not in the check's own block (#1297).
	Rets []int
	// NoCheck: on an instruction of the fast copy of a versioned loop
	// (loops.go), every run-time check the instruction would make is
	// discharged by a test of the loop's decision blocks (a pre-test before
	// the loop, a post-test after it): the emitter makes none of them
	NoCheck bool
	// WidthKnown: on an element access or a list walk of the fast copy, the
	// list's slot width is the element type's static one (the loop's width
	// pre-test, prim:lr-tag, holds), so the access makes no width test
	WidthKnown bool
	// Limit is, on the loop-test primitives (prim:lr-trip), the bound the
	// test compares with
	Limit int64
	// Aux, Strict, FLo, FHi, FM are the other parameters of the loop-test
	// primitives: an index offset (lr-index, lr-gpos), a strict guard (`<`),
	// and the float budget's bounds and per-iteration magnitude (lr-budget)
	Aux          int64
	Strict       bool
	FLo, FHi, FM float64
	// Dbl: on a Real `binary` `(2.0 * a) * b` (LR11): the operands are a and
	// b, and the emitter computes `a * (b + b)`, which rounds the same real
	// product once (scaling by two is exact)
	Dbl bool
	// Chunk: on an `iter:next` of the fast copy of a versioned loop in a unit
	// that starts tasks (loops.go, the chunked preempt point): the step ends
	// at the end of the chunk `iter:chunk` chose, not at the range's end
	Chunk bool
	// Fields names, for a take (`get:take-apart`, rule T, take.go), the field
	// each result but the last (the token) holds, and for a rebuild
	// (`new:reuse`) the field each operand after the first (the token)
	// fills: every field of the class, once.
	Fields []string
	// Kept names, for a take and each of its rebuilds, the fields the
	// rebuilds put back unchanged (take.go, keepUnchanged): on the sole
	// holder's path the take leaves them in the cell (each such result is
	// null, or an unread word) and the rebuild does not write them; the
	// copy path copies them as any other field.
	Kept []string
}

// The operations of rule T (docs/implement/ir_codegen_review.md 5.7;
// take.go), ordinary IOps whose ownership meaning is their operands' modes
// and results' kinds (W5):
//
//	%f1, …, %fk, %tok = op get:take-apart consume %x
//	    x, an object of a class, is taken apart: when x is its object's
//	    sole holder, each named field's reference moves into its result
//	    (the field is cleared), every other counted field is released, and
//	    %tok is the cell; otherwise each result is a copy of its field, x's
//	    reference is given back and %tok is null. Raises nothing.
//	%y = op new:reuse consume %tok, f1, …, fn
//	    a construction of the class into the token's cell, every field
//	    written; with a null token a fresh object (it raises, as any
//	    allocation: AllocationFailure).
//	drop consume %tok
//	    the token's drop frees the cell alone (its fields were moved out).
//
// A token is a variable of the descriptor TokenDesc: never copied
// (Validate), consumed once, by a rebuild or its drop.

// TokenDesc is the descriptor name of a take's token.
const TokenDesc = "Token"

// IsToken reports whether k is a take's token kind in u.
func (u *Unit) IsToken(k Kind) bool {
	return k.Ref && k.D < len(u.Descs) && u.Descs[k.D].Name == TokenDesc
}

// LoopKind tells a recorded loop's form.
type LoopKind uint8

const (
	LoopFor   LoopKind = iota // a `for`: Iter and Next are its iterator and its step
	LoopWhile                 // a `while` or a `loop`
)

// Loop is a loop as the builder made it (fbuild.iterateAfterSource, loop):
// the block that holds the iterator (Pre), the head, the body's first
// block, the block that ends the iteration (Cont, the preempt point and the
// back edge) and the exit. Block numbers are those of the function as
// built, before Insert (loops.go versions the loop there).
type Loop struct {
	Kind                        LoopKind
	Iter, Next                  *Instr
	IterVar                     int
	Pre, Head, Body, Cont, Exit int
	Src                         parse.Node
}

// TermTag is a terminator kind.
type TermTag uint8

const (
	TGoto   TermTag = iota // to To[0]
	TCbr                   // X (a scalar) non-zero to To[0], else To[1]
	TSwitch                // dispatch on X (read, borrowed) to one of To
	TRet                   // return Xs (consumed): the function's results
	TPanic                 // raise X (consumed, the panic record): return to the caller's panic edge
)

var termNames = [...]string{"goto", "cbr", "switch", "ret", "panic"}

// Term ends a block.
type Term struct {
	Tag       TermTag
	X         int
	Xs        []int
	To        []int
	Src       parse.Node
	Inline    *InlineCall
	ScopeCopy *ScopeCopy
	// InTry: a `ret` inside the body of a `try` or a `with` (a raise while
	// its results are made belongs to that body's handler, which the
	// terminator does not name)
	InTry bool
}

// InlineCall identifies a source producer executed inside its consumer.
type InlineCall struct {
	Decl   *parse.FunctionDecl
	At     parse.Node
	Parent *InlineCall
}

// ScopeCopy distinguishes generated copies of one lexical consumer body.
type ScopeCopy struct {
	Span   parse.Span
	Parent *ScopeCopy
}

type InlineArgs struct {
	Call *InlineCall
	Vars []int
}

// HandlerBinding names a payload or diagnostic record in its lexical scope.
type HandlerBinding struct {
	Var       int
	Name      parse.Ident
	Scope     parse.Node
	Inline    *InlineCall
	ScopeCopy *ScopeCopy
}

// Block is a basic block; Blocks[0] of a function is its entry.
type Block struct {
	Name   string
	Instrs []*Instr
	Term   Term
	// CtxPV, CtxPB: where a raise of the block's code goes, as the builder
	// knew it when it added the block's first instruction: the innermost
	// handler's panic record and block, or (CtxPB == -1) the function's
	// panic exit. Insertion reads it for the release a Releasable's drop
	// becomes (finding #1069). CtxSet is false for a block the builder put
	// no instruction in; CtxMixed marks a block holding code of two
	// contexts (no context then).
	CtxPV, CtxPB     int
	CtxSet, CtxMixed bool
}

// Succs returns the normal successors of b (panic edges excluded).
func (b *Block) Succs() []int {
	switch b.Term.Tag {
	case TGoto, TCbr, TSwitch:
		return b.Term.To
	}
	return nil
}

// Param is a parameter: borrowed (D-RC-12), or a loan (a `mutable`
// parameter: owned in the callee and given back at each exit), or owned
// (Own: a Releasable a constructor takes by move, R-15-WITH-22; the one
// parameter the callee consumes, outside the Lean fragment).
type Param struct {
	V    int
	Kind Kind
	Loan bool
	Own  bool
	// TypeArg: a parameter introducing a type parameter; its slot carries
	// no value
	TypeArg bool
}

// Var describes a variable.
type Var struct {
	Name string
	Kind Kind
	// Bounded: a local of a bounded type, which the emitter may keep as a
	// frame block (R-17-BOUNDED-2): a copy of it onto the heap may raise
	// AllocationFailure, so a copy Insert makes of it has a panic edge
	Bounded bool
}

// Func is the OIR of one function.
type Func struct {
	Name    string
	Params  []Param
	Results []Kind
	Vars    []Var
	Blocks  []*Block
	// PanicKind is the kind of a panic record (the unit's descriptor
	// "PanicRecord"): every panic edge binds an owned one.
	PanicKind Kind
	// Decl is the source declaration (nil for hand-built test IR).
	Decl *parse.FunctionDecl
	// InlineArgs identifies the captured parameter slots in each inlined producer.
	InlineArgs      []InlineArgs
	HandlerBindings []HandlerBinding
	// FusedYieldLoops identifies direct loops emitted with a qualified producer.
	FusedYieldLoops map[*parse.ForStmt]*parse.FunctionDecl
	// OldValues maps contract parameter names to their entry snapshots.
	OldValues map[string]int
	// OldFields holds the field snapshots read by debug postconditions.
	OldFields map[*parse.MemberExpr]int
	// Loops are the loops the builder recorded (loops.go reads them)
	Loops []*Loop
	// Poly counts the values the builder found untyped and took as
	// counted values of an unknown representation (build.go, poly).
	Poly int
}

// NewVar adds a variable and returns its number.
func (f *Func) NewVar(name string, k Kind) int {
	f.Vars = append(f.Vars, Var{Name: name, Kind: k})
	return len(f.Vars) - 1
}

// NewBlock adds a block and returns its index.
func (f *Func) NewBlock(name string) int {
	f.Blocks = append(f.Blocks, &Block{Name: name})
	return len(f.Blocks) - 1
}

// Unit is the OIR of a compilation unit: its descriptor table and its
// functions.
type Unit struct {
	Name  string
	Descs []Desc
	Funcs []*Func
	descs map[string]int
}

// Desc returns the index of the descriptor named name, adding it.
func (u *Unit) Desc(name string, linear bool) int {
	if u.descs == nil {
		u.descs = map[string]int{}
	}
	if d, ok := u.descs[name]; ok {
		return d
	}
	u.Descs = append(u.Descs, Desc{Name: name, Linear: linear})
	u.descs[name] = len(u.Descs) - 1
	return len(u.Descs) - 1
}

// Linear reports whether k is a Releasable value's kind.
func (u *Unit) Linear(k Kind) bool { return k.Ref && k.D < len(u.Descs) && u.Descs[k.D].Linear }

// Stats are a function's instruction counts.
type Stats struct {
	Instrs, Copies, Drops, Moves, Ops, PanicEdges, Blocks int
}

// Count returns f's instruction counts.
func (f *Func) Count() Stats {
	var s Stats
	s.Blocks = len(f.Blocks)
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			s.Instrs++
			switch in.Op {
			case ICopy:
				s.Copies++
			case IDrop:
				s.Drops++
			case IMove:
				s.Moves++
			case IOp:
				s.Ops++
			}
			if in.Raise {
				s.PanicEdges++
			}
		}
	}
	return s
}

// ---- text form -----------------------------------------------------------

func (f *Func) vname(v int) string {
	if v >= 0 && v < len(f.Vars) && f.Vars[v].Name != "" {
		return fmt.Sprintf("%%%d.%s", v, f.Vars[v].Name)
	}
	return fmt.Sprintf("%%%d", v)
}

func (k Kind) String() string {
	if !k.Ref {
		return "raw"
	}
	return fmt.Sprintf("ref%d", k.D)
}

// Dump renders f as text.
func (f *Func) Dump() string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "func %s(", f.Name)
	for i, p := range f.Params {
		if i > 0 {
			sb.WriteString(", ")
		}
		mode := "&"
		if p.Loan {
			mode = "mutable "
		}
		fmt.Fprintf(&sb, "%s%s:%s", mode, f.vname(p.V), p.Kind)
	}
	sb.WriteString(")")
	for _, r := range f.Results {
		sb.WriteString(" " + r.String())
	}
	sb.WriteString("\n")
	for bi, b := range f.Blocks {
		fmt.Fprintf(&sb, "b%d %s:\n", bi, b.Name)
		for _, in := range b.Instrs {
			sb.WriteString("  " + f.InstrString(in) + "\n")
		}
		sb.WriteString("  " + f.TermString(&b.Term) + "\n")
	}
	return sb.String()
}

// InstrString renders one instruction.
func (f *Func) InstrString(in *Instr) string {
	var sb strings.Builder
	for i, t := range in.T {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(f.vname(t))
	}
	if len(in.T) > 0 {
		sb.WriteString(" = ")
	}
	sb.WriteString(in.Op.String())
	if in.Op == IOp {
		fmt.Fprintf(&sb, " %s:%s", in.Class, in.What)
	} else if in.Op == IConst && in.What != "" {
		fmt.Fprintf(&sb, " %q", in.What)
	}
	for _, a := range in.Args {
		if a.M == Val {
			sb.WriteString(" " + f.vname(a.V))
		} else {
			sb.WriteString(" " + a.M.String() + " " + f.vname(a.V))
		}
	}
	if in.Raise {
		fmt.Fprintf(&sb, "  ; panic %s -> b%d", f.vname(in.PV), in.PB)
	}
	return sb.String()
}

// TermString renders a terminator.
func (f *Func) TermString(t *Term) string {
	var sb strings.Builder
	sb.WriteString(termNames[t.Tag])
	switch t.Tag {
	case TCbr, TSwitch, TPanic:
		sb.WriteString(" " + f.vname(t.X))
	case TRet:
		for _, x := range t.Xs {
			sb.WriteString(" " + f.vname(x))
		}
	}
	for _, b := range t.To {
		fmt.Fprintf(&sb, " b%d", b)
	}
	return sb.String()
}
