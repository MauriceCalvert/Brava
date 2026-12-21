package check

// Compile-time evaluator (CTE) — finding #57 M1.
//
// Scope (M1): a standalone, unwired AST interpreter for the pure
// closed-form subset of Brava expressions. Supports literals,
// identifier resolution against an environment, unary / binary
// arithmetic, comparison, boolean operators, range literals, and
// parenthesised expressions. Does NOT support: statements,
// function calls, composite-value construction, member / index
// access, type attributes — those land in M2 (control flow +
// function calls) and M3 (composite values + attributes). Not
// invoked from any caller; module is dead code from ci.bat's
// perspective until M4 wires it into the constant-initialiser
// resolution path.
//
// The interpreter is deliberately conservative about overflow,
// precision, and FP semantics: M1 uses native Go int64 / float64
// arithmetic without trapping; M4 will layer a step counter and
// the spec-mandated bit-exact approximate-real evaluation rules
// on top. Overflow / divide-by-zero / step-limit-exceeded surface
// as cteError values so the wire-in pass can map them to the
// E_CTE_STEP_LIMIT / E_RANGE_OVERFLOW diagnostic codes.

import (
	"fmt"
	"math"
	"math/big"
	"strings"
	"unicode/utf8"

	"bravac/parse"
	"bravac/scan"
)

// cteValueKind tags the active arm of a cteValue. Values are
// immutable; the interpreter never mutates a cteValue in place.
type cteValueKind int

const (
	cvInvalid cteValueKind = iota
	cvInt
	cvReal
	cvBool
	cvString
	cvChar
	cvRange
	cvGroup // M3: named group instance with field bindings
	cvList  // M3: ordered list of cteValues
	cvEnum  // M3: enum variant — typeName + ordinal + variantName
	cvSet   // a Set: items ascending, without repeats
	cvMap   // a Map: items are the keys ascending, vals their values
	cvDec   // a delta (exact decimal) value: dec scaled by 10^dscale
	cvNone  // NONE: the absent value of an optional `@T`
	cvFunc  // a function value: its declaration (fn)
	cvTuple // the several results of a function: items
)

// cteValue is the interpreter's value representation. Each arm
// uses a dedicated field; the kind tag selects which is live.
// Tagged-union form (versus interface{}) keeps allocation off
// the heap for the scalar arms and makes the dispatch arms easy
// to read.
type cteValue struct {
	kind cteValueKind
	i    int64
	// n is the exact value of a cvInt that does not fit int64 (nil
	// otherwise, then i is the value): R-12-CONST-6 integers are exact.
	n  *big.Int
	f  float64
	b  bool
	s  string
	c  rune
	lo int64
	hi int64
	// M3 composite arms.
	typeName string              // cvGroup, cvEnum — source-level type name
	fields   map[string]cteValue // cvGroup
	items    []cteValue          // cvList, cvSet; a cvMap's keys
	vals     []cteValue          // cvMap: the value of items[i]
	// cvDec: the exact value is dec / 10^dscale (R-02-DELTA-1).
	dec    *big.Int
	dscale int
	// cvFunc: the function the value names, its symbol (the type of its
	// signature), and whether it is wrapped to take and give a Parse
	// ParsedValue (map's operand, lower.valueAdapterOf).
	fn    *parse.FunctionDecl
	fsym  *Symbol
	adapt bool
	// kernel marks the CPU runner of the kernel fn (§17.48,
	// R-17-KERNEL-11): the lowerer emits its decoder and loop
	// (lower.kernelRunnerRecord).
	kernel bool
}

func cteInt(n int64) cteValue { return cteValue{kind: cvInt, i: n} }

// cteBigInt wraps an exact integer, in the int64 arm when it fits.
func cteBigInt(b *big.Int) cteValue {
	if b.IsInt64() {
		return cteInt(b.Int64())
	}
	return cteValue{kind: cvInt, n: new(big.Int).Set(b)}
}

// bigVal is a cvInt's exact value.
func (v cteValue) bigVal() *big.Int {
	if v.n != nil {
		return v.n
	}
	return big.NewInt(v.i)
}

// cteIntFromText parses an integer literal's text exactly.
func cteIntFromText(text string) cteValue {
	clean := strings.ReplaceAll(text, "_", "")
	base := 10
	switch {
	case strings.HasPrefix(clean, "0x") || strings.HasPrefix(clean, "0X"):
		base, clean = 16, clean[2:]
	case strings.HasPrefix(clean, "0b") || strings.HasPrefix(clean, "0B"):
		base, clean = 2, clean[2:]
	case strings.HasPrefix(clean, "0o") || strings.HasPrefix(clean, "0O"):
		base, clean = 8, clean[2:]
	}
	b, ok := new(big.Int).SetString(clean, base)
	if !ok {
		return cteInt(0)
	}
	return cteBigInt(b)
}

// cteCmpInt orders two cvInt values exactly.
func cteCmpInt(a, b cteValue) int {
	if a.n == nil && b.n == nil {
		switch {
		case a.i < b.i:
			return -1
		case a.i > b.i:
			return 1
		}
		return 0
	}
	return a.bigVal().Cmp(b.bigVal())
}

func cteReal(f float64) cteValue  { return cteValue{kind: cvReal, f: f} }
func cteBool(b bool) cteValue     { return cteValue{kind: cvBool, b: b} }
func cteString(s string) cteValue { return cteValue{kind: cvString, s: s} }
func cteChar(c rune) cteValue     { return cteValue{kind: cvChar, c: c} }
func cteRange(lo, hi int64) cteValue {
	return cteValue{kind: cvRange, lo: lo, hi: hi}
}
func cteGroup(name string, fields map[string]cteValue) cteValue {
	return cteValue{kind: cvGroup, typeName: name, fields: fields}
}
func cteList(items []cteValue) cteValue {
	return cteValue{kind: cvList, items: items}
}
func cteEnum(typeName, variantName string, ordinal int64) cteValue {
	return cteValue{kind: cvEnum, typeName: typeName, s: variantName, i: ordinal}
}

// cteEnv is a lexically-scoped environment of name → value
// bindings. Lookup walks up the parent chain; missing names
// surface as cteUnboundIdent.
//
// cr (M2 addition) is the CheckResult shared across the entire
// interpretation; CallExpr lowering consults cr.Refs / cr.Overload
// to resolve the callee to a *parse.FunctionDecl and cr.PurityOf
// to enforce the pure-callee gate. Inherited verbatim by child
// envs (function-frame scopes share the same cr as the calling
// scope). M1-shape callers pass cr=nil and avoid CallExpr.
type cteEnv struct {
	parent *cteEnv
	binds  map[string]cteValue
	cr     *CheckResult
	state  *cteState
	// fn is the function whose frame this env belongs to (nil at the
	// top level): its scope names the declared types of parameters and
	// locals for the binding-time checks (R-12-CONST-6).
	fn *parse.FunctionDecl
	// types are the declared types of the locals this block declared
	// (cteBindLocal): a local of a nested block is not in the function
	// scope's symbols, so its binding checks read it from here.
	types map[string]*TypeInfo
}

// declType is the declared type of a parameter or local of the frame's
// function, nil when the evaluator has no record of it (a local of a
// nested block: no check is applied, the run-time check stands).
func (e *cteEnv) declType(name string) *TypeInfo {
	for cur := e; cur != nil; cur = cur.parent {
		if t, ok := cur.types[name]; ok {
			return t
		}
	}
	if e == nil || e.cr == nil || e.fn == nil {
		return nil
	}
	sc := e.cr.Scopes[e.fn]
	if sc == nil {
		return nil
	}
	if syms := sc.Symbols[name]; len(syms) > 0 && syms[0] != nil {
		return syms[0].Type
	}
	return nil
}

// bindChecked binds name to v after the binding-time check of its
// declared type.
func (e *cteEnv) bindChecked(name string, v cteValue) *cteError {
	v, err := cteBindCheck(v, e.declType(name))
	if err != nil {
		return err
	}
	e.bind(name, v)
	return nil
}

// cteState (M4) holds the mutable step counter for a single CTE
// interpretation. defaultCTEStepLimit (10_000_000) matches the spec
// §12.9.1 R-12-CONST-5 recommendation. stepLimit <= 0 disables the
// check (unbounded run — used by M1-shape unit tests that pre-date
// the counter).
type cteState struct {
	steps     int64
	stepLimit int64
	// allocs counts allocation units created (R-12-CONST-10);
	// allocLimit <= 0 disables the check.
	allocs     int64
	allocLimit int64
	// hints maps a constructor whose own type the checker left without
	// its members' types (a literal in a function's return, a local's
	// initialiser, a constant's initialiser, or nested in a constructor
	// that has such a type: List(Set(...)), Map(k = Set(...)), a group
	// field) to the context's declared type for it (cteBuildSet,
	// cteBuildMap, hintArgs).
	hints map[parse.Expr]*TypeInfo
	// funcIDs numbers the functions Parse's thunk_word has named, from
	// 1: a rule's identity (R-17-GRAMMAR-1).
	funcIDs map[*parse.FunctionDecl]int64
	// home is the CheckResult the evaluation started in: a function value
	// of that unit called from another unit's frame (a Parse rule
	// function) runs in it.
	home *CheckResult
	// debugger marks an evaluation for a debugger watch over values read
	// at a stop (debug_eval.go): every operation completes with the
	// program's outcome, a conversion out of its type's range included,
	// where a constant's folding would leave it to the run-time path.
	debugger bool
}

// debugging reports an evaluation for a debugger watch.
func (e *cteEnv) debugging() bool { return e != nil && e.state != nil && e.state.debugger }

// hintCall records ti as the declared type of the constructor x when x is
// a call (the only form that reads it).
func (e *cteEnv) hintCall(x parse.Expr, ti *TypeInfo) {
	if _, ok := x.(*parse.CallExpr); ok && ti != nil {
		if e.state.hints == nil {
			e.state.hints = map[parse.Expr]*TypeInfo{}
		}
		e.state.hints[x] = ti
	}
}

// hintArgs hands the member types of the constructor x, whose type is ti
// (a List, Set or Map; a group's fields), to its arguments: a Set or Map
// nested in it is typed by the position it stands in.
func (e *cteEnv) hintArgs(x *parse.CallExpr, ti *TypeInfo) {
	if ti == nil || e.state == nil {
		return
	}
	switch ti.Kind {
	case TkSequence, TkSet:
		elem := staticListElem(ti)
		for _, a := range x.Args {
			e.hintCall(a.Value, elem)
		}
	case TkCollection:
		kt, vt := ti.Key, ti.Value
		if kt == nil && len(ti.Params) >= 2 {
			kt, vt = ti.Params[0], ti.Params[1]
		}
		for _, a := range x.Args {
			e.hintCall(a.Value, vt)
			if a.KeyExpr != nil {
				e.hintCall(a.KeyExpr, kt)
			}
		}
	case TkGroup:
		for i, a := range x.Args {
			if a.Name.Name != "" {
				e.hintCall(a.Value, cteFieldType(ti, a.Name.Name))
			} else if i < len(ti.Fields) {
				e.hintCall(a.Value, ti.Fields[i].Type)
			}
		}
	}
}

// callType is the type of the constructor x: its context's declared type
// when it has one (the checker leaves a Set or Map there without members),
// else the checker's.
func (e *cteEnv) callType(x *parse.CallExpr) *TypeInfo {
	if h := e.state.hints[x]; h != nil {
		return h
	}
	return e.cr.TypeOf[x]
}

// defaultCTEAllocationLimit is the normative per-constant allocation
// budget, 2^26 units (R-12-CONST-10).
const defaultCTEAllocationLimit int64 = 1 << 26

// defaultCTEStepLimit is the spec-recommended cap (§12.9.1
// R-12-CONST-5). The wire-in path (foldConstInits in cte_wire.go)
// uses this default; tests that want a tighter cap call
// newCTEEnvWithLimit.
const defaultCTEStepLimit int64 = 10_000_000

func newCTEEnv(parent *cteEnv) *cteEnv {
	var cr *CheckResult
	var st *cteState
	var fn *parse.FunctionDecl
	if parent != nil {
		cr = parent.cr
		st = parent.state
		fn = parent.fn
	}
	return &cteEnv{parent: parent, binds: make(map[string]cteValue), cr: cr, state: st, fn: fn}
}

// newCTEEnvWithCR creates a top-level env bound to a specific
// CheckResult. M2+ entry point — call this for any interpretation
// that may hit a CallExpr. The fresh cteState carries the default
// step limit; pass a smaller limit via newCTEEnvWithLimit when a
// test wants to exercise the abort path.
func newCTEEnvWithCR(cr *CheckResult) *cteEnv {
	return &cteEnv{
		binds: make(map[string]cteValue),
		cr:    cr,
		state: &cteState{stepLimit: defaultCTEStepLimit},
	}
}

// newCTEEnvWithLimit (M4) is newCTEEnvWithCR plus an explicit step
// limit. stepLimit <= 0 disables the check (unbounded). Used by the
// foldConstInits wire-in (defaultCTEStepLimit) and by unit tests
// that exercise cteStepLimit.
func newCTEEnvWithLimit(cr *CheckResult, stepLimit int64) *cteEnv {
	return &cteEnv{
		binds: make(map[string]cteValue),
		cr:    cr,
		state: &cteState{stepLimit: stepLimit, home: cr},
	}
}

// tickStep (M4) increments env.state.steps and returns a cteStepLimit
// error when the limit is reached. Called at the top of every
// cteInterpret / cteInterpretStmt invocation so both expression
// and statement nesting count toward the cap. Envs with state == nil
// (M1-shape direct unit tests) run unbounded.
func (e *cteEnv) tickStep() *cteError {
	if e == nil || e.state == nil {
		return nil
	}
	e.state.steps++
	if e.state.stepLimit > 0 && e.state.steps > e.state.stepLimit {
		return cteErr(cteStepLimit, "cte: step limit %d exceeded", e.state.stepLimit)
	}
	return nil
}

// rebind updates an existing binding, walking parent scopes to
// find the defining frame. New M2 callers: NameBindStmt
// (assignment) and CompoundAssignStmt re-bind into the innermost
// scope that declared the name, mirroring spec semantics for
// mutable locals.
func (e *cteEnv) rebind(name string, v cteValue) bool {
	for cur := e; cur != nil; cur = cur.parent {
		if _, ok := cur.binds[name]; ok {
			cur.binds[name] = v
			return true
		}
	}
	return false
}

func (e *cteEnv) bind(name string, v cteValue) {
	e.binds[name] = v
}

func (e *cteEnv) lookup(name string) (cteValue, bool) {
	for cur := e; cur != nil; cur = cur.parent {
		if v, ok := cur.binds[name]; ok {
			return v, true
		}
	}
	return cteValue{}, false
}

// cteError categorises an interpreter failure. The M4 wire-in
// maps each kind to a diagnostic code.
type cteErrorKind int

const (
	cteUnsupported cteErrorKind = iota
	cteUnboundIdent
	cteTypeMismatch
	cteDivByZero
	cteStepLimit  // M4 emits; M1 does not count steps yet
	ctePanic      // R-12-CONST-8: the evaluated code panicked (E_CTE_PANIC)
	cteAllocLimit // R-12-CONST-10: allocation budget exceeded (E_CTE_ALLOCATION_LIMIT)
)

type cteError struct {
	kind cteErrorKind
	msg  string
	// panicType names the panic's type for a ctePanic error (e.g.
	// IndexOutOfRange, or a user payload group).
	panicType string
}

func (e *cteError) Error() string { return e.msg }

// ctePanicErr is a panic raised by the evaluated code itself (an index
// out of range, an explicit `panic`): R-12-CONST-8 makes it the compile
// error E_CTE_PANIC.
func ctePanicErr(panicType, format string, args ...any) *cteError {
	return &cteError{kind: ctePanic, msg: fmt.Sprintf(format, args...), panicType: panicType}
}

// renderCallTarget renders a call's callee (`Offline`, `Pkg.Offline`).
func renderCallTarget(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		return renderCallTarget(x.Object) + "." + x.Member.Name
	}
	return "?"
}

// allocate charges n allocation units to the evaluation (R-12-CONST-10)
// and returns cteAllocLimit once the budget is exceeded. Envs without
// state (direct unit tests) run unbounded.
func (e *cteEnv) allocate(n int64) *cteError {
	if e == nil || e.state == nil || e.state.allocLimit <= 0 {
		return nil
	}
	e.state.allocs += n
	if e.state.allocs > e.state.allocLimit {
		return cteErr(cteAllocLimit, "cte: allocation limit %d exceeded", e.state.allocLimit)
	}
	return nil
}

func cteErr(kind cteErrorKind, format string, args ...any) *cteError {
	return &cteError{kind: kind, msg: fmt.Sprintf(format, args...)}
}

// cteInterpret evaluates an expression against an environment.
// Returns (value, nil) on success or (zero, cteError) on failure.
// M1 covers literals, identifier lookup, unary / binary operators
// over numeric and boolean operands, range literals, and
// parenthesised expressions. Any other AST node returns
// cteUnsupported so the M4 wire-in can fall back to runtime-init.
func cteInterpret(env *cteEnv, e parse.Expr) (cteValue, *cteError) {
	v, err := cteInterpretNode(env, e)
	if err != nil || env == nil || env.cr == nil || env.cr.ModularOps == nil {
		return v, err
	}
	return env.cteModular(e, v) // a reduction on a circle (R-02-MOD-3)
}

func cteInterpretNode(env *cteEnv, e parse.Expr) (cteValue, *cteError) {
	if err := env.tickStep(); err != nil {
		return cteValue{}, err
	}
	if e == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: nil expression")
	}
	// a static named-number expression the checker folded to a delta
	// (`2.0 ** 3` bound to a delta type, R-02-DELTA-1)
	if env.cr != nil {
		if v, ok := env.cr.SingleFolds[e]; ok {
			return cteReal(v), nil
		}
		if s, ok := env.cr.DeltaFold[e]; ok {
			if ti := env.cr.DeltaFoldType[e]; ti != nil && ti.Kind == TkDecimal {
				if n, ok := new(big.Int).SetString(s, 10); ok {
					return cteDec(n, ti.DecScale), nil
				}
			}
		}
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		if ti := env.decimalTypeOf(x); ti != nil {
			return cteDecFromInt(cteIntFromText(x.Text), ti.DecScale), nil
		}
		return cteIntFromText(x.Text), nil
	case *parse.RealLiteral:
		if ti := env.decimalTypeOf(x); ti != nil {
			return cteDecFromReal(x.Text, ti.DecScale)
		}
		f, err := ParseRealLiteral(x.Text, env.cr != nil && env.cr.IsSingleRealLiteral(x))
		if err != nil {
			return cteValue{}, cteErr(cteUnsupported, "cte: real literal %q: %v", x.Text, err)
		}
		return cteReal(f), nil
	case *parse.BoolLit:
		return cteBool(x.Val), nil
	case *parse.CharLiteral:
		return cteCharFromLiteral(x.Text)
	case *parse.NoneLit:
		return cteValue{kind: cvNone}, nil
	case *parse.StringLiteral:
		if x.IsFmt {
			return cteFormatString(env, x)
		}
		return cteStringFromLiteral(x)
	case *parse.IdentExpr:
		// TRUE / FALSE universe constants are bound as IdentExpr
		// in user source; recognise them inline so callers do not
		// have to pre-populate env with the universe bindings.
		switch x.Name.Name {
		case "TRUE", "true":
			return cteBool(true), nil
		case "FALSE", "false":
			return cteBool(false), nil
		case "NONE":
			if _, bound := env.lookup("NONE"); !bound {
				return cteValue{kind: cvNone}, nil
			}
		}
		if v, ok := env.lookup(x.Name.Name); ok {
			return v, nil
		}
		// M3: enum variant constant — `Day.Monday` lowers via
		// MemberExpr (handled there) but bare `Monday` (when the
		// enum is in the implicit prelude or imported) resolves to
		// a SymConstant whose Decl is the enclosing TypeDecl. Map
		// it to a cvEnum value carrying the ordinal.
		if env.cr != nil {
			if sym, ok := env.cr.Refs[x]; ok && sym != nil && sym.Kind == SymConstant {
				if td, ok := sym.Decl.(*parse.TypeDecl); ok {
					if et, ok := td.Body.(*parse.EnumType); ok {
						for i, v := range et.Variants {
							if v.Name == sym.Name {
								return cteEnum(td.Name.Name, sym.Name, int64(i)), nil
							}
						}
					}
				}
			}
		}
		if env.cr != nil {
			if sym, ok := env.cr.Refs[x]; ok && sym != nil && sym.Kind == SymConstant {
				if cd, ok := sym.Decl.(*parse.ConstDecl); ok {
					return cteConstValue(env, cd)
				}
			}
			// a function in value position (a callback, a thunk)
			if sym, ok := env.cr.Refs[x]; ok && sym != nil && sym.Kind == SymFunction && len(sym.Overloads) == 0 {
				if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
					return cteValue{kind: cvFunc, fn: fd, fsym: sym, s: fd.Name.Name}, nil
				}
			}
		}
		// a named member of CodePoint, visible bare (R-05-BARE-1)
		if code, ok := CodePointMemberCode(x.Name.Name); ok && env.cr != nil {
			if sym := env.cr.Refs[x]; sym != nil && sym.Type != nil && sym.Type.Kind == TkChar {
				return cteChar(rune(code)), nil
			}
		}
		return cteValue{}, cteErr(cteUnboundIdent, "cte: unbound identifier %q", x.Name.Name)
	case *parse.ExistenceExpr:
		// `x?`: whether the optional holds a value
		v, err := cteInterpret(env, x.X)
		if err != nil {
			return cteValue{}, err
		}
		return cteBool(v.kind != cvNone), nil
	case *parse.UnaryExpr:
		return cteInterpretUnary(env, x)
	case *parse.BinaryExpr:
		v, err := cteInterpretBinary(env, x)
		if err != nil {
			return v, err
		}
		return env.cteRoundSingle(x, v), nil
	case *parse.RangeExpr:
		return cteInterpretRange(env, x)
	case *parse.ConcatExpr:
		return cteInterpretConcat(env, x)
	case *parse.CallExpr:
		return cteInterpretCall(env, x)
	case *parse.MemberExpr:
		return cteInterpretMember(env, x)
	case *parse.IndexExpr:
		return cteInterpretIndex(env, x)
	case *parse.AttrExpr:
		return cteInterpretAttr(env, x)
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: unsupported expression %T", e)
}

// cteControl tags non-local control-flow results from statement
// interpretation. cteNext is the normal fall-through; cteReturn
// carries a value back to the calling FunctionDecl frame; cteExit
// and cteNextIter unwind to the enclosing loop's exit or head.
type cteControl int

const (
	cteNext cteControl = iota
	cteReturn
	cteExit
	cteNextIter
)

// cteInterpretMember evaluates a member-access expression. For
// cvGroup objects the field name is looked up in the binding map;
// for cvEnum the `name` / `ordinal` "fields" return the variant's
// String name and Count ordinal respectively (mirroring the
// `Variant'name` / `Variant'ordinal` attribute syntax — both
// shapes coexist in source).
func cteInterpretMember(env *cteEnv, x *parse.MemberExpr) (cteValue, *cteError) {
	if id, ok := x.Object.(*parse.IdentExpr); ok && env.cr != nil {
		// `CodePoint.Tab`: a named member of CodePoint (R-02-CODE-2)
		if ts := env.cr.Refs[id]; ts != nil && ts.Kind == SymType && ts.Type != nil && ts.Type.Kind == TkChar && !ts.Type.CharSubset {
			if code, ok := CodePointMemberCode(x.Member.Name); ok {
				return cteChar(rune(code)), nil
			}
		}
	}
	if id, ok := x.Object.(*parse.IdentExpr); ok && env.cr != nil {
		if ts := env.cr.Refs[id]; ts != nil && ts.Kind == SymType && ts.Type != nil && ts.Type.Kind == TkEnum {
			for i, n := range ts.Type.EnumNames {
				if n == x.Member.Name {
					return cteEnum(ts.Name, n, int64(i)), nil
				}
			}
			return cteValue{}, cteErr(cteUnsupported, "cte: enum %q has no variant %q", ts.Name, x.Member.Name)
		}
	}
	if id, ok := x.Object.(*parse.IdentExpr); ok && env.cr != nil {
		// `Pkg.NAME`: a constant of a used package
		if ps := env.cr.Refs[id]; ps != nil && (ps.Kind == SymPackage || ps.Kind == SymGateway) && ps.Members != nil {
			if ms := ps.Members.Symbols[x.Member.Name]; len(ms) == 1 {
				switch ms[0].Kind {
				case SymConstant:
					if cd, ok := ms[0].Decl.(*parse.ConstDecl); ok {
						if cd.Init == nil && id.Name.Name == "Platform" {
							if v, ok := ctePlatformValue(env, ps, ms[0]); ok {
								return v, nil
							}
						}
						return cteConstValue(env, cd)
					}
				case SymFunction:
					if fd, ok := ms[0].Decl.(*parse.FunctionDecl); ok {
						return cteValue{kind: cvFunc, fn: fd, fsym: ms[0], s: fd.Name.Name}, nil
					}
				}
			}
		}
	}
	obj, err := cteInterpret(env, x.Object)
	if err != nil {
		return cteValue{}, err
	}
	switch obj.kind {
	case cvGroup:
		if obj.fields == nil {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: group %q has no fields", obj.typeName)
		}
		if v, ok := obj.fields[x.Member.Name]; ok {
			return v, nil
		}
		return cteValue{}, cteErr(cteUnsupported, "cte: group %q has no field %q", obj.typeName, x.Member.Name)
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: member access on non-composite kind=%v", obj.kind)
}

// cteInterpretIndex evaluates `xs[i]` over a List or Range value.
// Slice (RangeExpr index) is M4+ territory.
func cteInterpretIndex(env *cteEnv, x *parse.IndexExpr) (cteValue, *cteError) {
	arr, err := cteInterpret(env, x.Array)
	if err != nil {
		return cteValue{}, err
	}
	idx, err := cteInterpret(env, x.Index)
	if err != nil {
		return cteValue{}, err
	}
	if idx.kind == cvRange && idx.s == "" && (arr.kind == cvList || arr.kind == cvString) {
		// `xs[a..b]`: the slice of a List or String (1-based, inclusive)
		n := int64(len(arr.items))
		var rs []rune
		if arr.kind == cvString {
			rs = []rune(arr.s)
			n = int64(len(rs))
		}
		if idx.hi < idx.lo {
			if arr.kind == cvString {
				return cteString(""), nil
			}
			return cteList(nil), nil
		}
		if idx.lo < 1 || idx.hi > n {
			return cteValue{}, ctePanicErr("IndexOutOfRange", "slice %d..%d out of range 1..%d", idx.lo, idx.hi, n)
		}
		if arr.kind == cvString {
			return cteString(string(rs[idx.lo-1 : idx.hi])), nil
		}
		return cteList(append([]cteValue(nil), arr.items[idx.lo-1:idx.hi]...)), nil
	}
	if idx.kind != cvInt {
		return cteValue{}, cteErr(cteTypeMismatch, "cte: index must be integer")
	}
	switch arr.kind {
	case cvList:
		// Brava List subscripts are 1-based (§7: xs[1] is the first
		// element, xs[0] panics IndexOutOfRange). This arm was
		// 0-based until finding #403 — latent while the M4 wire-in
		// discards folded values, fixed before M5 persists them.
		if idx.n != nil || idx.i < 1 || idx.i > int64(len(arr.items)) {
			return cteValue{}, ctePanicErr("IndexOutOfRange", "index %d out of range 1..%d", idx.i, len(arr.items))
		}
		return arr.items[idx.i-1], nil
	case cvString:
		// `s[i]`: the i-th code point, 1-based like a List's
		rs := []rune(arr.s)
		if idx.n != nil || idx.i < 1 || idx.i > int64(len(rs)) {
			return cteValue{}, ctePanicErr("IndexOutOfRange", "index %d out of range 1..%d", idx.i, len(rs))
		}
		return cteChar(rs[idx.i-1]), nil
	case cvRange:
		// `r[i]` yields the i-th value in the range, [lo, hi].
		if arr.s != "" {
			return cteValue{}, cteErr(cteUnsupported, "cte: index of a non-integer range")
		}
		if idx.n != nil || idx.i < 0 || arr.lo+idx.i > arr.hi {
			return cteValue{}, cteErr(cteDivByZero, "cte: range index %d out of range", idx.i)
		}
		return cteInt(arr.lo + idx.i), nil
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: index on non-array kind=%v", arr.kind)
}

// cteInterpretAttr evaluates `X'attr` for the attribute family
// covered in M3:
//   - On a TypeName for an enum: 'first / 'last / 'count yield
//     the first / last variant and the cardinality respectively.
//   - On a TypeName for a range type: 'first / 'last / 'count
//     read TypeInfo.Low / High.
//   - On an enum variant value (cvEnum): 'name returns the
//     variant's String name; 'ordinal returns its 1-based Count
//     ordinal per spec §2.
//
// Type-level attributes need cr to look up the TypeName's binding;
// variant-level attributes do not.
func cteInterpretAttr(env *cteEnv, x *parse.AttrExpr) (cteValue, *cteError) {
	if x.Attr.Name == "name" && env.cr != nil {
		if name := InlineVariantName(env.cr, x.X); name != "" {
			return cteString(name), nil
		}
	}
	// `(10..20)'first`: an attribute of a range value
	{
		if v, err := cteInterpret(env, x.X); err == nil && v.kind == cvRange && v.s == "" {
			switch x.Attr.Name {
			case "first":
				return cteInt(v.lo), nil
			case "last":
				return cteInt(v.hi), nil
			case "count":
				if v.hi < v.lo {
					return cteInt(0), nil
				}
				return cteInt(v.hi - v.lo + 1), nil
			}
		}
	}
	// Variant-level: X is an IdentExpr resolving to an enum
	// variant constant. Try the cvEnum value path first.
	if v, err := cteInterpret(env, x.X); err == nil && v.kind == cvEnum {
		switch x.Attr.Name {
		case "name":
			return cteString(v.s), nil
		case "ordinal":
			return cteInt(v.i + 1), nil // 1-based per spec §2
		}
		return cteValue{}, cteErr(cteUnsupported, "cte: unknown variant attribute %q", x.Attr.Name)
	}
	// `xs'range` of a List value: its positions 1 .. count(xs)
	if x.Attr.Name == "range" {
		isType := false
		if id, ok := x.X.(*parse.IdentExpr); ok {
			if _, bound := env.lookup(id.Name.Name); !bound {
				if sym := env.cr.Refs[id]; sym != nil && sym.Kind == SymType {
					isType = true
				}
			}
		}
		if !isType {
			if v, err := cteInterpret(env, x.X); err == nil && v.kind == cvList {
				return cteRange(1, int64(len(v.items))), nil
			}
		}
	}
	// Type-level: X is an IdentExpr resolving to a SymType. Read
	// the type's discrete attributes via cr.
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		return cteValue{}, cteErr(cteUnsupported, "cte: attribute base must be an identifier (got %T)", x.X)
	}
	if env.cr == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: type attribute needs CheckResult")
	}
	sym, ok := env.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymType {
		return cteValue{}, cteErr(cteUnsupported, "cte: %q is not a type name", id.Name.Name)
	}
	ti := sym.Type
	if ti == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: %q has no TypeInfo", id.Name.Name)
	}
	switch ti.Kind {
	case TkRange:
		switch x.Attr.Name {
		case "first":
			return cteInt(ti.Low), nil
		case "last":
			return cteInt(ti.High), nil
		case "count":
			return cteInt(ti.High - ti.Low + 1), nil
		case "range":
			if ti.WideHigh != nil || ti.WordHigh != 0 {
				// the bounds of a type past the signed word are not held
				// in the int64 pair (finding #1475)
				return cteValue{}, cteErr(cteUnsupported, "cte: 'range of a type past the signed 64-bit word")
			}
			return cteRange(ti.Low, ti.High), nil
		}
	case TkReal:
		// the bounds of an approximate real type
		if ti.HasRealBounds {
			switch x.Attr.Name {
			case "first":
				return cteReal(ti.RealLow), nil
			case "last":
				return cteReal(ti.RealHigh), nil
			}
		}
	case TkEnum:
		td, ok := sym.Decl.(*parse.TypeDecl)
		if !ok {
			return cteValue{}, cteErr(cteUnsupported, "cte: enum %q has no TypeDecl", sym.Name)
		}
		et, ok := td.Body.(*parse.EnumType)
		if !ok || len(et.Variants) == 0 {
			return cteValue{}, cteErr(cteUnsupported, "cte: enum %q has no variants", sym.Name)
		}
		switch x.Attr.Name {
		case "first":
			return cteEnum(sym.Name, et.Variants[0].Name, 0), nil
		case "last":
			return cteEnum(sym.Name, et.Variants[len(et.Variants)-1].Name, int64(len(et.Variants)-1)), nil
		case "count":
			return cteInt(int64(len(et.Variants))), nil
		case "range":
			r := cteRange(0, int64(len(et.Variants)-1))
			r.s, r.typeName = "enum", sym.Name
			return r, nil
		}
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: attribute %q on TypeKind %v not yet supported", x.Attr.Name, ti.Kind)
}

// cteInterpretCall evaluates a CallExpr by resolving its target
// to a *parse.FunctionDecl via cr.Overload / cr.Refs, gating on
// cr.PurityOf, lowering the argument expressions to cteValues,
// pushing a fresh function-scope env with the parameter bindings,
// and interpreting the body. Returns the first ReturnStmt's value
// (or cteUnsupported when no explicit return is hit — Brava
// functions without `return` are typed Unit, which the CTE
// doesn't model yet).
func cteInterpretCall(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError) {
	if env.cr == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: function call needs CheckResult (newCTEEnvWithCR)")
	}
	// M3: Type-named CallExprs — `Point(x=1, y=2)` constructs a
	// cvGroup; `List(1, 2, 3)` constructs a cvList. Dispatched
	// before resolveCallToFunctionDecl because the callee resolves
	// to SymType, not SymFunction, for these shapes.
	if id, ok := x.Func.(*parse.IdentExpr); ok {
		if sym, ok := env.cr.Refs[id]; ok && sym != nil && sym.Kind == SymType {
			if v, err, handled := cteInterpretTypeCall(env, x, sym); handled {
				return v, err
			}
		}
	}
	// a package-qualified type name `Hardware.Int32(0)`, `Pkg.Point(...)`
	if m, ok := x.Func.(*parse.MemberExpr); ok {
		if pid, ok := m.Object.(*parse.IdentExpr); ok {
			if ps := env.cr.Refs[pid]; ps != nil && (ps.Kind == SymPackage || ps.Kind == SymGateway) && ps.Members != nil {
				if ms := ps.Members.Symbols[m.Member.Name]; len(ms) == 1 && ms[0].Kind == SymType {
					if v, err, handled := cteInterpretTypeCall(env, x, ms[0]); handled {
						return v, err
					}
				}
			}
		}
	}
	// `List(T).fill(n, v)`: n copies of v (R-17-COLL-*)
	if v, err, handled := cteListFill(env, x); handled {
		return v, err
	}
	// `say(x)` is invisible: at compile time it is x (nothing is printed).
	if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "say" && len(x.Args) == 1 {
		if sym := env.cr.Refs[id]; sym != nil && sym.Kind == SymFunction && sym.Decl == nil {
			return cteInterpret(env, x.Args[0].Value)
		}
	}
	// `T'code(n)` (R-02-CODE-3)
	if a := CodeAttrCall(x); a != nil {
		return cteCodeCall(env, x, a)
	}
	// `T'try(x)` (R-02-CONV-6): x as a T, NONE outside T
	if v, err, handled := cteTryCall(env, x); handled {
		return v, err
	}
	// Math.round of a delta (R-02-CONV-8): cte_round.go
	if v, err, handled := cteMathRound(env, x); handled {
		return v, err
	}
	if v, err, handled := cteParseGlyphCall(env, x); handled {
		return v, err
	}
	if v, err, handled := cteUniverseCall(env, x); handled {
		return v, err
	}
	fd, recv, rerr := cteResolveCallee(env, x)
	if rerr != nil {
		return cteValue{}, rerr
	}
	if fd != nil && fd.Body == nil && cteIsDiscreteFunc(env, fd) {
		if v, err, handled := cteDiscreteCall(env, x, fd); handled {
			return v, err
		}
	}
	return cteCallFunction(env, x, fd, recv)
}

// cteInterpretTypeCall handles CallExpr whose Func resolves to a
// SymType. Two shapes are covered in M3:
//
//   - Group constructor `GroupName(field=value, ...)` returns a
//     cvGroup whose typeName is GroupName and whose fields map is
//     populated from named (or positional, against the GroupDecl
//     field order) arguments. Missing fields with declared
//     defaults are evaluated; missing fields with no default get
//     a zero-value of the appropriate kind (cteInt(0) / cteString
//     "" / etc.).
//   - List constructor `List(a, b, c)` returns a cvList of the
//     evaluated arg values. `List()` (no args) returns an empty
//     cvList.
//
// Returns (value, err, true) when handled; (zero, nil, false)
// when the sym shape is not yet supported (e.g. Map / Set
// constructors — M4+).
func cteInterpretTypeCall(env *cteEnv, x *parse.CallExpr, sym *Symbol) (cteValue, *cteError, bool) {
	ti := sym.Type
	if ti == nil {
		return cteValue{}, nil, false
	}
	if IsText(ti) && ti.Kind == TkSequence && ti.BoundedCap == 0 {
		// `String(a, b, ...)`: the text of its code points and Strings
		var sb strings.Builder
		for _, a := range x.Args {
			if a.Name.Name != "" || a.KeyExpr != nil || a.Mutable {
				return cteValue{}, cteErr(cteUnsupported, "cte: String argument form"), true
			}
			v, err := cteInterpret(env, a.Value)
			if err != nil {
				return cteValue{}, err, true
			}
			t, ok := cteText(v)
			if !ok {
				return cteValue{}, cteErr(cteUnsupported, "cte: String of a non-text value"), true
			}
			sb.WriteString(t)
		}
		if err := env.allocate(int64(utf8.RuneCountInString(sb.String()))); err != nil {
			return cteValue{}, err, true
		}
		return cteString(sb.String()), nil, true
	}
	switch ti.Kind {
	case TkSequence, TkSet, TkCollection:
		env.hintArgs(x, env.callType(x))
	case TkGroup:
		env.hintArgs(x, ti)
	}
	switch ti.Kind {
	case TkClass:
		return cteBuildClass(env, x, sym, ti)
	case TkGroup:
		gd, ok := sym.Decl.(*parse.GroupDecl)
		if !ok {
			return cteValue{}, cteErr(cteUnsupported, "cte: group %q has no GroupDecl", sym.Name), true
		}
		return cteBuildGroup(env, sym.Name, gd, x.Args, ti)
	case TkSequence:
		// `List(...)` constructor.
		items := make([]cteValue, 0, len(x.Args))
		for _, a := range x.Args {
			v, err := cteInterpret(env, a.Value)
			if err != nil {
				return cteValue{}, err, true
			}
			items = append(items, v)
		}
		if err := env.allocate(int64(len(items))); err != nil {
			return cteValue{}, err, true
		}
		return cteList(items), nil, true
	case TkSet:
		return cteBuildSet(env, x)
	case TkCollection:
		return cteBuildMap(env, x)
	case TkDecimal:
		return cteDecConvert(env, x, sym, ti)
	case TkReal:
		// `T(x)` to an approximate real type: the value bound to T, which
		// rounds it to T's digits (cteBindCheck)
		if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
			return cteValue{}, nil, false
		}
		v, err := cteInterpret(env, x.Args[0].Value)
		if err != nil {
			return cteValue{}, err, true
		}
		switch v.kind {
		case cvInt:
			f, _ := new(big.Float).SetInt(v.bigVal()).Float64()
			v = cteReal(f)
		case cvReal:
		default:
			return cteValue{}, cteErr(cteUnsupported, "cte: conversion to %q not folded", sym.Name), true
		}
		out, err := cteBindCheck(v, ti)
		return out, err, true
	case TkByte, TkIntegral, TkCountable:
		// `Byte(n)`, `Integral(n)`: the integer itself when it lies in the
		// type (a Byte is 0..255); another operand is left to the run-time
		// path
		if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
			return cteValue{}, nil, false
		}
		v, err := cteInterpret(env, x.Args[0].Value)
		if err != nil {
			return cteValue{}, err, true
		}
		if v.kind == cvInt && ti.Kind == TkByte && (v.n != nil || v.i < 0 || v.i > 255) && env.debugging() {
			return cteValue{}, ctePanicErr("RangeOverflow", "%s is outside %s", v.bigVal().String(), sym.Name), true
		}
		if v.kind != cvInt || (ti.Kind == TkByte && (v.n != nil || v.i < 0 || v.i > 255)) {
			return cteValue{}, cteErr(cteUnsupported, "cte: conversion to %q not folded", sym.Name), true
		}
		return v, nil, true
	case TkRange:
		// `T(x)` conversion to a range type: the value itself when it
		// lies in T. An out-of-range conversion is left to the run-time
		// path (unsupported here) rather than guessed at.
		if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
			return cteValue{}, nil, false
		}
		v, err := cteInterpret(env, x.Args[0].Value)
		if err != nil {
			return cteValue{}, err, true
		}
		if v.kind == cvInt && (v.n != nil || v.i < ti.Low || v.i > ti.High) && env.debugging() {
			return cteValue{}, ctePanicErr("RangeOverflow", "%s is outside %s (%d..%d)", v.bigVal().String(), sym.Name, ti.Low, ti.High), true
		}
		if v.kind != cvInt || v.n != nil || v.i < ti.Low || v.i > ti.High {
			return cteValue{}, cteErr(cteUnsupported, "cte: conversion to %q not folded", sym.Name), true
		}
		return v, nil, true
	}
	return cteValue{}, nil, false
}

// cteBuildGroup constructs a cvGroup from arg expressions matched
// against the GroupDecl's field list. Named args bind to the
// matching field name; positional args bind by source order.
// Mixed positional + named is not yet supported (M3 covers the
// common shapes; mixed-arity validation lives in the type
// checker, not the CTE).
func cteBuildGroup(env *cteEnv, name string, gd *parse.GroupDecl, args []parse.Argument, ti *TypeInfo) (cteValue, *cteError, bool) {
	fields := make(map[string]cteValue, len(gd.Fields))
	// A template construction `G(from old, f = v)` (R-04-TEMPLATE-1)
	// starts from the fields of old; the arguments after it name the
	// fields they change.
	if len(args) > 0 && args[0].From {
		old, err := cteInterpret(env, args[0].Value)
		if err != nil {
			return cteValue{}, err, true
		}
		if old.kind != cvGroup {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: template of group %q is not a group", name), true
		}
		for k, fv := range old.fields {
			fields[k] = fv
		}
		args = args[1:]
	}
	// Decide positional vs named: if any arg has a Name, treat
	// the whole call as named.
	allNamed := true
	for _, a := range args {
		if a.Name.Name == "" {
			allNamed = false
			break
		}
	}
	if allNamed {
		for _, a := range args {
			v, err := cteInterpret(env, a.Value)
			if err != nil {
				return cteValue{}, err, true
			}
			v, err = cteBindCheck(v, cteFieldType(ti, a.Name.Name))
			if err != nil {
				return cteValue{}, err, true
			}
			fields[a.Name.Name] = v
		}
	} else {
		for i, a := range args {
			if i >= len(gd.Fields) {
				return cteValue{}, cteErr(cteUnsupported, "cte: too many positional args for group %q", name), true
			}
			v, err := cteInterpret(env, a.Value)
			if err != nil {
				return cteValue{}, err, true
			}
			v, err = cteBindCheck(v, cteFieldType(ti, gd.Fields[i].Name.Name))
			if err != nil {
				return cteValue{}, err, true
			}
			fields[gd.Fields[i].Name.Name] = v
		}
	}
	// a field the construction omits takes its default
	for _, f := range gd.Fields {
		if _, given := fields[f.Name.Name]; given {
			continue
		}
		if f.Default == nil {
			continue // (the checker requires it given; a missing one is no static group)
		}
		denv := &cteEnv{binds: map[string]cteValue{}, cr: env.cr, state: env.state}
		dv, err := cteInterpret(denv, f.Default)
		if err != nil {
			return cteValue{}, err, true
		}
		dv, err = cteBindCheck(dv, cteFieldType(ti, f.Name.Name))
		if err != nil {
			return cteValue{}, err, true
		}
		fields[f.Name.Name] = dv
	}
	if err := env.allocate(1); err != nil {
		return cteValue{}, err, true
	}
	return cteGroup(name, fields), nil, true
}

// cteBindLocal interprets a function-local TypedVarDecl /
// MutableVarDecl Init expression and binds the result into frame.
// Locals without initialisers reserve the name but leave it
// unbound — first NameBindStmt fills it. M2's bind table tracks
// only initialised slots; reads of an uninitialised local would
// surface as cteUnboundIdent.
func cteBindLocal(frame *cteEnv, n parse.Node) *cteError {
	frame.noteLocalType(n)
	switch d := n.(type) {
	case *parse.TypedVarDecl:
		if d.Init == nil {
			return nil
		}
		frame.hintCall(d.Init, frame.declType(d.Name.Name))
		v, err := cteInterpret(frame, d.Init)
		if err != nil {
			return err
		}
		return frame.bindChecked(d.Name.Name, v)
	case *parse.MutableVarDecl:
		if d.Init == nil {
			return nil
		}
		frame.hintCall(d.Init, frame.declType(d.Name.Name))
		v, err := cteInterpret(frame, d.Init)
		if err != nil {
			return err
		}
		return frame.bindChecked(d.Name.Name, v)
	}
	return nil
}

// cteInterpretBlock runs each statement in sequence, propagating
// control-flow results up. A return / exit / next short-circuits
// the block. The block introduces a new lexical scope (parent =
// env) so locals declared via inline statements do not leak.
func cteInterpretBlock(env *cteEnv, b *parse.Block) (cteValue, cteControl, *cteError) {
	if b == nil {
		return cteValue{}, cteNext, nil
	}
	scope := newCTEEnv(env)
	for _, st := range b.Stmts {
		v, ctl, err := cteInterpretStmt(scope, st)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if ctl != cteNext {
			return v, ctl, nil
		}
	}
	return cteValue{}, cteNext, nil
}

func cteInterpretStmt(env *cteEnv, s parse.Stmt) (cteValue, cteControl, *cteError) {
	if err := env.tickStep(); err != nil {
		return cteValue{}, cteNext, err
	}
	switch st := s.(type) {
	case *parse.PanicStmt:
		// R-12-CONST-8: an explicit `panic` reached while evaluating a
		// constant is a compile-time panic (E_CTE_PANIC). The CTE has no
		// `try`, so a reached panic is never caught here.
		ptype, msg := "String", ""
		switch v := st.Value.(type) {
		case *parse.CallExpr:
			ptype = renderCallTarget(v.Func)
			msg = ptype + "(...)"
		case *parse.StringLiteral:
			if sv, err := cteStringFromLiteral(v); err == nil {
				msg = sv.s
			}
		case *parse.IdentExpr:
			ptype = v.Name.Name
		}
		return cteValue{}, cteNext, ctePanicErr(ptype, "%s", msg)
	case *parse.ReturnStmt:
		if len(st.Values) == 0 {
			return cteValue{}, cteReturn, nil
		}
		if len(st.Values) > 1 {
			items := make([]cteValue, len(st.Values))
			for i, e := range st.Values {
				v, err := cteInterpret(env, e)
				if err != nil {
					return cteValue{}, cteNext, err
				}
				items[i] = v
			}
			return cteValue{kind: cvTuple, items: items}, cteReturn, nil
		}
		if env.fn != nil {
			if sym := env.cr.Symbols[env.fn]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
				env.hintCall(st.Values[0], sym.Type.Returns[0])
			}
		}
		v, err := cteInterpret(env, st.Values[0])
		if err != nil {
			return cteValue{}, cteNext, err
		}
		return v, cteReturn, nil
	case *parse.IfStmt:
		c, err := cteInterpret(env, st.Cond)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if c.kind != cvBool {
			return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: if cond non-Boolean")
		}
		if c.b {
			return cteInterpretBlock(env, st.Then)
		}
		for _, ec := range st.Elsifs {
			ec2, err := cteInterpret(env, ec.Cond)
			if err != nil {
				return cteValue{}, cteNext, err
			}
			if ec2.kind != cvBool {
				return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: elsif cond non-Boolean")
			}
			if ec2.b {
				return cteInterpretBlock(env, ec.Body)
			}
		}
		if st.Else != nil {
			return cteInterpretBlock(env, st.Else)
		}
		return cteValue{}, cteNext, nil
	case *parse.CaseStmt:
		subj, err := cteInterpret(env, st.Subject)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		for _, wc := range st.Whens {
			matched, err := cteCaseMatch(env, subj, wc.Pattern)
			if err != nil {
				return cteValue{}, cteNext, err
			}
			if matched {
				return cteInterpretBlock(env, wc.Body)
			}
		}
		return cteValue{}, cteNext, nil
	case *parse.WhileStmt:
		for {
			c, err := cteInterpret(env, st.Cond)
			if err != nil {
				return cteValue{}, cteNext, err
			}
			if c.kind != cvBool {
				return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: while cond non-Boolean")
			}
			if !c.b {
				return cteValue{}, cteNext, nil
			}
			rv, ctl, err := cteInterpretBlock(env, st.Body)
			if err != nil {
				return cteValue{}, cteNext, err
			}
			switch ctl {
			case cteReturn:
				return rv, cteReturn, nil
			case cteExit:
				return cteValue{}, cteNext, nil
			}
		}
	case *parse.ForStmt:
		// M2: iterate a range expression (literal or stored).
		// List iteration lands in M3 alongside composite values.
		v, err := cteInterpret(env, st.Iter)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if (v.kind == cvList || v.kind == cvSet || v.kind == cvString) && st.Var2.Name == "" && len(st.More) == 0 && st.Step == nil {
			// the elements of a List or Set in order, the code points of a
			// String
			var elems []cteValue
			switch v.kind {
			case cvString:
				for _, r := range v.s {
					elems = append(elems, cteChar(r))
				}
			default:
				elems = v.items
			}
			for _, el := range elems {
				scope := newCTEEnv(env)
				scope.bind(st.Var.Name, el)
				rv, ctl, err := cteInterpretBlock(scope, st.Body)
				if err != nil {
					return cteValue{}, cteNext, err
				}
				if ctl == cteReturn {
					return rv, cteReturn, nil
				}
				if ctl == cteExit {
					break
				}
			}
			return cteValue{}, cteNext, nil
		}
		if v.kind != cvRange || v.s != "" {
			return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: for-iter over non-range (M2 limit)")
		}
		step := int64(1)
		if st.Step != nil {
			sv, err := cteInterpret(env, st.Step)
			if err != nil {
				return cteValue{}, cteNext, err
			}
			if sv.kind != cvInt {
				return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: for step non-integer")
			}
			if sv.n != nil {
				return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: for step beyond int64")
			}
			step = sv.i
		}
		body := func(i int64) (cteValue, cteControl, *cteError) {
			scope := newCTEEnv(env)
			scope.bind(st.Var.Name, cteInt(i))
			return cteInterpretBlock(scope, st.Body)
		}
		switch {
		case step > 0:
			for i := v.lo; i <= v.hi; i += step {
				rv, ctl, err := body(i)
				if err != nil {
					return cteValue{}, cteNext, err
				}
				if ctl == cteReturn {
					return rv, cteReturn, nil
				}
				if ctl == cteExit {
					break
				}
			}
		case step < 0:
			for i := v.hi; i >= v.lo; i += step {
				rv, ctl, err := body(i)
				if err != nil {
					return cteValue{}, cteNext, err
				}
				if ctl == cteReturn {
					return rv, cteReturn, nil
				}
				if ctl == cteExit {
					break
				}
			}
		default:
			return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: for step zero")
		}
		return cteValue{}, cteNext, nil
	case *parse.DestructureStmt:
		v, err := cteInterpret(env, st.RHS)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if v.kind != cvTuple || len(v.items) != len(st.Names) {
			return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: destructuring of a non-tuple")
		}
		for i, nm := range st.Names {
			if nm.Name == "_" {
				continue
			}
			iv, err := cteBindCheck(v.items[i], env.declType(nm.Name))
			if err != nil {
				return cteValue{}, cteNext, err
			}
			if !env.rebind(nm.Name, iv) {
				env.bind(nm.Name, iv)
			}
		}
		return cteValue{}, cteNext, nil
	case *parse.NameBindStmt:
		v, err := cteInterpret(env, st.RHS)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		id, ok := st.LHS.(*parse.IdentExpr)
		if !ok {
			if err := cteAssignElement(env, st.LHS, v, false, scan.EQ); err != nil {
				return cteValue{}, cteNext, err
			}
			return cteValue{}, cteNext, nil
		}
		v, err = cteBindCheck(v, env.declType(id.Name.Name))
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if !env.rebind(id.Name.Name, v) {
			// Fresh binding; introduce in current scope.
			env.bind(id.Name.Name, v)
		}
		return cteValue{}, cteNext, nil
	case *parse.CompoundAssignStmt:
		id, ok := st.LHS.(*parse.IdentExpr)
		if !ok {
			rhs, err := cteInterpret(env, st.RHS)
			if err != nil {
				return cteValue{}, cteNext, err
			}
			op := compoundOpToBinary(st.Op)
			if op == scan.EOF {
				return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: compound op %v", st.Op)
			}
			if err := cteAssignElement(env, st.LHS, rhs, true, op); err != nil {
				return cteValue{}, cteNext, err
			}
			return cteValue{}, cteNext, nil
		}
		cur, ok := env.lookup(id.Name.Name)
		if !ok {
			return cteValue{}, cteNext, cteErr(cteUnboundIdent, "cte: compound assign to unbound %q", id.Name.Name)
		}
		rhs, err := cteInterpret(env, st.RHS)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		op := compoundOpToBinary(st.Op)
		if op == scan.EOF {
			return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: compound op %v", st.Op)
		}
		newV, err := cteArith(op, cur, rhs)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if newV, err = cteModularSlot(env.declType(id.Name.Name), op, newV); err != nil {
			return cteValue{}, cteNext, err
		}
		newV, err = cteBindCheck(env.cteRoundSingle(st.LHS, newV), env.declType(id.Name.Name))
		if err != nil {
			return cteValue{}, cteNext, err
		}
		env.rebind(id.Name.Name, newV)
		return cteValue{}, cteNext, nil
	case *parse.TypedVarDecl:
		if err := cteBindLocal(env, st); err != nil {
			return cteValue{}, cteNext, err
		}
		return cteValue{}, cteNext, nil
	case *parse.MutableVarDecl:
		if err := cteBindLocal(env, st); err != nil {
			return cteValue{}, cteNext, err
		}
		return cteValue{}, cteNext, nil
	case *parse.ExitWhenStmt:
		if st.Cond == nil {
			return cteValue{}, cteExit, nil
		}
		c, err := cteInterpret(env, st.Cond)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if c.kind != cvBool {
			return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: exit-when cond non-Boolean")
		}
		if c.b {
			return cteValue{}, cteExit, nil
		}
		return cteValue{}, cteNext, nil
	case *parse.NextWhenStmt:
		if st.Cond == nil {
			return cteValue{}, cteNextIter, nil
		}
		c, err := cteInterpret(env, st.Cond)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if c.kind != cvBool {
			return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: next-when cond non-Boolean")
		}
		if c.b {
			return cteValue{}, cteNextIter, nil
		}
		return cteValue{}, cteNext, nil
	case *parse.AssertStmt:
		c, err := cteInterpret(env, st.Cond)
		if err != nil {
			return cteValue{}, cteNext, err
		}
		if c.kind != cvBool || !c.b {
			return cteValue{}, cteNext, cteErr(cteTypeMismatch, "cte: assert failed")
		}
		return cteValue{}, cteNext, nil
	}
	return cteValue{}, cteNext, cteErr(cteUnsupported, "cte: unsupported stmt %T", s)
}

func cteCaseMatch(env *cteEnv, subj cteValue, p parse.WhenPattern) (bool, *cteError) {
	if p.Others {
		return true, nil
	}
	if p.TypeName != nil {
		return false, cteErr(cteUnsupported, "cte: case-on-type (union narrowing) not in M2")
	}
	for _, pv := range p.Values {
		// Range pattern: literal `lo..hi` in a when arm matches if
		// the subject is integer and lies in [lo, hi].
		if rng, ok := pv.(*parse.RangeExpr); ok {
			lo, err := cteInterpret(env, rng.Low)
			if err != nil {
				return false, err
			}
			hi, err := cteInterpret(env, rng.High)
			if err != nil {
				return false, err
			}
			if subj.kind != cvInt || lo.kind != cvInt || hi.kind != cvInt {
				return false, cteErr(cteTypeMismatch, "cte: case range on non-integer")
			}
			if cteCmpInt(subj, lo) >= 0 && cteCmpInt(subj, hi) <= 0 {
				return true, nil
			}
			continue
		}
		v, err := cteInterpret(env, pv)
		if err != nil {
			return false, err
		}
		eq, err := cteEquals(subj, v)
		if err != nil {
			return false, err
		}
		if eq {
			return true, nil
		}
	}
	return false, nil
}

// compoundOpToBinary maps CompoundAssignStmt.Op (PLUS_EQ etc.) to
// the equivalent binary operator the cteArith dispatch
// understands. Returns scan.EOF as a sentinel for unsupported ops
// (e.g. AMP_EQ string-concat update is M3 territory).
func compoundOpToBinary(op scan.TokenKind) scan.TokenKind {
	switch op {
	case scan.PLUS_EQ:
		return scan.PLUS
	case scan.MINUS_EQ:
		return scan.MINUS
	case scan.STAR_EQ:
		return scan.STAR
	case scan.SLASH_EQ:
		return scan.SLASH
	case scan.STARSTAR_EQ:
		return scan.STARSTAR
	}
	return scan.EOF
}

// cteCharFromLiteral extracts the rune from a CharLiteral's raw
// source text (form: 'c' or '<utf-8-bytes>'). The lexer rejects
// multi-rune content, so the inner span decodes to one rune.
// Unicode-escape sequences land in M2 / M3 — for M1 we accept the
// scanner's raw form unchanged.
func cteCharFromLiteral(text string) (cteValue, *cteError) {
	if len(text) < 2 || text[0] != '\'' || text[len(text)-1] != '\'' {
		return cteValue{}, cteErr(cteUnsupported, "cte: malformed char literal %q", text)
	}
	body := text[1 : len(text)-1]
	if body == "" {
		return cteValue{}, cteErr(cteUnsupported, "cte: empty char literal")
	}
	r := []rune(body)
	if len(r) != 1 {
		return cteValue{}, cteErr(cteUnsupported, "cte: multi-rune char literal %q", text)
	}
	return cteChar(r[0]), nil
}

// cteStringFromLiteral extracts the body of a StringLiteral.
// An f-string (triple-quoted too) is the evaluator's cteFormatString.
func cteStringFromLiteral(sl *parse.StringLiteral) (cteValue, *cteError) {
	if sl.IsFmt {
		return cteValue{}, cteErr(cteUnsupported, "cte: f-string interpolation not yet supported")
	}
	// a triple-quoted literal reads as the lowerer reads it: the shared
	// normalisation of R-03-MULTI-4/-6/-7 (parse.StringLiteralBody)
	return cteString(parse.StringLiteralBody(sl.Text)), nil
}

func cteInterpretUnary(env *cteEnv, x *parse.UnaryExpr) (cteValue, *cteError) {
	v, err := cteInterpret(env, x.X)
	if err != nil {
		return cteValue{}, err
	}
	switch x.Op {
	case scan.MINUS:
		switch v.kind {
		case cvInt:
			return cteBigInt(new(big.Int).Neg(v.bigVal())), nil
		case cvReal:
			return cteReal(float64(-v.f)), nil
		case cvDec:
			return cteDec(new(big.Int).Neg(v.dec), v.dscale), nil
		}
		return cteValue{}, cteErr(cteTypeMismatch, "cte: unary - on non-numeric")
	case scan.PLUS:
		if v.kind == cvInt || v.kind == cvReal || v.kind == cvDec {
			return v, nil
		}
		return cteValue{}, cteErr(cteTypeMismatch, "cte: unary + on non-numeric")
	case scan.KW_NOT:
		if v.kind == cvBool {
			return cteBool(!v.b), nil
		}
		return cteValue{}, cteErr(cteTypeMismatch, "cte: not on non-Boolean")
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: unsupported unary op %v", x.Op)
}

func cteInterpretBinary(env *cteEnv, x *parse.BinaryExpr) (cteValue, *cteError) {
	// Short-circuit evaluation for `and` / `or`. xor is full-eval
	// (no short-circuit per spec §9.7 mixing-tier note).
	switch x.Op {
	case scan.KW_AND:
		l, err := cteInterpret(env, x.Left)
		if err != nil {
			return cteValue{}, err
		}
		if l.kind != cvBool {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: and on non-Boolean")
		}
		if !l.b {
			return cteBool(false), nil
		}
		r, err := cteInterpret(env, x.Right)
		if err != nil {
			return cteValue{}, err
		}
		if r.kind != cvBool {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: and on non-Boolean")
		}
		return cteBool(r.b), nil
	case scan.KW_OR:
		l, err := cteInterpret(env, x.Left)
		if err != nil {
			return cteValue{}, err
		}
		if l.kind != cvBool {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: or on non-Boolean")
		}
		if l.b {
			return cteBool(true), nil
		}
		r, err := cteInterpret(env, x.Right)
		if err != nil {
			return cteValue{}, err
		}
		if r.kind != cvBool {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: or on non-Boolean")
		}
		return cteBool(r.b), nil
	}
	// Eager-eval ops: arithmetic, comparison, xor.
	l, err := cteInterpret(env, x.Left)
	if err != nil {
		return cteValue{}, err
	}
	r, err := cteInterpret(env, x.Right)
	if err != nil {
		return cteValue{}, err
	}
	switch x.Op {
	case scan.KW_XOR:
		if l.kind != cvBool || r.kind != cvBool {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: xor on non-Boolean")
		}
		return cteBool(l.b != r.b), nil
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR:
		return cteArith(x.Op, l, r)
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		return cteCompare(x.Op, l, r)
	case scan.KW_IN:
		// `x in r` — M3 covers Range RHS (membership in [lo, hi])
		// and List RHS (linear scan). Set / Map keys / String contains
		// are M4 territory.
		if r.kind == cvRange {
			if r.s != "" {
				return cteValue{}, cteErr(cteUnsupported, "cte: `in` a non-integer range")
			}
			if l.kind != cvInt {
				return cteValue{}, cteErr(cteTypeMismatch, "cte: `in Range` needs integer LHS")
			}
			return cteBool(l.n == nil && l.i >= r.lo && l.i <= r.hi), nil
		}
		if r.kind == cvList {
			for _, it := range r.items {
				eq, err := cteEquals(l, it)
				if err != nil {
					return cteValue{}, err
				}
				if eq {
					return cteBool(true), nil
				}
			}
			return cteBool(false), nil
		}
		return cteValue{}, cteErr(cteUnsupported, "cte: `in` RHS must be Range or List")
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: unsupported binary op %v", x.Op)
}

func cteArith(op scan.TokenKind, l, r cteValue) (cteValue, *cteError) {
	if l.kind == cvDec || r.kind == cvDec {
		return cteDecArith(op, l, r)
	}
	// Promote int+real to real; otherwise keep operand kind.
	if l.kind == cvReal || r.kind == cvReal {
		lf := asFloat(l)
		rf := asFloat(r)
		switch op {
		case scan.PLUS:
			return cteReal(float64(lf + rf)), nil
		case scan.MINUS:
			return cteReal(float64(lf - rf)), nil
		case scan.STAR:
			return cteReal(float64(lf * rf)), nil
		case scan.SLASH:
			if rf == 0 {
				return cteValue{}, cteErr(cteDivByZero, "cte: real / by zero")
			}
			return cteReal(float64(lf / rf)), nil
		case scan.STARSTAR:
			pv, exact := realPow(lf, rf)
			if !exact {
				return cteValue{}, cteErr(cteUnsupported, "cte: real ** %g has no finite non-zero binary64 value the evaluator states (R-00-REALPOW-1)", rf)
			}
			return cteReal(pv), nil
		}
	}
	if l.kind != cvInt || r.kind != cvInt {
		return cteValue{}, cteErr(cteTypeMismatch, "cte: arithmetic on non-numeric")
	}
	switch op {
	case scan.PLUS:
		return cteBigInt(new(big.Int).Add(l.bigVal(), r.bigVal())), nil
	case scan.MINUS:
		return cteBigInt(new(big.Int).Sub(l.bigVal(), r.bigVal())), nil
	case scan.STAR:
		return cteBigInt(new(big.Int).Mul(l.bigVal(), r.bigVal())), nil
	case scan.SLASH:
		// Integer `/` is a compile error in user source per spec
		// §9 (`Math.quotient` is the spelled-out form); the
		// interpreter rejects it for symmetry.
		return cteValue{}, cteErr(cteTypeMismatch, "cte: integer / is a compile error; use Math.quotient")
	case scan.STARSTAR:
		return intPowBig(l, r)
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: arithmetic op %v", op)
}

func cteCompare(op scan.TokenKind, l, r cteValue) (cteValue, *cteError) {
	if l.kind == cvDec && (r.kind == cvInt || r.kind == cvReal) {
		r = cteDecOperand(r, l.dscale)
	} else if r.kind == cvDec && (l.kind == cvInt || l.kind == cvReal) {
		l = cteDecOperand(l, r.dscale)
	}
	// Equality on identical kinds; ordering on numeric pairs only
	// (M3 extends to enums / strings via Comparable contract).
	if op == scan.EQEQ || op == scan.SLASHEQ {
		eq, err := cteEquals(l, r)
		if err != nil {
			return cteValue{}, err
		}
		if op == scan.SLASHEQ {
			eq = !eq
		}
		return cteBool(eq), nil
	}
	if l.kind == cvDec && r.kind == cvDec && l.dscale == r.dscale {
		c := l.dec.Cmp(r.dec)
		switch op {
		case scan.LT:
			return cteBool(c < 0), nil
		case scan.GT:
			return cteBool(c > 0), nil
		case scan.LTEQ:
			return cteBool(c <= 0), nil
		case scan.GTEQ:
			return cteBool(c >= 0), nil
		}
	}
	if l.kind == cvReal || r.kind == cvReal {
		lf := asFloat(l)
		rf := asFloat(r)
		switch op {
		case scan.LT:
			return cteBool(lf < rf), nil
		case scan.GT:
			return cteBool(lf > rf), nil
		case scan.LTEQ:
			return cteBool(lf <= rf), nil
		case scan.GTEQ:
			return cteBool(lf >= rf), nil
		}
	}
	if l.kind == cvInt && r.kind == cvInt {
		c := cteCmpInt(l, r)
		switch op {
		case scan.LT:
			return cteBool(c < 0), nil
		case scan.GT:
			return cteBool(c > 0), nil
		case scan.LTEQ:
			return cteBool(c <= 0), nil
		case scan.GTEQ:
			return cteBool(c >= 0), nil
		}
	}
	// Text and code points order by code point (UTF-8 byte order is code
	// point order); an enumeration orders by ordinal (the checker admits
	// the operators on a Comparable one only).
	if ls, ok := cteText(l); ok {
		if rs, ok := cteText(r); ok {
			c := 0
			if l.kind == cvChar && r.kind == cvChar {
				switch {
				case l.c < r.c:
					c = -1
				case l.c > r.c:
					c = 1
				}
			} else {
				c = strings.Compare(ls, rs)
			}
			return cteOrdered(op, c)
		}
	}
	if l.kind == cvEnum && r.kind == cvEnum && l.typeName == r.typeName {
		c := 0
		switch {
		case l.i < r.i:
			c = -1
		case l.i > r.i:
			c = 1
		}
		return cteOrdered(op, c)
	}
	return cteValue{}, cteErr(cteTypeMismatch, "cte: comparison %v on incompatible kinds", op)
}

// cteText: the text of a String or of a code point.
func cteText(v cteValue) (string, bool) {
	switch v.kind {
	case cvString:
		return v.s, true
	case cvChar:
		return string(v.c), true
	}
	return "", false
}

// cteOrdered is the result of an ordering operator on a comparison c.
func cteOrdered(op scan.TokenKind, c int) (cteValue, *cteError) {
	switch op {
	case scan.LT:
		return cteBool(c < 0), nil
	case scan.GT:
		return cteBool(c > 0), nil
	case scan.LTEQ:
		return cteBool(c <= 0), nil
	case scan.GTEQ:
		return cteBool(c >= 0), nil
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: comparison %v", op)
}

func cteEquals(l, r cteValue) (bool, *cteError) {
	if l.kind != r.kind {
		// Allow int / real equality via promotion.
		if (l.kind == cvInt && r.kind == cvReal) || (l.kind == cvReal && r.kind == cvInt) {
			return asFloat(l) == asFloat(r), nil
		}
		// a code point and a one-glyph String are equal when their text is
		if ls, ok := cteText(l); ok {
			if rs, ok := cteText(r); ok {
				return ls == rs, nil
			}
		}
		return false, cteErr(cteTypeMismatch, "cte: == on incompatible kinds")
	}
	switch l.kind {
	case cvEnum:
		return l.typeName == r.typeName && l.i == r.i, nil
	case cvNone:
		return true, nil
	case cvList:
		if len(l.items) != len(r.items) {
			return false, nil
		}
		for i := range l.items {
			eq, err := cteEquals(l.items[i], r.items[i])
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case cvGroup:
		if l.typeName != r.typeName || len(l.fields) != len(r.fields) {
			return false, nil
		}
		for k, lv := range l.fields {
			rv, ok := r.fields[k]
			if !ok {
				return false, nil
			}
			eq, err := cteEquals(lv, rv)
			if err != nil || !eq {
				return false, err
			}
		}
		return true, nil
	case cvInt:
		return cteCmpInt(l, r) == 0, nil
	case cvReal:
		return l.f == r.f, nil
	case cvDec:
		if l.dscale != r.dscale {
			return false, cteErr(cteUnsupported, "cte: == on deltas of different scale")
		}
		return l.dec.Cmp(r.dec) == 0, nil
	case cvBool:
		return l.b == r.b, nil
	case cvString:
		return l.s == r.s, nil
	case cvChar:
		return l.c == r.c, nil
	case cvRange:
		return l.lo == r.lo && l.hi == r.hi && l.s == r.s && l.typeName == r.typeName, nil
	}
	return false, cteErr(cteTypeMismatch, "cte: == on unsupported kind")
}

func cteInterpretRange(env *cteEnv, x *parse.RangeExpr) (cteValue, *cteError) {
	lo, err := cteInterpret(env, x.Low)
	if err != nil {
		return cteValue{}, err
	}
	hi, err := cteInterpret(env, x.High)
	if err != nil {
		return cteValue{}, err
	}
	// A range of an enumeration's members or of code points keeps the
	// ordinals / code points as its bounds, tagged with its element kind
	// (cteValue.s): every consumer that reads integer bounds refuses it
	// (a `for`, an `in`, an index), and a constant of range type is
	// static data (R-09-RANGE-1, finding #1475).
	if lo.kind == cvEnum && hi.kind == cvEnum && lo.typeName == hi.typeName {
		r := cteRange(lo.i, hi.i)
		r.s, r.typeName = "enum", lo.typeName
		return r, nil
	}
	if lo.kind == cvChar && hi.kind == cvChar {
		r := cteRange(int64(lo.c), int64(hi.c))
		r.s = "char"
		return r, nil
	}
	if lo.kind != cvInt || hi.kind != cvInt {
		return cteValue{}, cteErr(cteTypeMismatch, "cte: range bounds must be integer")
	}
	if lo.n != nil || hi.n != nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: range bound beyond int64 not folded")
	}
	return cteRange(lo.i, hi.i), nil
}

func cteInterpretConcat(env *cteEnv, x *parse.ConcatExpr) (cteValue, *cteError) {
	l, err := cteInterpret(env, x.Left)
	if err != nil {
		return cteValue{}, err
	}
	r, err := cteInterpret(env, x.Right)
	if err != nil {
		return cteValue{}, err
	}
	if cteIsParser(l) && cteIsParser(r) {
		return cteParserSequence(env, l, r)
	}
	// a code point joins a String as its one-character text
	if l.kind == cvChar && r.kind == cvString {
		l = cteString(string(l.c))
	} else if l.kind == cvString && r.kind == cvChar {
		r = cteString(string(r.c))
	}
	if l.kind == cvList && r.kind == cvList {
		// List concatenation: a fresh List, its elements counted as units
		if err := env.allocate(int64(len(l.items) + len(r.items))); err != nil {
			return cteValue{}, err
		}
		items := append(append([]cteValue(nil), l.items...), r.items...)
		return cteList(items), nil
	}
	if l.kind != cvString || r.kind != cvString {
		return cteValue{}, cteErr(cteTypeMismatch, "cte: & on non-String operands (only string concat covered in M1)")
	}
	// R-12-CONST-10: the new string is created code point by code point.
	if err := env.allocate(int64(utf8.RuneCountInString(l.s) + utf8.RuneCountInString(r.s))); err != nil {
		return cteValue{}, err
	}
	return cteString(l.s + r.s), nil
}

// asFloat promotes an int or returns a real verbatim. Caller has
// already checked operand kinds belong to the numeric set.
func asFloat(v cteValue) float64 {
	switch v.kind {
	case cvInt:
		if v.n == nil {
			return float64(v.i)
		}
		f, _ := new(big.Float).SetInt(v.n).Float64() // round-to-nearest-even
		return f
	case cvReal:
		return v.f
	}
	return 0
}

// maxCTERealPowExp bounds the integer exponent the evaluator raises a
// real to exactly; a larger one is left to the run-time power.
const maxCTERealPowExp = 1024

// realPow is the real power base ** exp when the evaluator can state it
// exactly: an integer exponent whose exact rational power is a finite
// binary64 value. The run-time power rounds once from within 2^-140
// (R-00-REALPOW-1), so it returns the very same value whenever the exact
// power is representable. Any other power (a fractional exponent, a
// result that needs rounding, a zero base with a non-positive exponent,
// a non-finite operand) is not folded: exact is false and the constant is
// initialised at run time, where the power is defined.
func realPow(base, exp float64) (float64, bool) {
	if math.IsNaN(base) || math.IsInf(base, 0) || math.IsNaN(exp) || math.IsInf(exp, 0) {
		return 0, false
	}
	if exp != math.Trunc(exp) && base > 0 {
		return realFracPow(base, exp) // rounded once, as the run-time power does
	}
	if exp != math.Trunc(exp) || math.Abs(exp) > maxCTERealPowExp {
		return 0, false
	}
	n := int64(exp)
	if n == 0 {
		return 1, true
	}
	if base == 0 {
		if n < 0 {
			return 0, false
		}
		return 0, true
	}
	b := new(big.Rat)
	if b.SetFloat64(base) == nil {
		return 0, false
	}
	neg := n < 0
	if neg {
		n = -n
	}
	r := big.NewRat(1, 1)
	for ; n > 0; n >>= 1 {
		if n&1 == 1 {
			r.Mul(r, b)
		}
		if n > 1 {
			b.Mul(b, b)
		}
	}
	if neg {
		r.Inv(r)
	}
	f, _ := r.Float64() // the exact power rounded once to the nearest binary64
	if math.IsInf(f, 0) || f == 0 {
		return 0, false
	}
	return f, true
}

// maxCTEPowBits bounds the size of an exact integer power so a
// runaway exponent ends as the allocation-limit diagnostic, not as
// host memory exhaustion.
const maxCTEPowBits = 1 << 26

// intPowBig is exact integer exponentiation (R-12-CONST-6). A negative
// exponent yields 0, as the run-time helper does.
func intPowBig(l, r cteValue) (cteValue, *cteError) {
	if r.n != nil {
		if r.n.Sign() < 0 {
			return cteInt(0), nil
		}
		if l.n == nil && (l.i == 0 || l.i == 1) {
			return l, nil
		}
		if l.n == nil && l.i == -1 {
			if r.n.Bit(0) == 0 {
				return cteInt(1), nil
			}
			return l, nil
		}
		return cteValue{}, cteErr(cteAllocLimit, "cte: integer power result exceeds %d bits", maxCTEPowBits)
	}
	if r.i < 0 {
		return cteInt(0), nil
	}
	b := l.bigVal()
	if bl := b.BitLen(); bl > 1 && int64(bl-1) > maxCTEPowBits/max(r.i, 1) {
		return cteValue{}, cteErr(cteAllocLimit, "cte: integer power result exceeds %d bits", maxCTEPowBits)
	}
	return cteBigInt(new(big.Int).Exp(b, big.NewInt(r.i), nil)), nil
}

// cteBindCheck applies the binding-time rules of R-12-CONST-6 to v as it
// is bound to a name or position of type ti: an integer outside the
// type's range, and an approximate real that is infinite, NaN or outside
// the declared range, panic RangeOverflow (E_CTE_PANIC); an approximate
// real is normalised (negative zero becomes zero, R-02-FLOAT-ZERO-1) and
// a binary32 type rounds it to binary32 (R-02-FLOAT-1). A nil type, or
// one the evaluator has no rule for, leaves v unchanged.
func cteBindCheck(v cteValue, ti *TypeInfo) (cteValue, *cteError) {
	if ti == nil {
		return v, nil
	}
	switch {
	case ti.Kind == TkRef:
		// an optional `@T`: NONE, or a value bound to T (no nested
		// optionality, R-08-MAP_OPT-1)
		if v.kind == cvNone || ti.Elem == nil || ti.Elem.Kind == TkRef {
			return v, nil
		}
		return cteBindCheck(v, ti.Elem)
	case ti.Kind == TkDecimal:
		return cteDecBindCheck(v, ti)
	case v.kind == cvRange && IsRangeValue(ti):
		// a range value bound to `Range(T)`: a non-empty range's bounds are
		// T values (R-09-RANGE-1; an empty range binds whatever its
		// bounds)
		if v.lo <= v.hi && v.s == "" {
			if _, err := cteBindCheck(cteInt(v.lo), ti.Elem); err != nil {
				return v, err
			}
			if _, err := cteBindCheck(cteInt(v.hi), ti.Elem); err != nil {
				return v, err
			}
		}
		return v, nil
	case v.kind == cvInt && ti.Kind == TkRange:
		if ti.WideHigh != nil || ti.WordHigh != 0 {
			return v, nil
		}
		if v.n != nil || v.i < ti.Low || v.i > ti.High {
			return v, ctePanicErr("RangeOverflow", "value %s outside %d..%d", v.bigVal().String(), ti.Low, ti.High)
		}
	case v.kind == cvReal && ti.Kind == TkReal && IsApproximate(ti):
		f := v.f
		if IsSingle(ti) {
			f = float64(float32(f))
		}
		if math.IsNaN(f) || math.IsInf(f, 0) || (ti.HasRealBounds && (f < ti.RealLow || f > ti.RealHigh)) {
			return v, ctePanicErr("RangeOverflow", "real value %v outside the type's range", f)
		}
		if f == 0 {
			f = 0 // drops the sign of -0.0
		}
		return cteReal(f), nil
	}
	return v, nil
}

// cteRoundSingle rounds an approximate real result to binary32 when the
// expression's type is a `digits 1..6` type (the target rounds each
// result where it is produced).
func (e *cteEnv) cteRoundSingle(x parse.Expr, v cteValue) cteValue {
	if v.kind == cvReal && e.cr != nil && IsSingle(e.cr.TypeOf[x]) {
		return cteReal(float64(float32(v.f)))
	}
	return v
}

// cteFieldType is the declared type of a group's field, nil if unknown.
func cteFieldType(ti *TypeInfo, name string) *TypeInfo {
	if ti == nil {
		return nil
	}
	for _, f := range ti.Fields {
		if f.Name == name {
			return f.Type
		}
	}
	return nil
}

// cteAssignElement is `xs[i] = v` (or the compound `xs[i] op= v`) on a List
// variable: the variable is rebound to a copy of the List with the element
// replaced (a List is a value, R-00-IMMUT-1). The index is 1-based and in
// range or the evaluation panics.
func cteAssignElement(env *cteEnv, lhs parse.Expr, v cteValue, compound bool, op scan.TokenKind) *cteError {
	ix, ok := lhs.(*parse.IndexExpr)
	if !ok {
		return cteErr(cteUnsupported, "cte: assignment to non-ident LHS")
	}
	id, ok := ix.Array.(*parse.IdentExpr)
	if !ok {
		return cteErr(cteUnsupported, "cte: assignment to a nested element")
	}
	cur, ok := env.lookup(id.Name.Name)
	if !ok || cur.kind != cvList {
		return cteErr(cteUnsupported, "cte: element assignment on a non-List")
	}
	idx, err := cteInterpret(env, ix.Index)
	if err != nil {
		return err
	}
	if idx.kind != cvInt || idx.n != nil || idx.i < 1 || idx.i > int64(len(cur.items)) {
		return ctePanicErr("IndexOutOfRange", "index out of range 1..%d", len(cur.items))
	}
	if compound {
		nv, err := cteArith(op, cur.items[idx.i-1], v)
		if err != nil {
			return err
		}
		if lt := unwrapRef(env.declType(id.Name.Name)); lt != nil && lt.Elem != nil {
			if nv, err = cteModularSlot(lt.Elem, op, nv); err != nil { // `ring[i] += d` on a circle
				return err
			}
		}
		v = nv
	}
	if err := env.allocate(int64(len(cur.items))); err != nil {
		return err
	}
	items := append([]cteValue(nil), cur.items...)
	items[idx.i-1] = v
	nl := cteList(items)
	if !env.rebind(id.Name.Name, nl) {
		env.bind(id.Name.Name, nl)
	}
	return nil
}

// cteListFill evaluates `List(T).fill(n, v)`, a List of n copies of v.
func cteListFill(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError, bool) {
	m, ok := x.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "fill" || len(x.Args) != 2 {
		return cteValue{}, nil, false
	}
	tc, ok := m.Object.(*parse.CallExpr)
	if !ok {
		return cteValue{}, nil, false
	}
	id, ok := tc.Func.(*parse.IdentExpr)
	if !ok {
		return cteValue{}, nil, false
	}
	sym := env.cr.Refs[id]
	if sym == nil || sym.Kind != SymType || sym.Type == nil || sym.Type.Kind != TkSequence || IsText(sym.Type) {
		return cteValue{}, nil, false
	}
	for _, a := range x.Args {
		if a.Name.Name != "" || a.KeyExpr != nil || a.Mutable {
			return cteValue{}, cteErr(cteUnsupported, "cte: fill argument form"), true
		}
	}
	n, err := cteInterpret(env, x.Args[0].Value)
	if err != nil {
		return cteValue{}, err, true
	}
	if n.kind != cvInt || n.n != nil || n.i < 0 {
		return cteValue{}, cteErr(cteUnsupported, "cte: fill count is not a small natural number"), true
	}
	v, err := cteInterpret(env, x.Args[1].Value)
	if err != nil {
		return cteValue{}, err, true
	}
	if err := env.allocate(n.i); err != nil {
		return cteValue{}, err, true
	}
	items := make([]cteValue, n.i)
	for i := range items {
		items[i] = v
	}
	return cteList(items), nil, true
}
