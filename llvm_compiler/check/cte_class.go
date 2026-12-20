package check

import (
	"fmt"
	"math"
	"math/big"
	"strings"
	"unicode/utf8"

	"bravac/parse"
)

// Class values, function values and calls across packages in the
// compile-time evaluator (R-12-CONST-1, R-07-CTOR-12, finding #1474).
//
// A class instance is an immutable object (its fields are fixed at
// construction, R-07-STRUCT, and a "mutation" derives a new object through
// a template constructor, R-07-TEMPLATE-1), with no identity a program can
// observe: so the evaluator holds it as the same field map a group has
// (cvGroup), and the constant is one object whatever the number of reads
// (docs/spec/design/decisions.md, #1474: a class constant is immutable immortal static
// data).
//
// A function value is its declaration (cvFunc); a call runs the callee's
// body in the CheckResult that checked it (EffectTable.FuncCR), so a
// constant of one package may call another package's functions.

// ownerCR is the CheckResult that checked fd's body: the callee's own for a
// function of another unit, cr itself otherwise.
func ownerCR(cr *CheckResult, fd *parse.FunctionDecl) *CheckResult {
	if cr != nil && cr.Effects != nil {
		if o := cr.Effects.FuncCR[fd]; o != nil {
			return o
		}
	}
	return cr
}

// cteBuildClass constructs a class instance from the internal construction
// call `Name(field = value, ...)` a constructor's body ends in
// (parse.desugarConstructors); a template construction `Name(from old, f =
// v)` starts from the fields of old.
func cteBuildClass(env *cteEnv, x *parse.CallExpr, sym *Symbol, ti *TypeInfo) (cteValue, *cteError, bool) {
	if _, ok := sym.Decl.(*parse.ClassDecl); !ok {
		return cteValue{}, nil, false
	}
	if t := env.cr.TypeOf[x]; t != nil && t.Kind == TkClass && len(t.Fields) > 0 {
		ti = t // the instance: its fields' types are the arguments'
	}
	fields := map[string]cteValue{}
	for i, a := range x.Args {
		if a.Mutable || a.KeyExpr != nil {
			return cteValue{}, cteErr(cteUnsupported, "cte: class %q construction argument form", sym.Name), true
		}
		v, err := cteInterpret(env, a.Value)
		if err != nil {
			return cteValue{}, err, true
		}
		// a template: the first, unnamed argument that is an instance of
		// the class itself (R-07-TEMPLATE-1; the desugared template
		// constructor passes its `from` parameter so)
		if a.From || (i == 0 && a.Name.Name == "" && v.kind == cvGroup && v.typeName == sym.Name) {
			if v.kind != cvGroup {
				return cteValue{}, cteErr(cteTypeMismatch, "cte: template of %q is not an object", sym.Name), true
			}
			for k, fv := range v.fields {
				fields[k] = fv
			}
			continue
		}
		name := a.Name.Name
		if name == "" {
			if i >= len(ti.Fields) {
				return cteValue{}, cteErr(cteUnsupported, "cte: too many positional arguments for class %q", sym.Name), true
			}
			name = ti.Fields[i].Name
		}
		v, err = cteBindCheck(v, cteFieldType(ti, name))
		if err != nil {
			return cteValue{}, err, true
		}
		fields[name] = v
	}
	if len(fields) != len(ti.Fields) {
		return cteValue{}, cteErr(cteUnsupported, "cte: class %q construction leaves a field unassigned", sym.Name), true
	}
	if err := env.allocate(1); err != nil {
		return cteValue{}, err, true
	}
	return cteGroup(sym.Name, fields), nil, true
}

// cteResolveCallee resolves the target of a call: its declaration, and the
// receiver of a method-form call (`x.f(a)` is `f(x, a)`), nil for a plain
// one. A call through a function value names the value's function.
func cteResolveCallee(env *cteEnv, x *parse.CallExpr) (*parse.FunctionDecl, parse.Expr, *cteError) {
	if id, ok := x.Func.(*parse.IdentExpr); ok {
		if v, bound := env.lookup(id.Name.Name); bound && v.kind == cvFunc {
			return v.fn, nil, nil
		}
	}
	if fd := resolveCallToFunctionDecl(env.cr, x); fd != nil {
		return fd, nil, nil
	}
	m, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return nil, nil, cteErr(cteUnsupported, "cte: call of %q does not resolve to a FunctionDecl%s", calleeName(x.Func), cteOverloadHint(env.cr, x))
	}
	shim := &checker{cr: env.cr}
	if shim.isPackageObject(m.Object) {
		if fd := shim.calleeDecl(x); fd != nil {
			return fd, nil, nil
		}
		return nil, nil, cteErr(cteUnsupported, "cte: call of %q does not resolve to one function", m.Member.Name)
	}
	for _, sym := range []*Symbol{env.cr.MethodOverload[x], env.cr.CoreMethodOverload[x], env.cr.Overload[x]} {
		if sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
				return fd, m.Object, nil
			}
		}
	}
	// a method-form combinator on a Parser: the checker leaves the call
	// without a symbol (an imported class value, finding #490); it is
	// Parse's function of that name taking the receiver first
	if parserCombinators[m.Member.Name] || m.Member.Name == "map" {
		for _, fd := range env.cr.Effects.PackageFuncs["Parse"][m.Member.Name] {
			if len(fd.Params) == len(x.Args)+1 && fd.Params[0].Typ != nil && isParserTypeExpr(fd.Params[0].Typ) {
				return fd, m.Object, nil
			}
		}
	}
	return nil, nil, cteErr(cteUnsupported, "cte: method-form call of %q does not resolve", m.Member.Name)
}

// isParserTypeExpr: the type expression names Parse's Parser.
func isParserTypeExpr(t parse.TypeExpr) bool {
	if pt, ok := t.(*parse.ParamType); ok {
		t = pt.Base
	}
	nt, ok := t.(*parse.NamedType)
	return ok && len(nt.Name) > 0 && nt.Name[len(nt.Name)-1].Name == "Parser"
}

// cteCallFunction runs the function fd on the call x: its arguments (a
// method-form receiver first) are evaluated in the caller's environment,
// bound to the parameters under their declared types, the `require`
// clauses are checked (a violated one panics, R-11-REQUIRE-2), and the body
// is interpreted in the CheckResult that checked it.
func cteCallFunction(env *cteEnv, x *parse.CallExpr, fd *parse.FunctionDecl, recv parse.Expr) (cteValue, *cteError) {
	if pure, known := ownerCR(env.cr, fd).PurityOf[fd]; known && !pure {
		return cteValue{}, cteErr(cteUnsupported, "cte: impure function %q in CTE position", fd.Name.Name)
	}
	n := len(x.Args)
	if recv != nil {
		n++
	}
	if n > len(fd.Params) {
		return cteValue{}, cteErr(cteUnsupported, "cte: too many args to %q", fd.Name.Name)
	}
	args := make([]cteValue, len(fd.Params))
	given := make([]bool, len(fd.Params))
	next := 0
	bindPos := func(e parse.Expr) *cteError {
		v, err := cteInterpret(env, e)
		if err != nil {
			return err
		}
		args[next], given[next] = v, true
		next++
		return nil
	}
	if recv != nil {
		if err := bindPos(recv); err != nil {
			return cteValue{}, err
		}
	}
	for _, a := range x.Args {
		if a.Name.Name != "" {
			continue
		}
		if next >= len(fd.Params) {
			return cteValue{}, cteErr(cteUnsupported, "cte: too many args to %q", fd.Name.Name)
		}
		if err := bindPos(a.Value); err != nil {
			return cteValue{}, err
		}
	}
	for _, a := range x.Args {
		if a.Name.Name == "" {
			continue
		}
		idx := paramIndex(fd, a.Name.Name)
		if idx < 0 || given[idx] {
			return cteValue{}, cteErr(cteUnsupported, "cte: argument %q of %q", a.Name.Name, fd.Name.Name)
		}
		v, err := cteInterpret(env, a.Value)
		if err != nil {
			return cteValue{}, err
		}
		args[idx], given[idx] = v, true
	}
	return cteRunFunction(env, fd, args, given)
}

// cteRunFunction runs fd on argument values already evaluated (given marks
// the parameters that have one; an omitted one takes its default).
func cteRunFunction(env *cteEnv, fd *parse.FunctionDecl, args []cteValue, given []bool) (cteValue, *cteError) {
	if v, handled, err := cteBodylessCall(env, fd, args, given); handled {
		return v, err
	}
	if fd.Body == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: function %q has no body (extern / intrinsic)", fd.Name.Name)
	}
	// The frame runs in the CheckResult that checked the callee.
	frame := newCTEEnv(nil)
	frame.cr = ownerCR(env.cr, fd)
	if frame.cr != nil && frame.cr.Symbols[fd] == nil && env.state != nil && env.state.home != nil {
		frame.cr = ownerCR(env.state.home, fd)
	}
	frame.state = env.state
	frame.fn = fd
	for i, p := range fd.Params {
		if p.Typ == nil {
			continue // a bare-slot type parameter: no value binding
		}
		if !given[i] {
			if p.Default == nil {
				return cteValue{}, cteErr(cteUnsupported, "cte: missing arg for parameter %q", p.Name.Name)
			}
			dv, err := cteInterpret(frame, p.Default)
			if err != nil {
				return cteValue{}, err
			}
			args[i] = dv
		}
		if err := frame.bindChecked(p.Name.Name, args[i]); err != nil {
			return cteValue{}, err
		}
	}
	for _, r := range fd.Requires {
		if isNoneContract(r) {
			continue
		}
		c, err := cteInterpret(frame, r)
		if err != nil {
			return cteValue{}, err
		}
		if c.kind != cvBool {
			return cteValue{}, cteErr(cteTypeMismatch, "cte: require of %q is not a Boolean", fd.Name.Name)
		}
		if !c.b {
			return cteValue{}, ctePanicErr("AssertError", "require precondition violated in %s", fd.Name.Name)
		}
	}
	// Pre-bind any function-level local declarations.
	for _, loc := range fd.Locals {
		if err := cteBindLocal(frame, loc); err != nil {
			return cteValue{}, err
		}
	}
	v, ctl, err := cteInterpretBlock(frame, fd.Body)
	if err != nil {
		return cteValue{}, err
	}
	if ctl == cteReturn {
		if sym := frame.cr.Symbols[fd]; sym != nil && sym.Type != nil {
			if len(sym.Type.Returns) == 1 {
				return cteBindCheck(v, sym.Type.Returns[0])
			}
			if len(sym.Type.Returns) > 1 && v.kind == cvTuple && len(v.items) == len(sym.Type.Returns) {
				items := make([]cteValue, len(v.items))
				for i := range v.items {
					bv, err := cteBindCheck(v.items[i], sym.Type.Returns[i])
					if err != nil {
						return cteValue{}, err
					}
					items[i] = bv
				}
				return cteValue{kind: cvTuple, items: items}, nil
			}
		}
		return v, nil
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: function %q did not return a value", fd.Name.Name)
}

// isNoneContract: the clause is `none` (no condition).
func isNoneContract(e parse.Expr) bool {
	switch c := e.(type) {
	case *parse.NoneLit:
		return true
	case *parse.IdentExpr:
		return c.Name.Name == "none"
	}
	return false
}

// cteBodylessCall evaluates a call of a function that has no Brava body:
// the compiler-provided conversion `brava.as_word` (the same machine word
// under another type: the argument itself), and the Core operations the
// evaluator models (cteCoreOp). handled is false for any other.
func cteBodylessCall(env *cteEnv, fd *parse.FunctionDecl, args []cteValue, given []bool) (cteValue, bool, *cteError) {
	if fd.Body != nil {
		return cteValue{}, false, nil
	}
	if v, handled, err := cteKernelPrimitive(env, fd, args, given); handled {
		return v, true, err
	}
	if fd.IntrinsicName == "brava.as_word" && fd.Name.Name == "thunk_word" && len(args) == 1 && given[0] &&
		args[0].kind == cvFunc && args[0].fn != nil {
		// Parse's thunk_word: a rule function's identity, the same number
		// for the same function (R-17-GRAMMAR-1)
		if env.state.funcIDs == nil {
			env.state.funcIDs = map[*parse.FunctionDecl]int64{}
		}
		id, ok := env.state.funcIDs[args[0].fn]
		if !ok {
			id = int64(len(env.state.funcIDs) + 1)
			env.state.funcIDs[args[0].fn] = id
		}
		return cteInt(id), true, nil
	}
	if fd.IntrinsicName == "brava.as_word" && len(args) >= 1 && given[0] {
		return args[0], true, nil
	}
	if strings.HasPrefix(fd.IntrinsicName, "brava.math_") {
		if v, ok := cteMathIntrinsic(fd.IntrinsicName, args, given); ok {
			return v, true, nil
		}
	}
	// map(p, f) of a Parser: the lowerer hands Parse's typed_map the
	// function wrapped to take and give a ParsedValue (lower.parseTypedV)
	if fd.Name.Name == "map" && len(fd.Params) == 2 && len(args) == 2 && given[0] && given[1] &&
		fd.Params[0].Typ != nil && isParserTypeExpr(fd.Params[0].Typ) && args[1].kind == cvFunc {
		tm := cteParseFunc(env, "typed_map", 2)
		if tm == nil {
			return cteValue{}, true, cteErr(cteUnsupported, "cte: Parse.typed_map is not available")
		}
		f := args[1]
		f.adapt = true
		v, err := cteRunFunction(env, tm, []cteValue{args[0], f}, []bool{true, true})
		return v, true, err
	}
	// combine(a, b, f) of Parsers: Parse's typed_combine over f wrapped to
	// take two ParsedValues and give one (lower.parseTypedV)
	if fd.Name.Name == "combine" && len(fd.Params) == 3 && len(args) == 3 && given[0] && given[1] && given[2] &&
		fd.Params[0].Typ != nil && isParserTypeExpr(fd.Params[0].Typ) && args[2].kind == cvFunc {
		tc := cteParseFunc(env, "typed_combine", 3)
		if tc == nil {
			return cteValue{}, true, cteErr(cteUnsupported, "cte: Parse.typed_combine is not available")
		}
		f := args[2]
		f.adapt = true
		v, err := cteRunFunction(env, tc, []cteValue{args[0], args[1], f}, []bool{true, true, true})
		return v, true, err
	}
	if v, ok, err := cteExternOp(env, fd, args, given); ok {
		return v, true, err
	}
	if v, ok, err := cteCoreOp(env, fd.Name.Name, args, given); ok {
		return v, true, err
	}
	return cteValue{}, false, nil
}

// cteCoreOp is a Core operation of the evaluator's model: `count` of a
// String, List, Set or Map, and `append` of a List (a fresh List, R-12-CONST-10
// allocation units for its elements).
func cteCoreOp(env *cteEnv, name string, args []cteValue, given []bool) (cteValue, bool, *cteError) {
	for i := range args {
		if !given[i] {
			return cteValue{}, false, nil
		}
	}
	switch name {
	case "count":
		if len(args) != 1 {
			return cteValue{}, false, nil
		}
		switch a := args[0]; a.kind {
		case cvString:
			return cteInt(int64(utf8.RuneCountInString(a.s))), true, nil
		case cvList, cvSet, cvMap:
			return cteInt(int64(len(a.items))), true, nil
		}
	case "get":
		// get(m, k): the value at k, NONE when k is absent (R-17-MAP-2)
		if len(args) == 2 && args[0].kind == cvMap {
			for i, k := range args[0].items {
				if same, err := cteEquals(k, args[1]); err != nil || same {
					return args[0].vals[i], true, err
				}
			}
			return cteValue{kind: cvNone}, true, nil
		}
		// get(s, i): the element at the 1-based i, NONE outside 1..count
		if len(args) == 2 && args[0].kind == cvList && args[1].kind == cvInt {
			if i := args[1]; i.n == nil && i.i >= 1 && i.i <= int64(len(args[0].items)) {
				return args[0].items[i.i-1], true, nil
			}
			return cteValue{kind: cvNone}, true, nil
		}
	case "contains", "contains_key":
		if len(args) == 2 {
			switch a := args[0]; {
			case a.kind == cvSet || a.kind == cvList && name == "contains" || a.kind == cvMap && name == "contains_key":
				for _, item := range a.items {
					if same, err := cteEquals(item, args[1]); err != nil || same {
						return cteBool(true), true, err
					}
				}
				return cteBool(false), true, nil
			}
		}
	case "is_empty":
		switch a := args[0]; {
		case len(args) != 1:
		case a.kind == cvString:
			return cteBool(a.s == ""), true, nil
		case a.kind == cvList || a.kind == cvSet || a.kind == cvMap:
			return cteBool(len(a.items) == 0), true, nil
		}
	case "first", "last":
		if len(args) == 1 && args[0].kind == cvList {
			items := args[0].items
			if len(items) == 0 {
				return cteValue{}, true, ctePanicErr("IndexOutOfRange", "%s of an empty List", name)
			}
			if name == "first" {
				return items[0], true, nil
			}
			return items[len(items)-1], true, nil
		}
	case "abs":
		if len(args) == 1 && args[0].kind == cvInt {
			return cteBigInt(new(big.Int).Abs(args[0].bigVal())), true, nil
		}
	case "min", "max":
		if len(args) == 2 && args[0].kind == cvInt && args[1].kind == cvInt {
			c := args[0].bigVal().Cmp(args[1].bigVal())
			if name == "min" && c <= 0 || name == "max" && c >= 0 {
				return args[0], true, nil
			}
			return args[1], true, nil
		}
	case "append":
		if len(args) == 2 && args[0].kind == cvList {
			if err := env.allocate(int64(len(args[0].items)) + 1); err != nil {
				return cteValue{}, true, err
			}
			items := make([]cteValue, 0, len(args[0].items)+1)
			items = append(items, args[0].items...)
			items = append(items, args[1])
			return cteList(items), true, nil
		}
	}
	return cteValue{}, false, nil
}

// cteTryCall evaluates `T'try(x)` for an integer range type T: x when it
// lies in T, NONE otherwise (R-02-CONV-6).
func cteTryCall(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError, bool) {
	a, ok := x.Func.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "try" || len(x.Args) != 1 || env.cr == nil {
		return cteValue{}, nil, false
	}
	id, ok := a.X.(*parse.IdentExpr)
	if !ok {
		return cteValue{}, nil, false
	}
	sym := env.cr.Refs[id]
	if sym == nil || sym.Kind != SymType || sym.Type == nil || sym.Type.Kind != TkRange && sym.Type.Kind != TkByte {
		return cteValue{}, nil, false
	}
	v, err := cteInterpret(env, x.Args[0].Value)
	if err != nil {
		return cteValue{}, err, true
	}
	if v.kind != cvInt {
		return cteValue{}, cteErr(cteUnsupported, "cte: 'try of a non-integer"), true
	}
	lo, hi := sym.Type.Low, sym.Type.High
	if sym.Type.Kind == TkByte {
		lo, hi = 0, 255
	}
	if v.n != nil || v.i < lo || v.i > hi {
		return cteValue{kind: cvNone}, nil, true
	}
	return v, nil, true
}

// cteOverloadHint names why an identifier call has no recorded target.
func cteOverloadHint(cr *CheckResult, x *parse.CallExpr) string {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return fmt.Sprintf(" (callee form %T)", x.Func)
	}
	sym := cr.Refs[id]
	if sym == nil {
		return " (no symbol)"
	}
	return fmt.Sprintf(" (symbol kind %d, %d overloads)", sym.Kind, len(sym.Overloads))
}

// cteCodeCall evaluates `T'code(n)` (R-02-CODE-3): the member of CodePoint,
// or of a code enumeration, numbered n. A number that is no member is left
// to the run-time path, where the call is an `@T`.
func cteCodeCall(env *cteEnv, x *parse.CallExpr, a *parse.AttrExpr) (cteValue, *cteError) {
	id, _ := a.X.(*parse.IdentExpr)
	if id == nil || env.cr == nil || len(x.Args) != 1 {
		return cteValue{}, cteErr(cteUnsupported, "cte: 'code call form")
	}
	sym := env.cr.Refs[id]
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: 'code of a non-type")
	}
	nv, err := cteInterpret(env, x.Args[0].Value)
	if err != nil {
		return cteValue{}, err
	}
	if nv.kind != cvInt || nv.n != nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: 'code of a non-integer")
	}
	t := sym.Type
	if !codeIsMember(t, nv.i) {
		return cteValue{}, cteErr(cteUnsupported, "cte: 'code(%d) is no member of %s", nv.i, sym.Name)
	}
	if t.Kind == TkChar {
		return cteChar(rune(nv.i)), nil
	}
	ord := CodeOrdinal(t, nv.i)
	if ord < 0 || ord >= len(t.EnumNames) {
		return cteValue{}, cteErr(cteUnsupported, "cte: 'code(%d) of %s", nv.i, sym.Name)
	}
	return cteEnum(sym.Name, t.EnumNames[ord], int64(ord)), nil
}

// RoundIntegralFloat applies a Math operation that returns an integral float.
func RoundIntegralFloat(operation string, value float64) (float64, bool) {
	switch operation {
	case "floor":
		return math.Floor(value), true
	case "ceil":
		return math.Ceil(value), true
	case "trunc":
		return math.Trunc(value), true
	}
	return 0, false
}

// cteMathIntrinsic evaluates a Math intrinsic of real operands: each is the
// IEEE-754 operation the machine instruction computes, correctly rounded
// (sqrt, fma) or exact (the rest).
func cteMathIntrinsic(name string, args []cteValue, given []bool) (cteValue, bool) {
	f := make([]float64, len(args))
	for i, a := range args {
		if !given[i] || a.kind != cvReal {
			return cteValue{}, false
		}
		f[i] = a.f
	}
	switch name {
	case "brava.math_floor", "brava.math_ceil", "brava.math_trunc":
		if len(f) != 1 {
			return cteValue{}, false
		}
		r, ok := RoundIntegralFloat(strings.TrimPrefix(name, "brava.math_"), f[0])
		return cteReal(r), ok
	case "brava.math_sqrt", "brava.math_fabs", "brava.math_round":
		if len(f) != 1 {
			return cteValue{}, false
		}
		var r float64
		switch name {
		case "brava.math_sqrt":
			r = math.Sqrt(f[0])
		case "brava.math_fabs":
			r = math.Abs(f[0])
		default:
			r = math.Round(f[0])
		}
		return cteReal(r), true
	case "brava.math_fma":
		if len(f) == 3 {
			return cteReal(math.FMA(f[0], f[1], f[2])), true
		}
	}
	return cteValue{}, false
}
