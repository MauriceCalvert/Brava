package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Typed parsers (§17.22, R-17-PARSE-19/21, R-17-PARSEOP-3/8, finding
// #527).
//
// A Parser(T) matches the same way whatever its T: Parse's matcher is
// ordinary Brava over Parser(Match) nodes, and every Parser(T) instance has
// the same layout (Parser has no field of type T). T only says what value a
// match produces. Parse computes that value after matching as a ParsedValue, the
// one machine word a value of any type travels in (the uniform word
// encoding of a generic slot: `coerce` to and from `ptr`).
//
// The compiler converts between a T and its ParsedValue where T is known, at the
// call: map(p, f) hands Parse f wrapped in an adapter taking and giving a
// ParsedValue; find, find_after, find_all, parse and the function forms of
// replace_first / replace_all call Parse's ParsedValue bodies and convert the
// result to T.

// parseTypedSurfaces names the Parse functions whose signatures carry a
// T value, so their calls are lowered here.
var parseTypedSurfaces = map[string]bool{
	"map": true, "find": true, "find_after": true, "find_all": true,
	"parse": true, "replace_first": true, "replace_all": true, "combine": true,
}

// isParseSymbol reports whether sym is a function declared in the Parse
// package, directly or in one of its classes (a class member's symbol
// carries no file, so its declaration is looked up).
func (l *lowerer) isParseSymbol(sym *check.Symbol) bool {
	if sym == nil {
		return false
	}
	if sym.File != nil {
		for _, d := range sym.File.Decls {
			if pd, ok := d.(*parse.PackageDecl); ok && len(pd.Name) == 1 && pd.Name[0].Name == "Parse" {
				return true
			}
		}
		return false
	}
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.Pkg.Name != "Parse" {
			continue
		}
		for _, e := range ext.Pkg.Public {
			cd, ok := e.Decl.(*parse.ClassDecl)
			if !ok {
				continue
			}
			for _, m := range cd.Public {
				if m == sym.Decl {
					return true
				}
			}
		}
	}
	return false
}

// lowerParseTypedCall lowers a call of one of parseTypedSurfaces. ok is
// false for every other call.
func (l *lowerer) lowerParseTypedCall(x *parse.CallExpr) (value, bool) {
	name, operands, ok := l.parseTypedSurface(x)
	if !ok {
		return value{}, false
	}
	ops := make([]value, len(operands))
	for i, o := range operands {
		ops[i] = l.lowerExprV(o)
	}
	return l.parseTypedV(x, name, operands, ops), true
}

// parseTypedSurface reports a call of one of parseTypedSurfaces of the
// shape its lowering takes: its name and its operands (a method form's
// receiver first). Shared by both paths (the OIR emitter's parseTyped).
func (l *lowerer) parseTypedSurface(x *parse.CallExpr) (string, []parse.Expr, bool) {
	var operands []parse.Expr
	name := ""
	var sym *check.Symbol
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
		sym = l.cr.Refs[f]
	case *parse.MemberExpr:
		name = f.Member.Name
		if obj, ok := f.Object.(*parse.IdentExpr); ok && l.cr.Refs[obj] != nil && l.cr.Refs[obj].Kind == check.SymPackage {
			sym = l.cr.Refs[obj].Members.Lookup(name)
		} else {
			operands = append(operands, f.Object)
		}
	default:
		return "", nil, false
	}
	if !parseTypedSurfaces[name] {
		return "", nil, false
	}
	if ov := l.cr.Overload[x]; ov != nil {
		sym = ov
	}
	for _, a := range x.Args {
		operands = append(operands, a.Value)
	}
	if sym != nil {
		fd, ok := sym.Decl.(*parse.FunctionDecl)
		if !ok || fd.Body != nil || !l.isParseSymbol(sym) {
			return "", nil, false
		}
	} else if !((name == "map" && len(operands) == 2 || name == "combine" && len(operands) == 3) &&
		l.isParserExpr(operands[0])) {
		// A method-form combinator on an imported class value carries
		// no symbol (finding #490); only map and combine are Parser
		// methods here.
		return "", nil, false
	}
	n := map[string]int{"map": 2, "find": 2, "find_after": 3, "find_all": 2, "parse": 2, "replace_first": 3, "replace_all": 3,
		"combine": 3}[name]
	if len(operands) != n {
		return "", nil, false
	}
	if name == "replace_first" || name == "replace_all" {
		ft := l.exprTypeInfo(operands[2])
		if ft == nil || ft.Kind != check.TkFunc {
			return "", nil, false // the String form has a body
		}
	}
	return name, operands, true
}

// parseTypedV is a typed surface's value core on its operands' values
// (parseTypedSurface's shape): the call of Parse's ParsedValue body and
// the conversion of its result to T. Every operand is borrowed; the
// result is what the body returns, converted: a find's @T holds the one
// value the body's word List carried (the List is freed), find_all's
// List(T) is the body's (or its rebuilt copy), map's Parser and the
// replacements' String the body's own.
func (l *lowerer) parseTypedV(x *parse.CallExpr, name string, operands []parse.Expr, ops []value) value {
	switch name {
	case "map":
		p := coerce(l.b, ops[0], "ptr")
		f := l.valueAdapterOf(ops[1], l.exprTypeInfo(operands[1]), operands[1])
		e := l.parseHelper("Parser", "typed_map")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", r, e.mangled, p, f)
		return value{reg: r, ty: "ptr"}
	case "combine":
		// combine(a, b, f) (R-17-PARSE-27): Parse's typed_combine over f
		// wrapped to take two ParsedValues and give one
		a := coerce(l.b, ops[0], "ptr")
		b := coerce(l.b, ops[1], "ptr")
		f := l.valueAdapterOf(ops[2], l.exprTypeInfo(operands[2]), operands[2])
		e := l.parseHelper("Parser", "typed_combine")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s, ptr %s)", r, e.mangled, a, b, f)
		return value{reg: r, ty: "ptr"}
	case "find", "find_after":
		s := coerce(l.b, ops[0], "ptr")
		b := coerce(l.b, ops[1], "ptr")
		// The helpers take `start: Integral` (a 128-bit word): the
		// argument is widened here, since an `i64` passed to an `i128`
		// parameter leaves its upper word undefined (finding #1335).
		start := "1"
		if name == "find_after" {
			wide := l.b.FreshReg()
			l.b.Emit("%s = sext i64 %s to i128", wide, coerce(l.b, ops[2], "i64"))
			start = wide
		}
		helper := "typed_find"
		if name == "find_after" {
			helper = "typed_find_after" // checks start <= count(s)
		}
		e := l.parseHelper("Parse", helper)
		vs := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s, i128 %s)", vs, e.mangled, s, b, start)
		ti := l.typedCallResult(x)
		if ti != nil && ti.Kind == check.TkRef && ir.LLVMType(ti) == "ptr" {
			// a pointer-shaped T: the value moved out of the word List
			// by a function of its own, whose result is owned
			r := l.b.FreshReg()
			l.b.Emit("%s = call ptr %s(ptr %s)", r, l.parseTakeFirst(ti.Elem), vs)
			return value{reg: r, ty: "ptr"}
		}
		return l.optionalFromValues(vs, ti)
	case "find_all":
		s := coerce(l.b, ops[0], "ptr")
		b := coerce(l.b, ops[1], "ptr")
		e := l.parseHelper("Parse", "typed_find_all")
		vs := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", vs, e.mangled, s, b)
		return value{reg: l.wordAs(vs, l.typedCallResult(x)), ty: "ptr"}
	case "parse":
		s := coerce(l.b, ops[0], "ptr")
		b := coerce(l.b, ops[1], "ptr")
		e := l.parseHelper("Parse", "typed_parse")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", r, e.mangled, s, b)
		// A Result's Ok payload is a generic slot: it holds the value
		// in the word encoding the ParsedValue already is; a List of
		// counted values (a Match) is rebuilt into a List described by its
		// type, so the Result's drop releases what it holds (#1272).
		return value{reg: l.rebuildOkPayload(r, operands[1], x), ty: "ptr"}
	}
	// replace_first, replace_all (the function form)
	s := coerce(l.b, ops[0], "ptr")
	b := coerce(l.b, ops[1], "ptr")
	f := l.valueAdapterOf(ops[2], l.exprTypeInfo(operands[2]), operands[2])
	e := l.parseHelper("Parse", "typed_"+name)
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, ptr %s, ptr %s)", r, e.mangled, s, b, f)
	return value{reg: r, ty: "ptr"}
}

// typedCallResult is the checker's type of a typed-surface call: @T,
// List(T) or Result(T, ParseError) with T instantiated.
func (l *lowerer) typedCallResult(x *parse.CallExpr) *check.TypeInfo {
	return l.exprTypeInfo(x)
}

// optionalFromValues turns typed_find' list (empty, or the one value)
// into an @T of type ti.
func (l *lowerer) optionalFromValues(vs string, ti *check.TypeInfo) value {
	var elem *check.TypeInfo
	if ti != nil && ti.Kind == check.TkRef {
		elem = ti.Elem
	}
	optTy := "ptr"
	if ti != nil {
		optTy = ir.LLVMType(ti)
	}
	n := l.seqCount(vs)
	present := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, 0", present, n)
	someL := l.b.FreshLabel("parse_some")
	noneL := l.b.FreshLabel("parse_none")
	joinL := l.b.FreshLabel("parse_found")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", present, someL, noneL)

	l.b.StartBlock(someL)
	raw := l.seqAt(vs, "0")
	w := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", w, raw)
	someV := ""
	if len(optTy) > 5 && optTy[:5] == "{i1, " {
		payloadTy := optTy[5 : len(optTy)-1]
		payload := l.wordTo(w, elem, payloadTy)
		t := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", t, optTy)
		someV = l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s %s, %s %s, 1", someV, optTy, t, payloadTy, payload)
	} else {
		someV = l.wordAs(w, elem)
	}
	someEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(noneL)
	noneV := "null"
	if optTy != "ptr" {
		noneV = l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 false, 0", noneV, optTy)
	}
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(joinL)
	r := l.b.FreshReg()
	l.b.Emit("%s = phi %s [ %s, %%%s ], [ %s, %%%s ]", r, optTy, someV, someEnd, noneV, noneL)
	// The word List, consumed (its one value moved to the result), is
	// freed.
	l.dropSeq(value{reg: vs, ty: "ptr"})
	return value{reg: r, ty: optTy}
}

// parseTakeFirst emits (once per element type) `ptr (ptr %vs)`: the value
// of type elem the word List vs (a find body's result: empty, or the one
// value) carries, converted from its word (wordAs), or null; vs, consumed,
// is freed. The value moves out of vs (a ParsedValue is handed on once),
// so the result owns its reference.
func (l *lowerer) parseTakeFirst(elem *check.TypeInfo) string {
	name := "@brava_parse_take." + sanitizeTypeName(l.instanceTypeName(elem))
	if l.parseAdapters == nil {
		l.parseAdapters = map[string]bool{}
	}
	if l.parseAdapters[name] {
		return name
	}
	l.parseAdapters[name] = true
	saved := l.b
	l.b = ir.NewBuilder(saved.Mod)
	defer func() { l.b = saved }()
	l.b.NewFunction(fmt.Sprintf("internal ptr %s(ptr %%vs)", name), name)
	l.b.StartBlock("entry")
	n := l.seqCount("%vs")
	present := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, 0", present, n)
	l.b.Emit("br i1 %s, label %%some, label %%none", present)
	l.b.StartBlock("some")
	raw := l.seqAt("%vs", "0")
	w := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", w, raw)
	v := l.wordAs(w, elem)
	l.dropSeq(value{reg: "%vs", ty: "ptr"})
	l.b.Emit("ret ptr %s", v)
	l.b.StartBlock("none")
	l.dropSeq(value{reg: "%vs", ty: "ptr"})
	l.b.Emit("ret ptr null")
	return name
}

// wordTo converts the word w (a ParsedValue) to a value of type ti, whose LLVM
// type is ty. A ParsedValue is a moved value: Parse computes each one
// afresh (produce) and hands it on once, so the conversion that reads it
// consumes it — a value wider than a word gives its box back once read,
// a rebuilt List its word List (wordAs).
func (l *lowerer) wordTo(w string, ti *check.TypeInfo, ty string) string {
	if ty == "ptr" {
		return l.wordAs(w, ti)
	}
	v := coerce(l.b, value{reg: w, ty: "ptr"}, ty)
	if isBoxedWide(ty) && !l.keepWideBoxes {
		l.b.Emit("call void %s(ptr %s)", l.boxPartFn("release"), w)
	}
	return v
}

// wordAs is the ptr-typed value of ti a word stands for. A List whose
// elements are wider than a word holds them boxed as ParsedValues; its own
// slots hold them in the collection encoding, so it is rebuilt, and the
// word List (raw slots), consumed, is freed. A List of counted elements
// (a find_all's Matches, their Strings: phase P8) is rebuilt too: the
// word List's raw slots own nothing, while each ParsedValue is the one
// reference to its value (moved, never copied), so the values move into a
// List described by its type, whose slots own them.
func (l *lowerer) wordAs(w string, ti *check.TypeInfo) string {
	if !listNeedsRebuild(ti, 0) && !(ti != nil && ti.Kind == check.TkSequence && l.holdsEnds(setElemType(ti), 0)) {
		return w
	}
	elem := setElemType(ti)
	ety := ir.LLVMType(elem)
	r := l.mapList(w, l.collDescriptor(ti), func(raw string) string {
		ew := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", ew, raw)
		return slotEncode(l.b, value{reg: l.wordTo(ew, elem, ety), ty: ety})
	})
	l.dropSeq(value{reg: w, ty: "ptr"})
	return r
}

// valueWord is v (of type ti) as a word: the inverse of wordAs/wordTo.
//
// A List of counted elements (a map function's List(String), say) becomes
// a word List too, since wordAs rebuilds every such List from one: its
// raw slots own one reference to each element, and v, whose reference
// the caller hands over (an adapter's f result), is given back. Passing
// v through unchanged let wordAs read a typed List as a word List and
// free its elements with it (finding #2238).
func (l *lowerer) valueWord(v value, ti *check.TypeInfo) string {
	if !listNeedsRebuild(ti, 0) {
		if ti == nil || ti.Kind != check.TkSequence || !l.holdsEnds(setElemType(ti), 0) {
			return coerce(l.b, v, "ptr")
		}
		elem := setElemType(ti)
		ety := ir.LLVMType(elem)
		src := coerce(l.b, v, "ptr")
		words := l.mapList(src, "", func(raw string) string {
			ev := slotDecode(l.b, raw, ety)
			// the slot's element is v's; the word List takes a reference
			// of its own before v is given back
			l.walkHeld("retain", ev, elem)
			w := l.valueWord(ev, elem)
			r := l.b.FreshReg()
			l.b.Emit("%s = ptrtoint ptr %s to i64", r, w)
			return r
		})
		l.dropSeq(value{reg: src, ty: "ptr"})
		return words
	}
	elem := setElemType(ti)
	ety := ir.LLVMType(elem)
	return l.mapList(coerce(l.b, v, "ptr"), "", func(raw string) string {
		ev := slotDecode(l.b, raw, ety)
		w := l.valueWord(ev, elem)
		r := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", r, w)
		return r
	})
}

// listNeedsRebuild reports whether ti is a List whose elements (at any
// depth) are wider than a word, so its slots and its ParsedValue differ.
func listNeedsRebuild(ti *check.TypeInfo, depth int) bool {
	if ti == nil || ti.Kind != check.TkSequence || depth > 8 {
		return false
	}
	elem := setElemType(ti)
	if elem == nil {
		return false
	}
	return isBoxedWide(ir.LLVMType(elem)) || listNeedsRebuild(elem, depth+1)
}

// mapList emits a loop building a new List from src, each slot converted
// by conv (an i64 slot in, an i64 slot out).
// The new List is described by the record desc (collDescriptor), or holds
// raw slots (ParsedValue words) when desc is "".
func (l *lowerer) mapList(src, desc string, conv func(raw string) string) string {
	n := l.seqCount(src)
	dst := l.b.FreshReg()
	if desc != "" {
		l.emitSeqNewDesc(dst, desc)
	} else {
		l.emitSeqNewRaw(dst)
	}
	entry := l.b.Block.Label
	headL := l.b.FreshLabel("parse_list_head")
	bodyL := l.b.FreshLabel("parse_list_body")
	doneL := l.b.FreshLabel("parse_list_done")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	// Named registers: the index and its successor are defined out of
	// the order unnamed registers must follow.
	i := "%" + l.b.FreshLabel("parse_list_i")
	next := "%" + l.b.FreshLabel("parse_list_next")
	// The back edge's block is known only after the body is emitted.
	phiAt := len(l.b.Block.Lines)
	l.b.Emit("PHI")
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	head := l.b.Block
	l.b.StartBlock(bodyL)
	raw := l.seqAt(src, i)
	slot := conv(raw)
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", dst, slot)
	l.b.Emit("%s = add i64 %s, 1", next, i)
	back := l.b.Block.Label
	l.b.Emit("br label %%%s", headL)
	head.Lines[phiAt] = fmt.Sprintf("  %s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, entry, next, back)
	l.b.StartBlock(doneL)
	return dst
}

// valueAdapterOf takes the value v of a function f: function(X) return Y
// (of type ft) and returns a closure record of the same function taking and giving ParsedValues:
// its code converts the ParsedValue to X, calls f, and converts the Y result
// back (a String result is already a word). The record has f's record as
// its environment and outlives the call (a Parser holds it): a constant
// when f is a top-level function's constant record (the usual case), else
// heap-allocated and not given back (a function value known only at run
// time, e.g. a parameter; finding #1367).
func (l *lowerer) valueAdapterOf(v value, ft *check.TypeInfo, operand parse.Expr) string {
	fv := coerce(l.b, v, "ptr")
	if !strings.HasPrefix(fv, "@") {
		if cv, ok := l.constFunctionValue(operand); ok {
			fv = cv
		}
	}
	if ft == nil || ft.Kind != check.TkFunc || len(ft.Params) < 1 || len(ft.Params) > 2 || len(ft.Returns) != 1 {
		panic(fmt.Sprintf("lower: Parse adapter for a function value of neither one nor two parameters (%s), finding #527",
			check.DisplayName(l.cr, ft)))
	}
	code := ""
	if len(ft.Params) == 1 {
		code = l.adapterCode(ft.Params[0], ft.Returns[0])
	} else {
		code = l.adapterCode2(ft.Params[0], ft.Params[1], ft.Returns[0])
	}
	if strings.HasPrefix(fv, "@") {
		// f is a top-level function's constant closure record, so its
		// adapter is a constant too: nothing to allocate, nothing to free
		// (finding #1367). One record per (adapter, f) pair.
		name := fmt.Sprintf("@\"brava_parse_rec.%s|%s\"", strings.TrimPrefix(code, "@brava_parse_adapt."), strings.Trim(fv[1:], "\""))
		if l.parseAdapters == nil {
			l.parseAdapters = map[string]bool{}
		}
		if !l.parseAdapters[name] {
			l.parseAdapters[name] = true
			l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant { ptr, ptr } { ptr %s, ptr %s }", name, code, fv))
		}
		return name
	}
	l.addExtern(`ptr @brava_rt_alloc(i64)`)
	rec := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_alloc(i64 16)", rec)
	l.b.Emit("store ptr %s, ptr %s", code, rec)
	envp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" { ptr, ptr }, ptr %s, i32 0, i32 1", envp, rec)
	l.b.Emit("store ptr %s, ptr %s", fv, envp)
	return rec
}

// constFunctionValue is the constant closure record of operand when it
// names a top-level function (the ownership IR carries the value in a slot,
// where it no longer shows as a constant).
func (l *lowerer) constFunctionValue(operand parse.Expr) (string, bool) {
	id, ok := operand.(*parse.IdentExpr)
	if !ok || l.oirAuto == nil {
		return "", false
	}
	sym := l.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymFunction {
		return "", false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || l.oirBuilder().Enclosing(fd) != nil {
		return "", false // a nested function's record lives on a frame
	}
	v, ok := l.functionValueV(sym)
	if !ok || !strings.HasPrefix(v.reg, "@") {
		return "", false
	}
	return v.reg, true
}

// adapterCode emits (once per argument and result type) the code of a
// ParsedValue adapter: `ptr (ptr %env, ptr %w)` where %env is the adapted
// function's closure record.
func (l *lowerer) adapterCode(arg, res *check.TypeInfo) string {
	// A ParsedValue word holds an `Integral` as the signed 64-bit word;
	// the function-type ABI carries it at 128 bits (finding #721).
	argTy, resTy := ir.LLVMType(arg), ir.LLVMType(res)
	if arg != nil && arg.Kind == check.TkIntegral {
		argTy = "i64"
	}
	if res != nil && res.Kind == check.TkIntegral {
		resTy = "i64"
	}
	key := sanitizeTypeName(l.instanceTypeName(arg) + "_to_" + l.instanceTypeName(res))
	name := "@brava_parse_adapt." + key
	if l.parseAdapters == nil {
		l.parseAdapters = map[string]bool{}
	}
	if l.parseAdapters[name] {
		return name
	}
	l.parseAdapters[name] = true
	saved := l.b
	l.b = ir.NewBuilder(saved.Mod)
	defer func() { l.b = saved }()
	l.b.NewFunction(fmt.Sprintf("internal ptr %s(ptr %%env, ptr %%w)", name), name)
	l.b.StartBlock("entry")
	x := l.wordTo("%w", arg, argTy)
	code := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: code, Ty: "ptr", Addr: "%env"})
	envp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" { ptr, ptr }, ptr %%env, i32 0, i32 1", envp)
	fenv := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: fenv, Ty: "ptr", Addr: envp})
	callArg := fmt.Sprintf("%s %s", argTy, x)
	if abi := fnABIType(arg); abi != argTy {
		callArg = fmt.Sprintf("i128 %s", l.liftI128(value{reg: x, ty: argTy}, false))
	}
	r := l.b.FreshReg()
	rv := value{reg: r, ty: resTy}
	if abi := fnABIType(res); abi != resTy {
		l.b.Emit("%s = call i128 %s(ptr %s, %s)", r, code, fenv, callArg)
		rv = l.narrowWide(r)
	} else {
		l.b.Emit("%s = call %s %s(ptr %s, %s)", r, resTy, code, fenv, callArg)
	}
	if argTy == "ptr" && l.holdsEnds(arg, 0) {
		// the argument the ParsedValue moved in (the one reference to a
		// Match, a String, ...) is the adapter's: f borrowed it, so it is
		// given back once f returns (phase P8; it leaked, with its Strings)
		l.walkHeld("release", value{reg: x, ty: "ptr"}, arg)
	}
	out := l.valueWord(rv, res)
	l.b.Emit("ret ptr %s", out)
	return name
}

// adapterCode2 emits (once per argument and result types) the code of a
// two-argument ParsedValue adapter, combine's (R-17-PARSE-27):
// `ptr (ptr %env, ptr %w1, ptr %w2)` where %env is the adapted function's
// closure record. Each argument is converted from its word as
// adapterCode's one is, and given back once f returns.
func (l *lowerer) adapterCode2(arg1, arg2, res *check.TypeInfo) string {
	args := []*check.TypeInfo{arg1, arg2}
	tys := make([]string, 2)
	for i, a := range args {
		tys[i] = ir.LLVMType(a)
		if a != nil && a.Kind == check.TkIntegral {
			tys[i] = "i64"
		}
	}
	resTy := ir.LLVMType(res)
	if res != nil && res.Kind == check.TkIntegral {
		resTy = "i64"
	}
	key := sanitizeTypeName(l.instanceTypeName(arg1) + "_and_" + l.instanceTypeName(arg2) + "_to_" + l.instanceTypeName(res))
	name := "@brava_parse_adapt2." + key
	if l.parseAdapters == nil {
		l.parseAdapters = map[string]bool{}
	}
	if l.parseAdapters[name] {
		return name
	}
	l.parseAdapters[name] = true
	saved := l.b
	l.b = ir.NewBuilder(saved.Mod)
	defer func() { l.b = saved }()
	l.b.NewFunction(fmt.Sprintf("internal ptr %s(ptr %%env, ptr %%w1, ptr %%w2)", name), name)
	l.b.StartBlock("entry")
	xs := []string{l.wordTo("%w1", arg1, tys[0]), l.wordTo("%w2", arg2, tys[1])}
	code := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: code, Ty: "ptr", Addr: "%env"})
	envp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" { ptr, ptr }, ptr %%env, i32 0, i32 1", envp)
	fenv := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: fenv, Ty: "ptr", Addr: envp})
	callArgs := make([]string, 2)
	for i, a := range args {
		callArgs[i] = fmt.Sprintf("%s %s", tys[i], xs[i])
		if abi := fnABIType(a); abi != tys[i] {
			callArgs[i] = fmt.Sprintf("i128 %s", l.liftI128(value{reg: xs[i], ty: tys[i]}, false))
		}
	}
	r := l.b.FreshReg()
	rv := value{reg: r, ty: resTy}
	if abi := fnABIType(res); abi != resTy {
		l.b.Emit("%s = call i128 %s(ptr %s, %s, %s)", r, code, fenv, callArgs[0], callArgs[1])
		rv = l.narrowWide(r)
	} else {
		l.b.Emit("%s = call %s %s(ptr %s, %s, %s)", r, resTy, code, fenv, callArgs[0], callArgs[1])
	}
	for i, a := range args {
		if tys[i] == "ptr" && l.holdsEnds(a, 0) {
			l.walkHeld("release", value{reg: xs[i], ty: "ptr"}, a)
		}
	}
	out := l.valueWord(rv, res)
	l.b.Emit("ret ptr %s", out)
	return name
}

// rebuildOkPayload converts the fresh Result r of Parse's typed_parse, a
// Result(ParsedValue, ParseError) whose Ok payload is the parsed value in
// its word encoding, to the call's Result(T, ParseError), T the parser's
// type argument (the call's own type is the declaration's, T still
// open). Each instance has its own layout (value-representation step 5,
// inst_layout.go): when T's payload is not a pointer word (a scalar, a
// 128-bit value, an optional) the value is decoded from its word into a
// new Result of the call's instance and r's storage is given back; a
// List payload is rebuilt into a List described by its type, so the
// Result's drop releases what it holds (#1272). The ParseError of an Err
// is a pointer in both layouts. r is new (one reference).
//
// typed_parse is a body compiled once for every T (an erased body, plan
// step 10): this conversion is its boundary.
func (l *lowerer) rebuildOkPayload(r string, parser parse.Expr, x *parse.CallExpr) string {
	pti := l.exprTypeInfo(parser)
	if pti == nil || len(pti.Params) != 1 {
		panic("lower: Parse.parse: the parser's type argument is unknown (value-representation step 5)")
	}
	pt := pti.Params[0]
	want := l.parseResultType(x, pt)
	okW := l.resultVariantOf(want, 0, "Parse.parse")
	errW := l.resultVariantOf(want, 1, "Parse.parse")
	if errW.storeTy(0) != "ptr" || errW.slot(0) != 1 {
		panic("lower: Parse.parse: a ParseError payload that is not a pointer word (value-representation step 5)")
	}
	// the source: Result(ParsedValue, ParseError), its Ok payload a word
	// at struct index 1 (a ParsedValue is a pointer)
	const srcTy = "{ i8, ptr }"
	tag := l.loadTag(okW.tagType(), r)
	isOk := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, %d", isOk, tag, okW.tag)
	fixL := l.b.FreshLabel("parse_ok_fix")
	doneL := l.b.FreshLabel("parse_ok_done")
	from := l.b.Block.Label
	l.b.Emit("br i1 %s, label %%%s, label %%%s", isOk, fixL, doneL)
	l.b.StartBlock(fixL)
	fp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %s, ptr %s, i32 0, i32 1", fp, srcTy, r)
	w := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: w, Ty: "ptr", Addr: fp})
	out := r
	if okW.storeTy(0) == "ptr" && okW.slot(0) == 1 && okW.fieldTypes[0] == "ptr" {
		// a pointer payload: the same layout; a List is rebuilt in place
		if pt != nil && pt.Kind == check.TkSequence && !hasTypeParam(pt) && (listNeedsRebuild(pt, 0) || l.holdsEnds(setElemType(pt), 0)) {
			nl := l.wordAs(w, pt)
			l.b.Emit("store ptr %s, ptr %s", nl, fp)
		}
	} else {
		// the value decoded from its word into the instance's own Result;
		// a box the word was (a 128-bit value, an optional, a range value)
		// and r's storage are given back
		working := okW.fieldTypes[0]
		v := value{reg: l.wordTo(w, pt, working), ty: working}
		nr := l.buildResult(want, 0, v)
		l.ensureExtern("@brava_rt_free")
		l.b.Emit("call void @brava_rt_free(ptr %s)", r)
		out = nr.reg
	}
	fixEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
	if out == r {
		return r
	}
	res := l.b.FreshReg()
	l.b.Emit("%s = phi ptr [ %s, %%%s ], [ %s, %%%s ]", res, r, from, out, fixEnd)
	return res
}

// parseResultType is Parse.parse's Result(T, ParseError) for the call x
// over the parser type argument pt: the call's type with its open T
// replaced by pt.
func (l *lowerer) parseResultType(x *parse.CallExpr, pt *check.TypeInfo) *check.TypeInfo {
	rt := l.cr.TypeOf[x]
	if rt == nil || len(rt.Params) != 2 {
		panic("lower: Parse.parse: the call's Result type is unknown (value-representation step 5)")
	}
	if p := rt.Params[0]; p != nil && p.Kind == check.TkTypeParam {
		return l.substInstance(rt, map[string]*check.TypeInfo{p.ParamName: pt}, 0)
	}
	return rt
}
