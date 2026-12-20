package lower

import (
	"bravac/lower/facts"
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Function values are closures (finding #322, §11.6).
//
// A Brava function value is a pointer to a two-word closure record
//
//	{ ptr code, ptr env }
//
// and every function reached through a value takes the environment as a
// leading `ptr` parameter: `code(env, args...)`. A nested function that
// captures enclosing locals gets a stack-allocated record whose env holds
// the captured variables' addresses (it is downward-only, R-11-NEST-2, so
// the enclosing frame outlives every use). A top-level function used as a
// value gets a private constant record whose code is a thunk that drops
// the environment and calls the function, so direct calls keep the plain
// calling convention. Runtime kernels that take a comparator
// (`seq_sort_cmp`, `coll_*_eq`, ...) receive closure records the same way.

// closureFor returns the global closure record for the top-level function
// mangled (signature retTy(paramTys...)), emitting it and its thunk on
// first use.
func (l *lowerer) closureFor(mangled, retTy string, paramTys []string) string {
	return l.closureForAdapt(mangled, "", retTy, retTy, paramTys, paramTys, nil, nil)
}

// closureForAdapt is closureFor for a function whose own signature
// (innerRet, innerTys) differs from the function-type ABI (retTy,
// paramTys) it is called through. A function type carries `Integral` as
// the signed 128-bit word (fnABIType, finding #721); a function whose
// `require` / `ensure` bounds an `Integral` within the 64-bit word keeps
// that word, so the thunk sign-extends its result and narrows each such
// argument: a value past the word fails the `require` that bounds it, so
// it panics as the function's precondition would (R-11-REQUIRE-2); it
// never truncates. An unsigned 64-bit word (Word64) parameter takes
// 0 .. 2**64 - 1 and an unsigned result widens with zext (finding
// #1160: a Word64 predicate of 0xFFFF_FFFF_FFFF_FFFF passed to
// first_or panicked as a precondition failure): unsigned[i] marks
// parameter i, unsignedRets[i] result i (one entry per result of a
// function of several, finding #1092).
func (l *lowerer) closureForAdapt(mangled, name, retTy, innerRet string, paramTys, innerTys []string, unsigned, unsignedRets []bool) string {
	clo := mangled + ".clo"
	if l.closures == nil {
		l.closures = map[string]bool{}
	}
	if l.closures[clo] {
		return clo
	}
	l.closures[clo] = true
	thunk := mangled + ".thunk"
	params := []string{"ptr %env"}
	var args []string
	blk := &ir.BasicBlock{Label: "entry"}
	cur := blk
	fn := &ir.Function{Name: thunk}
	narrows := 0
	for i, t := range paramTys {
		params = append(params, fmt.Sprintf("%s %%a%d", t, i))
		in := innerTys[i]
		switch {
		case in == t:
			args = append(args, fmt.Sprintf("%s %%a%d", t, i))
		case t == "i128" && in == "i64":
			narrows++
			next := &ir.BasicBlock{Label: fmt.Sprintf("arg%d", i)}
			lo, hi := "-9223372036854775808", "9223372036854775807"
			if i < len(unsigned) && unsigned[i] {
				// A Word64 argument arrives as its value (0 .. 2**64 - 1,
				// a typed caller zero-extends) or as its slot bits
				// sign-extended (an erased Core instance, e.g. Query's
				// `any(xs, p)`, reads the element from an i64 slot): both
				// images truncate to the word's bits (FX7 sweep).
				lo, hi = "-9223372036854775808", "18446744073709551615"
			}
			cur.Lines = append(cur.Lines,
				fmt.Sprintf("  %%lo%d = icmp slt i128 %%a%d, %s", i, i, lo),
				fmt.Sprintf("  %%hi%d = icmp sgt i128 %%a%d, %s", i, i, hi),
				fmt.Sprintf("  %%out%d = or i1 %%lo%d, %%hi%d", i, i, i),
				"  "+l.checkBrLine(fmt.Sprintf("%%out%d", i), false, next.Label, "overflow"))
			fn.Blocks = append(fn.Blocks, cur)
			cur = next
			cur.Lines = append(cur.Lines, fmt.Sprintf("  %%w%d = trunc i128 %%a%d to i64", i, i))
			args = append(args, fmt.Sprintf("i64 %%w%d", i))
		default:
			cur.Lines = append(cur.Lines, fmt.Sprintf("  %%w%d = sext %s %%a%d to %s", i, t, i, in))
			args = append(args, fmt.Sprintf("%s %%w%d", in, i))
		}
	}
	fn.Sig = ir.MustSignature(fmt.Sprintf("internal %s %s(%s)", retTy, thunk, strings.Join(params, ", ")))
	call := fmt.Sprintf("call %s %s(%s)", innerRet, mangled, strings.Join(args, ", "))
	switch {
	case retTy == "void":
		cur.Lines = append(cur.Lines, "  "+call, "  ret void")
	case innerRet == retTy:
		cur.Lines = append(cur.Lines, "  %r = "+call, fmt.Sprintf("  ret %s %%r", retTy))
	case innerRet == "i64" && retTy == "i128":
		cur.Lines = append(cur.Lines, "  %w = "+call, "  %r = "+widenOp(unsignedRets, 0)+" i64 %w to i128", "  ret i128 %r")
	case len(splitAggregate(innerRet)) > 1 && len(splitAggregate(innerRet)) == len(splitAggregate(retTy)):
		// several results (finding #1092): each widened as a single one
		ins, outs := splitAggregate(innerRet), splitAggregate(retTy)
		cur.Lines = append(cur.Lines, "  %w = "+call)
		agg := "zeroinitializer"
		for i := range ins {
			cur.Lines = append(cur.Lines, fmt.Sprintf("  %%e%d = extractvalue %s %%w, %d", i, innerRet, i))
			el := fmt.Sprintf("%%e%d", i)
			switch {
			case ins[i] == outs[i]:
			case ins[i] == "i64" && outs[i] == "i128":
				cur.Lines = append(cur.Lines, fmt.Sprintf("  %%x%d = %s i64 %%e%d to i128", i, widenOp(unsignedRets, i), i))
				el = fmt.Sprintf("%%x%d", i)
			default:
				panic(fmt.Sprintf("lower: closure adapter %s -> %s for %s", innerRet, retTy, mangled))
			}
			cur.Lines = append(cur.Lines, fmt.Sprintf("  %%r%d = insertvalue %s %s, %s %s, %d", i, retTy, agg, outs[i], el, i))
			agg = fmt.Sprintf("%%r%d", i)
		}
		cur.Lines = append(cur.Lines, fmt.Sprintf("  ret %s %s", retTy, agg))
	default:
		panic(fmt.Sprintf("lower: closure adapter %s -> %s for %s", innerRet, retTy, mangled))
	}
	fn.Blocks = append(fn.Blocks, cur)
	if narrows > 0 {
		savedFn, savedBlk := l.b.Fn, l.b.Block
		l.b.Enter(fn)
		l.b.StartBlock("overflow")
		l.emitCheckFailure(facts.CheckRequire, panicWith("AssertError: require precondition violated in "+name))
		l.b.Fn, l.b.Block = savedFn, savedBlk
	}
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant { ptr, ptr } { ptr %s, ptr null }", clo, thunk))
	return clo
}

// cmpClosure is closureFor for a derived / user comparator `i1 (ptr, ptr)`
// handed to a runtime kernel.
func (l *lowerer) cmpClosure(fn string) string {
	return l.closureFor(fn, "i1", []string{"ptr", "ptr"})
}

// funcTypeLLVM returns the LLVM result and parameter types of a TkFunc
// in the function-type ABI: `Integral` is the signed 128-bit word
// (fnABIType, finding #721).
func funcTypeLLVM(ft *check.TypeInfo) (string, []string) {
	return funcSigLLVM(ft, fnABIType)
}

// funcOwnLLVM returns the LLVM result and parameter types of a declared
// function's own signature: a bounded `Integral` is the 64-bit word.
func funcOwnLLVM(ft *check.TypeInfo) (string, []string) {
	return funcSigLLVM(ft, ir.LLVMType)
}

func funcSigLLVM(ft *check.TypeInfo, conv func(*check.TypeInfo) string) (string, []string) {
	retTy := "void"
	var params []string
	if ft == nil {
		return retTy, nil
	}
	if len(ft.Returns) > 1 {
		// several results: one aggregate (resultsType, finding #1092)
		parts := make([]string, len(ft.Returns))
		for i, r := range ft.Returns {
			parts[i] = conv(r)
		}
		retTy = "{" + strings.Join(parts, ", ") + "}"
	} else if len(ft.Returns) > 0 && ft.Returns[0] != nil && ft.Returns[0].Kind != check.TkUnit {
		retTy = conv(ft.Returns[0])
	}
	for _, p := range ft.Params {
		params = append(params, conv(p))
	}
	return retTy, params
}

// fnABIType is the LLVM type of a function type's parameter or result:
// every `Integral` slot is the signed 128-bit word, so a function value
// carries any integer range value exactly (R-02-COUNT-1, finding #721),
// however the function type was spelled or instantiated.
func fnABIType(ti *check.TypeInfo) string {
	if ti != nil && ti.Kind == check.TkIntegral {
		return "i128"
	}
	return ir.LLVMType(ti)
}

// callClosure emits a call through the closure record clo.
func (l *lowerer) callClosure(clo, retTy string, args []value) value {
	code := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: code, Ty: "ptr", Addr: clo})
	envp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" { ptr, ptr }, ptr %s, i32 0, i32 1", envp, clo)
	env := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: env, Ty: "ptr", Addr: envp})
	parts := []string{"ptr " + env}
	for _, a := range args {
		parts = append(parts, fmt.Sprintf("%s %s", a.ty, a.reg))
	}
	if retTy == "void" {
		l.b.Emit("call void %s(%s)", code, strings.Join(parts, ", "))
		return value{reg: "void", ty: "void"}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call %s %s(%s)", r, retTy, code, strings.Join(parts, ", "))
	return value{reg: r, ty: retTy}
}

// widenOp is the extension of result i of a closure adapter: zext for an
// unsigned word (unsignedRets[i]), sext otherwise.
func widenOp(unsignedRets []bool, i int) string {
	if i < len(unsignedRets) && unsignedRets[i] {
		return "zext"
	}
	return "sext"
}

// erasedClosure is the closure record of the top-level function sym for a
// call of an erased Core instance (a bodied Query function compiled once
// for every element type, e.g. `any(s, predicate)`), whose declared
// function-typed parameter fnTy names a type parameter. The erased body
// calls it with each such argument as its collection slot (`ptr`, the i64
// cell an element is stored as) and reads such a result as a slot; the
// thunk decodes each slot into the function's own parameter type and
// encodes its result. The function-type ABI (closureForAdapt) passes an
// integer as i128, which the erased caller never did: the argument arrived
// in half a register (FX7 sweep: a Word64 predicate failed its own range
// check). ok is false when no erased position needs the adaptation or a
// result cannot be encoded in a slot without a box.
func (l *lowerer) erasedClosure(mangled, name string, sym *check.Symbol, fnTy *check.TypeInfo) (string, bool) {
	if sym == nil || sym.Type == nil || fnTy == nil || fnTy.Kind != check.TkFunc ||
		len(fnTy.Params) != len(sym.Type.Params) {
		return "", false
	}
	erased := false
	for _, p := range fnTy.Params {
		if p != nil && p.Kind == check.TkTypeParam {
			erased = true
		}
	}
	retErased := len(fnTy.Returns) == 1 && fnTy.Returns[0] != nil && fnTy.Returns[0].Kind == check.TkTypeParam
	if !erased && !retErased {
		return "", false
	}
	innerRet, inner := funcOwnLLVM(sym.Type)
	outerRet, outer := funcTypeLLVM(fnTy)
	if retErased {
		switch innerRet {
		case "i128", "void":
			return "", false
		}
		if isInlineOpt(innerRet) || ir.IsRangeRep(innerRet) {
			return "", false // a result that needs a box
		}
		outerRet = "ptr"
	}
	clo := mangled + ".eclo"
	if l.closures == nil {
		l.closures = map[string]bool{}
	}
	if l.closures[clo] {
		return clo, true
	}
	l.closures[clo] = true
	thunk := mangled + ".ethunk"
	params := []string{"ptr %env"}
	for i, p := range fnTy.Params {
		t := outer[i]
		if p != nil && p.Kind == check.TkTypeParam {
			t = "ptr"
		}
		params = append(params, fmt.Sprintf("%s %%a%d", t, i))
	}
	fn := &ir.Function{Name: thunk, Sig: ir.MustSignature(fmt.Sprintf("internal %s %s(%s)", outerRet, thunk, strings.Join(params, ", ")))}
	savedFn, savedBlk := l.b.Fn, l.b.Block
	l.b.Enter(fn)
	l.b.StartBlock("entry")
	var args []string
	for i, p := range fnTy.Params {
		a := fmt.Sprintf("%%a%d", i)
		in := inner[i]
		if p != nil && p.Kind == check.TkTypeParam {
			raw := l.b.FreshReg()
			l.b.Emit("%s = ptrtoint ptr %s to i64", raw, a)
			var v value
			if in == "i128" {
				v = l.unboxWide(raw, sym.Type.Params[i])
			} else {
				v = slotDecode(l.b, raw, in)
			}
			args = append(args, fmt.Sprintf("%s %s", in, coerce(l.b, v, in)))
			continue
		}
		if outer[i] == in {
			args = append(args, fmt.Sprintf("%s %s", in, a))
			continue
		}
		args = append(args, fmt.Sprintf("%s %s", in, coerce(l.b, value{reg: a, ty: outer[i]}, in)))
	}
	call := fmt.Sprintf("call %s %s(%s)", innerRet, mangled, strings.Join(args, ", "))
	switch {
	case innerRet == "void":
		l.b.Emit("%s", call)
		l.b.Emit("ret void")
	case retErased:
		r := l.b.FreshReg()
		l.b.Emit("%s = %s", r, call)
		cell := slotEncode(l.b, value{reg: r, ty: innerRet})
		p := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", p, cell)
		l.b.Emit("ret ptr %s", p)
	default:
		r := l.b.FreshReg()
		l.b.Emit("%s = %s", r, call)
		out := r
		if innerRet != outerRet {
			out = coerce(l.b, value{reg: r, ty: innerRet}, outerRet)
		}
		l.b.Emit("ret %s %s", outerRet, out)
	}
	l.b.Fn, l.b.Block = savedFn, savedBlk
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant { ptr, ptr } { ptr %s, ptr null }", clo, thunk))
	return clo, true
}

// eraseClosureArgs replaces each function argument of the call x of an
// erased Core instance fd by its erasedClosure, where fd's declared
// parameter is a function type over a type parameter.
func (l *lowerer) eraseClosureArgs(x *parse.CallExpr, fd *parse.FunctionDecl, args []value) {
	if fd == nil || fd.Body == nil {
		return
	}
	dsym := l.symOf(fd)
	if dsym == nil || dsym.Type == nil || !check.InCorePackage(dsym, "Query", "Collections") {
		return
	}
	for i, a := range x.Args {
		if i >= len(args) || i >= len(dsym.Type.Params) || a.Name.Name != "" {
			continue
		}
		pt := dsym.Type.Params[i]
		if pt != nil && pt.Kind == check.TkTypeParam && args[i].ty != "ptr" {
			// A value in a type-parameter position is passed as the slot
			// the erased body reads it as (FX7 sweep: a Byte argument was
			// passed as an i8 to a `ptr` parameter, its upper bits
			// garbage, so `contains` missed it).
			var cell string
			switch args[i].ty {
			case "i1", "i8", "i16", "i32":
				cell = l.b.FreshReg()
				l.b.Emit("%s = zext %s %s to i64", cell, args[i].ty, args[i].reg)
			default:
				cell = slotEncode(l.b, args[i])
			}
			p := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", p, cell)
			args[i] = value{reg: p, ty: "ptr"}
			continue
		}
		if pt == nil || pt.Kind != check.TkFunc {
			continue
		}
		id, ok := a.Value.(*parse.IdentExpr)
		if !ok {
			continue
		}
		fsym := l.cr.Refs[id]
		if fsym == nil || fsym.Kind != check.SymFunction {
			continue
		}
		e, ok := l.knownFuncs[fsym.Name]
		if !ok {
			continue
		}
		if clo, ok := l.erasedClosure(e.mangled, fsym.Name, fsym, pt); ok {
			args[i] = value{reg: clo, ty: "ptr"}
		}
	}
}
