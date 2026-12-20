package lower

import (
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// deliverDecl is the `deliver` method of the sink class typeName, or nil.
func (l *lowerer) deliverDecl(typeName string) *parse.FunctionDecl {
	for fd := range l.funcByDecl {
		if fd.Name.Name == "deliver" && len(fd.Params) > 0 && firstParamTypeName(fd) == typeName {
			return fd
		}
	}
	return nil
}

// returnsSinkResult reports whether fd's one result is named SinkResult.
func returnsSinkResult(fd *parse.FunctionDecl) bool {
	if len(fd.Returns) != 1 {
		return false
	}
	nt, ok := fd.Returns[0].(*parse.NamedType)
	return ok && len(nt.Name) > 0 && nt.Name[len(nt.Name)-1].Name == "SinkResult"
}

// sinkResultAdapter emits (once per deliver) the function the sink stack calls
// in place of a deliver that returns a SinkResult: it calls deliver, applies the
// result's exit_code (R-15-TERM-2) and annotations (R-15-SINK-6) and returns the
// outcome the walk reads. The record is the walk's (passed through).
func (l *lowerer) sinkResultAdapter(deliver string) string {
	if n, ok := l.sinkAdapters[deliver]; ok {
		return n
	}
	if l.sinkAdapters == nil {
		l.sinkAdapters = map[string]string{}
	}
	name := fmt.Sprintf("@brava_sink_adapt.%d", len(l.sinkAdapters)+1)
	l.sinkAdapters[deliver] = name
	l.emitSinkAdapter(name, nil, "  %res = call ptr "+deliver+"(ptr %inst, ptr %rec)", true)
	return name
}

// emitSinkAdapter emits `internal ptr name(ptr %inst, ptr %rec)`: pre, then the
// line that calls the sink into %res, then (for a SinkResult) the application of
// its exit code and annotations, and the outcome the walk reads.
func (l *lowerer) emitSinkAdapter(name string, pre []string, call string, isResult bool) {
	l.ensureExtern("@brava_rt_panic_set_exit_code")
	l.ensureExtern("@brava_rt_panic_merge_annotations")
	fn := &ir.Function{Name: name, Sig: ir.MustSignature(fmt.Sprintf("internal ptr %s(ptr %%inst, ptr %%rec)", name))}
	body := append(append([]string{}, pre...), call)
	if !isResult {
		// the function returns the outcome itself
		body = append(body, "  ret ptr %res")
		fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "entry", Lines: body})
		l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
		return
	}
	body = append(body,
		"  %flagp = getelementptr "+pInb+" %SinkResult, ptr %res, i32 0, i32 2, i32 0",
		"  %flag = load i1, ptr %flagp",
		"  br i1 %flag, label %setcode, label %annot",
	)
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "entry", Lines: body})
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "setcode", Lines: []string{
		"  %codep = getelementptr " + pInb + " %SinkResult, ptr %res, i32 0, i32 2, i32 1",
		"  %code = load i64, ptr %codep",
		"  call void @brava_rt_panic_set_exit_code(i64 %code)",
		"  br label %annot",
	}})
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "annot", Lines: []string{
		"  %annp = getelementptr " + pInb + " %SinkResult, ptr %res, i32 0, i32 1",
		"  %ann = load ptr, ptr %annp",
		"  call void @brava_rt_panic_merge_annotations(ptr %rec, ptr %ann)",
		"  %outp = getelementptr " + pInb + " %SinkResult, ptr %res, i32 0, i32 0",
		"  %out = load ptr, ptr %outp",
		// the result is the adapter's (a callee's result is owned,
		// D-RC-12): released once applied
		"  call void " + l.partFn("release", check.UniverseSinkRecord("SinkResult")) + "(ptr %res)",
		"  ret ptr %out",
	}})
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
}

// lowerFunctionSink lowers Panic.register of a sink given as a top-level function
// (R-15-REG-2): register(f), register(f, options), register(f, config) and
// register(f, config, options). The registration's instance slot carries the
// configuration value (R-15-SINK-19); an adapter, generated per function, calls f
// with the record (and the configuration) and applies a SinkResult it returns.
func (l *lowerer) lowerFunctionSink(x *parse.CallExpr, fd *parse.FunctionDecl) value {
	ent, ok := l.funcByDecl[fd]
	if !ok || ent.mangled == "" || (len(fd.Params) != 1 && len(fd.Params) != 2) {
		l.errorf("Panic.register: a sink function takes the record and optionally a configuration value")
		return vNull
	}
	args := x.Args[1:]
	var cfg, opts *value
	if len(fd.Params) == 2 {
		if len(args) == 0 {
			l.errorf("Panic.register: the sink %s takes a configuration value", fd.Name.Name)
			return vNull
		}
		v := l.lowerExprV(args[0].Value)
		cfg = &v
		args = args[1:]
	}
	if len(args) > 0 {
		v := l.lowerExprV(args[0].Value)
		opts = &v
	}
	return l.functionSinkV(fd, ent, cfg, opts, false)
}

// functionSinkV is lowerFunctionSink over its operands' values (the old
// path's and the OIR's): cfg the configuration value (nil when f takes
// none), opts the SinkOptions record (nil for the defaults); cfgOwned that
// the registry holds a counted reference of its own to a pointer
// configuration (a scalar one is stored as raw bits, never owned).
func (l *lowerer) functionSinkV(fd *parse.FunctionDecl, ent funcEntry, cfg, opts *value, cfgOwned bool) value {
	l.ensureExtern(ent.mangled)
	cfgReg, cfgTy := "null", "ptr"
	if cfg != nil {
		v := *cfg
		if v.ty == "ptr" {
			cfgReg = v.reg
		} else if bits, ok := l.scalarPayloadBits(v); ok {
			cfgReg, cfgTy = bits, v.ty
		}
	}
	pri, budget := "0", defaultSinkBudgetMicroseconds
	if opts != nil {
		optsPtr := coerce(l.b, *opts, "ptr")
		pp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%SinkOptions, ptr %s, i32 0, i32 0", pp, optsPtr)
		pri = l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: pri, Ty: "i64", Addr: pp})
		bp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%SinkOptions, ptr %s, i32 0, i32 1", bp, optsPtr)
		budget = l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: budget, Ty: "i64", Addr: bp})
	}
	key := fmt.Sprintf("fn:%s:%s", ent.mangled, cfgTy)
	adapter, ok := l.sinkAdapters[key]
	if !ok {
		if l.sinkAdapters == nil {
			l.sinkAdapters = map[string]string{}
		}
		adapter = fmt.Sprintf("@brava_sink_fn.%d", len(l.sinkAdapters)+1)
		l.sinkAdapters[key] = adapter
		var pre []string
		callArgs := "ptr %rec"
		if len(fd.Params) == 2 {
			if cfgTy == "ptr" {
				callArgs += ", ptr %inst"
			} else {
				pre = append(pre, "  %cfgw = ptrtoint ptr %inst to i64")
				switch cfgTy {
				case "i64":
					callArgs += ", i64 %cfgw"
				case "i1":
					pre = append(pre, "  %cfgv = icmp ne i64 %cfgw, 0")
					callArgs += ", i1 %cfgv"
				case "double":
					pre = append(pre, "  %cfgv = bitcast i64 %cfgw to double")
					callArgs += ", double %cfgv"
				default:
					pre = append(pre, fmt.Sprintf("  %%cfgv = trunc i64 %%cfgw to %s", cfgTy))
					callArgs += fmt.Sprintf(", %s %%cfgv", cfgTy)
				}
			}
		}
		l.emitSinkAdapter(adapter, pre, "  %res = call ptr "+ent.mangled+"("+callArgs+")", returnsSinkResult(fd))
	}
	l.ensureExtern("@brava_rt_panic_register_impl")
	handle := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_panic_register_impl(ptr %s, ptr %s, i64 %s, i64 %s, i64 %d)", handle, cfgReg, adapter, pri, budget, ownedFlag(cfgOwned && cfgReg != "null" && cfgTy == "ptr"))
	return value{reg: handle, ty: "ptr"}
}
