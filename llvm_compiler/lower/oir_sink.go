package lower

import (
	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// ---- Panic.register (§15.9) in the OIR --------------------------------------
//
// `register(s)`, `register(s, priority)`, `register(s, priority, budget)` of
// a sink object, and `register(f)`, `register(f, config)`, `register(f,
// options)`, `register(f, config, options)` of a top-level function
// (R-15-REG-2): the old path's value-level forms (objectSinkV,
// functionSinkV) over the OIR's operands, each borrowed by the call
// (D-RC-12). The registry keeps the sink object (or the configuration
// value) for as long as it is registered, so the call gives it a reference
// of its own (a dup): a sink made in the call (`register(MySink())`) is
// then the registry's as on the old path, and a sink a variable names is
// never read by a delivery after that variable dropped it. The registry
// gives the reference back when the handle is released
// (brava_rt_panic_release_handle: the owned flag passed to the register
// entry says the instance word is a counted reference; a function sink's
// scalar configuration is raw bits and is not). The task's copy of the
// sink stack and a raise's snapshot hold references of their own
// (panic_state.brava snapshot_sinks), so a walk after the `with` unwound
// still finds its sinks. The handle is a Releasable SinkHandle, linear,
// released by its `with` (p6Release).

// panicRegister reports a call of the Panic package's `register` (the
// universe's privileged builtin, not a function of the program's).
func (l *lowerer) panicRegister(call *parse.CallExpr) bool {
	name, pkg := l.callNameAndPkg(call)
	if name != "register" || (pkg != "" && pkg != "Panic") || len(call.Args) == 0 {
		return false
	}
	sym := l.calleeSymOf(call)
	return sym != nil && sym.Kind == check.SymFunction && sym.Decl == nil
}

// isSinkRegisterInit reports a `with` binding initialised by register.
func (l *lowerer) isSinkRegisterInit(init parse.Expr) bool {
	ce, ok := init.(*parse.CallExpr)
	return ok && l.panicRegister(ce)
}

// typeRegisterCall types register's result: the SinkHandle.
func (e *oirEmitter) typeRegisterCall(in *oir.Instr, set func(int, *check.TypeInfo)) {
	if len(in.T) != 1 {
		e.refuse("register-results")
	}
	set(in.T[0], check.UniverseSinkHandle())
}

// registerOp emits register over the OIR's operands.
func (e *oirEmitter) registerOp(in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	if len(in.Pos) != len(call.Args) || len(in.T) != 1 {
		e.refuse("register-operands")
	}
	for i, a := range call.Args {
		if in.Pos[i] < 0 || a.Mutable || a.From || a.Name.Name != "" {
			e.refuse("register-arg-form")
		}
	}
	// kept is an operand the registry keeps: its own reference
	// (and whether that reference is a counted one the runtime gives back)
	kept := func(i int) (value, bool) {
		v := e.load(in.Pos[i])
		ti := e.ti[in.Pos[i]]
		if l.isHolder(ti) && !e.countedTI(ti) {
			e.refuse("register-kept-uncounted") // a String (P8)
		}
		e.dup(v, ti)
		return v, v.ty == "ptr" && l.isHolder(ti)
	}
	var h value
	if fd := l.funcRefDecl(call.Args[0].Value); fd != nil {
		ent, ok := l.funcByDecl[fd]
		if !ok || ent.mangled == "" || (len(fd.Params) != 1 && len(fd.Params) != 2) {
			e.refuse("register-sink-fn")
		}
		rest := 1
		var cfg, opts *value
		cfgOwned := false
		if len(fd.Params) == 2 {
			if len(call.Args) < 2 {
				e.refuse("register-sink-config")
			}
			v, o := kept(1)
			cfg, cfgOwned = &v, o
			rest = 2
		}
		if len(call.Args) > rest+1 {
			e.refuse("register-sink-fn-args")
		}
		if len(call.Args) == rest+1 {
			v := e.load(in.Pos[rest])
			if v.ty != "ptr" {
				e.refuse("register-sink-options")
			}
			opts = &v
		}
		h = l.functionSinkV(fd, ent, cfg, opts, cfgOwned)
	} else {
		typeName, ok := l.sinkArgClassName(call.Args[0].Value)
		if !ok || len(call.Args) > 3 {
			e.refuse("register-sink-object")
		}
		sink, sinkOwned := kept(0)
		if sink.ty != "ptr" {
			e.refuse("register-sink-type-%s", sink.ty)
		}
		var pri, budget *value
		if len(call.Args) >= 2 {
			v, _ := e.plain(in.Pos[1])
			if !isIntType(v.ty) {
				e.refuse("register-priority-%s", v.ty)
			}
			pri = &v
		}
		if len(call.Args) == 3 {
			v := e.load(in.Pos[2])
			if v.ty != "ptr" {
				e.refuse("register-budget-%s", v.ty)
			}
			budget = &v
		}
		h = l.objectSinkV(sink.reg, typeName, pri, budget, sinkOwned)
	}
	if h.ty != "ptr" || h.reg == vNull.reg {
		e.refuse("register-unresolved")
	}
	e.store(in.T[0], h)
}
