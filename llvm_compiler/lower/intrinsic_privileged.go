package lower

// intrinsic_privileged.go — privileged-package intrinsics (06b stage 3).
//
// A small closed family of intrinsics (method_address,
// Panic.register*) needs access to argument AST nodes — TypeOf of
// the receiver, the literal text of a string-literal second
// argument — so it cannot use the generic lowerIntrinsicCall path,
// which operates on pre-lowered argument values. This file provides
// the dispatcher and per-intrinsic helpers.
//
// Spec / notes:
//   docs/notes/compiler_notes_20_runtime_slots.md §3a
//   docs/spec/06_contracts.md §6
//   BRIEF_2026_06b_sink_machinery.md §3 (decision: B.1-narrowed)

import (
	"strings"

	"bravac/check"
	"bravac/parse"
)

// isPrivilegedIntrinsic reports whether the named intrinsic uses
// the AST-aware dispatch path. Anything not in this list falls
// through to the generic lowerIntrinsicCall on pre-lowered values.
func isPrivilegedIntrinsic(name string) bool {
	switch name {
	case "brava.runtime.method_address",
		"brava.panic.register",
		"brava.panic.register_pri",
		"brava.panic.register_budget",
		"brava.panic.register_full",
		"brava.runtime.task_slot_get",
		"brava.runtime.task_slot_set":
		return true
	}
	return false
}

// privilegedPackages lists the packages whose function bodies may
// invoke method_address. Calling it from anywhere else is a
// compile error. The Panic.register intrinsics are gated
// implicitly by being declared inside Panic; user code calls them
// through the Panic package's exported surface.
var privilegedPackages = map[string]bool{
	"Panic":   true,
	"Locale":  true,
	"Random":  true,
	"Logging": true,
	"Tracing": true,
}

// resolveCalleeEntry returns the funcEntry the call resolves to,
// preferring the type checker's Overload resolution and falling
// back to a name lookup. For the privileged-package builtins
// (`register` and `method_address`, declared in panic.brava but
// not parsed by bravac today), a synthetic entry is returned so
// the privileged-intrinsic dispatcher fires.
func (l *lowerer) resolveCalleeEntry(x *parse.CallExpr) (funcEntry, bool) {
	if picked, ok := l.cr.Overload[x]; ok && picked != nil {
		if fd, ok := picked.Decl.(*parse.FunctionDecl); ok {
			if e, ok := l.funcByDecl[fd]; ok {
				return e, true
			}
		}
	}
	var name string
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		name = fn.Name.Name
	case *parse.MemberExpr:
		name = fn.Member.Name
	}
	if name != "" {
		if e, ok := l.knownFuncs[name]; ok {
			return e, true
		}
		if entry, ok := synthesizePrivilegedEntry(name, len(x.Args)); ok {
			return entry, true
		}
	}
	return funcEntry{}, false
}

// synthesizePrivilegedEntry returns a funcEntry for a call to one
// of the privileged-package builtins that live in panic.brava (or
// in future Logging / Tracing) but aren't loaded into knownFuncs
// because bravac currently parses only the user's single source
// file. The arg count picks the right intrinsic name for the
// four `register` overloads.
func synthesizePrivilegedEntry(name string, argCount int) (funcEntry, bool) {
	switch name {
	case "register":
		// 1 arg: register(s)
		// 2 args: register(s, priority) or register(s, budget)
		//        — stage 3 always routes to register_pri here;
		//        Duration-typed dispatch is stage 5 once Duration
		//        narrowing is wired.
		// 3 args: register(s, priority, budget)
		switch argCount {
		case 1:
			return funcEntry{intrinsicName: "brava.panic.register", retType: "ptr"}, true
		case 2:
			return funcEntry{intrinsicName: "brava.panic.register_pri", retType: "ptr"}, true
		case 3:
			return funcEntry{intrinsicName: "brava.panic.register_full", retType: "ptr"}, true
		}
	case "method_address":
		return funcEntry{intrinsicName: "brava.runtime.method_address", retType: "ptr"}, true
	case "task_slot_get":
		return funcEntry{intrinsicName: "brava.runtime.task_slot_get", retType: "ptr"}, true
	case "task_slot_set":
		return funcEntry{intrinsicName: "brava.runtime.task_slot_set", retType: "void"}, true
	}
	return funcEntry{}, false
}

// lowerPrivilegedIntrinsic dispatches by intrinsic name. Each
// per-intrinsic helper does its own argument handling and emits
// the appropriate IR. Errors are logged via l.errorf; helpers
// return a placeholder (vNull or vZero) so emission continues
// without an LLVM-IR-level crash.
func (l *lowerer) lowerPrivilegedIntrinsic(name string, x *parse.CallExpr) value {
	switch name {
	case "brava.runtime.method_address":
		return l.lowerMethodAddress(x)
	case "brava.panic.register":
		return l.lowerPanicRegister(x, false, false)
	case "brava.panic.register_pri":
		return l.lowerPanicRegister(x, true, false)
	case "brava.panic.register_budget":
		return l.lowerPanicRegister(x, false, true)
	case "brava.panic.register_full":
		return l.lowerPanicRegister(x, true, true)
	case "brava.runtime.task_slot_get":
		return l.lowerTaskSlotGet(x)
	case "brava.runtime.task_slot_set":
		return l.lowerTaskSlotSet(x)
	}
	l.errorf("unknown privileged intrinsic %q", name)
	return vZero
}

const taskSlotGet = "brava.runtime.task_slot_get"
const taskSlotSet = "brava.runtime.task_slot_set"

var taskSlotIDs = map[string]int64{"Panic": 0, "Locale": 1, "Random": 2, "Logging": 3, "Tracing": 4}

func (l *lowerer) taskSlotID(x *parse.CallExpr) (int64, bool) {
	slot, allowed := taskSlotIDs[l.pkg]
	if allowed && len(x.Args) != 0 {
		value, ok := l.foldStaticInt(x.Args[0].Value, 0)
		if ok && value.IsInt64() && value.Int64() == slot {
			return slot, true
		}
	}
	l.errorf("task slot access must name the constant slot owned by package %q", l.pkg)
	return 0, false
}

func (l *lowerer) lowerTaskSlotGet(x *parse.CallExpr) value {
	slot, ok := l.taskSlotID(x)
	if !ok {
		return vNull // law: BL-4 taskSlotID reported the error
	}
	return l.emitTaskSlotGet(slot)
}

func (l *lowerer) emitTaskSlotGet(slot int64) value {
	result := l.b.FreshReg()
	l.emitRTCallAssign(result, "ptr @brava_rt_task_slot_get(i64 %d)", slot)
	return value{reg: result, ty: "ptr"}
}

func (l *lowerer) lowerTaskSlotSet(x *parse.CallExpr) value {
	slot, ok := l.taskSlotID(x)
	if !ok {
		return vZero // law: BL-4 taskSlotID reported the error
	}
	if len(x.Args) != 2 {
		l.errorf("task_slot_set: expected 2 args, got %d", len(x.Args))
		return vZero
	}
	l.emitTaskSlotSet(slot, l.lowerExprV(x.Args[1].Value))
	return vZero
}

func (l *lowerer) emitTaskSlotSet(slot int64, data value) {
	l.emitRTCall("void @brava_rt_task_slot_set(i64 %d, ptr %s)", slot, coerce(l.b, data, "ptr"))
}

// lowerMethodAddress emits a constant function-pointer expression
// for the method `<TypeOf(args[0])>.<args[1] literal text>`. The
// static type of the receiver must be a concrete class (TkClass);
// the second argument must be a string literal. The result is the
// mangled symbol of <TypeName>_<MethodName> as a `ptr` value.
//
// Privileged: only callable from inside Panic / Locale / Random /
// Logging / Tracing. The check uses l.pkg, the lowerer's
// currently-active package name set by lowerDecl.
func (l *lowerer) lowerMethodAddress(x *parse.CallExpr) value {
	if !privilegedPackages[l.pkg] {
		l.errorf("method_address: privileged intrinsic; not callable from package %q", l.pkg)
		return vNull
	}
	if len(x.Args) != 2 {
		l.errorf("method_address: expected 2 args, got %d", len(x.Args))
		return vNull
	}
	mangled, ok := l.resolveMethodPointer(x.Args[0].Value, x.Args[1].Value)
	if !ok {
		return vNull // law: BL-4 resolveMethodPointer reported the error
	}
	l.ensureExtern(mangled)
	return value{reg: mangled, ty: "ptr"}
}

// resolveMethodPointer looks up the mangled name of the method
// referenced by (receiver expression, name expression). Returns
// "", false on resolution failure after reporting via errorf.
func (l *lowerer) resolveMethodPointer(recv parse.Expr, nameExpr parse.Expr) (string, bool) {
	ti, ok := l.cr.TypeOf[recv]
	if !ok || ti == nil {
		l.errorf("method_address: receiver type is unknown at call site")
		return "", false
	}
	if ti.Kind != check.TkClass {
		l.errorf("method_address: receiver must be a concrete class, got kind %v", ti.Kind)
		return "", false
	}
	typeName := check.DisplayName(l.cr, ti)
	if typeName == "" || typeName == "class" {
		l.errorf("method_address: receiver class has no nominal name")
		return "", false
	}
	sl, ok := nameExpr.(*parse.StringLiteral)
	if !ok {
		l.errorf("method_address: name argument must be a string literal")
		return "", false
	}
	methodName := strings.Trim(sl.Text, `"`)
	if methodName == "" {
		l.errorf("method_address: empty method name")
		return "", false
	}
	return l.resolveMethodNameOnly(methodName, typeName)
}

// resolveMethodNameOnly performs the same lookup as
// resolveMethodPointer but with the receiver type name already
// in hand. Three resolution strategies are tried in order:
// (1) `<TypeName>_<MethodName>` in knownFuncs (class-qualified
// overload from preregisterDecl); (2) the bare method name in
// knownFuncs (single non-overloaded class method); (3) a walk
// of funcByDecl for a function with the right name whose first
// parameter is the receiver type (catches signature-suffixed
// overloads).
func (l *lowerer) resolveMethodNameOnly(method, typeName string) (string, bool) {
	qualified := typeName + "_" + method
	if e, ok := l.knownFuncs[qualified]; ok {
		return e.mangled, true
	}
	if e, ok := l.knownFuncs[method]; ok && firstParamTypeName(e.overloadDecl) == typeName {
		return e.mangled, true
	}
	for fd, e := range l.funcByDecl {
		if fd.Name.Name != method || len(fd.Params) == 0 {
			continue
		}
		if firstParamTypeName(fd) == typeName {
			return e.mangled, true
		}
	}
	l.errorf("method_address: no method %q on %s", method, typeName)
	return "", false
}

// sinkArgClassName extracts the concrete class name of the sink
// expression at the call site of Panic.register. Three resolution
// paths are tried in order so the helper is robust to the various
// shapes the type checker may or may not populate for constructor
// calls: cr.TypeOf on the expression itself, cr.Refs on a
// constructor IdentExpr, and cr.Refs on a bound-local IdentExpr.
func (l *lowerer) sinkArgClassName(e parse.Expr) (string, bool) {
	if ti, ok := l.cr.TypeOf[e]; ok && ti != nil && ti.Kind == check.TkClass {
		if name := check.DisplayName(l.cr, ti); name != "" && name != "class" {
			return name, true
		}
	}
	if ce, ok := e.(*parse.CallExpr); ok {
		if id, ok := ce.Func.(*parse.IdentExpr); ok {
			if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Kind == check.SymType {
				if sym.Type != nil && sym.Type.Kind == check.TkClass && sym.Name != "" {
					return sym.Name, true
				}
				// Symbol may carry the class name without a TkClass kind
				// (e.g. when class methods are present but conformance
				// fails); still accept the nominal name.
				if sym.Name != "" {
					return sym.Name, true
				}
			}
		}
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Type != nil {
			if sym.Type.Kind == check.TkClass {
				if name := check.DisplayName(l.cr, sym.Type); name != "" && name != "class" {
					return name, true
				}
			}
		}
	}
	return "", false
}

// firstParamTypeName returns the unqualified type name of fd's
// first parameter, or "" if it isn't a simple NamedType.
func firstParamTypeName(fd *parse.FunctionDecl) string {
	if fd == nil || len(fd.Params) == 0 {
		return ""
	}
	nt, ok := fd.Params[0].Typ.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[len(nt.Name)-1].Name
}

// lowerPanicRegister emits the call-site expansion of
// Panic.register in all four overload shapes. The intrinsic
// mechanism is the same: capture the sink's deliver function
// pointer via the method_address mechanism, then call
// brava_rt_panic_register_impl with (instance, fn_ptr, priority,
// budget_us).
//
// hasPri / hasBudget flag whether the call site provided each as
// an extra positional argument. Defaults: priority = 0, budget =
// 5 seconds (§15.9.3), passed as a count of microseconds; a given
// budget is a Clock Duration, passed as its microsecond count. The
// runtime stores the budget; it does not enforce it yet
// (R-15-SINK-15).
func (l *lowerer) lowerPanicRegister(x *parse.CallExpr, hasPri, hasBudget bool) value {
	if len(x.Args) < 1 {
		l.errorf("Panic.register: missing sink argument")
		return vNull
	}
	sinkExpr := x.Args[0].Value
	if fd := l.funcRefDecl(sinkExpr); fd != nil {
		return l.lowerFunctionSink(x, fd)
	}
	sinkVal := l.lowerExprV(sinkExpr)
	sinkPtr := coerce(l.b, sinkVal, "ptr")
	typeName, ok := l.sinkArgClassName(sinkExpr)
	if !ok {
		l.errorf("Panic.register: sink must be a concrete class implementing PanicSink")
		return vNull
	}
	var pri, budget *value
	argIdx := 1
	if hasPri {
		if argIdx >= len(x.Args) {
			l.errorf("Panic.register: missing priority argument")
			return vNull
		}
		v := l.lowerExprV(x.Args[argIdx].Value)
		pri = &v
		argIdx++
	}
	if hasBudget {
		if argIdx >= len(x.Args) {
			l.errorf("Panic.register: missing budget argument")
			return vNull
		}
		v := l.lowerExprV(x.Args[argIdx].Value)
		budget = &v
	}
	return l.objectSinkV(sinkPtr, typeName, pri, budget, false)
}

// objectSinkV is lowerPanicRegister of a sink object over its operands'
// values (the old path's and the OIR's): sinkPtr the object, typeName its
// class, pri the priority and budget the Clock Duration (nil for the
// defaults), owned that the registry holds a counted reference of its own
// to the object (the runtime gives it back at the handle's release).
func (l *lowerer) objectSinkV(sinkPtr, typeName string, pri, budget *value, owned bool) value {
	// Capture the sink's deliver function pointer at the call site
	// using the method_address mechanism. We accept any of three
	// shapes for the sink argument so the resolution is robust to
	// the checker's varying TypeOf coverage on constructor calls:
	//
	//   (a) cr.TypeOf[sinkExpr] is a TkClass — direct read.
	//   (b) sinkExpr is a constructor call `T()` and cr.Refs on
	//       its callee IdentExpr resolves to a SymType — read the
	//       symbol's Type.
	//   (c) sinkExpr is an IdentExpr (a bound local variable) whose
	//       symbol Type is a TkClass.
	deliverMangled, ok := l.resolveMethodNameOnly("deliver", typeName)
	if !ok {
		return vNull // law: BL-4 resolveMethodNameOnly reported the error
	}
	l.ensureExtern(deliverMangled)
	// A deliver that returns a SinkResult (R-15-SINK-4) is registered through
	// an adapter that applies the result and hands the walk its outcome.
	if fd := l.deliverDecl(typeName); fd != nil && returnsSinkResult(fd) {
		deliverMangled = l.sinkResultAdapter(deliverMangled)
	}

	priReg := "0"
	if pri != nil {
		priReg = coerce(l.b, *pri, "i64")
	}
	// Budget argument (if provided): a Clock Duration, passed as its
	// count of microseconds.
	budgetUs := defaultSinkBudgetMicroseconds
	if budget != nil {
		budgetUs = l.durationMicroseconds(*budget)
	}

	// Emit the runtime call. brava_rt_panic_register_impl returns
	// a ptr to a freshly-allocated SinkHandle.
	l.ensureExtern("@brava_rt_panic_register_impl")
	handleReg := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_panic_register_impl(ptr %s, ptr %s, i64 %s, i64 %s, i64 %d)",
		handleReg, sinkPtr, deliverMangled, priReg, budgetUs, ownedFlag(owned))
	return value{reg: handleReg, ty: "ptr"}
}

// ownedFlag is the register entry's owned word: 1 when the instance word
// is a counted reference the registry gives back, 0 when it is raw bits or
// a borrowed pointer.
func ownedFlag(owned bool) int {
	if owned {
		return 1
	}
	return 0
}
