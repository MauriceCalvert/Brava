package lower

import (
	"bravac/lower/ir"
	"fmt"
	"os"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// ---- the Task package (§13.2) in the OIR -----------------------------------
//
// Task's operations are the old path's value-level ones (lowerTaskCall,
// taskStartV, joinAll) over the OIR's operands, each borrowed by the call
// (D-RC-12):
//   - `Task.scope()` returns its TaskScope owned: a Releasable, linear, which
//     its `with` releases (p6Release: brava_rt_scope_release, R-13-SCOPE-3).
//   - `Task.start` / `Task.detach` pack f's closure and the arguments; a
//     holder argument is given the pack's own reference (a dup), which the
//     task's entry drops when f returns or ends in a panic, a channel end
//     argument as any other (R-13-CLIFE-1, phase P9); the panic_to end is
//     given the task record's own reference, which the runtime gives back
//     when the task ends. The handle is a token the runtime owns: outside
//     the counts in both paths (R-13-START-2).
//   - `Task.join` returns f's result owned (the old path's ownedCall), and
//     raises the task's panic where it is joined (R-13-JOIN-1): the call
//     may raise, its panic edge is the instruction's.
//   - `Task.join_all` returns a new List owning the results.

// taskHandle reports a Task(T) handle: the Task package's class of no
// fields, the runtime's token whatever its T (the old path's fieldless
// object; its T only types what join returns).
func (l *lowerer) taskHandle(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkClass || len(ti.Fields) != 0 {
		return false
	}
	name := ti.GenericName
	if name == "" {
		name = l.cr.InstanceBaseName(ti)
	}
	if name == "" {
		name = check.DisplayName(l.cr, ti)
	}
	if name == "class" && ti.ClassName == "Task" && ti.InstanceOf == nil && l.cr.DeclForType(ti) == nil {
		// `Task()`, the handle of a task with no result (§13.2.2): the
		// checker leaves it the generic base itself, declared by the
		// Task package (no symbol in this unit), not an instance
		return true
	}
	return name == "Task" || (len(name) > 5 && name[:5] == "Task(")
}

// taskScopeType identifies the runtime token even when ownership came
// from a constructor parameter instead of a local Task.scope() call.
func (l *lowerer) taskScopeType(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkClass || ti.ClassName != "TaskScope" {
		return false
	}
	for _, scope := range l.cr.Scopes {
		if scope.Kind != check.ScopePackage {
			continue
		}
		pkg := scope.Lookup("Task")
		if pkg == nil || (pkg.Kind != check.SymPackage && pkg.Kind != check.SymGateway) || pkg.Members == nil {
			continue
		}
		if sym := pkg.Members.Lookup("TaskScope"); sym != nil && sym.Type == ti {
			return true
		}
	}
	return false
}

// taskCall names a call of one of the Task package's operations
// (lowerTaskCall's), or "".
func (e *oirEmitter) taskCall(call *parse.CallExpr) string {
	name, pkg := e.l.callNameAndPkg(call)
	if name == "release" && pkg == "Task" && len(call.Args) == 1 {
		return "release"
	}
	if (pkg != "Task" && pkg != "Concurrent") || !e.l.resolvedExternal(call) {
		return ""
	}
	switch name {
	case "scope":
		return name
	case "start", "detach":
		if len(call.Args) >= 2 {
			return name
		}
	case "join", "is_complete", "kill", "join_all":
		if len(call.Args) == 1 {
			return name
		}
	}
	return ""
}

// taskResultTI is the type T of what joining a handle of type ti returns
// (nil while it is open).
func (e *oirEmitter) taskResultTI(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || len(ti.Params) != 1 || !concreteTI(ti.Params[0]) || hasTypeParam(ti.Params[0]) {
		return nil
	}
	return ti.Params[0]
}

// typeTaskCall types a Task operation's result.
func (e *oirEmitter) typeTaskCall(in *oir.Instr, call *parse.CallExpr, name string, set func(int, *check.TypeInfo)) {
	if len(in.T) == 0 {
		return
	}
	if len(in.T) != 1 {
		e.refuse("task-%s-results", name)
	}
	ct := e.l.cr.TypeOf[call]
	if ct == nil || ct.Kind == check.TkBad {
		ct = e.exprTI(call) // (the checker's instance of the call)
	}
	switch name {
	case "scope":
		if ct == nil || ct.Kind != check.TkClass {
			if sym := e.l.calleeSymOf(call); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
				ct = sym.Type.Returns[0]
			}
		}
		if ct == nil || ct.Kind != check.TkClass {
			e.refuse("task-scope-type")
		}
		set(in.T[0], ct)
	case "start":
		// Task(R), R the result of f (the checker leaves the handle's T
		// unbound: f's function type binds it)
		if ct != nil && e.l.taskHandle(ct) && e.taskResultTI(ct) != nil {
			set(in.T[0], ct)
			return
		}
		if ct == nil || !e.l.taskHandle(ct) {
			// (the declared result of start, Task(T), when the checker
			// left the call untyped: a task of no result)
			if sym := e.l.calleeSymOf(call); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
				ct = sym.Type.Returns[0]
			}
		}
		ft := e.l.cr.TypeOf[call.Args[1].Value]
		if ft == nil || ft.Kind != check.TkFunc || ct == nil || !e.l.taskHandle(ct) {
			e.refuse("task-start-type")
		}
		if len(ft.Returns) == 0 {
			set(in.T[0], ct) // Task(): no result to type
			return
		}
		if len(ft.Returns) != 1 || ft.Returns[0] == nil || hasTypeParam(ft.Returns[0]) {
			e.refuse("task-start-result")
		}
		h := *ct
		h.Params = []*check.TypeInfo{ft.Returns[0]}
		set(in.T[0], &h)
	case "join":
		if concreteTI(ct) && !hasTypeParam(ct) && ct.Kind != check.TkUnit {
			set(in.T[0], ct)
			return
		}
		if len(in.Pos) != 1 || e.ti[in.Pos[0]] == nil {
			return // typed once its handle is
		}
		rt := e.taskResultTI(e.ti[in.Pos[0]])
		if rt == nil {
			if os.Getenv("OIR_WHY") != "" {
				h := e.ti[in.Pos[0]]
				fmt.Fprintln(os.Stderr, "oir-why: task-join handle", check.DisplayName(e.l.cr, h), len(h.Params), h.GenericName, e.l.cr.InstanceBaseName(h), e.l.taskHandle(h), "call", check.DisplayName(e.l.cr, ct), e.l.cr.InstTypes[call] != nil)
			}
			e.refuse("task-join-type")
		}
		set(in.T[0], rt)
	case "is_complete":
		set(in.T[0], boolTI)
	case "join_all":
		if concreteTI(ct) && !hasTypeParam(ct) && ct.Kind == check.TkSequence {
			set(in.T[0], ct)
			return
		}
		if len(in.Pos) != 1 || e.ti[in.Pos[0]] == nil {
			return
		}
		lt := e.ti[in.Pos[0]]
		if lt.Kind != check.TkSequence {
			e.refuse("task-join-all-source")
		}
		rt := e.taskResultTI(setElemType(lt))
		if rt == nil {
			e.refuse("task-join-all-type")
		}
		set(in.T[0], &check.TypeInfo{Kind: check.TkSequence, Elem: rt, Params: []*check.TypeInfo{rt}})
	default:
		e.refuse("task-%s-result", name)
	}
}

// taskOp emits a Task operation over the OIR's operands.
func (e *oirEmitter) taskOp(in *oir.Instr, call *parse.CallExpr, name string) {
	l := e.l
	result := func(x value) {
		if len(in.T) == 0 {
			return
		}
		if len(in.T) != 1 || x.ty != e.ll[in.T[0]] {
			e.refuse("task-%s-result-%s", name, x.ty)
		}
		e.store(in.T[0], x)
	}
	if name == "scope" {
		r := e.reg()
		l.emitRTCallAssign(r, "ptr @brava_rt_scope_new()")
		result(value{reg: r, ty: "ptr"})
		return
	}
	if len(in.Pos) != len(call.Args) {
		e.refuse("task-%s-operands", name)
	}
	for _, p := range in.Pos {
		if p < 0 {
			e.refuse("task-%s-operand", name)
		}
	}
	switch name {
	case "start", "detach":
		e.taskStart(in, call, name, result)
	case "release":
		scope := e.load(in.Pos[0])
		l.emitRTCall("void @brava_rt_scope_release(ptr %s)", scope.reg)
	case "join":
		h := e.load(in.Pos[0])
		raw := e.reg()
		l.emitRTCallAssign(raw, "i64 @brava_rt_task_join(ptr %s)", h.reg)
		if len(in.T) == 0 {
			// a result nobody reads stays the record's (phase P9)
			if rt := e.taskResultTI(e.ti[in.Pos[0]]); rt != nil && l.isHolder(rt) && !e.countedTI(rt) {
				e.refuse("task-join-dropped-holder")
			}
			return
		}
		ty := e.ll[in.T[0]]
		if ty == "" || ty == "void" {
			e.refuse("task-join-type-%s", ty)
		}
		r := l.taskSlotDecode(raw, ty)
		// a counted result is the record's: the joiner takes a reference
		// of its own, so a second join (or the record's reclaim) is
		// independent of this one (phase P9)
		e.dup(r, e.ti[in.T[0]])
		result(r)
	case "is_complete":
		h := e.load(in.Pos[0])
		r := e.reg()
		l.emitRTCallAssign(r, "i1 @brava_rt_task_is_complete(ptr %s)", h.reg)
		result(value{reg: r, ty: "i1"})
	case "kill":
		h := e.load(in.Pos[0])
		l.emitRTCall("void @brava_rt_task_kill(ptr %s)", h.reg)
	case "join_all":
		hs := e.load(in.Pos[0])
		if len(in.T) != 1 {
			e.refuse("task-join-all-dropped")
		}
		result(value{reg: l.joinAll(hs.reg, e.ti[in.T[0]]), ty: "ptr"})
	default:
		e.refuse("task-%s", name)
	}
}

// taskStart is Task.start / Task.detach over the OIR's operands
// (taskStartV): the scope, f, then f's arguments and panic_to.
func (e *oirEmitter) taskStart(in *oir.Instr, call *parse.CallExpr, name string, result func(value)) {
	l := e.l
	scope := e.load(in.Pos[0])
	if scope.ty != "ptr" {
		e.refuse("task-scope-operand")
	}
	fArg := call.Args[1].Value
	fTI := l.cr.TypeOf[fArg]
	if fTI == nil || fTI.Kind != check.TkFunc || hasTypeParam(fTI) || mentionsTypeParamFn(fTI) {
		e.refuse("task-fn-type")
	}
	clo := e.load(in.Pos[1])
	if clo.ty != "ptr" {
		e.refuse("task-fn-operand")
	}
	_, paramTys := funcTypeLLVM(fTI)
	panicTo := "null"
	var args []value
	var argTIs []*check.TypeInfo
	var inlCaps []int64
	fd := l.funcRefDecl(fArg)
	for i, a := range call.Args[2:] {
		p := in.Pos[i+2]
		if a.Name.Name == "panic_to" {
			v := e.load(p)
			if v.ty != "ptr" || l.chanEndSide(e.ti[p]) != 0 {
				e.refuse("task-panic-to")
			}
			// the task record's own reference, given back when the task
			// ends (Runtime/tasks.brava task_fiber)
			e.dup(v, e.ti[p])
			panicTo = v.reg
			continue
		}
		if a.Name.Name != "" || a.Mutable || a.From {
			e.refuse("task-arg-form")
		}
		if _, _, ok := l.taskInlineArg(fd, len(args), a); ok {
			// an inline bounded argument byte-copied into the pack
			// (finding #851): the OIR does not carry the old path's
			// inline locals' blocks here
			e.refuse("task-arg-inline")
		}
		k := len(args)
		if k >= len(paramTys) || k >= len(fTI.Params) {
			e.refuse("task-arg-count")
		}
		pt := fTI.Params[k]
		ti := e.ti[p]
		v := e.fit(e.load(p), ti, pt, paramTys[k])
		if l.isHolder(pt) && !e.countedTI(pt) {
			e.refuse("task-arg-holder") // a holder outside the counts (a String: P8)
		}
		args = append(args, v)
		argTIs = append(argTIs, pt)
		inlCaps = append(inlCaps, 0)
	}
	t := l.taskStartV(scope.reg, fArg, fTI, clo.reg, args, argTIs, inlCaps, panicTo, func(i int) {
		e.dup(args[i], argTIs[i]) // the pack's own reference
	})
	if name == "detach" {
		// no token: the reference Task.start's token would hold is given
		// back at once (the record keeps its scope's and its fiber's)
		l.emitRTCall("void @brava_rt_task_release(ptr %s)", t)
		return
	}
	result(value{reg: t, ty: "ptr"})
}

// ---- Concurrent's CancelToken (§13, lowerCancelTokenCall) ------------------

// cancelCall names a call of `cancel_token`, `cancel` or `is_cancelled`
// (Concurrent's bodiless surface), or "".
func (e *oirEmitter) cancelCall(call *parse.CallExpr) string {
	name, pkg := e.l.callNameAndPkg(call)
	if pkg != "" && pkg != "Concurrent" {
		return ""
	}
	switch name {
	case "cancel_token":
		if len(call.Args) == 0 && e.l.resolvedExternal(call) {
			return name
		}
	case "cancel", "is_cancelled":
		if len(call.Args) == 1 && e.l.resolvedExternal(call) {
			return name
		}
	}
	return ""
}

// typeCancelCall types a CancelToken operation's result.
func (e *oirEmitter) typeCancelCall(in *oir.Instr, call *parse.CallExpr, name string, set func(int, *check.TypeInfo)) {
	if len(in.T) == 0 {
		return
	}
	switch name {
	case "cancel_token":
		ct := e.l.cr.TypeOf[call]
		if ct == nil || ct.Kind != check.TkClass || !e.fieldless(ct) {
			e.refuse("cancel-token-type")
		}
		set(in.T[0], ct)
	case "is_cancelled":
		set(in.T[0], boolTI)
	default:
		e.refuse("cancel-%s-result", name)
	}
}

// cancelOp is the old path's: the token is a one-word cell outside the
// counts (a class of no fields, as on the old path, which never frees
// it), set and read sequentially consistent.
func (e *oirEmitter) cancelOp(in *oir.Instr, name string) {
	l := e.l
	switch name {
	case "cancel_token":
		if len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
			e.refuse("cancel-token-form")
		}
		cell := e.reg()
		l.emitRTCallAssign(cell, "ptr @brava_rt_alloc(i64 8)")
		e.emit("store atomic i64 0, ptr %s seq_cst, "+pAl8+"", cell)
		e.store(in.T[0], value{reg: cell, ty: "ptr"})
	case "cancel":
		if len(in.Pos) != 1 {
			e.refuse("cancel-form")
		}
		cell := e.load(in.Pos[0])
		if cell.ty != "ptr" {
			e.refuse("cancel-operand")
		}
		e.emit("store atomic i64 1, ptr %s seq_cst, "+pAl8+"", cell.reg)
	default:
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("is-cancelled-form")
		}
		cell := e.load(in.Pos[0])
		if cell.ty != "ptr" {
			e.refuse("is-cancelled-operand")
		}
		w, r := e.reg(), e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: w, Ty: "i64", Addr: cell.reg, Atomic: "seq_cst", Align: pAl8})
		e.emit("%s = icmp ne i64 %s, 0", r, w)
		e.store(in.T[0], value{reg: r, ty: "i1"})
	}
}
