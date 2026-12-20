package check

import (
	"strings"

	"bravac/parse"
)

// Resource-class panics in the `try` union (finding #487).
//
// R-15-TRY-1: the union a `try`'s handlers must cover (R-15-TRY-3) holds
// every catchable panic the protected block can raise — the user payloads
// of `panic` statements (panic.go, rule_case.go) AND the resource-class
// catalogue panics (R-15-CAT-6). Logic panics are proven absent and the
// fatal ones (`ForeignFault`, `KillTimeout`) are uncatchable (R-15-CAT-7,
// R-15-CAT-9), so neither class is ever a member.
//
// Where each resource panic is raised:
//
//   - StackExhausted — at any call in Brava code (R-15-CAT-4, R-15-CAT-8).
//     A type conversion or a group/class/collection construction is not a
//     call.
//   - AllocationFailure — at any operation that allocates (R-15-CAT-4,
//     R-07-COLL-6): `&`, f-strings and multi-line strings, collection
//     literals, class construction. A call whose body is not summarised
//     here (stdlib, another package, a function value, a method) may
//     allocate, so it contributes AllocationFailure too (the sound
//     over-approximation of R-15-TRY-8).
//   - DuplicateKey — a `Map` literal with a computed key (R-07-LIT-13).
//   - ChannelClosed — `send` / `receive` on a `Channel` and `select`
//     (§13.8).
//   - SinkReleaseFailed — releasing a `SinkHandle` (§15.9.4).
//   - Each release (the end of a `with`, R-15-WITH-13) calls the value's
//     `release` operation: a call (StackExhausted) that may allocate
//     (AllocationFailure).
//   - TaskCancelled — delivered at a safe point of a killed task: a wait
//     or a preemption point (R-13-KILL-3, R-13-SCHED-3). A function does
//     not know which task runs it, so the union of every `try` whose body
//     has a safe point holds it, wherever the function is declared
//     (R-13-KILL-4, R-15-TRY-11; finding #2156). The body's safe points
//     are the ones R-13-KILL-3 and R-13-SCHED-3 list, read off the block
//     itself: a call (a wait is a call, `select` included), an
//     allocation, a loop back-edge, the release at the end of a `with`.
//     A call is a safe point of its own, so no callee needs summarising
//     to see one. The analysis reads the source: a safe point the
//     lowering adds that is none of these is not seen, and a
//     TaskCancelled delivered there into a handler without an arm for it
//     goes on unchanged (R-15-TRY-9), it never becomes a logic panic.
//   - SinkTimeout is recorded in `PanicInfo.suppressed` (R-15-SINK-15) and
//     never propagates, so it is never a member.
//
// A user function's resource set is summarised over the call graph like
// its payload set (computePanic): resOf holds, per function declared in
// the file, the resource groups it can let escape (nested `try` bodies
// excluded — their exhaustive handlers catch them; handlers included).

const (
	resStackExhausted    = "StackExhausted"
	resAllocationFailure = "AllocationFailure"
	resDuplicateKey      = "DuplicateKey"
	resChannelClosed     = "ChannelClosed"
	resDeadlock          = "Deadlock"
	resSinkReleaseFailed = "SinkReleaseFailed"
	resTaskCancelled     = "TaskCancelled"
)

// resourceOrder fixes the order resource groups appear in an inferred
// union (and so in diagnostics).
var resourceOrder = []string{
	resStackExhausted, resAllocationFailure, resDuplicateKey,
	resChannelClosed, resDeadlock, resSinkReleaseFailed, resTaskCancelled,
}

// isResourceGroup reports a resource-class catalogue group a try union
// can hold.
func isResourceGroup(name string) bool {
	for _, n := range resourceOrder {
		if n == name {
			return true
		}
	}
	return false
}

// resSet is a set of resource-group names.
type resSet map[string]bool

func (s resSet) merge(o resSet) bool {
	grew := false
	for k := range o {
		if !s[k] {
			s[k] = true
			grew = true
		}
	}
	return grew
}

// ordered returns the members in resourceOrder.
func (s resSet) ordered() []string {
	var out []string
	for _, n := range resourceOrder {
		if s[n] {
			out = append(out, n)
		}
	}
	return out
}

// resFacts is the per-block result of the resource walk: the groups the
// block raises directly and the summarised user functions it calls.
type resFacts struct {
	direct  resSet
	callees []*parse.FunctionDecl
	// loop: the block has a loop back-edge, a preemption point where a
	// kill is delivered too (R-13-SCHED-3).
	loop bool
	// safe: the block has a safe point (R-13-KILL-3, R-13-SCHED-3) — a
	// call, an allocation, a loop back-edge or a release — where a kill
	// is delivered as TaskCancelled (R-15-TRY-11).
	safe bool
}

// computeResourcePanics fills c.resOf (the call-graph fixpoint of every
// file function's resource set). Runs inside computePanic, before the
// rule pass.
func (c *checker) computeResourcePanics(f *parse.File) {
	var fds []*parse.FunctionDecl
	walkDecls(f, func(fd *parse.FunctionDecl) { fds = append(fds, fd) })
	c.resOf = make(map[*parse.FunctionDecl]resSet, len(fds))
	for _, fd := range fds {
		c.resOf[fd] = resSet{}
	}
	facts := make(map[*parse.FunctionDecl]resFacts, len(fds))
	for _, fd := range fds {
		rf := c.resourceFacts(fd.Body, nil)
		facts[fd] = rf
		c.resOf[fd].merge(rf.direct)
		// An `is separate` slot's `panics` clause states its resource
		// groups (R-11-SEPARATE-3, R-15-TRY-8).
		if fd.IsSeparate {
			for _, name := range SlotPanicTypes(fd) {
				if isResourceGroup(name) {
					c.resOf[fd][name] = true
				}
			}
		}
	}
	for iter := 0; iter <= len(fds); iter++ {
		changed := false
		for _, fd := range fds {
			for _, callee := range facts[fd].callees {
				if c.resOf[fd].merge(c.resOf[callee]) {
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}

}

// resourcePanicsInBlock returns the resource groups the protected block b
// can raise (R-15-TRY-1), in resourceOrder. with, when non-nil, is the
// `with` whose handler is being typed: the release of its own bindings
// is part of what that handler can receive (R-15-WITH-13).
func (c *checker) resourcePanicsInBlock(b *parse.Block, with *parse.WithStmt) []string {
	rf := c.resourceFacts(b, with)
	s := resSet{}
	s.merge(rf.direct)
	for _, callee := range rf.callees {
		s.merge(c.resOf[callee])
	}
	if rf.safe {
		s[resTaskCancelled] = true
	}
	return s.ordered()
}

// resourceFacts walks b (nested try bodies excluded, their handlers
// included) and records the resource groups it raises directly and the
// summarised file functions it calls. with, when non-nil, adds the
// release of that statement's own bindings.
func (c *checker) resourceFacts(b *parse.Block, with *parse.WithStmt) resFacts {
	rf := resFacts{direct: resSet{}}
	seenCallee := map[*parse.FunctionDecl]bool{}
	var expr func(e parse.Expr)
	w := astWalker{skipTryBody: true}
	w.exprPred = func(e parse.Expr) bool {
		switch x := e.(type) {
		case *parse.ConcatExpr:
			rf.direct[resAllocationFailure] = true
			rf.safe = true
		case *parse.StringLiteral:
			if x.IsFmt || x.IsTriple {
				rf.direct[resAllocationFailure] = true
				rf.safe = true
			}
		case *parse.CallExpr:
			c.resourceCall(x, &rf, seenCallee)
			c.iterResourceFacts(c.advancedIterTypes(x), &rf)
			for _, a := range x.Args {
				if a.KeyExpr != nil {
					expr(a.KeyExpr)
				}
			}
		}
		return false // keep walking
	}
	expr = func(e parse.Expr) { w.walkExpr(e) }
	release := func(ws *parse.WithStmt) {
		rf.safe = true
		rf.direct[resStackExhausted] = true
		rf.direct[resAllocationFailure] = true
		for _, fd := range c.withReleaseDecls(ws) {
			if _, ok := c.resOf[fd]; ok && !seenCallee[fd] {
				seenCallee[fd] = true
				rf.callees = append(rf.callees, fd)
			}
		}
		for _, bnd := range ws.Bindings {
			if c.withBindingTypeName(bnd) == "SinkHandle" {
				rf.direct[resSinkReleaseFailed] = true
			}
		}
	}
	w.stmtPred = func(s parse.Stmt) bool {
		rf.callees = append(rf.callees, c.iterAdvanceDecls(s)...)
		switch st := s.(type) {
		case *parse.WhileStmt, *parse.ForStmt, *parse.LoopStmt:
			rf.loop = true
			rf.safe = true
			c.iterResourceFacts(c.advancedIterTypes(st), &rf)
		case *parse.YieldFromStmt:
			c.iterResourceFacts(c.advancedIterTypes(st), &rf)
		case *parse.PanicStmt:
			// `panic Panic.ChannelClosed()` raises that resource group.
			if n := c.raisedCatalogueGroup(st.Value); isResourceGroup(n) {
				rf.direct[n] = true
			}
		case *parse.WithStmt:
			release(st)
		case *parse.SelectStmt:
			rf.safe = true // a wait
			rf.direct[resChannelClosed] = true
			for _, br := range st.Branches {
				expr(br.Channel)
				expr(br.Value)
				expr(br.Timeout)
				w.walkBlock(br.Body)
			}
			return false
		}
		return false
	}
	w.walkBlock(b)
	if with != nil {
		release(with)
	}
	return rf
}

// resourceCall classifies one call expression.
func (c *checker) resourceCall(call *parse.CallExpr, rf *resFacts, seen map[*parse.FunctionDecl]bool) {
	sym := c.callTargetSym(call)
	if sym != nil && sym.Kind == SymType {
		// A conversion or a construction, not a call.
		name := sym.Name
		ti := sym.Type
		switch {
		case name == "Map" || (ti != nil && ti.Kind == TkCollection):
			rf.direct[resAllocationFailure] = true
			rf.safe = true
			computed := 0
			for _, a := range call.Args {
				if a.KeyExpr != nil {
					computed++
				}
			}
			if computed > 0 && len(call.Args) > 1 {
				rf.direct[resDuplicateKey] = true
			}
		case name == "List" || name == "Set" ||
			(ti != nil && (ti.Kind == TkSequence || ti.Kind == TkSet || ti.Kind == TkClass)):
			rf.direct[resAllocationFailure] = true
			rf.safe = true
		}
		return
	}
	// a call: a preemption point, and a wait when it blocks (R-13-SCHED-3,
	// R-13-KILL-3)
	rf.safe = true
	rf.direct[resStackExhausted] = true
	if isChannelOp(call, c) {
		rf.direct[resChannelClosed] = true
		rf.direct[resDeadlock] = true // a blocked send or receive (R-13-DET-7)
	}
	switch c.taskOp(call) {
	case "join", "join_all":
		// `join` re-raises the joined task's panic (R-13-JOIN-1): any
		// catchable group, since the task's own set is not tracked here.
		for _, n := range resourceOrder {
			rf.direct[n] = true
		}
	case "kill", "is_complete":
		// A token kept past its scope names a reclaimed task: the use
		// raises TaskCancelled (§13.2.1).
		rf.direct[resTaskCancelled] = true
	}
	fd := c.calleeDecl(call)
	if fd == nil && sym != nil {
		fd, _ = sym.Decl.(*parse.FunctionDecl)
	}
	if fd != nil {
		if _, ok := c.resOf[fd]; ok {
			if !seen[fd] {
				seen[fd] = true
				rf.callees = append(rf.callees, fd)
			}
			return
		}
	}
	// A call through a function value raises the resource groups its
	// type declares (R-11-FNTYPE-3); like any unsummarised callee it may
	// allocate.
	if vt := c.valueCallType(call); vt != nil {
		for _, n := range vt.FnPanics {
			if isResourceGroup(n) {
				rf.direct[n] = true
			}
		}
		if vt.FnPanicsAny {
			// `panics any` opens the union: every catchable group.
			for _, n := range resourceOrder {
				rf.direct[n] = true
			}
		}
	}
	// The callee's body is not summarised: it may allocate.
	rf.direct[resAllocationFailure] = true
}

// callTargetSym resolves the symbol a call's callee names: a bare
// identifier through Refs, `Pkg.member` through the package's members.
func (c *checker) callTargetSym(call *parse.CallExpr) *Symbol {
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		return c.cr.Refs[f]
	case *parse.MemberExpr:
		id, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		pkg := c.cr.Refs[id]
		if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
			return nil
		}
		return pkg.Members.Lookup(f.Member.Name)
	}
	return nil
}

// isChannelOp reports a blocking channel operation, `send` / `receive`
// whose first argument (or method receiver) is a channel end (§13.8).
func isChannelOp(call *parse.CallExpr, c *checker) bool {
	name := calleeName(call.Func)
	if name != "send" && name != "receive" {
		return false
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok && c.isChannelType(c.cr.TypeOf[m.Object]) {
		return true
	}
	if len(call.Args) > 0 && c.isChannelType(c.cr.TypeOf[call.Args[0].Value]) {
		return true
	}
	// An instantiated Sender(T) / Receiver(T) class may carry no name of
	// its own: read the callee's declared first parameter type.
	fd := c.calleeDecl(call)
	if fd == nil {
		if sym := c.callTargetSym(call); sym != nil {
			fd, _ = sym.Decl.(*parse.FunctionDecl)
		}
	}
	if fd == nil || len(fd.Params) == 0 {
		return false
	}
	t := fd.Params[0].Typ
	if pt, ok := t.(*parse.ParamType); ok {
		t = pt.Base
	}
	nt, ok := t.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	return EndBaseName(nt.Name[len(nt.Name)-1].Name) != ""
}

// EndBaseName maps a channel end class name to its side: "Sender" and
// "SharedSender" are "Sender", "Receiver" and "SharedReceiver" are
// "Receiver", anything else "". The single-holder ends (package Channel) and the
// shared ends (package Concurrent, R-13-DET-6) are distinct types with
// one runtime representation.
func EndBaseName(name string) string {
	switch name {
	case "Sender", "SharedSender":
		return "Sender"
	case "Receiver", "SharedReceiver":
		return "Receiver"
	}
	return ""
}

// IsSharedEndName reports a shared end class name (R-13-DET-6).
func IsSharedEndName(name string) bool {
	return name == "SharedSender" || name == "SharedReceiver"
}

// isChannelType reports a channel type: a callback (the built-in kind)
// or one of the Concurrent package's channel ends, Sender(T) and
// Receiver(T) (§13.1).
func (c *checker) isChannelType(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	if ti.Kind == TkChannel {
		return true
	}
	return c.channelEnd(ti) != ""
}

// isReceiveEnd reports a type select and receive read from: a
// Receiver(T), or a callback (the foreign side sends).
func (c *checker) isReceiveEnd(ti *TypeInfo) bool {
	return ti != nil && (ti.Kind == TkChannel || c.channelEnd(ti) == "Receiver")
}

// channelEnd names a channel end type, "Sender" or "Receiver", else "".
func (c *checker) channelEnd(ti *TypeInfo) string {
	if ti == nil {
		return ""
	}
	for _, spelled := range []string{"Sender", "Receiver", "SharedSender", "SharedReceiver"} {
		n := DisplayName(c.cr, ti)
		if n == spelled || strings.HasPrefix(n, spelled+"(") {
			return EndBaseName(spelled)
		}
		// An instantiated end is a clone of the class with no symbol of
		// its own: name it by its generic base (finding #438).
		if ti.Kind == TkClass && (ti.GenericName == spelled || c.cr.InstanceBaseName(ti) == spelled) {
			return EndBaseName(spelled)
		}
	}
	return ""
}

// withBindingTypeName returns the declared (else inferred) type name of
// a with binding.
func (c *checker) withBindingTypeName(bnd parse.WithBinding) string {
	if nt, ok := bnd.Typ.(*parse.NamedType); ok && len(nt.Name) > 0 {
		return nt.Name[len(nt.Name)-1].Name
	}
	if ti := c.cr.TypeOf[bnd.Init]; ti != nil {
		return DisplayName(c.cr, ti)
	}
	return ""
}

// withReleaseDecls returns the user `release` methods the end of ws
// calls (R-15-WITH-13): the `release` of each binding's class.
func (c *checker) withReleaseDecls(ws *parse.WithStmt) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	for _, bnd := range ws.Bindings {
		ti := c.cr.TypeOf[bnd.Init]
		if ti == nil {
			continue
		}
		cd, ok := c.cr.DeclForType(ti).(*parse.ClassDecl)
		if !ok {
			continue
		}
		if fd := classMethod(cd, "release"); fd != nil {
			out = append(out, fd)
		}
	}
	return out
}

// withReleasesInBlock returns the user `release` methods of every `with`
// in b, nested try bodies excluded (computePanic's payload half).
func (c *checker) withReleasesInBlock(b *parse.Block) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	w := astWalker{skipTryBody: true, stmtPred: func(s parse.Stmt) bool {
		if ws, ok := s.(*parse.WithStmt); ok {
			out = append(out, c.withReleaseDecls(ws)...)
		}
		return false
	}}
	w.walkBlock(b)
	return out
}

// raisedCatalogueGroup names the catalogue group a `panic` statement's
// value constructs (`panic Panic.ChannelClosed()`, `panic
// StackExhausted()`), or "" for any other payload. The catalogue's
// symbols are the universe's (no declaration of their own).
func (c *checker) raisedCatalogueGroup(value parse.Expr) string {
	call, ok := value.(*parse.CallExpr)
	if !ok {
		return ""
	}
	sym := c.callTargetSym(call)
	if sym == nil || sym.Kind != SymType || sym.Decl != nil {
		return ""
	}
	return sym.Name
}

// taskOp names the Task operation a call performs on a task token —
// "join", "join_all", "kill" or "is_complete" — or "". The call is
// recognised by its callee, an operation of the package declaring the
// Task(T) and TaskScope types, or by its first argument's type, a
// Task(T) (a List(Task(T)) for join_all), as channel operations are by
// their channel end.
func (c *checker) taskOp(call *parse.CallExpr) string {
	name := calleeName(call.Func)
	switch name {
	case "join", "join_all", "kill", "is_complete":
	default:
		return ""
	}
	var arg *TypeInfo
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		id, isID := m.Object.(*parse.IdentExpr)
		if isID && c.cr.Refs[id] != nil && c.cr.Refs[id].Kind == SymPackage {
			if pkg := c.cr.Refs[id]; pkg.Members != nil && pkg.Members.Lookup("Task") != nil &&
				pkg.Members.Lookup("TaskScope") != nil {
				return name // `Task.join(t)`: the operation of package Task
			}
		} else {
			arg = c.cr.TypeOf[m.Object] // method form `t.join()`
		}
	}
	if arg == nil && len(call.Args) > 0 {
		arg = c.cr.TypeOf[call.Args[0].Value]
	}
	if name == "join_all" && arg != nil && arg.Elem != nil {
		arg = arg.Elem
	}
	if c.isTaskType(arg) {
		return name
	}
	return ""
}

// isTaskType reports a Task(T) token type (§13.2.2).
func (c *checker) isTaskType(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	n := DisplayName(c.cr, ti)
	return n == "Task" || strings.HasPrefix(n, "Task(") ||
		ti.GenericName == "Task" || c.cr.InstanceBaseName(ti) == "Task"
}

// ChannelEndSide is 0 for a Concurrent Sender(T), 1 for a Receiver(T)
// (the runtime's end codes), else -1; the lowerer's chanEndSide and the
// ownership IR's end-holding bindings (R-13-CLIFE-1) read it.
func ChannelEndSide(cr *CheckResult, ti *TypeInfo) int {
	if ti == nil || ti.Kind != TkClass {
		return -1
	}
	name := ti.GenericName
	if name == "" {
		name = cr.InstanceBaseName(ti)
	}
	switch EndBaseName(name) {
	case "Sender":
		return 0
	case "Receiver":
		return 1
	}
	return -1
}

// HoldsChannelEnd reports a type whose value holds a reference to a
// channel end (R-13-CLIFE-1): an end, or a value with one in a field, an
// element, a member or a payload. A binding of such a type keeps its
// reference to the end of its block (the ownership IR's keep).
func HoldsChannelEnd(cr *CheckResult, ti *TypeInfo) bool {
	seen := map[*TypeInfo]bool{}
	var has func(t *TypeInfo) bool
	has = func(t *TypeInfo) bool {
		if t == nil || seen[t] {
			return false
		}
		seen[t] = true
		if ChannelEndSide(cr, t) >= 0 {
			return true
		}
		if t.Kind == TkFunc {
			return false
		}
		for _, f := range t.Fields {
			if has(f.Type) {
				return true
			}
		}
		for _, c := range t.Cases {
			if has(c.Type) {
				return true
			}
			for _, f := range c.Fields {
				if has(f.Type) {
					return true
				}
			}
		}
		for _, p := range t.Params {
			if has(p) {
				return true
			}
		}
		return has(t.Elem) || has(t.Key) || has(t.Value)
	}
	return has(ti)
}

// iterResourceFacts adds the resource groups the effect-carrying iterable
// types its advance names (R-06-ITER-EFFECT-1); `panics any` opens the union.
func (c *checker) iterResourceFacts(types []*TypeInfo, rf *resFacts) {
	for _, t := range types {
		for _, n := range t.FnPanics {
			if isResourceGroup(n) {
				rf.direct[n] = true
			}
		}
		if t.FnPanicsAny {
			for _, n := range resourceOrder {
				rf.direct[n] = true
			}
		}
	}
}
