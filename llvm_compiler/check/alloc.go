package check

import (
	"strconv"
	"strings"

	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// Allocation summaries (R-14-NOALLOC-3, R-11-RECUR-2, R-14-NOALLOC-6,
// R-12-MULTIFILE-9).
//
// computeAlloc summarises every function of the package being checked:
// whether it may allocate (and the operation and call chain that do),
// whether it reaches a call through a function value whose callee is
// unknown, and whether it reaches a call cycle. The summaries are
// computed through the call graph like purity: a callee of this package
// by its own summary, a callee of a used package by the record that
// package published in the shared EffectTable (from its checked source,
// or from its `.bravai` on an incremental cache hit), and a bodyless
// signature (a runtime-served standard-library operation) by its
// signature at the call site.
//
// The operations that may allocate are, exactly (R-14-NOALLOC-3):
//
//   - creating or growing an unbounded collection (`List`, `Set`, `Map`,
//     `PriorityQueue`) or a `String`: a collection construction, `&` and
//     `&=`, an f-string, `to_string`, a Map or List subscript store (a
//     List store copies a shared List, D-RC-4 and D-RC-8), and a call of
//     a runtime-served operation whose declared result is an unbounded
//     collection or String or that grows its collection argument in place
//     (`enqueue`); the bounded counterparts of the others never allocate up
//     to the frame limit (R-17-BOUNDED-2), but a bounded value above the
//     limit, a BoundedPriorityQueue that is not a frame local with in-place
//     uses, and a bounded local the lowerer keeps on the heap for its uses
//     (`from`, Set/Map restrictions) do (findings #1490, #1530,
//     alloc_bounded.go, bounded_pq.go);
//   - creating an `@T` reference: a plain `T` value promoted to `@T`
//     (R-08-PROMOTE-1) in an initialisation, an assignment, a return or an
//     argument;
//   - materialising a pipeline: `to_list`, `to_set`, `to_map`;
//   - calling a function whose summary marks it allocating;
//   - and, start-up-only, `Task.start`, `Task.detach`, channel creation and
//     `Panic.register`. Every task is created by one of the first two:
//     `spawn` is a removed keyword (R-01-REMOVED-1, rejected by the
//     scanner), so no statement form creates one (finding #1591).
//
// A generator's state is its frame, of bounded size unless its body
// allocates, which the call edge to it already reaches. A call through
// a function-typed parameter of the calling function is resolved at each
// call site (R-00-PURITY-5): the function passed there is a reference,
// and every function a body references as a value is an edge of the call
// graph.

// EffectTable holds the summaries of every function checked in one
// compiler invocation, keyed by declaration. The driver shares one table
// across the packages it compiles so a consumer reads each callee's
// record (R-12-MULTIFILE-9); a fresh CheckResult has its own.
// RetentionDependency says Parameter is retained if the function supplied
// to Callback retains its Argument. All three positions are zero-based.
type RetentionDependency struct {
	Parameter int
	Callback  int
	Argument  int
}

type EffectTable struct {
	Facts map[*parse.FunctionDecl]*AllocFact
	// Retains records, per parameter, whether the function retains its
	// argument (R-00-MUTABLE-22): computed from the body when the
	// function's unit is checked (recordRetention), or read from the
	// unit's interface. A consumer's borrow check reads it for a callee
	// of another unit (R-00-MUTABLE-21, finding #901).
	Retains map[*parse.FunctionDecl][]bool
	// RetentionDependencies specialize Retains when the actual function
	// passed to a callback parameter is known.
	RetentionDependencies map[*parse.FunctionDecl][]RetentionDependency
	// BorrowDependencies lists, per function, the `mutable` bindings its
	// body lends read-only through a call of one of its own function
	// parameters: Callback is the parameter, Argument the callback's
	// parameter the binding is passed to (Parameter unused). A caller
	// passes there a function that does not retain that argument
	// (R-00-MUTABLE-22, finding #2286). Recorded with Retains.
	BorrowDependencies map[*parse.FunctionDecl][]RetentionDependency
	// Owned records, per parameter, whether the function takes the
	// argument by move (finding #1277, rule_owned.go): a subset of
	// Retains, computed when the unit is checked or read from its
	// interface (`owns`). Absent means every parameter is borrowed.
	Owned map[*parse.FunctionDecl][]bool
	// NoRaise records a function that raises nothing: no path through its
	// body can return with a panic in flight (finding #1072). The lowerer
	// infers it from the function's code under propagation by return
	// (lower.p6Infer), or the unit's interface states it (`no_raise`); a
	// consumer's call of it is followed by no test of the panic word.
	// Absent means it may raise.
	NoRaise map[*parse.FunctionDecl]bool
	// StaticConsts marks each package constant whose value is static data
	// (StaticConst): a reading unit of another package, which does not
	// hold the declaring package's CheckResult, reads it here (finding
	// #1090, piece 3). The unit's interface states it (`static NAME`).
	StaticConsts map[*parse.ConstDecl]bool
	// FuncCR maps each function of a checked unit to the CheckResult that
	// checked its body: the compile-time evaluator (R-12-CONST-1) runs a
	// callee of another package in the callee's own result, which holds
	// the symbols, overloads and types of its body (finding #1474).
	FuncCR map[*parse.FunctionDecl]*CheckResult
	// PackageFuncs lists a unit's functions by package name and function
	// name (a class's public functions among them): the evaluator reads a
	// method-form Parse combinator (`member_of(Digit).repeat(4)`), whose
	// call carries no symbol, from here.
	PackageFuncs map[string]map[string][]*parse.FunctionDecl
	// ConstCR maps each package constant of a checked unit to that unit's
	// CheckResult (a constant of one package read by another's initialiser).
	ConstCR map[*parse.ConstDecl]*CheckResult
	// DeclPkg is the package qualifier of each function and constant a
	// checked unit declares (not the nested functions): the name a
	// reference list gives a target (references.go).
	DeclPkg map[parse.Node]string
}

// NewEffectTable returns an empty table.
func NewEffectTable() *EffectTable {
	return &EffectTable{Facts: map[*parse.FunctionDecl]*AllocFact{}, Retains: map[*parse.FunctionDecl][]bool{}}
}

// Merge copies o's records into t.
func (t *EffectTable) Merge(o *EffectTable) {
	if t == nil || o == nil || t == o {
		return
	}
	for fd, f := range o.Facts {
		t.Facts[fd] = f
	}
	if t.Retains == nil {
		t.Retains = map[*parse.FunctionDecl][]bool{}
	}
	if len(o.RetentionDependencies) != 0 && t.RetentionDependencies == nil {
		t.RetentionDependencies = make(map[*parse.FunctionDecl][]RetentionDependency)
	}
	if len(o.BorrowDependencies) != 0 && t.BorrowDependencies == nil {
		t.BorrowDependencies = make(map[*parse.FunctionDecl][]RetentionDependency)
	}
	for fd, r := range o.Retains {
		t.Retains[fd] = r
		if ds := o.RetentionDependencies[fd]; len(ds) != 0 {
			t.RetentionDependencies[fd] = ds
		} else {
			delete(t.RetentionDependencies, fd)
		}
		if ds := o.BorrowDependencies[fd]; len(ds) != 0 {
			t.BorrowDependencies[fd] = ds
		} else {
			delete(t.BorrowDependencies, fd)
		}
	}
	if len(o.Owned) > 0 && t.Owned == nil {
		t.Owned = map[*parse.FunctionDecl][]bool{}
	}
	for fd, r := range o.Owned {
		t.Owned[fd] = r
	}
	if len(o.NoRaise) > 0 && t.NoRaise == nil {
		t.NoRaise = map[*parse.FunctionDecl]bool{}
	}
	for fd, r := range o.NoRaise {
		t.NoRaise[fd] = r
	}
	if len(o.StaticConsts) > 0 && t.StaticConsts == nil {
		t.StaticConsts = map[*parse.ConstDecl]bool{}
	}
	for cd, r := range o.StaticConsts {
		t.StaticConsts[cd] = r
	}
	if len(o.FuncCR) > 0 && t.FuncCR == nil {
		t.FuncCR = map[*parse.FunctionDecl]*CheckResult{}
	}
	for fd, cr := range o.FuncCR {
		t.FuncCR[fd] = cr
	}
	if len(o.ConstCR) > 0 && t.ConstCR == nil {
		t.ConstCR = map[*parse.ConstDecl]*CheckResult{}
	}
	for cd, cr := range o.ConstCR {
		t.ConstCR[cd] = cr
	}
	if len(o.DeclPkg) > 0 && t.DeclPkg == nil {
		t.DeclPkg = map[parse.Node]string{}
	}
	for n, pkg := range o.DeclPkg {
		t.DeclPkg[n] = pkg
	}
	for pkg, byName := range o.PackageFuncs {
		if t.PackageFuncs == nil {
			t.PackageFuncs = map[string]map[string][]*parse.FunctionDecl{}
		}
		if t.PackageFuncs[pkg] == nil {
			t.PackageFuncs[pkg] = map[string][]*parse.FunctionDecl{}
		}
		for name, fds := range byName {
			t.PackageFuncs[pkg][name] = fds
		}
	}
}

// registerFuncOwners records, in the shared table, the CheckResult of each
// function of the unit being checked and its package's functions by name
// (EffectTable.FuncCR, PackageFuncs), for the compile-time evaluator of a
// unit that uses this one.
func (c *checker) registerFuncOwners() {
	if c.cr.Effects == nil {
		c.cr.Effects = NewEffectTable()
	}
	t := c.cr.Effects
	if t.FuncCR == nil {
		t.FuncCR = map[*parse.FunctionDecl]*CheckResult{}
	}
	if t.PackageFuncs == nil {
		t.PackageFuncs = map[string]map[string][]*parse.FunctionDecl{}
	}
	if t.ConstCR == nil {
		t.ConstCR = map[*parse.ConstDecl]*CheckResult{}
	}
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					t.ConstCR[cd] = c.cr
				}
			}
		case *parse.GatewayDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					t.ConstCR[cd] = c.cr
				}
			}
		case *parse.ConstDecl:
			t.ConstCR[n] = c.cr
		}
	}
	pkg := c.packageQualifier()
	if t.DeclPkg == nil {
		t.DeclPkg = map[parse.Node]string{}
	}
	refPkg := c.referenceQualifier()
	for _, fd := range topFunctions(c.file) {
		t.DeclPkg[fd] = refPkg
	}
	for _, cd := range fileConstants(c.file) {
		t.DeclPkg[cd] = refPkg
	}
	byName := t.PackageFuncs[pkg]
	if byName == nil {
		byName = map[string][]*parse.FunctionDecl{}
		t.PackageFuncs[pkg] = byName
	}
	for _, fd := range fileFunctions(c.file) {
		_, seen := t.FuncCR[fd]
		t.FuncCR[fd] = c.cr
		if pkg != "" && !seen {
			byName[fd.Name.Name] = append(byName[fd.Name.Name], fd)
		}
	}
}

// Witness is one reached operation: its description and the call chain
// from the summarised function to the function that holds it.
type Witness struct {
	Op    string
	Chain []string
}

// ChainText renders the chain `a -> b -> c`.
func (w *Witness) ChainText() string {
	if w == nil {
		return ""
	}
	return strings.Join(w.Chain, " -> ")
}

// AllocFact is the summary of one function.
type AllocFact struct {
	// Alloc is the first operation that may allocate (or is start-up-only)
	// the function contains or reaches; nil when there is none.
	Alloc *Witness
	// Indirect is the first call through a function value other than a
	// function-typed parameter it contains or reaches (R-14-NOALLOC-6).
	Indirect *Witness
	// Cycle is a call cycle reachable from the function (R-11-RECUR-2),
	// rendered `f -> g -> f`; empty when its call graph is acyclic.
	Cycle string
	// Axiom is the first operation whose proof rests on a library axiom
	// (R-14-NOAXIOM-2, R-17-MATH-15) the function contains or reaches.
	Axiom *Witness
}

// allocSite is one classified operation or call edge in a body.
type allocSite struct {
	span     diag.Span
	op       string              // an allocating / start-up-only operation
	indirect string              // a call through an unknown function value
	target   *parse.FunctionDecl // a call or reference edge
	axiom    string              // an operation whose proof rests on a library axiom
}

// computeAlloc fills cr.AllocOf, c.allocSites and the shared table's
// records for every function of the package.
func computeAlloc(c *checker) {
	cr := c.cr
	if cr.Effects == nil {
		cr.Effects = NewEffectTable()
	}
	c.recordStaticConsts()
	fds := fileFunctions(c.file)
	own := make(map[*parse.FunctionDecl]bool, len(fds))
	for _, fd := range fds {
		own[fd] = true
	}
	qual := c.packageQualifier()
	name := func(fd *parse.FunctionDecl) string {
		if qual == "" {
			return fd.Name.Name
		}
		return qual + "." + fd.Name.Name
	}
	c.allocMembers = c.indexAllocMembers(fds)
	c.allocSites = make(map[*parse.FunctionDecl][]allocSite, len(fds))
	facts := make(map[*parse.FunctionDecl]*AllocFact, len(fds))
	for _, fd := range fds {
		saved := c.currentFn
		c.currentFn = fd
		sites := c.scanAllocSites(fd)
		c.currentFn = saved
		c.allocSites[fd] = sites
		f := &AllocFact{}
		for _, s := range sites {
			if s.op != "" && f.Alloc == nil {
				f.Alloc = &Witness{Op: s.op, Chain: []string{name(fd)}}
			}
			if s.indirect != "" && f.Indirect == nil {
				f.Indirect = &Witness{Op: s.indirect, Chain: []string{name(fd)}}
			}
			if s.axiom != "" && f.Axiom == nil {
				f.Axiom = &Witness{Op: s.axiom, Chain: []string{name(fd)}}
			}
		}
		facts[fd] = f
	}
	factOf := func(g *parse.FunctionDecl) *AllocFact {
		if f, ok := facts[g]; ok {
			return f
		}
		return cr.Effects.Facts[g]
	}
	extend := func(fd *parse.FunctionDecl, w *Witness) *Witness {
		return &Witness{Op: w.Op, Chain: append([]string{name(fd)}, w.Chain...)}
	}
	// Fixed point: a function without a witness takes its first edge's.
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			f := facts[fd]
			for _, s := range c.allocSites[fd] {
				if s.target == nil {
					continue
				}
				g := factOf(s.target)
				if g == nil {
					continue
				}
				if f.Alloc == nil && g.Alloc != nil {
					f.Alloc, changed = extend(fd, g.Alloc), true
				}
				if f.Indirect == nil && g.Indirect != nil {
					f.Indirect, changed = extend(fd, g.Indirect), true
				}
				if f.Axiom == nil && g.Axiom != nil {
					f.Axiom, changed = extend(fd, g.Axiom), true
				}
			}
		}
	}
	// Cycles: a function on a cycle of this package's graph names it; any
	// other takes the cycle its first edge reaches (here or in a used
	// package's record).
	edges := func(fd *parse.FunctionDecl) []*parse.FunctionDecl {
		var out []*parse.FunctionDecl
		for _, s := range c.allocSites[fd] {
			if s.target != nil && own[s.target] {
				out = append(out, s.target)
			}
		}
		return out
	}
	for _, fd := range fds {
		if path := cycleThrough(fd, edges); path != nil {
			names := make([]string, len(path))
			for i, p := range path {
				names[i] = name(p)
			}
			facts[fd].Cycle = strings.Join(names, " -> ")
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			f := facts[fd]
			if f.Cycle != "" {
				continue
			}
			for _, s := range c.allocSites[fd] {
				if s.target == nil {
					continue
				}
				if g := factOf(s.target); g != nil && g.Cycle != "" {
					f.Cycle, changed = g.Cycle, true
					break
				}
			}
		}
	}
	c.allocFacts = facts
	for _, fd := range fds {
		cr.AllocOf[fd] = facts[fd].Alloc != nil
		if fd.Body != nil {
			cr.Effects.Facts[fd] = facts[fd]
		}
	}
}

// cycleThrough returns a path fd -> ... -> fd through edges, or nil.
func cycleThrough(fd *parse.FunctionDecl, edges func(*parse.FunctionDecl) []*parse.FunctionDecl) []*parse.FunctionDecl {
	prev := map[*parse.FunctionDecl]*parse.FunctionDecl{}
	queue := []*parse.FunctionDecl{fd}
	seen := map[*parse.FunctionDecl]bool{}
	for len(queue) > 0 {
		n := queue[0]
		queue = queue[1:]
		for _, m := range edges(n) {
			if m == fd {
				var path []*parse.FunctionDecl
				for k := n; k != fd; k = prev[k] {
					path = append([]*parse.FunctionDecl{k}, path...)
				}
				return append(append([]*parse.FunctionDecl{fd}, path...), fd)
			}
			if !seen[m] {
				seen[m] = true
				prev[m] = n
				queue = append(queue, m)
			}
		}
	}
	return nil
}

// packageQualifier names the package being checked (`Collections.List`),
// or "" for a program unit.
func (c *checker) packageQualifier() string {
	for _, d := range c.file.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			parts := make([]string, len(pd.Name))
			for i, id := range pd.Name {
				parts[i] = id.Name
			}
			return strings.Join(parts, ".")
		}
	}
	return ""
}

// scanAllocSites classifies fd's body in source order (try bodies
// included: `try` recovers from panics, not from allocation).
func (c *checker) scanAllocSites(fd *parse.FunctionDecl) []allocSite {
	if fd.Body == nil {
		return nil
	}
	var sites []allocSite
	savedPQ := c.pqScan
	c.pqScan = AnalyzeBoundedPQ(c.cr, fd, c.localDeclType)
	defer func() { c.pqScan = savedPQ }()
	callee := map[parse.Expr]bool{}
	add := func(n parse.Node, s allocSite) {
		s.span = parse.NodeSpan(n)
		sites = append(sites, s)
	}
	if s, ok := c.boundedResultSite(fd); ok {
		sites = append(sites, s)
	}
	promote := func(n parse.Node, target *TypeInfo, v parse.Expr) {
		if c.promotesToRef(target, v) {
			add(n, allocSite{op: "the promotion of a " + DisplayName(c.cr, c.cr.TypeOf[v]) + " value to an @ reference"})
		}
	}
	// A bounded value held on the heap by its type (above the frame-storage
	// limit, or a priority queue) allocates where one is created
	// (R-17-BOUNDED-2, findings #1480, #1490).
	oversize := func(n parse.Node, ti *TypeInfo) {
		if r := c.heapBoundedReason(ti); r != "" {
			add(n, allocSite{op: r})
		}
	}
	// A bounded local the lowerer keeps on the heap for its uses.
	heapLocal := func(st parse.Node) {
		if site, ok := c.boundedLocalSite(fd, st); ok {
			add(st, site)
		}
	}
	w := astWalker{}
	w.exprPred = func(e parse.Expr) bool {
		switch e.(type) {
		case *parse.IdentExpr, *parse.MemberExpr, *parse.IndexExpr:
			// a read of an existing value creates none
		default:
			oversize(e, c.cr.TypeOf[e])
		}
		switch x := e.(type) {
		case *parse.ConcatExpr:
			if !IsBounded(c.cr.TypeOf[x]) {
				add(x, allocSite{op: "the `&` concatenation"})
			}
		case *parse.StringLiteral:
			// A plain or multi-line literal, and an f-string with no
			// interpolation, is static constant data (finding #592).
			if x.IsFmt && FmtInterpolates(x) {
				add(x, allocSite{op: "the f-string"})
			}
		case *parse.BinaryExpr:
			// An operator on a class or group operand calls the user's
			// operator function (R-01-OP_OVERLOAD-1, finding #593).
			for _, g := range c.operatorMembers(x) {
				add(x, allocSite{target: g})
			}
			if c.restsOnLibraryAxiom(x) {
				add(x, allocSite{axiom: "the real power `x ** y`, whose bound rests on the library axioms of `ln` and `**`"})
			}
		case *parse.CallExpr:
			callee[x.Func] = true
			c.classifyAllocCall(fd, x, add)
			// A generic callee calls its placeholders' contract members,
			// resolved per instantiation: each member of a type bound at
			// this call is an edge (finding #593).
			for _, g := range c.instantiatedMembers(x) {
				add(x, allocSite{target: g})
			}
			if sym := c.callTargetSym(x); sym != nil && sym.Kind == SymFunction && sym.Type != nil && sym.Type.Kind == TkFunc {
				for i, a := range x.Args {
					if a.Name.Name == "" && i < len(sym.Type.Params) {
						promote(a.Value, sym.Type.Params[i], a.Value)
					}
				}
			}
		case *parse.IdentExpr, *parse.MemberExpr:
			if callee[x] {
				return false
			}
			if name, ok := c.computedConstRead(x); ok {
				add(x, allocSite{op: "the read of the package constant " + name + ", whose value is not static data and is built where it is read"})
			}
			if sym := c.namedFunction(x); sym != nil {
				if g, ok := sym.Decl.(*parse.FunctionDecl); ok {
					add(x, allocSite{target: g})
				}
			}
		}
		return false
	}
	var retType *TypeInfo
	if sym := c.cr.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
		retType = sym.Type.Returns[0]
	}
	w.stmtPred = func(s parse.Stmt) bool {
		switch st := s.(type) {
		case *parse.NameBindStmt:
			if ix, ok := st.LHS.(*parse.IndexExpr); ok {
				if mt := c.cr.TypeOf[ix.Array]; mt != nil && mt.Kind == TkCollection && !IsBounded(mt) {
					add(st, allocSite{op: "the Map subscript store (it may add a key)"})
				} else if mt != nil && mt.Kind == TkSequence && !IsBounded(mt) {
					// D-RC-8: an in-place update of an unbounded List not
					// proven unique copies it when it is shared (D-RC-4).
					add(st, allocSite{op: "the List subscript store (it copies a shared List)"})
				}
			}
			promote(st, c.cr.TypeOf[st.LHS], st.RHS)
		case *parse.CompoundAssignStmt:
			if st.Op == scan.AMP_EQ && !IsBounded(c.cr.TypeOf[st.LHS]) {
				add(st, allocSite{op: "the `&=` concatenation"})
			}
		case *parse.TypedVarDecl:
			oversize(st, c.localDeclType(st))
			heapLocal(st)
			promote(st, c.localDeclType(st), st.Init)
		case *parse.MutableVarDecl:
			oversize(st, c.localDeclType(st))
			heapLocal(st)
			promote(st, c.localDeclType(st), st.Init)
		case *parse.ReturnStmt:
			if len(st.Values) == 1 {
				promote(st, retType, st.Values[0])
			}
		case *parse.PanicStmt:
			// delivering it builds the payload's image (R-14-NOALLOC-7)
			if site, ok := c.payloadImageSite(st); ok {
				add(st, site)
			}
		case *parse.TryStmt:
			// a handler that may keep its info copies it to the heap
			if HandlerKeepsInfo(c.cr, st) {
				add(st, allocSite{op: "the handler's `" + st.InfoVar.Name +
					"`, kept beyond the handler (it is copied out of the task's reserved panic block; read its fields in place to allocate nothing)"})
			}
		}
		return false
	}
	w.walkBlock(fd.Body)
	return sites
}

// localDeclType is the declared type of a local declaration, or nil.
func (c *checker) localDeclType(decl parse.Node) *TypeInfo {
	if sym := c.cr.Symbols[decl]; sym != nil {
		return sym.Type
	}
	return c.localTypes[decl]
}

// promotesToRef reports a plain T value v flowing into a `@T` slot of
// type target (R-08-PROMOTE-1): it creates a reference.
func (c *checker) promotesToRef(target *TypeInfo, v parse.Expr) bool {
	if target == nil || target.Kind != TkRef || v == nil {
		return false
	}
	if _, ok := v.(*parse.NoneLit); ok {
		return false
	}
	vt := c.cr.TypeOf[v]
	if vt == nil || vt.Kind == TkRef || vt.Kind == TkBad || vt.Kind == TkUnit {
		return false
	}
	// A guarded read of an existing reference is that reference, not a
	// new one (R-05-NARROW-*).
	if id, ok := v.(*parse.IdentExpr); ok {
		if sym := c.cr.Refs[id]; sym != nil && sym.Type != nil && sym.Type.Kind == TkRef {
			return false
		}
	}
	return true
}

// unboundedHeads are the type names whose values live on the heap.
var unboundedHeads = map[string]bool{
	"String": true, "List": true, "Set": true, "Map": true, "PriorityQueue": true,
}

// growsInPlace are the runtime-served operations that grow their first
// (collection) argument in place without returning it.
var growsInPlace = map[string]bool{
	"enqueue": true, "append": true, "prepend": true, "insert": true,
	"add": true, "put": true, "extend": true,
}

// classifyAllocCall classifies one call for computeAlloc.
func (c *checker) classifyAllocCall(fd *parse.FunctionDecl, call *parse.CallExpr, add func(parse.Node, allocSite)) {
	name, qual := "", ""
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
	case *parse.MemberExpr:
		name = f.Member.Name
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			qual = id.Name.Name
		}
	}
	rt := c.cr.TypeOf[call]
	switch {
	case isTaskQual(qual) && (name == "start" || name == "detach"):
		add(call, allocSite{op: "Task." + name + " (tasks are created at start-up)"})
		return
	case c.callResolvesToPanicRegister(call):
		add(call, allocSite{op: "Panic.register (sinks are registered at start-up)"})
		return
	case name == "Channel" && qual == "":
		add(call, allocSite{op: "channel creation"})
		return
	case name == "priority_queue" && len(call.Args) == 0 && IsBoundedPQ(rt) && c.pqInPlace(call):
		// the empty queue the frame form of a local starts from
		return
	case qual == "" && name == "enqueue" && len(call.Args) > 0 && c.isPriorityQueueType(c.cr.TypeOf[call.Args[0].Value]):
		// PriorityQueue's enqueue, bound through its universe stub: it
		// builds a new queue. A frame-form BoundedPriorityQueue local
		// takes it in place (bounded_pq.go); any other bounded queue is a
		// heap object (#580, #1490, #1530).
		switch {
		case IsBounded(c.cr.TypeOf[call.Args[0].Value]) && c.pqInPlace(call):
		case IsBounded(c.cr.TypeOf[call.Args[0].Value]):
			add(call, allocSite{op: "the call of enqueue (a BoundedPriorityQueue is built in place only when it is a frame local of this function, " +
				"R-17-BOUNDED-2; this one is the heap instance)"})
		default:
			add(call, allocSite{op: "the call of enqueue (it grows its PriorityQueue)"})
		}
		return
	case qual == "" && name == "dequeue" && len(call.Args) > 0 && IsBounded(c.cr.TypeOf[call.Args[0].Value]) &&
		c.isPriorityQueueType(c.cr.TypeOf[call.Args[0].Value]):
		if !c.pqInPlace(call) {
			add(call, allocSite{op: "the call of dequeue (a BoundedPriorityQueue is taken in place only when it is a frame local of this function, " +
				"R-17-BOUNDED-2; this one is the heap instance)"})
		}
		return
	case qual == "" && (name == "to_string" || name == "to_list" || name == "to_set" || name == "to_map"):
		if !IsBounded(rt) {
			add(call, allocSite{op: "the call of " + name})
		}
		return
	}
	if sym := c.callTargetSym(call); sym != nil && sym.Kind == SymType {
		// A construction or conversion: a new unbounded collection
		// allocates; its bounded counterpart is part of the value.
		if rt != nil && !IsBounded(rt) && (rt.Kind == TkSequence || rt.Kind == TkSet || rt.Kind == TkCollection ||
			c.isPriorityQueueType(rt)) {
			add(call, allocSite{op: "the " + DisplayName(c.cr, rt) + "(...) construction"})
		}
		return
	}
	if c.ownParamCalled(fd, call) >= 0 {
		return // resolved at each call site (R-00-PURITY-5)
	}
	if c.isFunctionValueCall(call) {
		add(call, allocSite{indirect: "the call through the function value " + calleeText(call.Func)})
		return
	}
	g := c.siteCallee(call)
	if g == nil {
		return
	}
	if g.Body != nil || c.cr.Effects.Facts[g] != nil {
		add(call, allocSite{target: g})
		return
	}
	// A bodyless signature (runtime-served): judged by what it declares.
	if op := c.bodylessAlloc(call, g, name, rt); op != "" {
		add(call, allocSite{op: op})
	}
}

// bodylessAlloc classifies a call of a runtime-served signature g.
func (c *checker) bodylessAlloc(call *parse.CallExpr, g *parse.FunctionDecl, name string, rt *TypeInfo) string {
	for _, a := range call.Args {
		if IsBounded(c.cr.TypeOf[a.Value]) {
			return "" // an operation on a bounded value (R-17-BOUNDED-2)
		}
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok && IsBounded(c.cr.TypeOf[m.Object]) {
		return ""
	}
	if IsBounded(rt) {
		return ""
	}
	if len(g.Returns) == 1 && unboundedHeads[typeExprHead(g.Returns[0])] {
		what := typeExprHead(g.Returns[0])
		if rt != nil && rt.Kind != TkBad && rt.Kind != TkUnit {
			what = DisplayName(c.cr, rt)
		}
		return "the call of " + name + " (it returns a new " + what + ")"
	}
	if len(g.Returns) == 0 && growsInPlace[name] && len(g.Params) > 0 && g.Params[0].Mutable &&
		unboundedHeads[typeExprHead(g.Params[0].Typ)] {
		return "the call of " + name + " (it grows its " + typeExprHead(g.Params[0].Typ) + ")"
	}
	return ""
}

// typeExprHead is the last name of a (possibly parameterised) named type.
func typeExprHead(t parse.TypeExpr) string {
	switch x := t.(type) {
	case *parse.NamedType:
		if len(x.Name) > 0 {
			return x.Name[len(x.Name)-1].Name
		}
	case *parse.ParamType:
		return typeExprHead(x.Base)
	}
	return ""
}

// isPriorityQueueType reports a PriorityQueue(T) value type: an instance
// of Collections' class (the PriorityQueue in scope), or its bounded
// counterpart, the one bounded class family.
func (c *checker) isPriorityQueueType(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkClass {
		return false
	}
	if IsBounded(ti) {
		return true
	}
	sym := c.scope.Lookup("PriorityQueue")
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return false
	}
	if sym.Type == ti || (ti.InstanceOf != nil && ti.InstanceOf == sym.Type) {
		// An instance the Collections package built (the result type
		// of its own `priority_queue()`, finding #594) is one too.
		return true
	}
	for _, inst := range c.cr.Instances[sym.Type] {
		if inst == ti {
			return true
		}
	}
	return false
}

// calleeText renders a callee expression for a diagnostic.
func calleeText(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		return calleeText(x.Object) + "." + x.Member.Name
	}
	return "value"
}

// FmtInterpolates reports whether an f-string has an interpolated
// expression part; one without is a constant String (finding #592).
func FmtInterpolates(x *parse.StringLiteral) bool {
	for _, p := range x.Parts {
		if p.IsExpr {
			return true
		}
	}
	return false
}

// allocOperatorNames are the operators a class or group may implement.
var allocOperatorNames = map[scan.TokenKind]string{
	scan.LT: "<", scan.GT: ">", scan.LTEQ: "<=", scan.GTEQ: ">=",
	scan.EQEQ: "==", scan.SLASHEQ: "<>", scan.PLUS: "+", scan.MINUS: "-",
	scan.STAR: "*", scan.SLASH: "/", scan.STARSTAR: "**",
}

// indexAllocMembers indexes the functions of fds that implement an
// operator or a contract member by the type name of their first
// parameter: the functions a generic instantiation may call on a type
// bound to one of its placeholders.
func (c *checker) indexAllocMembers(fds []*parse.FunctionDecl) map[string][]*parse.FunctionDecl {
	names := map[string]bool{}
	for _, n := range allocOperatorNames {
		names[n] = true
	}
	if c.cr.Contracts != nil {
		for _, ms := range c.cr.Contracts.Required {
			for _, m := range ms {
				names[m.Name] = true
			}
		}
	}
	out := map[string][]*parse.FunctionDecl{}
	for _, fd := range fds {
		if fd.Body == nil || !names[strings.Trim(fd.Name.Name, `"`)] {
			continue
		}
		sym := c.cr.Symbols[fd]
		if sym == nil || sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Params) == 0 {
			continue
		}
		if key := allocMemberKey(c, sym.Type.Params[0]); key != "" {
			out[key] = append(out[key], fd)
		}
	}
	return out
}

// allocMemberKey names a user type that can carry member functions, or "".
func allocMemberKey(c *checker, ti *TypeInfo) string {
	if ti == nil {
		return ""
	}
	switch ti.Kind {
	case TkGroup, TkClass, TkUnion, TkEnum:
		return c.typeName(ti)
	}
	return ""
}

// operatorMembers returns the user operator functions bin may call.
func (c *checker) operatorMembers(bin *parse.BinaryExpr) []*parse.FunctionDecl {
	name := allocOperatorNames[bin.Op]
	if name == "" {
		return nil
	}
	key := allocMemberKey(c, c.cr.TypeOf[bin.Left])
	if key == "" {
		return nil
	}
	var out []*parse.FunctionDecl
	for _, g := range c.allocMembers[key] {
		if strings.Trim(g.Name.Name, `"`) == name {
			out = append(out, g)
		}
	}
	return out
}

// instantiatedMembers returns, for a call of a generic function (or of a
// universe operation served per element type), the
// member functions of every user type the call binds: the arguments'
// types and their element, key and value types. The generic body is
// checked against its contracts (R-11-TYPEPARAM-4), so the members it
// can reach on a bound type are among these.
func (c *checker) instantiatedMembers(call *parse.CallExpr) []*parse.FunctionDecl {
	if len(c.allocMembers) == 0 {
		return nil
	}
	g := c.siteCallee(call)
	if g == nil {
		g = c.calleeDecl(call)
	}
	switch {
	case g != nil && len(placeholderContracts(g)) == 0:
		return nil // not generic: its own summary is the edge
	case g == nil:
		// A universe operation (`contains`, `index_of` on a List) is
		// served per element type; one that is not a function call
		// (a construction, a conversion) binds nothing.
		if sym := c.callTargetSym(call); sym == nil || sym.Kind != SymFunction {
			return nil
		}
	}
	seen := map[string]bool{}
	var out []*parse.FunctionDecl
	var visit func(ti *TypeInfo, depth int)
	visit = func(ti *TypeInfo, depth int) {
		if ti == nil || depth > 4 {
			return
		}
		if key := allocMemberKey(c, ti); key != "" && !seen[key] {
			seen[key] = true
			out = append(out, c.allocMembers[key]...)
		}
		visit(ti.Elem, depth+1)
		visit(ti.Key, depth+1)
		visit(ti.Value, depth+1)
	}
	for _, ti := range c.boundCalleeTypes(call, g) {
		visit(ti, 0)
	}
	return out
}

// boundCalleeTypes returns the types a call binds to its callee's type
// parameters: the members reachable through a placeholder are those of
// the type bound to it (R-11-TYPEPARAM-4), not those of a container the
// argument merely is. `count(xs)` on a `List(T)` binds T to the element
// type; the List class's own operators (`==`, `<>`, `<`, which need
// `T: Equatable` / `Comparable` of the element) are not reached through
// it, so a function of the List package that calls `count` is not on a
// cycle with them (finding #1590).
//
// Every overload the callee's name carries whose parameters the arguments
// can fill (plausibleArgs) is unified with the argument types; one that
// leaves a type parameter unbound, a method-form call, a named argument
// and a callee without a signature give every argument's type instead:
// the widest reading, which only adds edges.
func (c *checker) boundCalleeTypes(call *parse.CallExpr, g *parse.FunctionDecl) []*TypeInfo {
	var args []*TypeInfo
	for _, a := range call.Args {
		args = append(args, c.cr.TypeOf[a.Value])
		if a.Name.Name != "" {
			return args
		}
	}
	var sigs []*TypeInfo
	if g != nil {
		if sym := c.cr.Symbols[g]; sym != nil {
			sigs = append(sigs, sym.Type)
		}
	} else if sym := c.callTargetSym(call); sym != nil {
		sigs = append(sigs, sym.Type)
		for _, o := range sym.Overloads {
			sigs = append(sigs, o.Type)
		}
	}
	var out []*TypeInfo
	matched := false
	for _, sig := range sigs {
		if sig == nil || sig.Kind != TkFunc || len(sig.Params) < len(args) {
			continue
		}
		if !plausibleArgs(sig.Params, args) {
			continue
		}
		matched = true
		subst := map[string]*TypeInfo{}
		var need []string
		for i, at := range args {
			unifyTypeParamsAny(collectionViewKV(sig.Params[i]), collectionViewKV(at), subst)
		}
		for _, p := range sig.Params {
			collectTypeParams(p, map[*TypeInfo]bool{}, &need)
		}
		for _, n := range need {
			if subst[n] == nil {
				return args
			}
			out = append(out, subst[n])
		}
	}
	if !matched {
		// no declared overload fits: a universe operation
		return operandTypes(args)
	}
	return out
}

// operandTypes is, for a call of a universe operation (`get`, `contains`,
// `count` of a collection), the types its operands bind: an argument that
// is a Core List, Set or Map contributes its element, key and value types;
// the collection's own operators are not called by the operation.
func operandTypes(args []*TypeInfo) []*TypeInfo {
	var out []*TypeInfo
	for _, at := range args {
		v := collectionViewKV(at)
		switch {
		case v == nil:
		case v.Kind == TkSequence || v.Kind == TkSet || v.Kind == TkCollection:
			for _, e := range []*TypeInfo{v.Elem, v.Key, v.Value} {
				if e != nil {
					out = append(out, e)
				}
			}
		default:
			out = append(out, at)
		}
	}
	return out
}

// plausibleArgs: the arguments can fill the parameters of one overload.
// Kinds differ only through a type parameter, an `@T` slot, an unresolved
// argument, or a Set or String read as the List of its elements.
func plausibleArgs(params, args []*TypeInfo) bool {
	for i, at := range args {
		pt := collectionViewKV(params[i])
		at = collectionViewKV(at)
		if pt == nil || at == nil || pt.Kind == at.Kind {
			continue
		}
		switch {
		case pt.Kind == TkTypeParam, pt.Kind == TkRef, at.Kind == TkTypeParam, at.Kind == TkRef,
			at.Kind == TkBad, pt.Kind == TkBad:
		case pt.Kind == TkSequence && (at.Kind == TkSet || IsText(at)):
		default:
			// scalars and ranges convert among themselves (a subrange
			// argument fills an Integral parameter)
			if isScalarKind(pt.Kind) && isScalarKind(at.Kind) {
				continue
			}
			return false
		}
	}
	return true
}

func isScalarKind(k TypeKind) bool {
	switch k {
	case TkBoolean, TkIntegral, TkCountable, TkReal, TkChar, TkByte, TkRange, TkEnum, TkDecimal:
		return true
	}
	return false
}

// mayBeReal: e is of a digits type (TkReal, the library's Real64 spelling
// included), or of a placeholder an instance may bind to one (contract
// Approximate or Numeric: the strict reading, a power that is real at some
// instance rests on the axioms there).
func (c *checker) mayBeReal(e parse.Expr) bool {
	if ti := c.cr.TypeOf[e]; ti != nil && ti.Kind == TkReal {
		return true
	}
	if c.currentFn == nil {
		return false
	}
	if ph := c.placeholderOf(e); ph != "" {
		switch placeholderContracts(c.currentFn)[ph] {
		case "Approximate", "Numeric":
			return true
		}
	}
	return false
}

// unitStripped: e without the unit operand erasure left in it (`x / T'unit` is `x * 1`, ErasedQuantity). A value of
// a placeholder T is in [T] and a computed power takes plain operands (R-02-UNIT-7, R-11-TYPEPARAM-5), so
// the operand of a generic power is written `x / T'unit`: the placeholder's value with its unit taken off.
func unitStripped(e parse.Expr) parse.Expr {
	for {
		n, ok := ErasedQuantity(e)
		if !ok {
			return e
		}
		e = n
	}
}

// restsOnLibraryAxiom: x is an operation whose proof rests on a library
// axiom (R-14-NOAXIOM-2): a power `x ** y` on an approximate base whose
// exponent is of an approximate type and not the literal `0.0` — the proof
// layer bounds it only by the margin of R-17-MATH-11, from the axioms of
// `ln` and `**` (R-17-MATH-15).
func (c *checker) restsOnLibraryAxiom(x *parse.BinaryExpr) bool {
	if x.Op != scan.STARSTAR || !c.mayBeReal(unitStripped(x.Left)) || !c.mayBeReal(unitStripped(x.Right)) {
		return false
	}
	if lit, ok := x.Right.(*parse.RealLiteral); ok {
		if f, err := strconv.ParseFloat(strings.ReplaceAll(lit.Text, "_", ""), 64); err == nil && f == 0 {
			return false
		}
	}
	return true
}

// computedConstRead: e reads a package constant of a heap type (a
// collection, a class or group value) whose value is not static data
// (StaticConst, finding #1076): the read builds the value, so it
// allocates. A static List, a String literal and a scalar allocate
// nothing at the read.
func (c *checker) computedConstRead(e parse.Expr) (string, bool) {
	sym := constRefSym(c.cr, e)
	if sym == nil || sym.Type == nil || sym.Type.Kind == TkBad || !isRefKind(sym.Type) {
		return "", false
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok || cd.Init == nil {
		return "", false
	}
	if StaticConst(constCR(c.cr, sym), cd) != nil {
		return "", false
	}
	// a constant of another package: the fact its package recorded
	// (the declaring package's CheckResult is not held here)
	if c.cr.Effects != nil && c.cr.Effects.StaticConsts[cd] {
		return "", false
	}
	return sym.Name, true
}

// isRefKind reports whether a value of type ti may carry a heap value (it
// is one, or holds one). An unknown type is assumed to.
func isRefKind(ti *TypeInfo) bool {
	if ti == nil {
		return true
	}
	switch ti.Kind {
	case TkUnit, TkBoolean, TkIntegral, TkCountable, TkReal, TkChar,
		TkByte, TkRange, TkEnum, TkDecimal:
		return false
	}
	return true
}

// recordStaticConsts publishes, in the shared table, each package constant
// of the unit whose value is static data, for the units that read it
// (computedConstRead; the interface records it as `static NAME`).
func (c *checker) recordStaticConsts() {
	note := func(cd *parse.ConstDecl) {
		if cd == nil || cd.Init == nil {
			return
		}
		if sv := StaticConst(c.cr, cd); sv != nil {
			if c.cr.Effects.StaticConsts == nil {
				c.cr.Effects.StaticConsts = map[*parse.ConstDecl]bool{}
			}
			c.cr.Effects.StaticConsts[cd] = true
		}
	}
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					note(cd)
				}
			}
		case *parse.ConstDecl:
			note(n)
		}
	}
}

// pqInPlace reports a call the frame form of a BoundedPriorityQueue local
// runs in place (bounded_pq.go).
func (c *checker) pqInPlace(call *parse.CallExpr) bool {
	return c.pqScan != nil && c.pqScan.Ops[call] != 0
}
