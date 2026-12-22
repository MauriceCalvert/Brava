package check

import "bravac/parse"

// RefKind is how a function or constant names another (R-12-MULTIFILE-13).
type RefKind uint8

const (
	// RefCall: a call of a function.
	RefCall RefKind = iota
	// RefValue: a function named as a value (§11.7), passed or stored.
	RefValue
	// RefConst: a read of a package constant.
	RefConst
)

// String is the kind's word in the interface's reference list.
func (k RefKind) String() string {
	switch k {
	case RefValue:
		return "value"
	case RefConst:
		return "const"
	}
	return "call"
}

// Ref is one reference of a function or constant: its target (a
// *parse.FunctionDecl or *parse.ConstDecl), how it names it, and whether
// the name stands in a contract (`require`, `ensure`), which a proof reads
// and a running program does not.
//
// A call of an operation the compiler provides (`enqueue` of a priority
// queue, `count` of a list: a bodiless signature of the universe, which the
// lowerer binds to the library function of that name and first parameter)
// has no target: Named holds `name(Head`, the function's name and the head
// of its first parameter's type, and the reference is to every function of
// the program's units that matches.
type Ref struct {
	Target   parse.Node
	Named    string
	Kind     RefKind
	Contract bool
}

// ReferenceMutation, when set (tests), drops from every reference list the
// references of the kinds it names: the mutation that shows a gate depends on
// a kind of reference. Nil in every build.
var ReferenceMutation func(RefKind) bool

// computeReferences records, for each function and constant the unit
// declares, the functions and constants it references (CheckResult.References,
// R-12-MULTIFILE-13): calls (the operator functions and the members of the
// types a generic call binds among them), function values, constant reads,
// the iterator and `release` functions a `for` and a `with` call, and the
// names in a function's contracts. A nested function's references belong
// to the function that holds it (§11.6).
func computeReferences(c *checker) {
	cr := c.cr
	cr.References = map[parse.Node][]Ref{}
	for _, fd := range topFunctions(c.file) {
		cr.References[fd] = c.functionRefs(fd)
	}
	for _, cd := range fileConstants(c.file) {
		rs := refSet{owner: cr.Effects}
		c.exprRefs(&rs, cd.Init, false)
		cr.References[cd] = rs.list
	}
}

// referenceQualifier is the package name a reference list gives the unit's
// declarations: the package's own name, and for a provider (`package X
// provides P`) the consumer's, under which its functions fill P's slots
// (§12.14): a call of a slot then names the provider's function.
func (c *checker) referenceQualifier() string {
	for _, d := range c.file.Decls {
		pd, ok := d.(*parse.PackageDecl)
		if !ok || len(pd.Provides) == 0 {
			continue
		}
		name := ""
		for i, id := range pd.Provides {
			if i > 0 {
				name += "."
			}
			name += id.Name
		}
		return name
	}
	return c.packageQualifier()
}

// refSet accumulates references without repeating one. owner is the unit's
// table, whose DeclPkg says which functions belong to a unit; nested are the
// functions nested in the one being listed.
type refSet struct {
	list   []Ref
	seen   map[Ref]bool
	owner  *EffectTable
	nested map[*parse.FunctionDecl]bool
}

// add records a reference to a function or constant. A function no unit
// declares and no function nests (the compiler's own operation) is
// recorded by name (Ref.Named).
func (s *refSet) add(target parse.Node, kind RefKind, contract bool) {
	if target == nil || (ReferenceMutation != nil && ReferenceMutation(kind)) {
		return
	}
	r := Ref{Target: target, Kind: kind, Contract: contract}
	if fd, ok := target.(*parse.FunctionDecl); ok && s.provided(fd) {
		r = Ref{Named: fd.Name.Name + "(" + firstParamHead(fd), Kind: kind, Contract: contract}
	}
	if s.seen == nil {
		s.seen = map[Ref]bool{}
	}
	if s.seen[r] {
		return
	}
	s.seen[r] = true
	s.list = append(s.list, r)
}

// provided reports whether fd is a function the compiler provides: no unit
// declares it and no function nests it.
func (s *refSet) provided(fd *parse.FunctionDecl) bool {
	if s.owner == nil || s.nested[fd] {
		return false
	}
	_, declared := s.owner.DeclPkg[fd]
	return !declared
}

// addNamed records a reference by name (Ref.Named).
func (s *refSet) addNamed(pattern string, kind RefKind, contract bool) {
	if ReferenceMutation != nil && ReferenceMutation(kind) {
		return
	}
	r := Ref{Named: pattern, Kind: kind, Contract: contract}
	if s.seen == nil {
		s.seen = map[Ref]bool{}
	}
	if !s.seen[r] {
		s.seen[r] = true
		s.list = append(s.list, r)
	}
}

// receiverHead is the head of the type of the argument a call's operation
// is bound by: the receiver of a method-form call, else the first argument
// (`PriorityQueue` of `enqueue(open, e)`); empty when it has no type.
func (c *checker) receiverHead(call *parse.CallExpr) string {
	var arg parse.Expr
	if m, ok := call.Func.(*parse.MemberExpr); ok && !c.isPackageObject(m.Object) {
		arg = m.Object
	} else if len(call.Args) > 0 {
		arg = call.Args[0].Value
	}
	ti := c.cr.TypeOf[arg]
	if arg == nil || ti == nil {
		return ""
	}
	return typeHead(ti)
}

// typeHead is the name a library function's first parameter gives a type of
// ti: the class's name, `List`, `Set`, `Map` or `String`; empty when the
// type has no such name.
func typeHead(ti *TypeInfo) string {
	for ti != nil && ti.Kind == TkRef {
		ti = ti.Elem
	}
	switch {
	case ti == nil:
		return ""
	case IsText(ti):
		return "String"
	case ti.Kind == TkClass:
		return ti.ClassName
	case ti.Kind == TkSequence:
		return "List"
	case ti.Kind == TkSet:
		return "Set"
	case ti.Kind == TkCollection:
		return "Map"
	}
	return ""
}

// firstParamHead is the head of the type of fd's first parameter, empty for
// none (`PriorityQueue` of `q: PriorityQueue(T)`).
func firstParamHead(fd *parse.FunctionDecl) string {
	if len(fd.Params) == 0 || fd.Params[0].Typ == nil {
		return ""
	}
	return typeExprHead(fd.Params[0].Typ)
}

// topFunctions are the functions a unit declares in its package and its
// classes: fileFunctions without the nested ones.
func topFunctions(f *parse.File) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	walkDecls(f, func(fd *parse.FunctionDecl) { out = append(out, fd) })
	return out
}

// nestedFunctions are the functions nested in fd's body, at any depth.
func nestedFunctions(fd *parse.FunctionDecl) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	if fd.Body == nil {
		return nil
	}
	w := astWalker{stmtPred: func(s parse.Stmt) bool {
		if ns, ok := s.(*parse.NestedFuncStmt); ok && ns.Decl != nil {
			out = append(out, ns.Decl)
			out = append(out, nestedFunctions(ns.Decl)...)
		}
		return false
	}}
	w.walkBlock(fd.Body)
	return out
}

// fileConstants are the package constants of a unit.
func fileConstants(f *parse.File) []*parse.ConstDecl {
	var out []*parse.ConstDecl
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *parse.ConstDecl:
			out = append(out, n)
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					out = append(out, cd)
				}
			}
		case *parse.GatewayDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					out = append(out, cd)
				}
			}
		}
	}
	return out
}

// functionRefs lists the references of fd: its body and the bodies of the
// functions nested in it, its local declarations, and its contracts.
func (c *checker) functionRefs(fd *parse.FunctionDecl) []Ref {
	rs := refSet{owner: c.cr.Effects, nested: map[*parse.FunctionDecl]bool{}}
	for _, n := range nestedFunctions(fd) {
		rs.nested[n] = true
	}
	c.bodyRefs(&rs, fd)
	for _, e := range fd.Requires {
		c.exprRefs(&rs, e, true)
	}
	for _, e := range fd.Ensures {
		c.exprRefs(&rs, e, true)
	}
	return rs.list
}

// bodyRefs adds the references of fd's body, nested functions included.
func (c *checker) bodyRefs(rs *refSet, fd *parse.FunctionDecl) {
	for _, l := range fd.Locals {
		switch d := l.(type) {
		case *parse.TypedVarDecl:
			c.exprRefs(rs, d.Init, false)
		case *parse.MutableVarDecl:
			c.exprRefs(rs, d.Init, false)
		}
	}
	if fd.Body == nil {
		return
	}
	for _, g := range c.withReleasesInBlock(fd.Body) {
		rs.add(g, RefCall, false)
	}
	callee := map[parse.Expr]bool{}
	w := astWalker{}
	w.stmtPred = func(s parse.Stmt) bool {
		for _, g := range c.iterAdvanceDecls(s) {
			rs.add(g, RefCall, false)
		}
		c.iterableRefs(rs, s)
		if ns, ok := s.(*parse.NestedFuncStmt); ok && ns.Decl != nil {
			c.bodyRefs(rs, ns.Decl)
		}
		return false
	}
	w.exprPred = func(e parse.Expr) bool {
		c.exprRef(rs, e, false, callee)
		return false
	}
	w.walkBlock(fd.Body)
}

// iterableRefs adds, for a `for` or `yield from` over a value of a class
// (an Iterable or an Iterator), the `iterator` and `next` functions that
// class's package declares: the loop runs them, and the call names neither.
func (c *checker) iterableRefs(rs *refSet, s parse.Stmt) {
	var source parse.Expr
	switch st := s.(type) {
	case *parse.ForStmt:
		source = st.Iter
	case *parse.YieldFromStmt:
		source = st.Iter
	default:
		return
	}
	for {
		at, ok := source.(*parse.IndexExpr)
		if !ok || at.Via != "at" {
			break
		}
		source = at.Index
	}
	t := unwrapRef(c.cr.TypeOf[source])
	if t == nil || t.Kind != TkClass || t.ClassName == "" {
		return
	}
	rs.addNamed("iterator("+t.ClassName, RefCall, false)
	rs.addNamed("next("+t.ClassName, RefCall, false)
}

// exprRefs adds the references of the expression e.
func (c *checker) exprRefs(rs *refSet, e parse.Expr, contract bool) {
	if e == nil {
		return
	}
	callee := map[parse.Expr]bool{}
	w := astWalker{exprPred: func(x parse.Expr) bool {
		c.exprRef(rs, x, contract, callee)
		return false
	}}
	w.walkExpr(e)
}

// exprRef adds what the one expression e names; callee marks the function
// expressions of calls already seen (a callee is a call, not a value).
func (c *checker) exprRef(rs *refSet, e parse.Expr, contract bool, callee map[parse.Expr]bool) {
	switch x := e.(type) {
	case *parse.BinaryExpr:
		for _, g := range c.operatorMembers(x) {
			rs.add(g, RefCall, contract)
		}
	case *parse.CallExpr:
		callee[x.Func] = true
		c.callRefs(rs, x, contract)
	case *parse.IdentExpr, *parse.MemberExpr:
		if callee[x] {
			return
		}
		if sym := constRefSym(c.cr, x); sym != nil {
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok {
				rs.add(cd, RefConst, contract)
			}
		}
		if sym := c.namedFunction(x); sym != nil {
			for _, g := range symbolDecls(sym) {
				rs.add(g, RefValue, contract)
			}
		}
	}
}

// callRefs adds the functions the call x can run: its callee, every
// overload of its name when the checker left the choice open, and the
// members of the types it binds.
func (c *checker) callRefs(rs *refSet, x *parse.CallExpr, contract bool) {
	if c.isFunctionValueCall(x) {
		return
	}
	callee := func(g *parse.FunctionDecl) {
		if rs.provided(g) {
			rs.addNamed(g.Name.Name+"("+c.receiverHead(x), RefCall, contract)
			return
		}
		rs.add(g, RefCall, contract)
	}
	if g := c.refCallee(x); g != nil {
		callee(g)
	} else if sym := c.callTargetSym(x); sym != nil && sym.Kind == SymFunction {
		decls := symbolDecls(sym)
		for _, g := range decls {
			callee(g)
		}
		if len(decls) == 0 {
			rs.addNamed(sym.Name+"("+c.receiverHead(x), RefCall, contract)
		}
	}
	for _, g := range c.instantiatedMembers(x) {
		rs.add(g, RefCall, contract)
	}
}

// refCallee is the function a call names: the overload the checker chose
// (free or method form), else the one function of the name.
func (c *checker) refCallee(call *parse.CallExpr) *parse.FunctionDecl {
	for _, m := range []map[*parse.CallExpr]*Symbol{c.cr.Overload, c.cr.MethodOverload, c.cr.CoreMethodOverload} {
		if sym := m[call]; sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
				return fd
			}
		}
	}
	return c.siteCallee(call)
}

// symbolDecls are the function declarations of a symbol and of the other
// functions sharing its name.
func symbolDecls(sym *Symbol) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
		out = append(out, fd)
	}
	for _, o := range sym.Overloads {
		if fd, ok := o.Decl.(*parse.FunctionDecl); ok {
			out = append(out, fd)
		}
	}
	return out
}
