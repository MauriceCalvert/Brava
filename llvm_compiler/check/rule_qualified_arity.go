package check

import "bravac/parse"

// checkQualifiedCallArity is the arity half of checkCallArity for a
// package-qualified call `Pkg.f(args)` (finding #467; R-11-NODEFAULT-1,
// every call supplies every parameter). The bare form was checked; the
// qualified form was not, so `Math.sqrt(x, y)` compiled against the
// one-parameter sqrt and the lowerer dropped the extra argument. Only
// the count is checked here; overload selection for qualified calls is
// left to the lowerer, as before.
func (c *checker) checkQualifiedCallArity(call *parse.CallExpr, mem *parse.MemberExpr) {
	if c.checkQueryMethodArity(call, mem) {
		return
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		c.checkMethodCallArity(call, mem)
		return
	}
	pkg := c.cr.Refs[obj]
	if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
		if pkg == nil || pkg.Kind != SymType {
			c.checkMethodCallArity(call, mem)
		}
		return
	}
	name := obj.Name.Name + "." + mem.Member.Name
	if variadicStdlibCalls[name] {
		return
	}
	cands := pkg.Members.Symbols[mem.Member.Name]
	if len(cands) == 0 {
		return
	}
	nargs := len(call.Args)
	var fns []*Symbol
	for _, s := range cands {
		if s == nil || s.Kind != SymFunction {
			continue
		}
		fns = append(fns, s)
		fns = append(fns, s.Overloads...)
	}
	if len(fns) == 0 {
		return
	}
	fns = dedupByDecl(fns)
	lo0, hi0 := -1, -1
	var fit []*Symbol
	for _, s := range fns {
		lo, hi := functionArity(s)
		if hi < 0 {
			return // unknown signature: auto-fit, as for a bare call
		}
		if nargs >= lo && nargs <= hi {
			fit = append(fit, s)
			continue
		}
		if lo0 < 0 {
			lo0, hi0 = lo, hi
		}
	}
	if len(fit) > 0 {
		// R-02-CONV-1 (finding #458): some overload must accept the
		// argument types.
		fit = filterNamesFit(call, fit)
		// A qualified call names its overload set as a bare call does:
		// record the one candidate the arity and argument types leave,
		// so typing and lowering use that overload, not the set's first
		// member (`Parse.split(s, p, limit)` lowered as the two-argument
		// split, ignoring limit, and typed its result's elements as
		// integers).
		ok := c.filterArgCompatible(call, name, fit)
		if len(ok) > 1 {
			// a candidate whose placeholder contract an argument does not
			// satisfy is no candidate (R-07-PARAM-3): `Math.abs(x)` of a
			// digits value is not the `T: Discrete` form (#1030)
			var held []*Symbol
			for _, s := range ok {
				if c.placeholderContractsHold(call, s) {
					held = append(held, s)
				}
			}
			ok = held
		}
		ok = c.filterParamContract(call, ok) // (FX14: among generic forms)
		if len(ok) == 1 {
			c.cr.Overload[call] = ok[0]
			normaliseCallArgs(call, ok[0]) // R-11-NAMED-1 (finding #498)
			c.markGlyphArgs(call, ok[0])
			c.checkArgInjections(call, ok[0])
		}
		return
	}
	if len(fns) > 1 {
		c.errorf(parse.NodeSpan(call), "E3001",
			"call to %q: no overload takes %d argument(s)", name, nargs)
		return
	}
	if lo0 == hi0 {
		c.errorf(parse.NodeSpan(call), "E3001",
			"call to %q: expected %d argument(s), got %d", name, lo0, nargs)
		return
	}
	c.errorf(parse.NodeSpan(call), "E3001",
		"call to %q: expected %d..%d argument(s), got %d", name, lo0, hi0, nargs)
}

// variadicStdlibCalls are the stdlib functions the spec declares with a
// variable argument list, which the stdlib's placeholder declarations
// cannot spell: Task.start / Task.detach take `parent, f, args...` and
// the optional `panic_to =` (§13.2, §17 Task). Their calls are
// compiler-dispatched.
var variadicStdlibCalls = map[string]bool{
	"Task.start":  true,
	"Task.detach": true,
	"Concurrent.start":  true,
	"Concurrent.detach": true,
}

// queryProjectionOps are the Query members (§17.2) that take the
// sequence and exactly one further argument — a projection, predicate,
// key or count. Their method form `xs.sum(it)` is compiler-dispatched
// (lower/query.go), so no declaration checks its arity.
var queryProjectionOps = map[string]bool{
	"sum": true, "average": true, "min_by": true, "max_by": true,
	"where": true, "select": true, "flat_map": true,
	"order_by": true, "order_by_descending": true, "then_by": true,
	"any": true, "all": true, "take": true,
	// element-bound steps (§9.6.2): their argument is an expression of
	// the element, not the function value Query's signature names
	"group_by": true, "to_collection": true, "take_while": true, "skip_while": true, "distinct_by": true,
}

// checkQueryMethodArity checks the method form of a Query member on a
// collection receiver: `ws.sum()` names no projection, and the Query
// signature `sum(s: List(T), field: function(T) return N)` requires one
// (finding #787: the call passed the checker and failed in lowering as
// an unknown function). It reports whether it diagnosed the call.
func (c *checker) checkQueryMethodArity(call *parse.CallExpr, mem *parse.MemberExpr) bool {
	if !queryProjectionOps[mem.Member.Name] || len(call.Args) == 1 || mem.Member.Name == "to_collection" && len(call.Args) == 2 {
		return false
	}
	if obj, ok := mem.Object.(*parse.IdentExpr); ok {
		if s := c.cr.Refs[obj]; s != nil && (s.Kind == SymPackage || s.Kind == SymType) {
			return false
		}
	}
	recv := c.cr.TypeOf[mem.Object]
	if recv == nil {
		return false
	}
	switch recv.Kind {
	case TkSequence, TkSet, TkCollection:
	default:
		return false
	}
	c.errorf(parse.NodeSpan(call), "E3001",
		"call to %q: expected 1 argument after the receiver, got %d (R-11-NODEFAULT-1)",
		mem.Member.Name, len(call.Args))
	return true
}

// checkMethodCallArity checks the method form `v.f(args)` of a call to
// a user function, which is `f(v, args)` (docs/spec/chain.md): it
// supplies exactly one argument per parameter, the receiver included
// (R-11-ARITY-1, finding #824). `b.ticket_at(xs, 2)` against
// `ticket_at(order, i)` passed the checker and lowered with three
// arguments for two parameters. The check applies only when every
// visible function named f is a user declaration with a known
// signature: prelude names, compiler-dispatched collection methods and
// function-valued fields keep their own dispatch.
func (c *checker) checkMethodCallArity(call *parse.CallExpr, mem *parse.MemberExpr) {
	if c.scope == nil || c.isPreludeFunction(mem.Member.Name) || queryProjectionOps[mem.Member.Name] {
		return
	}
	recv := c.cr.TypeOf[mem.Object]
	if recv == nil || recv.Kind == TkBad {
		return
	}
	for _, f := range recv.Fields {
		if f.Name == mem.Member.Name {
			return // a function-valued field
		}
	}
	nargs := len(call.Args) + 1
	visible := dedupByDecl(c.scope.LookupAll(mem.Member.Name))
	core := false
	for _, s := range visible {
		if s == nil {
			continue
		}
		if s.Kind != SymFunction {
			return
		}
		fd, ok := s.Decl.(*parse.FunctionDecl)
		if !ok || fd == nil {
			return
		}
		if _, user := c.cr.Symbols[fd]; !user {
			core = true
		}
	}
	if core {
		c.checkCoreMethodCall(call, mem, visible)
		return
	}
	var fns []*Symbol
	for _, s := range visible {
		if s == nil {
			continue
		}
		lo, hi := functionArity(s)
		if hi < 0 || (nargs >= lo && nargs <= hi) {
			return
		}
		fns = append(fns, s)
	}
	if len(fns) == 0 {
		return
	}
	if len(fns) > 1 {
		c.errorf(parse.NodeSpan(call), "E3001",
			"call to %q: no overload takes %d argument(s), the receiver included (R-11-ARITY-1)",
			mem.Member.Name, nargs)
		return
	}
	lo, hi := functionArity(fns[0])
	if lo == hi {
		c.errorf(parse.NodeSpan(call), "E3001",
			"call to %q: expected %d argument(s), the receiver included, got %d (R-11-ARITY-1)",
			mem.Member.Name, lo, nargs)
		return
	}
	c.errorf(parse.NodeSpan(call), "E3001",
		"call to %q: expected %d..%d argument(s), the receiver included, got %d (R-11-ARITY-1)",
		mem.Member.Name, lo, hi, nargs)
}

// placeholderContractsHold: no positional argument of call breaks the
// contract of the placeholder typing its parameter in cand (an undecided
// one holds: the generic rules judge it).
func (c *checker) placeholderContractsHold(call *parse.CallExpr, cand *Symbol) bool {
	fd, ok := cand.Decl.(*parse.FunctionDecl)
	if !ok {
		return true
	}
	contracts := placeholderContracts(fd)
	for i, a := range call.Args {
		if a.Name.Name != "" || i >= len(fd.Params) || isLiteralArg(a.Value) {
			continue
		}
		ph := directPlaceholder(fd.Params[i].Typ)
		if ph == "" {
			continue
		}
		if holds, decided := c.contractHolds(c.cr.TypeOf[a.Value], contracts[ph]); decided && !holds {
			return false
		}
	}
	return true
}

// mathScalarAbsMinMax is the type of `Math.abs(x)`, `Math.min(a, b)` or
// `Math.max(a, b)` over one digits type: that type (R-17-MATH-1, §17.4
// `abs(x: T: Numeric) return T`: each result keeps its argument's
// precision and range). The call is the digits form the checker
// recorded (`abs(x: Real64)`, exact for these three), its binary64
// result the argument type's value (#1030). Nil for any other call.
func (c *checker) mathScalarAbsMinMax(call *parse.CallExpr) *TypeInfo {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Math" {
		return nil
	}
	if pkg := c.cr.Refs[obj]; pkg == nil || pkg.Kind != SymPackage {
		return nil
	}
	name := mem.Member.Name
	if name != "abs" && name != "min" && name != "max" {
		return nil
	}
	ov := c.cr.Overload[call]
	if ov == nil || ov.Type == nil || len(ov.Type.Returns) != 1 || ov.Type.Returns[0].Kind != TkReal {
		return nil
	}
	t := scalarAbsMinMaxType(c.cr, name, call)
	if t == nil || t.Kind != TkReal {
		return nil
	}
	if c.cr.ExprTypes == nil {
		c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.ExprTypes[call] = t
	return t
}

// checkCoreMethodCall checks the method form `v.f(args)` of a call to a
// declared Core function (finding #1160): it is the call `f(v, args)`
// (docs/spec/chain.md), so it supplies one argument per parameter, the
// receiver included (R-11-ARITY-1), and names the overload the bare
// call would: the one whose parameters accept the receiver and the
// arguments (R-02-CONV-1), scored as checkCallArity scores a bare call.
// `xs.single_or(d)` and `xs.last_or(a, b)` used to pass the checker and
// fail in lowering, and `xs.first_or(d)` beside `first_or(s, predicate)`
// was left to the lowerer's first overload of the arity. The pick is
// recorded in cr.CoreMethodOverload.
func (c *checker) checkCoreMethodCall(call *parse.CallExpr, mem *parse.MemberExpr, visible []*Symbol) {
	name := mem.Member.Name
	full := &parse.CallExpr{
		Span: call.Span,
		Func: &parse.IdentExpr{Span: mem.Span, Name: mem.Member},
		Args: append([]parse.Argument{{Span: parse.NodeSpan(mem.Object), Value: mem.Object}}, call.Args...),
	}
	nargs := len(full.Args)
	var fns, fit []*Symbol
	for _, s := range visible {
		if s == nil {
			continue
		}
		fns = append(fns, s)
		lo, hi := functionArity(s)
		if hi < 0 {
			return // unknown signature: auto-fit, as for a bare call
		}
		if nargs >= lo && nargs <= hi {
			fit = append(fit, s)
		}
	}
	if len(fns) == 0 {
		return
	}
	if len(fit) == 0 {
		if len(fns) > 1 {
			c.errorf(parse.NodeSpan(call), "E3001",
				"call to %q: no overload takes %d argument(s), the receiver included (R-11-ARITY-1)",
				name, nargs)
			return
		}
		lo, hi := functionArity(fns[0])
		if lo == hi {
			c.errorf(parse.NodeSpan(call), "E3001",
				"call to %q: expected %d argument(s), the receiver included, got %d (R-11-ARITY-1)",
				name, lo, nargs)
			return
		}
		c.errorf(parse.NodeSpan(call), "E3001",
			"call to %q: expected %d..%d argument(s), the receiver included, got %d (R-11-ARITY-1)",
			name, lo, hi, nargs)
		return
	}
	fit = filterNamesFit(full, fit)
	if len(fit) == 0 {
		return
	}
	fit = c.filterArgCompatible(full, name, fit)
	if len(fit) == 0 {
		return
	}
	var best *Symbol
	bestScore := -1
	for _, cand := range fit {
		if cand.Type == nil || cand.Type.Kind != TkFunc {
			continue
		}
		score := 0
		for i, pt := range callParamTypes(full, cand) {
			score += methodArgScore(c, c.cr.TypeOf[full.Args[i].Value], pt)
		}
		if score > bestScore {
			best, bestScore = cand, score
		}
	}
	if best == nil {
		return
	}
	c.cr.CoreMethodOverload[call] = best
	if fd, ok := best.Decl.(*parse.FunctionDecl); ok {
		NormaliseArgs(call, fd, 1) // R-11-NAMED-1
	}
}
