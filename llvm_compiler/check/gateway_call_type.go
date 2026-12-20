package check

import "bravac/parse"

// gatewayCallResult types a gateway-qualified call `Gw.f(args)` by the
// declared result type of the gateway function it names: an `is external`
// binding (whose signature the resolver attaches to cr.Symbols[fn], finding
// #421) or a bodied gateway function. The MemberExpr callee itself types
// BadType (the gateway symbol carries no fields), so the call was untyped
// and the conversion rules skipped it: `Price'try(MathGw.c_sqrt(x))`, a
// raw Hardware.Float64 into a delta type, was not rejected
// (R-02-FLOAT-DELTA-CONV-2) and crashed the lowerer. Returns nil when the
// callee is not a gateway function with a single result, or the name is
// overloaded without a unique arity match.
func (c *checker) gatewayCallResult(x *parse.CallExpr) *TypeInfo {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	objId, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := c.cr.Refs[objId]
	if sym == nil || sym.Kind != SymGateway {
		return nil
	}
	gd, ok := sym.Decl.(*parse.GatewayDecl)
	if !ok {
		return nil
	}
	var found *TypeInfo
	matches := 0
	consider := func(n parse.Node, name string, params int) {
		if name != mem.Member.Name || params != len(x.Args) {
			return
		}
		s := c.cr.Symbols[n]
		if s == nil || s.Type == nil || s.Type.Kind != TkFunc || len(s.Type.Returns) != 1 {
			return
		}
		if rt := s.Type.Returns[0]; rt != nil && rt.Kind != TkBad {
			found = rt
			matches++
		}
	}
	for _, fn := range gd.Funcs {
		if fn != nil {
			consider(fn, fn.Name.Name, len(fn.Params))
		}
	}
	for _, m := range gd.Decls {
		if fd, ok := m.(*parse.FunctionDecl); ok && gatewaySourceFunction(fd) {
			consider(fd, fd.Name.Name, len(fd.Params))
		}
	}
	if matches != 1 {
		return nil
	}
	return found
}
