package check

import "bravac/parse"

// ruleDefaultScope enforces R-06-DEFAULT-2 / §6.2: a contract
// default body may only call functions declared inside the same
// contract. A call to a free function (or any name outside the
// contract's own function set) is rejected.
func (c *checker) ruleDefaultScope(d *parse.ContractDecl) {
	if d == nil {
		return
	}
	allowed := contractCalleeSet(d)
	for _, fn := range d.Funcs {
		if fn.Body == nil {
			continue
		}
		c.walkDefaultBody(fn, allowed)
	}
}

// contractCalleeSet returns the set of function names that a default
// body inside contract d may legally call: every other function
// declared directly in d.
func contractCalleeSet(d *parse.ContractDecl) map[string]bool {
	out := make(map[string]bool, len(d.Funcs))
	for _, fn := range d.Funcs {
		out[fn.Name.Name] = true
	}
	return out
}

// walkDefaultBody recurses into the body block emitting E_TYPE for
// any call whose callee is a bare identifier not in `allowed`.
func (c *checker) walkDefaultBody(fn *parse.FunctionDecl, allowed map[string]bool) {
	w := &astWalker{exprPred: func(e parse.Expr) bool {
		call, ok := e.(*parse.CallExpr)
		if !ok {
			return false
		}
		id, ok := call.Func.(*parse.IdentExpr)
		if !ok {
			return false
		}
		name := id.Name.Name
		if allowed[name] || isUniverseName(name) {
			return false
		}
		c.errorf(call.Span, "E_TYPE",
			"contract default body may only call other functions in the same contract; %q is external",
			name)
		return false
	}}
	w.walkBlock(fn.Body)
}

// isUniverseName reports whether name is a built-in that any code
// may call. Operator-like names ("==", "<>", "<") and the standard
// numeric / collection primitives are allowed.
func isUniverseName(name string) bool {
	switch name {
	case "==", "<>", "<", ">", "<=", ">=",
		"+", "-", "*", "/", "**",
		"count", "length", "size", "first", "last":
		return true
	}
	return false
}
