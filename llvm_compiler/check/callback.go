package check

import (
	"strings"

	"bravac/parse"
)

// resolveCallbackDecl gives a callback declaration (§16.4) its type: a
// channel of the value the compiler-generated bridge delivers. A push
// callback (no result, R-16-CB-2) and a request-response callback
// (R-16-CB-5) deliver their parameters to the Brava receiver (the element
// is the first; a callback with several delivers them all, received by
// destructuring, R-16-CB-2); a pull callback (a result and no
// parameters, R-16-CB-3) carries its result from Brava to C. The type is the parameter / result type of the
// callback value `cb: on_input` that an `is external` binding takes.
func (r *resolver) resolveCallbackDecl(cb *parse.CallbackDecl, scope *Scope) {
	sym := r.cr.Symbols[cb]
	if sym == nil {
		return
	}
	saved := r.scope
	r.scope = scope
	defer func() { r.scope = saved }()
	var params []*TypeInfo
	for _, p := range cb.Params {
		params = append(params, r.resolveTypeExpr(p.Typ))
	}
	var rets []*TypeInfo
	for _, rt := range cb.Returns {
		rets = append(rets, r.resolveTypeExpr(rt))
	}
	elem := BadType
	switch {
	case cb.Kind == parse.CallbackPull && len(rets) > 0:
		elem = rets[0]
	case len(params) > 0:
		elem = params[0]
	}
	var result *TypeInfo
	if len(rets) > 0 {
		result = rets[0]
	}
	sym.Type = &TypeInfo{Kind: TkChannel, Elem: elem, Callback: cb, CallbackParams: params, CallbackResult: result}
}

// checkCallbackDelivery enforces the shapes of callback traffic (E_TYPE):
//
//   - R-16-CB-2: a callback with several parameters delivers them all, as
//     a multiple-value result. `receive(cb)` on it is the right-hand side
//     of a destructuring with one target per parameter
//     (`a: T, b: U = receive(cb)`); `try_receive` and a select branch,
//     which bind one value, do not apply to it.
//   - R-16-CB-17: `send` / `try_send` take a pull callback.
//   - R-16-CB-6: `respond(cb, value)` takes a request-response callback
//     and a value of its declared result type.
func (c *checker) checkCallbackDelivery() {
	visitFn := func(fd *parse.FunctionDecl) {
		if fd == nil || fd.Body == nil {
			return
		}
		destructured := map[*parse.CallExpr]bool{}
		w := astWalker{
			stmtPred: func(s parse.Stmt) bool {
				d, ok := s.(*parse.DestructureStmt)
				if !ok {
					return false
				}
				call, ok := d.RHS.(*parse.CallExpr)
				if !ok || calleeName(call.Func) != "receive" || len(call.Args) != 1 {
					return false
				}
				ti := c.cr.TypeOf[call.Args[0].Value]
				if ti == nil || ti.Callback == nil {
					return false
				}
				destructured[call] = true
				if n := callbackDelivered(ti); n != len(d.Names) {
					c.errorf(d.Span, "E_TYPE",
						"receive on callback %q delivers %d value(s); destructure it into exactly %d target(s), one per parameter (R-16-CB-2)",
						ti.Callback.Name.Name, n, n)
				}
				return false
			},
			exprPred: func(e parse.Expr) bool {
				call, ok := e.(*parse.CallExpr)
				if !ok || len(call.Args) == 0 {
					return false
				}
				name := calleeName(call.Func)
				ti := c.cr.TypeOf[call.Args[0].Value]
				switch name {
				case "receive", "try_receive":
					if ti == nil || ti.Callback == nil || callbackDelivered(ti) < 2 || destructured[call] {
						return false
					}
					c.errorf(call.Span, "E_TYPE",
						"%s on callback %q, which delivers its %d parameters together: receive them by destructuring, `%s = receive(...)` (R-16-CB-2)",
						name, ti.Callback.Name.Name, callbackDelivered(ti), callbackTargets(ti))
				case "send", "try_send":
					if _, builtin := call.Func.(*parse.IdentExpr); !builtin {
						return false
					}
					if ti == nil || ti.Callback == nil || ti.Callback.Kind == parse.CallbackPull {
						return false
					}
					c.errorf(parse.NodeSpan(call.Args[0].Value), "E_TYPE",
						"%s on callback %q: brava sends to pull callbacks only (`callback name() return T`); a push or request-response callback is received from, and a request is answered with respond (R-16-CB-16)",
						name, ti.Callback.Name.Name)
				case "respond":
					if _, builtin := call.Func.(*parse.IdentExpr); !builtin {
						return false
					}
					if ti == nil || ti.Callback == nil || ti.Callback.Kind != parse.CallbackRequestResponse {
						c.errorf(parse.NodeSpan(call.Args[0].Value), "E_TYPE",
							"respond takes a request-response callback (one with parameters and a result) as its first argument (R-16-CB-6)")
						return false
					}
					if len(call.Args) != 2 {
						c.errorf(call.Span, "E_TYPE",
							"respond takes the callback and one reply value: `respond(cb, value)` (R-16-CB-6)")
						return false
					}
					c.checkBinding(call.Args[1].Value, ti.CallbackResult, "respond's reply")
				}
				return false
			},
		}
		w.walkBlock(fd.Body)
	}
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.GatewayDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.FunctionDecl:
			visitFn(d)
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

// callbackDelivered is the number of values a receive on the callback
// yields: its parameters (push, request-response), else its one result.
func callbackDelivered(ti *TypeInfo) int {
	if ti.Callback.Kind == parse.CallbackPull || len(ti.CallbackParams) == 0 {
		return 1
	}
	return len(ti.CallbackParams)
}

// callbackTargets spells the destructuring targets of a callback's
// parameters for a diagnostic.
func callbackTargets(ti *TypeInfo) string {
	var parts []string
	for _, p := range ti.Callback.Params {
		parts = append(parts, p.Name.Name+": T")
	}
	return strings.Join(parts, ", ")
}
