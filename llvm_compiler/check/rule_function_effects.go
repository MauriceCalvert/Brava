package check

import (
	"fmt"

	"bravac/parse"
)

// fnBinding is a value bound to a slot of function type, recorded by
// checkBinding (a declaration's initialiser, an assignment, a return
// value) for checkFunctionEffects, which runs once purity and panic sets
// are known.
type fnBinding struct {
	value parse.Expr
	to    *TypeInfo
	what  string
}

// recordFnBinding notes a binding whose slot type is a function type or
// a collection of them (R-11-FNTYPE-2 checks it after the analyses).
func (c *checker) recordFnBinding(e parse.Expr, to *TypeInfo, what string) {
	if e == nil || to == nil {
		return
	}
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	switch to.Kind {
	case TkFunc:
	case TkContract:
		if !IsIterableContract(c.cr, to) {
			return
		}
	case TkSequence, TkSet:
		if to.Elem == nil || to.Elem.Kind != TkFunc {
			return
		}
	default:
		return
	}
	c.fnBindings = append(c.fnBindings, fnBinding{value: e, to: to, what: what})
}

// checkFunctionEffects enforces R-11-FNTYPE-2 (E_FUNCTION_EFFECTS):
// naming a function where a function type is expected — an argument, an
// initialiser, a field or element, a return value, a registration —
// creates a value of that type, and the function's inferred purity and
// panic set must fit it: an impure function only where the type says
// `impure`, every catchable panic it may raise listed or covered by
// `panics any`. A value of one function type fits another when its
// effects do (pure fits `impure`, a smaller set a larger, every set
// `panics any`). Runs after computePurity and computePanic.
func (c *checker) checkFunctionEffects() {
	if c.inRuntimeUnit() {
		c.recordFieldAddresses()
		return
	}
	for _, b := range c.fnBindings {
		c.checkFnValue(b.value, b.to, b.what)
	}
	parse.Walk(c.file, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		c.checkCallFnArgs(call)
		c.ruleGrammarRuleEffects(call) // R-17-GRAMMAR-2 (#2089)
	})
}

// checkCallFnArgs checks each argument of call bound to a function-typed
// parameter (or group field, or element of a List/Set construction).
func (c *checker) checkCallFnArgs(call *parse.CallExpr) {
	if vt := c.valueCallType(call); vt != nil {
		for i, a := range call.Args {
			if i < len(vt.Params) {
				c.checkFnValue(a.Value, vt.Params[i], fmt.Sprintf("argument %d", i+1))
			}
		}
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	if sym == nil {
		return
	}
	switch sym.Kind {
	case SymFunction:
		fd, _ := sym.Decl.(*parse.FunctionDecl)
		for i, pt := range callParamTypes(call, sym) {
			what := fmt.Sprintf("argument %d of %q", i+1, parse.CtorDisplayName(sym.Name))
			if fd != nil {
				if a := call.Args[i]; a.Name.Name != "" {
					what = fmt.Sprintf("argument %s of %q", a.Name.Name, parse.CtorDisplayName(sym.Name))
				} else if i < len(fd.Params) {
					what = fmt.Sprintf("argument %s of %q", fd.Params[i].Name.Name, parse.CtorDisplayName(sym.Name))
				}
			}
			c.iterSlotAdvances = fd == nil || fd.Body == nil || c.cr.Symbols[fd] == nil
			c.checkFnValue(call.Args[i].Value, pt, what)
			c.iterSlotAdvances = false
			if _, own := c.cr.Symbols[fd]; own && fd != nil && fd.Body != nil && (RangeValueElem(c.cr, call.Args[i].Value) != nil || IsIterableContract(c.cr, unwrapRef(pt)) || c.iterableObject(call.Args[i].Value) || c.textToOpenList(call.Args[i].Value, pt)) {
				// a range value or an Iterable object bound to a List or
				// Set parameter of the unit's own function, or a Map or
				// String bound to an `Iterable(T)` one: the parameter
				// collects its elements (R-09-IDX-8, finding #1232), as a
				// declaration's slot does
				c.noteCollectBind(call.Args[i].Value, pt)
			}
		}
	case SymType:
		ti := sym.Type
		if ti == nil {
			return
		}
		switch ti.Kind {
		case TkGroup, TkClass:
			for i, a := range call.Args {
				if a.From {
					continue
				}
				var ft *TypeInfo
				if a.Name.Name != "" {
					for _, f := range ti.Fields {
						if f.Name == a.Name.Name {
							ft = f.Type
						}
					}
				} else if i < len(ti.Fields) {
					ft = ti.Fields[i].Type
				}
				name := a.Name.Name
				if name == "" && i < len(ti.Fields) {
					name = ti.Fields[i].Name
				}
				c.checkFnValue(a.Value, ft, fmt.Sprintf("field %s of %s", name, sym.Name))
			}
		}
	}
}

// checkFnValue checks one value e bound to a slot of type to.
func (c *checker) checkFnValue(e parse.Expr, to *TypeInfo, what string) {
	if e == nil || to == nil {
		return
	}
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	if _, iter := c.iterableSlot(to); iter {
		// an Iterable(T) slot: the lazy effects of the value fit the
		// effects its type states (R-06-ITER-EFFECT-1, finding #1294)
		c.checkIterableValue(e, to, what)
		return
	}
	if to.Kind == TkSequence || to.Kind == TkSet {
		// A List / Set construction: each element is bound to the
		// element type.
		call, ok := e.(*parse.CallExpr)
		if !ok || to.Elem == nil || to.Elem.Kind != TkFunc {
			return
		}
		if sym := c.callTargetSym(call); sym == nil || sym.Kind != SymType {
			return
		}
		for _, a := range call.Args {
			c.checkFnValue(a.Value, to.Elem, "element of "+what)
		}
		return
	}
	if to.Kind != TkFunc {
		return
	}
	var v valueEffects
	desc := ""
	if sym := c.namedFunction(e); sym != nil {
		v = c.effectsOfFunction(sym)
		desc = fmt.Sprintf("function %q", parse.CtorDisplayName(sym.Name))
	} else if ti := c.cr.TypeOf[e]; ti != nil && ti.Kind == TkFunc {
		v = effectsOfType(c.cr, ti)
		desc = "a function value whose type"
		if m := c.funcTypeMisfit(v, to); m != "" {
			c.errorf(parse.NodeSpan(e), "E_FUNCTION_EFFECTS",
				"%s states effects that do not fit %s (%s): %s (R-11-FNTYPE-2)",
				desc, what, c.funcTypeText(to), m)
		}
		return
	} else {
		return
	}
	if m := c.funcTypeMisfit(v, to); m != "" {
		c.errorf(parse.NodeSpan(e), "E_FUNCTION_EFFECTS",
			"%s does not fit %s (%s): %s (R-11-FNTYPE-2)",
			desc, what, c.funcTypeText(to), m)
	}
}

// funcTypeText renders a function type for a diagnostic.
func (c *checker) funcTypeText(ti *TypeInfo) string {
	s := "function("
	for i, p := range ti.Params {
		if i > 0 {
			s += ", "
		}
		s += c.typeName(p)
	}
	s += ")"
	if len(ti.Returns) > 0 {
		s += " return " + c.typeName(ti.Returns[0])
	}
	if ti.FnImpure {
		s += " impure"
	}
	switch {
	case ti.FnPanicsAny:
		s += " panics any"
	case len(ti.FnPanics) > 0:
		s += " panics "
		for i, n := range ti.FnPanics {
			if i > 0 {
				s += " | "
			}
			s += n
		}
	}
	return s
}

// iterableObject: e is an object of a class implementing Iterable (an
// argument a List or Set parameter collects, noteCollectBind).
func (c *checker) iterableObject(e parse.Expr) bool {
	t := c.cr.TypeOf[e]
	return t != nil && t.Kind == TkClass && c.classTypeListsContract(t, "Iterable")
}

// textToOpenList: e is a String given to a generic `List(T)` parameter,
// which collects its code points (the instance binds T to CodePoint); a
// String given to a `List(CodePoint)` one is TextCodePoints' conversion.
func (c *checker) textToOpenList(e parse.Expr, pt *TypeInfo) bool {
	t, p := c.cr.TypeOf[e], unwrapRef(pt)
	if t == nil || !IsText(t) || p == nil || p.Kind != TkSequence || IsBounded(p) {
		return false
	}
	el := p.Elem
	if el == nil && len(p.Params) == 1 {
		el = p.Params[0]
	}
	return el != nil && el.Kind == TkTypeParam
}

// recordFieldAddresses notes, in a compiler-private unit, each argument
// that gives a runtime record's field where the callee takes an `@Byte`
// (an atomic intrinsic, a platform function): the argument is the field's
// address, which exists only inside that call (R-16-INTR-17,
// CheckResult.RecordFieldAddress). Every call is visited, an external
// function's among them.
func (c *checker) recordFieldAddresses() {
	parse.Walk(c.file, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		sym := c.cr.Overload[call]
		if sym == nil {
			sym = c.cr.MethodOverload[call]
		}
		if sym == nil {
			sym = c.callTargetSym(call)
		}
		if m, ok := call.Func.(*parse.MemberExpr); ok && sym == nil {
			// a nested package's or gateway's function (`Kernel32.f(...)`)
			if id, ok := m.Object.(*parse.IdentExpr); ok {
				if ps := c.cr.Refs[id]; ps != nil && (ps.Kind == SymPackage || ps.Kind == SymGateway) && ps.Members != nil {
					if syms := ps.Members.Symbols[m.Member.Name]; len(syms) == 1 {
						sym = syms[0]
					}
				}
			}
		}
		if sym == nil || sym.Kind != SymFunction {
			return
		}
		params := callParamTypes(call, sym)
		if params == nil && sym.Type != nil && sym.Type.Kind == TkFunc {
			// an external function (`Kernel32.f`, a parse.ExternalFunction):
			// its parameters by position
			params = make([]*TypeInfo, len(call.Args))
			for i := range call.Args {
				if i < len(sym.Type.Params) && call.Args[i].Name.Name == "" {
					params[i] = sym.Type.Params[i]
				}
			}
		}
		for i, pt := range params {
			if pt == nil || pt.Kind != TkRef || pt.Elem == nil || pt.Elem.Kind != TkByte {
				continue
			}
			m, ok := call.Args[i].Value.(*parse.MemberExpr)
			if !ok || !c.recordFieldIsWord(m) {
				continue
			}
			if c.cr.RecordFieldAddress == nil {
				c.cr.RecordFieldAddress = map[parse.Expr]*TypeInfo{}
			}
			c.cr.RecordFieldAddress[m] = pt
		}
	})
}

// recordFieldIsWord: m is a field of a runtime record reached through its
// raw address whose declared type is a word (neither an address, `@...`,
// which is passed as the address it holds, nor a record held inline): the
// field whose place a call taking an `@Byte` is given (R-16-INTR-17).
func (c *checker) recordFieldIsWord(m *parse.MemberExpr) bool {
	if !c.rawRecordPlace(m.Object) {
		return false
	}
	rec := c.cr.TypeOf[m.Object]
	if rec != nil && rec.Kind == TkRef {
		rec = rec.Elem
	}
	if rec == nil || rec.Kind != TkGroup {
		return false
	}
	for _, f := range rec.Fields {
		if f.Name == m.Member.Name {
			return f.Type != nil && f.Type.Kind != TkRef && f.Type.Kind != TkGroup
		}
	}
	return false
}
