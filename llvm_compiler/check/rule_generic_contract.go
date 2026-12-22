package check

import (
	"bravac/parse"
	"bravac/scan"
)

// Generic-function placeholders (finding #439, ruling R50).
//
// R-07-PARAM-3 (E_CONTRACT_MISSING): at a call, the type a placeholder
// stands for — the type of the arguments it types, inferred from the
// arguments only (R9) — must satisfy the placeholder's contract.
// `add("x", "y")` against `a: T: Numeric` is rejected; compiling it
// would give an instance that segfaults.
//
// R-07-PARAM-5 (E_TYPE): arguments typed by one placeholder must have one
// type (`atan2(y, x)` with y: Length, x: Pixel is rejected).
//
// R-11-TYPEPARAM-4 (E_TYPE): the body is checked against the contract,
// not against any one type: arithmetic on a placeholder needs a numeric
// contract (Numeric / Approximate / Exact), `<` needs Comparable.

// placeholderContracts maps each placeholder a function's parameters
// introduce to its contract name ("" when unconstrained).
func placeholderContracts(fd *parse.FunctionDecl) map[string]string {
	out := map[string]string{}
	for _, p := range fd.Params {
		collectPlaceholders(p.Typ, out)
	}
	return out
}

func collectPlaceholders(te parse.TypeExpr, out map[string]string) {
	switch t := te.(type) {
	case *parse.ConstrainedType:
		name := ""
		if nt, ok := t.Constraint.(*parse.NamedType); ok && len(nt.Name) > 0 {
			name = nt.Name[len(nt.Name)-1].Name
		}
		if prev, seen := out[t.Name.Name]; !seen || prev == "" {
			out[t.Name.Name] = name
		}
	case *parse.NamedType:
		if len(t.Name) == 1 && isPlaceholderName(t.Name[0].Name) {
			if _, seen := out[t.Name[0].Name]; !seen {
				out[t.Name[0].Name] = ""
			}
		}
	case *parse.ParamType:
		for _, a := range t.Args {
			collectPlaceholders(a, out)
		}
	case *parse.RefType:
		collectPlaceholders(t.Elem, out)
	}
}

// isPlaceholderName: a single capital letter names a type parameter and
// nothing else (R-01-IDENT_CASE-13).
func isPlaceholderName(s string) bool {
	return len(s) == 1 && s[0] >= 'A' && s[0] <= 'Z'
}

// directPlaceholder returns the placeholder that types a whole parameter
// (`x: T` or `x: T: C`), else "".
func directPlaceholder(te parse.TypeExpr) string {
	switch t := te.(type) {
	case *parse.ConstrainedType:
		return t.Name.Name
	case *parse.NamedType:
		if len(t.Name) == 1 && isPlaceholderName(t.Name[0].Name) {
			return t.Name[0].Name
		}
	}
	return ""
}

// contractHolds reports whether a concrete argument type satisfies a
// placeholder contract; ok=false when the type is not concrete enough to
// decide (unresolved, itself a placeholder), so no diagnostic is raised.
func (c *checker) contractHolds(ti *TypeInfo, contract string) (holds, ok bool) {
	cr := c.cr
	if ti == nil || ti.Kind == TkBad || ti.Kind == TkTypeParam || ti.Kind == TkContract {
		return false, false
	}
	switch contract {
	case "":
		return true, true
	case "Numeric":
		if IsRangeValue(ti) {
			return false, true // a range value is no number (R-06-BUILTIN-1)
		}
		switch ti.Kind {
		case TkIntegral, TkCountable, TkRange, TkByte, TkReal, TkDecimal:
			return true, true
		}
		return false, true
	case "Approximate":
		return ti.Kind == TkReal, true
	case "Exact":
		return ti.Kind == TkDecimal, true
	case "Discrete":
		switch ti.Kind {
		case TkIntegral, TkCountable, TkRange, TkByte, TkEnum, TkBoolean, TkChar:
			if IsRangeValue(ti) {
				return false, true
			}
			return true, true
		}
		return false, true
	case "Modular":
		return isModularType(ti), true // R-02-MOD-8
	case "Cyclic":
		return isCyclicType(ti), true // R-02-MOD-8
	case "Equatable", "Comparable", "Formattable":
		if contract == "Comparable" && IsRangeValue(ti) {
			return false, true // a range value has no order (R-06-BUILTIN-1)
		}
		return typeDeclaresContract(cr, ti, contract), true
	}
	// A user contract decides only when it is a declared contract; any
	// other built-in contract name is left to its own checks.
	if c.scope != nil {
		if sym := c.scope.Lookup(contract); sym != nil && sym.Kind == SymContract {
			if _, user := sym.Decl.(*parse.ContractDecl); user {
				return typeDeclaresContract(cr, ti, contract), true
			}
		}
	}
	return false, false
}

// isLiteralArg: a literal has no type of its own (it is typed by
// context), so it neither fixes a placeholder nor is checked against it.
func isLiteralArg(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		return isLiteralArg(x.X)
	}
	return false
}

func (c *checker) calleeDecl(call *parse.CallExpr) *parse.FunctionDecl {
	if ov := c.cr.Overload[call]; ov != nil {
		if fd, ok := ov.Decl.(*parse.FunctionDecl); ok {
			return fd
		}
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		// `Pkg.f(...)` of a package's one function of that name
		// (`Discrete.image(x)`, FX14).
		if obj, ok := m.Object.(*parse.IdentExpr); ok {
			if ps := c.cr.Refs[obj]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
				if syms := ps.Members.Symbols[m.Member.Name]; len(syms) == 1 && syms[0].Kind == SymFunction {
					fd, _ := syms[0].Decl.(*parse.FunctionDecl)
					return fd
				}
			}
		}
		return nil
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymFunction || len(sym.Overloads) > 0 {
		return nil
	}
	fd, _ := sym.Decl.(*parse.FunctionDecl)
	return fd
}

// ruleGenericCallContract checks a call to a generic function.
func (c *checker) ruleGenericCallContract(call *parse.CallExpr) {
	fd := c.calleeDecl(call)
	if fd == nil {
		return
	}
	contracts := placeholderContracts(fd)
	if fd.Body == nil {
		// A bodyless (compiler-provided) signature keeps its own dispatch,
		// but the built-in numeric contracts it names are checked like any
		// other (Discrete.image of a delta value, FX14; R-07-PARAM-3).
		for ph, ct := range contracts {
			if !numericContracts[ct] && ct != "Cyclic" && ct != "Modular" { // R-02-MOD-8: `advance` of a bodyless declaration
				delete(contracts, ph)
			}
		}
	}
	if len(contracts) == 0 {
		return
	}
	bound := map[string]*TypeInfo{}
	fixed := map[string]bool{}              // a placeholder some argument has a type for
	firstLiteral := map[string]parse.Expr{} // the first literal argument typed by a placeholder
	for i, a := range call.Args {
		if a.Name.Name != "" || i >= len(fd.Params) {
			continue // named arguments: positional mapping only
		}
		ph := directPlaceholder(fd.Params[i].Typ)
		if ph != "" && isLiteralArg(a.Value) {
			if firstLiteral[ph] == nil {
				firstLiteral[ph] = a.Value
			}
			continue
		}
		if ph == "" {
			continue
		}
		fixed[ph] = true
		ti := c.cr.TypeOf[a.Value]
		holds, ok := c.contractHolds(ti, contracts[ph])
		if !ok {
			continue
		}
		if !holds {
			c.errorf(parse.NodeSpan(a.Value), "E_CONTRACT_MISSING",
				"argument %d of %q has type %s, which does not satisfy contract %s required by placeholder %s (R-07-PARAM-3)",
				i+1, fd.Name.Name, c.typeName(ti), contracts[ph], ph)
			return
		}
		if prev, seen := bound[ph]; seen && c.typeName(prev) != c.typeName(ti) {
			if pu, tu := c.unitOfValueType(prev), c.unitOfValueType(ti); pu.known && tu.known &&
				(!pu.u.Same(tu.u) || !sameScale(pu.point, tu.point) && (pu.point != nil || tu.point != nil)) {
				return // the units differ: the unit diagnostic is the call's (R-02-UNIT-8, design §16.2)
			}
			c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
				"arguments typed by placeholder %s of %q must have one type: %s and %s (R-07-PARAM-5)",
				ph, fd.Name.Name, c.typeName(prev), c.typeName(ti))
			return
		}
		bound[ph] = ti
	}
	// A point written `n * S` is a number of its circle with no type of its own,
	// so a placeholder of the contract Modular or Cyclic that only such points
	// are given for has no type for the instance to count steps on (R-02-MOD-8,
	// finding #2892): the point is bound to a type on its scale first.
	for ph, lit := range firstLiteral {
		if ct := contracts[ph]; (ct == "Modular" || ct == "Cyclic") && !fixed[ph] {
			c.errorf(parse.NodeSpan(lit), "E_CONTRACT_MISSING",
				"every argument typed by placeholder %s of %q is a number literal, which has no type on a circle to satisfy contract %s: bind the point to a type on its scale first (`zero: Sequence = 0 * Serial`), then pass the name (R-02-MOD-8)",
				ph, fd.Name.Name, ct)
			return
		}
	}
}

// ruleGenericBodyOp checks an operator inside a generic function body
// against the contract of a placeholder-typed operand.
func (c *checker) ruleGenericBodyOp(bin *parse.BinaryExpr) {
	if c.currentFn == nil {
		return
	}
	contracts := placeholderContracts(c.currentFn)
	// R-11-SHADOW-2: inside a generic class a letter the class lists
	// denotes the class's parameter, contract included, in every
	// function declared there.
	if cd := c.enclosingClass(c.currentFn); cd != nil {
		for _, tp := range cd.Params {
			name := ""
			if nt, ok := tp.Constraint.(*parse.NamedType); ok && len(nt.Name) > 0 {
				name = nt.Name[len(nt.Name)-1].Name
			}
			if prev, seen := contracts[tp.Name.Name]; seen && prev == "" {
				contracts[tp.Name.Name] = name
			}
		}
	}
	if len(contracts) == 0 {
		return
	}
	ph := c.placeholderOf(bin.Left)
	if ph == "" {
		ph = c.placeholderOf(bin.Right)
	}
	if ph == "" {
		return
	}
	contract, known := contracts[ph]
	if !known {
		return
	}
	var need string
	switch bin.Op {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR:
		switch contract {
		case "Numeric", "Approximate", "Exact":
			return
		}
		need = "a numeric contract (Numeric, Approximate or Exact)"
	case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		switch contract {
		case "Comparable", "Numeric", "Exact", "Approximate", "Discrete":
			return
		case "Modular", "Cyclic":
			c.errorf(bin.Span, "E_MODULAR_ORDER",
				"`%s` orders values of %s, which is %s: no contract a circle satisfies provides an order. \"is b after a?\" is `nearest(a, to = b) > 0`; \"is p between a and b?\" is `within(p, a, to = b)` (R-02-MOD-8)",
				opText(bin.Op), ph, contract)
			return
		}
		need = "Comparable"
	default:
		return
	}
	shown := contract
	if shown == "" {
		shown = "no contract"
	}
	c.errorf(bin.Span, "E_TYPE",
		"operator on placeholder %s needs %s, but %s has %s (R-11-TYPEPARAM-4: a generic body is checked against its contract)",
		ph, need, ph, shown)
}

// placeholderOf returns the placeholder name when e is a parameter of
// the current function typed by a whole placeholder.
func (c *checker) placeholderOf(e parse.Expr) string {
	id, ok := e.(*parse.IdentExpr)
	if !ok || c.currentFn == nil {
		return ""
	}
	for _, p := range c.currentFn.Params {
		if p.Name.Name == id.Name.Name {
			return directPlaceholder(p.Typ)
		}
	}
	return ""
}

// numericContracts: the placeholder contracts contractHolds decides for every
// type (finding #837).
var numericContracts = map[string]bool{"Numeric": true, "Approximate": true, "Exact": true, "Discrete": true}

// filterResultContract keeps the overloads whose placeholder in a function
// parameter's result (`field: function(T) return N: Discrete`) is satisfied
// by the result type of the function the call passes: `Query.sum` is one
// signature per kind of N (R-17-QUERY-32). When no overload is left, the first
// argument that fails a contract is E_CONTRACT_MISSING (R-07-PARAM-3), so
// `average` of an integer projection is rejected (integer `/` is
// E_NEQ_OPERATOR, R-02-ARITH). Only the numeric contracts decide; any other
// result placeholder is left to the generic rules.
func (c *checker) filterResultContract(call *parse.CallExpr, name string, cands []*Symbol) []*Symbol {
	var keep []*Symbol
	var firstFail *parse.Argument
	failContract, failType := "", ""
	for _, cand := range cands {
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok {
			keep = append(keep, cand)
			continue
		}
		fits := true
		for i := range call.Args {
			a := call.Args[i]
			j := i
			if a.Name.Name != "" {
				j = -1
				for k := range fd.Params {
					if fd.Params[k].Name.Name == a.Name.Name {
						j = k
					}
				}
			}
			if j < 0 || j >= len(fd.Params) {
				continue
			}
			ft, ok := fd.Params[j].Typ.(*parse.FuncType)
			if !ok || len(ft.Returns) != 1 {
				continue
			}
			ct, ok := ft.Returns[0].(*parse.ConstrainedType)
			if !ok {
				continue
			}
			nt, ok := ct.Constraint.(*parse.NamedType)
			if !ok || len(nt.Name) == 0 || !numericContracts[nt.Name[len(nt.Name)-1].Name] {
				continue
			}
			at := c.cr.TypeOf[a.Value]
			if at == nil || at.Kind != TkFunc || len(at.Returns) != 1 {
				continue
			}
			contract := nt.Name[len(nt.Name)-1].Name
			if holds, decided := c.contractHolds(at.Returns[0], contract); decided && !holds {
				fits = false
				if firstFail == nil {
					firstFail, failContract, failType = &call.Args[i], contract, c.typeName(at.Returns[0])
				}
				break
			}
		}
		if fits {
			keep = append(keep, cand)
		}
	}
	if len(keep) == 0 && firstFail != nil {
		c.errorf(parse.NodeSpan(firstFail.Value), "E_CONTRACT_MISSING",
			"the function passed to %q returns %s, which does not satisfy contract %s required by its result placeholder (R-07-PARAM-3)",
			name, failType, failContract)
		return nil
	}
	return keep
}

// ruleScalarBuiltinContract checks the universe `abs(x)`, `min(a, b)` and
// `max(a, b)` over a scalar the way Math's own signatures do (§17.4,
// R-07-PARAM-3): `abs` takes a Numeric value, `min` / `max` two values
// of a Comparable type. A Boolean, an enumeration not declared
// Comparable, a range value or an optional has no such operation
// (E_CONTRACT_MISSING); collections and positions take their own forms
// and are not judged here (FX14).
func (c *checker) ruleScalarBuiltinContract(call *parse.CallExpr) {
	var name string
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if sym := c.cr.Refs[f]; sym == nil || sym.Decl != nil {
			return // a declared function: its own signature decides
		}
		name = f.Name.Name
	case *parse.MemberExpr:
		// `Math.abs` / `min` / `max`: Core's forms take Discrete, Exact
		// and approximate arguments; the spec's contracts (§17.4: abs
		// Numeric, min / max Comparable) are held here.
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Math" {
			return
		}
		if ps := c.cr.Refs[obj]; ps == nil || ps.Kind != SymPackage {
			return
		}
		name = f.Member.Name
	default:
		return
	}
	want := ""
	switch {
	case name == "abs" && len(call.Args) == 1:
		want = "Numeric"
	case (name == "min" || name == "max") && len(call.Args) == 2:
		want = "Comparable"
	default:
		return
	}
	for i, a := range call.Args {
		ti := c.cr.TypeOf[a.Value]
		if ti == nil {
			continue
		}
		scalar := false
		switch ti.Kind {
		case TkBoolean, TkEnum, TkChar, TkRef:
			scalar = true
		case TkRange:
			scalar = IsRangeValue(ti)
		}
		if !scalar {
			continue
		}
		holds, known := c.contractHolds(ti, want)
		if ti.Kind == TkRef || IsRangeValue(ti) || ti.Kind == TkBoolean {
			holds, known = false, true
		}
		if ti.Kind == TkEnum && want == "Comparable" {
			holds, known = ti.EnumComparable, true
		}
		if ti.Kind == TkChar && want == "Comparable" {
			holds, known = true, true
		}
		if known && !holds {
			if ti.Kind == TkEnum && ti.EnumCyclic && want == "Comparable" {
				c.errorf(parse.NodeSpan(a.Value), "E_MODULAR_ORDER",
					"`%s` orders the members of %s, a cyclic enumeration, which has no order: \"is b after a?\" is `nearest(a, to = b) > 0` (R-02-CYCLIC-1)",
					name, c.typeName(ti))
				return
			}
			c.errorf(parse.NodeSpan(a.Value), "E_CONTRACT_MISSING",
				"argument %d of %q has type %s, which is not %s (§17.4, R-07-PARAM-3)", i+1, name, c.typeName(ti), want)
			return
		}
	}
}

// ruleImageDiscrete checks `image(v)` / `Discrete.image(v)`, the
// compiler-provided image of a discrete value (§17.6: `image(v: T:
// Discrete)`): an argument that is no integer, enumeration, CodePoint or
// Boolean — a delta, a digits value, a range value, a String — is
// E_CONTRACT_MISSING (R-07-PARAM-3; FX14: it printed the value's default
// format). Its signature comes from the package interface, whose
// placeholder contracts the generic call rule cannot read.
func (c *checker) ruleImageDiscrete(call *parse.CallExpr) {
	if len(call.Args) != 1 {
		return
	}
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name != "image" {
			return
		}
		if sym := c.cr.Refs[f]; sym != nil && sym.Decl != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Body != nil {
				return // a bodied function of its own (not the compiler's image)
			}
		}
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || f.Member.Name != "image" {
			return
		}
		if ps := c.cr.Refs[obj]; ps == nil || ps.Kind != SymPackage || obj.Name.Name != "Discrete" {
			return
		}
	default:
		return
	}
	ti := c.cr.TypeOf[call.Args[0].Value]
	if holds, known := c.contractHolds(ti, "Discrete"); known && !holds {
		c.errorf(parse.NodeSpan(call.Args[0].Value), "E_CONTRACT_MISSING",
			"image takes a discrete value (an integer, an enumeration, a CodePoint, a Boolean); %s is not Discrete: format it with f\"{x}\" or to_string (§17.6, R-07-PARAM-3)",
			c.typeName(ti))
	}
}

// filterParamContract keeps the overloads whose built-in numeric placeholder
// contracts (Numeric, Approximate, Exact, Discrete) hold for the arguments
// bound to them (R-07-PARAM-3): `abs(x: T: Discrete)` and `abs(x: T: Exact)`
// both fit a placeholder by kind alone, and the tie left a Word64's
// `Math.abs` unresolved — untyped and its instance unproven (FX14). When no
// candidate is left the list is returned unchanged, for the call's own
// diagnostic.
func (c *checker) filterParamContract(call *parse.CallExpr, cands []*Symbol) []*Symbol {
	if len(cands) < 2 {
		return cands
	}
	// Only a choice among generic forms is made here: beside a concrete
	// overload (Math's Real64 forms) the existing scoring and the
	// call's own typing decide, as before (an approximate intermediate
	// keeps binding to Real64, R-02-FLOAT-2).
	for _, cand := range cands {
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok || len(placeholderContracts(fd)) == 0 {
			return cands
		}
	}
	var keep []*Symbol
	for _, cand := range cands {
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok {
			keep = append(keep, cand)
			continue
		}
		contracts := placeholderContracts(fd)
		fits := true
		for i, a := range call.Args {
			if a.Name.Name != "" || i >= len(fd.Params) || isLiteralArg(a.Value) {
				continue
			}
			ph := directPlaceholder(fd.Params[i].Typ)
			ct := contracts[ph]
			if ph == "" || !numericContracts[ct] {
				continue
			}
			if holds, known := c.contractHolds(c.cr.TypeOf[a.Value], ct); known && !holds {
				fits = false
				break
			}
		}
		if fits {
			keep = append(keep, cand)
		}
	}
	if len(keep) == 0 {
		return cands
	}
	return keep
}
