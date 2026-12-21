package check

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Units of measure, declarations (§2.14; si_units_plan items 2 and 3).
//
// A unit or scale name is a type-category name in the namespace of types
// (R-02-UNIT-1, R-02-SCALE-1): it is collected into its scope as a
// SymUnit, so it is zoned, exported, imported and qualified as a type is,
// and a second declaration of the name is a duplicate. This file checks:
//
//   - a definition or offset that depends on the unit or scale being
//     declared, directly or through other units, scales or named numbers;
//   - a name in a definition that is not a unit, a named number or a named
//     quantity (not static), or that names a scale (a point);
//   - a `unit` or `scale` clause on a subtype or on a declaration that is
//     not an integer range, `delta` or `digits` type, and a clause naming
//     something that is not a unit (or, for `scale`, a scale);
//
// and evaluates each declaration with the unit algebra (check/unit.go),
// exactly, once per declaration (unitSlot): a definition that is not
// positive, a named quantity in it that holds a point, and a scale whose
// unit or offset does not match the scale it is placed against are found
// there. Each is E_UNIT_DECL (R-02-UNIT-2, R-02-UNIT-4, R-02-SCALE-1,
// R-02-SCALE-2). A type's measure clause gives its TypeInfo its Unit or
// Scale (setTypeMeasure), which the checking of expressions reads
// (unit_expr.go). A unit name used as an expression (R-02-UNIT-5) is
// erased before the type checker sees it (unit_erase.go), and so is a
// conversion `x to U` (R-02-UNIT-9, unit_convert.go); a scale name in its
// two forms, `n * S` and `p / S` (R-02-SCALE-2), likewise, and `p to S`
// (R-02-SCALE-4) with the conversions.

// isUnitSym reports whether sym names a unit (not a scale).
func isUnitSym(sym *Symbol) bool {
	if sym == nil || sym.Kind != SymUnit {
		return false
	}
	_, ok := sym.Decl.(*parse.UnitDecl)
	return ok
}

// isScaleSym reports whether sym names a scale.
func isScaleSym(sym *Symbol) bool {
	if sym == nil || sym.Kind != SymUnit {
		return false
	}
	_, ok := sym.Decl.(*parse.ScaleDecl)
	return ok
}

// namedNumberDecl is the declaration of a named number (or named
// quantity, R-02-NAMEDNUM-6) sym names: a module constant with no type
// mark; nil for anything else.
func namedNumberDecl(sym *Symbol) *parse.ConstDecl {
	if sym == nil || sym.Kind != SymConstant {
		return nil
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok || cd.Typ != nil || cd.Init == nil {
		return nil
	}
	return cd
}

// namedNumberInit is the initialiser of the named number or named
// quantity sym names, as written: unit erasure (unit_erase.go) leaves the
// declaration's Init without its unit operands, and keeps the written form
// on the symbol for the unit evaluator. nil when sym is not a named number.
func namedNumberInit(sym *Symbol) parse.Expr {
	cd := namedNumberDecl(sym)
	if cd == nil {
		return nil
	}
	if sym.unitInit != nil {
		return sym.unitInit
	}
	return cd.Init
}

// lookupUnitPath resolves a possibly qualified name (`Si.Metre`) from
// scope, through package members.
func lookupUnitPath(scope *Scope, path []parse.Ident) *Symbol {
	if scope == nil || len(path) == 0 {
		return nil
	}
	sym := scope.Lookup(path[0].Name)
	for i := 1; i < len(path) && sym != nil; i++ {
		if sym.Members == nil {
			return nil
		}
		next := sym.Members.Symbols[path[i].Name]
		if len(next) == 0 {
			return nil
		}
		sym = next[0]
	}
	return sym
}

func unitPathText(path []parse.Ident) string {
	parts := make([]string, len(path))
	for i, id := range path {
		parts[i] = id.Name
	}
	return strings.Join(parts, ".")
}

func unitPathSpan(path []parse.Ident) parse.Span {
	return parse.Span{Start: path[0].Span.Start, End: path[len(path)-1].Span.End}
}

// checkUnitDecl checks a unit declaration (R-02-UNIT-1, R-02-UNIT-2) and
// evaluates its meaning (R-02-UNIT-3).
func (r *resolver) checkUnitDecl(d *parse.UnitDecl) {
	n0 := len(r.diags)
	if d.Def != nil {
		r.checkUnitDefNames(d.Def, fmt.Sprintf("the definition of %s", d.Name.Name))
	}
	r.checkUnitCycle(d, d.Name)
	r.reportUnitSlot(d, n0)
}

// reportUnitSlot evaluates the unit or scale d declares and reports why
// it has no meaning, unless the names or the cycle check already said so
// (n0: the diagnostics before them).
func (r *resolver) reportUnitSlot(d parse.Node, n0 int) {
	sym := r.cr.Symbols[d]
	if sym == nil || sym.unit == nil {
		return
	}
	evalUnitSlot(sym)
	if e := sym.unit.err; e != nil && !e.silent && len(r.diags) == n0 {
		r.errorf(e.span, "E_UNIT_DECL", "%s", e.msg)
	}
}

// checkScaleDecl checks a scale declaration (R-02-SCALE-1).
func (r *resolver) checkScaleDecl(d *parse.ScaleDecl) {
	n0 := len(r.diags)
	if d.Unit != nil {
		r.checkUnitExprNames(d.Unit, false, fmt.Sprintf("the unit of scale %s", d.Name.Name))
	}
	if d.From != nil {
		sym := lookupUnitPath(r.scope, d.From)
		switch {
		case sym == nil:
			r.errorf(unitPathSpan(d.From), "E_UNRESOLVED_IDENTIFIER",
				"unresolved identifier %q", unitPathText(d.From))
		case !isScaleSym(sym):
			r.errorf(unitPathSpan(d.From), "E_UNIT_DECL",
				"`from %s`: %s is not a scale; a scale's zero is placed relative to another scale's (R-02-SCALE-1)",
				unitPathText(d.From), unitPathText(d.From))
		}
	}
	if d.Offset != nil {
		r.checkUnitDefNames(d.Offset, fmt.Sprintf("the offset of scale %s", d.Name.Name))
	}
	if d.Modulo != nil {
		// the period's names (R-02-MOD-1, finding #2897): an undefined name or a scale there
		// left the scale with no `modulo` clause and no diagnostic, a circle silently straight
		r.checkUnitDefNames(d.Modulo, fmt.Sprintf("the period of scale %s", d.Name.Name))
	}
	r.checkUnitCycle(d, d.Name)
	r.reportUnitSlot(d, n0)
}

// checkUnitDefNames checks every name of a definition or offset
// (R-02-UNIT-2): each is a unit, a named number or a named quantity.
func (r *resolver) checkUnitDefNames(u *parse.UnitExpr, what string) {
	if u == nil {
		return
	}
	switch u.Op {
	case parse.UnitName:
		if len(u.Name) == 0 {
			return // a syntax error, already reported
		}
		name := unitPathText(u.Name)
		sym := lookupUnitPath(r.scope, u.Name)
		if sym != nil && len(u.Name) == 1 {
			r.checkNameAmbiguous(name, u.Span) // R-12-COLL-2
		}
		switch {
		case sym == nil:
			r.errorf(u.Span, "E_UNRESOLVED_IDENTIFIER", "unresolved identifier %q in %s", name, what)
		case isUnitSym(sym), namedNumberDecl(sym) != nil:
		case isScaleSym(sym):
			r.errorf(u.Span, "E_UNIT_DECL",
				"%s names the scale %s: a reading on a scale is a point, and a unit is defined by amounts only (R-02-UNIT-2, R-02-SCALE-2)",
				what, name)
		default:
			r.errorf(u.Span, "E_UNIT_DECL",
				"%s is not static: %s is not a unit, a named number or a named quantity (R-02-UNIT-2)", what, name)
		}
	case parse.UnitMul, parse.UnitDiv:
		r.checkUnitDefNames(u.Left, what)
		r.checkUnitDefNames(u.Right, what)
	case parse.UnitPow, parse.UnitNeg:
		r.checkUnitDefNames(u.Left, what)
	}
}

// checkUnitExprNames checks every name of a unit expression
// (R-02-UNIT-4): each is a unit or, where typeParams is set, a type
// parameter (R-11-TYPEPARAM-5).
func (r *resolver) checkUnitExprNames(u *parse.UnitExpr, typeParams bool, what string) {
	if u == nil {
		return
	}
	switch u.Op {
	case parse.UnitName:
		if len(u.Name) == 0 {
			return
		}
		name := unitPathText(u.Name)
		sym := lookupUnitPath(r.scope, u.Name)
		if sym != nil && len(u.Name) == 1 && sym.Kind != SymTypeParam {
			r.checkNameAmbiguous(name, u.Span) // R-12-COLL-2
		}
		switch {
		case isUnitSym(sym):
		case typeParams && len(u.Name) == 1 && (sym != nil && sym.Kind == SymTypeParam || isTypeParamName(name)):
		case sym == nil:
			r.errorf(u.Span, "E_UNRESOLVED_IDENTIFIER", "unresolved identifier %q in %s", name, what)
		case isScaleSym(sym):
			r.errorf(u.Span, "E_UNIT_DECL",
				"%s names the scale %s: a unit expression names units; a type of points ends with `scale %s` (R-02-UNIT-4, R-02-SCALE-2)",
				what, name, name)
		default:
			r.errorf(u.Span, "E_UNIT_DECL", "%s: %s is not a unit (R-02-UNIT-4)", what, name)
		}
	case parse.UnitMul, parse.UnitDiv:
		r.checkUnitExprNames(u.Left, typeParams, what)
		r.checkUnitExprNames(u.Right, typeParams, what)
	case parse.UnitPow, parse.UnitNeg:
		r.checkUnitExprNames(u.Left, typeParams, what)
	}
}

// isTypeParamName: a type parameter is a single capital letter
// (R-01-IDENT_CASE-13).
func isTypeParamName(name string) bool {
	return len(name) == 1 && name[0] >= 'A' && name[0] <= 'Z'
}

// unitDeps are the units, scales and named numbers the declaration n
// refers to, each with the scope its own names resolve in.
func (r *resolver) unitDeps(n parse.Node, scope *Scope) []*Symbol {
	var out []*Symbol
	add := func(sym *Symbol) {
		if sym == nil {
			return
		}
		if sym.Kind == SymUnit || namedNumberDecl(sym) != nil {
			out = append(out, sym)
		}
	}
	var names func(u *parse.UnitExpr)
	names = func(u *parse.UnitExpr) {
		if u == nil {
			return
		}
		if u.Op == parse.UnitName {
			add(lookupUnitPath(scope, u.Name))
		}
		names(u.Left)
		names(u.Right)
	}
	switch d := n.(type) {
	case *parse.UnitDecl:
		names(d.Def)
	case *parse.ScaleDecl:
		names(d.Unit)
		if d.From != nil {
			add(lookupUnitPath(scope, d.From))
		}
		names(d.Offset)
	case *parse.ConstDecl:
		parse.Walk(d.Init, func(m parse.Node) {
			switch x := m.(type) {
			case *parse.IdentExpr:
				add(scope.Lookup(x.Name.Name))
			case *parse.MemberExpr:
				if id, ok := x.Object.(*parse.IdentExpr); ok {
					add(lookupUnitPath(scope, []parse.Ident{id.Name, x.Member}))
				}
			case *parse.UnitExpr:
				if x.Op == parse.UnitName {
					add(lookupUnitPath(scope, x.Name))
				}
			}
		})
	}
	return out
}

// checkUnitCycle reports a unit or scale whose definition, offset or
// `from` clause depends on itself (R-02-UNIT-2, R-02-SCALE-1).
func (r *resolver) checkUnitCycle(d parse.Node, name parse.Ident) {
	seen := map[parse.Node]bool{}
	type item struct {
		sym *Symbol
		via string // the first declaration on the way
	}
	var stack []item
	for _, s := range r.unitDeps(d, r.scope) {
		stack = append(stack, item{s, s.Name})
	}
	for len(stack) > 0 {
		it := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if it.sym.Decl == d {
			if it.via == name.Name {
				r.errorf(name.Span, "E_UNIT_DECL",
					"%s is defined in terms of itself (R-02-UNIT-2, R-02-SCALE-1)", name.Name)
			} else {
				r.errorf(name.Span, "E_UNIT_DECL",
					"%s is defined in terms of itself, through %s (R-02-UNIT-2, R-02-SCALE-1)", name.Name, it.via)
			}
			return
		}
		if seen[it.sym.Decl] {
			continue
		}
		seen[it.sym.Decl] = true
		for _, s := range r.unitDeps(it.sym.Decl, it.sym.Scope) {
			stack = append(stack, item{s, it.via})
		}
	}
}

// checkTypeMeasure checks the `unit` or `scale` clause of a type
// declaration (R-02-UNIT-4, R-02-SCALE-2): on an integer range, `delta`
// or `digits` type only, naming a unit or a scale. ti is the declared
// type as resolved.
func (r *resolver) checkTypeMeasure(d *parse.TypeDecl, ti *TypeInfo) {
	m := d.Measure
	numeric := false
	switch d.Body.(type) {
	case *parse.ExactType, *parse.ApproxType:
		numeric = true
	case *parse.RangeType:
		numeric = ti != nil && (ti.Kind == TkRange || ti.Kind == TkIntegral)
	}
	if !numeric {
		r.errorf(m.Span, "E_UNIT_DECL",
			"%s is not numeric: only an integer range, `delta` or `digits` type is measured in a unit or on a scale (R-02-UNIT-4, R-02-SCALE-2)",
			d.Name.Name)
		return
	}
	n0 := len(r.diags)
	r.checkMeasureNames(m, d.Name.Name)
	if len(r.diags) == n0 && ti != nil && ti != BadType {
		r.setTypeMeasure(ti, m)
		r.checkMeasuredRange(d, ti)
	}
}

// checkMeasuredRange checks the range a measured `delta` or `digits`
// type writes against its measure (R-02-MOD-2): on a modular scale the
// scale supplies the range, and the type's residues, its grid and its
// bounds are settled here; on any other unit or scale the range is
// declared as ever (R-02-DELTA-1, R-02-FLOAT-RANGE), which the parser
// let pass where the declaration ends with `scale S`.
func (r *resolver) checkMeasuredRange(d *parse.TypeDecl, ti *TypeInfo) {
	var low, high parse.Expr
	switch b := d.Body.(type) {
	case *parse.ExactType:
		low, high = b.Low, b.High
	case *parse.ApproxType:
		low, high = b.Low, b.High
	}
	if sc := ti.Scale; sc.Modular() {
		r.checkModularType(d, ti, sc)
		return
	}
	if low != nil || high != nil {
		return
	}
	switch d.Body.(type) {
	case *parse.ExactType:
		r.errorf(parse.NodeSpan(d.Body), "E_RANGE",
			"a `delta` type declares its range, `delta D a..b`; only a type on a modular scale takes its range from the scale (R-02-DELTA-1, R-02-MOD-2)")
	case *parse.ApproxType:
		r.errorf(parse.NodeSpan(d.Body), "E_FLOAT_NO_RANGE",
			"float type requires a range clause (LOW..HIGH); only a type on a modular scale takes its range from the scale (R-02-FLOAT-RANGE, R-02-MOD-2)")
	}
}

// checkMeasureNames checks what a measure clause names.
func (r *resolver) checkMeasureNames(m *parse.Measure, typeName string) {
	if !m.Scale {
		r.checkUnitExprNames(m.Unit, false, fmt.Sprintf("the unit of %s", typeName))
		return
	}
	if m.Unit == nil || len(m.Unit.Name) == 0 {
		return
	}
	sym := lookupUnitPath(r.scope, m.Unit.Name)
	name := unitPathText(m.Unit.Name)
	switch {
	case isScaleSym(sym):
	case sym == nil:
		r.errorf(m.Unit.Span, "E_UNRESOLVED_IDENTIFIER", "unresolved identifier %q", name)
	case isUnitSym(sym):
		r.errorf(m.Unit.Span, "E_UNIT_DECL",
			"%s is a unit, not a scale: a type of amounts ends with `unit %s` (R-02-SCALE-2)", name, name)
	default:
		r.errorf(m.Unit.Span, "E_UNIT_DECL", "%s is not a scale (R-02-SCALE-2)", name)
	}
}

// checkSubtypeMeasure rejects a `unit` or `scale` clause on a subtype,
// which has its base's (R-02-UNIT-4, R-02-SCALE-2).
func (r *resolver) checkSubtypeMeasure(d *parse.SubtypeDecl) {
	word := "unit"
	if d.Measure.Scale {
		word = "scale"
	}
	r.errorf(d.Measure.Span, "E_UNIT_DECL",
		"%s is a subtype: it has the %s of its base, and states none of its own (R-02-UNIT-4, R-02-SCALE-2)",
		d.Name.Name, word)
}

// unitIsNotAType reports a unit or scale named where a type is expected
// (R-02-UNIT-4: a unit expression is not a type).
func (r *resolver) unitIsNotAType(sym *Symbol, span parse.Span) {
	what, clause := "unit", "unit"
	if isScaleSym(sym) {
		what, clause = "scale", "scale"
	}
	r.errorf(span, "E_TYPE",
		"%s is a %s, not a type: declare a numeric type that ends with `%s %s` and use its name (R-02-UNIT-4)",
		sym.Name, what, clause, sym.Name)
}

// ---------------------------------------------------------------------
// Evaluation (si_units_plan item 3)
// ---------------------------------------------------------------------

// unitSlot is the evaluated meaning of one unit or scale declaration,
// shared by every copy of its symbol (an importing package's included):
// a declaration is evaluated once, in its own package's scope.
type unitSlot struct {
	// pkg qualifies the declaration's identity (UnitKey).
	pkg string
	// state: 0 not evaluated, 1 being evaluated (a cycle reads it as no
	// meaning), 2 done.
	state uint8
	unit  *Unit  // a unit's meaning; nil when it has none
	scale *Scale // a scale's meaning; nil when it has none
	// err says why the declaration has no meaning; nil when it has one,
	// silent when another check reports the cause (an unresolved or
	// non-static name, a cycle, a dependency without a meaning).
	err *unitErr
}

// unitErr is why a definition, offset or unit expression has no value.
type unitErr struct {
	span   parse.Span
	msg    string
	silent bool
}

var unitErrSilent = &unitErr{silent: true}

// newUnitSlot gives the unit or scale symbol of d its slot.
func (r *resolver) newUnitSlot(d parse.Node) {
	if sym := r.cr.Symbols[d]; sym != nil && sym.Kind == SymUnit {
		sym.unit = &unitSlot{pkg: r.unitPkg}
	}
}

// unitPackageName is the dotted name of pkg as its package declaration
// states it, or the program's name for a program unit.
func unitPackageName(pkg *parse.Package) string {
	if pkg == nil {
		return ""
	}
	if !pkg.IsProgramUnit {
		for _, f := range pkg.Files {
			for _, d := range f.Decls {
				if pd, ok := d.(*parse.PackageDecl); ok && len(pd.Name) > 0 {
					return unitPathText(pd.Name)
				}
			}
		}
	}
	return pkg.Name
}

// homeOf is the scope sym was declared in.
func homeOf(sym *Symbol) *Scope {
	if sym.Home != nil {
		return sym.Home
	}
	return sym.Scope
}

// UnitOfSymbol is the meaning of the unit sym names; nil when sym is not
// a unit or its declaration has no meaning.
func UnitOfSymbol(sym *Symbol) *Unit {
	if !isUnitSym(sym) || sym.unit == nil {
		return nil
	}
	evalUnitSlot(sym)
	return sym.unit.unit
}

// ScaleOfSymbol is the meaning of the scale sym names; nil when sym is
// not a scale or its declaration has no meaning.
func ScaleOfSymbol(sym *Symbol) *Scale {
	if !isScaleSym(sym) || sym.unit == nil {
		return nil
	}
	evalUnitSlot(sym)
	return sym.unit.scale
}

// UnitOfType is the unit of ti's values: the unit of its `unit` clause,
// of its scale for a type of points, of its base for a subtype, and the
// unit one for a type declared without the clause (Integral and Byte
// among them) (R-02-UNIT-4).
func UnitOfType(ti *TypeInfo) *Unit {
	if ti == nil || ti.Unit == nil {
		return UnitOne()
	}
	return ti.Unit
}

// symbolText is the symbol `as` gives, or the name (R-02-UNIT-1).
func symbolText(lit *parse.StringLiteral, name string) string {
	if lit == nil {
		return name
	}
	return parse.StringLiteralBody(lit.Text)
}

// evalUnitSlot evaluates the declaration of the unit or scale sym, once.
func evalUnitSlot(sym *Symbol) {
	s := sym.unit
	if s == nil || s.state != 0 {
		return
	}
	s.state = 1
	defer func() { s.state = 2 }()
	scope := homeOf(sym)
	key := UnitKey(s.pkg, sym.Name)
	switch d := sym.Decl.(type) {
	case *parse.UnitDecl:
		symText := symbolText(d.Symbol, d.Name.Name)
		if d.Def == nil {
			s.unit = baseUnit(key, d.Name.Name, symText) // R-02-UNIT-1
			return
		}
		v, err := evalUnitDef(d.Def, scope, false, 0)
		what := "the definition of " + d.Name.Name
		switch {
		case err != nil:
			s.err = err.at(d.Def.Span, what)
		case v.sign < 0:
			s.err = &unitErr{span: d.Def.Span, msg: what + " is negative: a unit is a positive multiple of other units (R-02-UNIT-2)"}
		case v.sign == 0:
			s.err = &unitErr{span: d.Def.Span, msg: what + " is zero: a unit is a positive multiple of other units (R-02-UNIT-2)"}
		default:
			s.unit = declaredUnit(key, d.Name.Name, symText, v.u) // R-02-UNIT-2, -3
		}
	case *parse.ScaleDecl:
		s.scale, s.err = evalScale(d, key, scope)
	}
}

// evalScale is the meaning of the scale declaration d (R-02-SCALE-1).
func evalScale(d *parse.ScaleDecl, key string, scope *Scope) (*Scale, *unitErr) {
	if d.Unit == nil {
		return nil, unitErrSilent
	}
	u, err := evalUnitDef(d.Unit, scope, true, 0)
	if err != nil {
		return nil, err.at(d.Unit.Span, "the unit of scale "+d.Name.Name)
	}
	sc := &Scale{Key: key, Name: d.Name.Name, Symbol: symbolText(d.Symbol, d.Name.Name), Unit: u.u, Root: key}
	if d.Modulo != nil {
		// R-02-MOD-1: the period is a static, exact, positive quantity
		// commensurable with the unit of the scale.
		what := "the period of scale " + d.Name.Name
		q, err := evalUnitDef(d.Modulo, scope, false, 0)
		switch {
		case err != nil:
			return nil, err.at(d.Modulo.Span, what)
		case q.sign <= 0:
			return nil, &unitErr{span: d.Modulo.Span, msg: what + " is not positive: a circle has a positive circumference (R-02-MOD-1)"}
		case !q.u.Commensurable(sc.Unit):
			return nil, &unitErr{span: d.Modulo.Span, msg: fmt.Sprintf(
				"%s is in %s, which is not commensurable with %s, the unit of the scale (R-02-MOD-1)",
				what, q.u.Text(), sc.Unit.Text())}
		}
		sc.Period = offsetOf(q.sign, q.u.Mag)
		sc.Centred = d.Centred
	}
	if d.From == nil {
		return sc, nil // a root: related to no scale declared before it
	}
	other := lookupUnitPath(scope, d.From)
	if !isScaleSym(other) || other.unit == nil {
		return nil, unitErrSilent // reported by checkScaleDecl
	}
	evalUnitSlot(other)
	base := other.unit.scale
	if base == nil {
		return nil, unitErrSilent // the other scale's own declaration says why
	}
	name, otherName := d.Name.Name, unitPathText(d.From)
	if !sc.Unit.Commensurable(base.Unit) {
		// Related scales read one quantity: the affine map between them
		// multiplies by the ratio of their units, which exists only for
		// commensurable units (R-02-SCALE-4).
		return nil, &unitErr{span: d.Unit.Span, msg: fmt.Sprintf(
			"scale %s is in %s and scale %s in %s: a scale is placed relative to a scale of commensurable unit (R-02-SCALE-1)",
			name, sc.Unit.Text(), otherName, base.Unit.Text())}
	}
	// R-02-MOD-1: a `from` clause relates two straight scales or two
	// modular scales of the same period.
	switch {
	case sc.Modular() != base.Modular():
		return nil, &unitErr{span: unitPathSpan(d.From), msg: fmt.Sprintf(
			"scale %s is %s and scale %s is %s: a circle is not related to a line (R-02-MOD-1)",
			name, modularWord(sc), otherName, modularWord(base))}
	case sc.Modular() && !offsetsEqual(sc.Period, base.Period):
		return nil, &unitErr{span: d.Modulo.Span, msg: fmt.Sprintf(
			"scale %s and scale %s are circles of different periods: related modular scales have the same period (R-02-MOD-1)",
			name, otherName)}
	}
	if d.Offset == nil {
		return nil, unitErrSilent // a syntax error
	}
	what := "the offset of scale " + name
	if hasUnitNeg(d.Offset) {
		return nil, &unitErr{span: d.Offset.Span, msg: what + " is negated: a scale below another is written `from " + otherName + " - q` (R-02-SCALE-1)"}
	}
	q, err := evalUnitDef(d.Offset, scope, false, 0)
	if err != nil {
		return nil, err.at(d.Offset.Span, what)
	}
	if !q.u.Commensurable(sc.Unit) {
		return nil, &unitErr{span: d.Offset.Span, msg: fmt.Sprintf(
			"%s is in %s, which is not commensurable with %s, the unit of the scale (R-02-SCALE-1)",
			what, q.u.Text(), sc.Unit.Text())}
	}
	off := offsetOf(q.sign, q.u.Mag) // the offset as an amount in the coherent unit
	if d.Minus {
		off = off.Neg()
	}
	sc.Root = base.Root
	sc.Zero = base.Zero.Add(off)
	return sc, nil
}

func modularWord(s *Scale) string {
	if s.Modular() {
		return "modular"
	}
	return "straight"
}

func hasUnitNeg(u *parse.UnitExpr) bool {
	if u == nil {
		return false
	}
	return u.Op == parse.UnitNeg || hasUnitNeg(u.Left) || hasUnitNeg(u.Right)
}

// at places a non-silent error at span, prefixing what was evaluated.
func (e *unitErr) at(span parse.Span, what string) *unitErr {
	if e == nil || e.silent {
		return e
	}
	return &unitErr{span: span, msg: what + " " + e.msg}
}

// setTypeMeasure gives ti the unit or scale of its declaration's measure
// clause (R-02-UNIT-4, R-02-SCALE-2). A type of points has its scale and
// the scale's unit, the unit of its steps.
func (r *resolver) setTypeMeasure(ti *TypeInfo, m *parse.Measure) {
	if m == nil || m.Unit == nil {
		return
	}
	if m.Scale {
		if sc := ScaleOfSymbol(lookupUnitPath(r.scope, m.Unit.Name)); sc != nil {
			ti.Scale, ti.Unit = sc, sc.Unit
		}
		return
	}
	if v, err := evalUnitDef(m.Unit, r.scope, true, 0); err == nil {
		ti.Unit = v.u
	} else if !err.silent {
		r.errorf(m.Unit.Span, "E_UNIT_DECL", "%s", err.at(m.Unit.Span, "the unit of "+typeNameOfMeasure(r, ti)).msg)
	}
}

func typeNameOfMeasure(r *resolver, ti *TypeInfo) string {
	for d, sym := range r.cr.Symbols {
		if sym != nil && sym.Type == ti {
			if td, ok := d.(*parse.TypeDecl); ok {
				return td.Name.Name
			}
		}
	}
	return "the type"
}

// unitValue is a static quantity: sign·u, the number folded into u's
// magnitude (zero has sign 0 and u's exponents).
type unitValue struct {
	sign int
	u    *Unit
}

// unitValueOf is the plain number q.
func unitValueOf(q *big.Rat) unitValue {
	if q.Sign() == 0 {
		return unitValue{u: UnitOne()}
	}
	return unitValue{sign: q.Sign(), u: UnitOne().Scaled(MagOfRat(new(big.Rat).Abs(q)))}
}

func (a unitValue) mul(b unitValue) unitValue {
	return unitValue{sign: a.sign * b.sign, u: a.u.Mul(b.u)}
}

// pow is a to the rational power e; err when it has no real value.
func (a unitValue) pow(e *big.Rat) (unitValue, *unitErr) {
	out := unitValue{sign: a.sign, u: a.u.Pow(e)}
	switch {
	case a.sign == 0 && e.Sign() < 0:
		return out, &unitErr{msg: "divides by zero"}
	case a.sign < 0 && !e.IsInt() && new(big.Int).Rem(e.Denom(), big.NewInt(2)).Sign() == 0:
		return out, &unitErr{msg: "takes an even root of a negative number, which has no real value: a unit is a positive multiple of other units (R-02-UNIT-2)"}
	case a.sign < 0 && new(big.Int).Rem(e.Num(), big.NewInt(2)).Sign() == 0:
		out.sign = 1
	}
	return out, nil
}

// maxUnitDepth bounds the named numbers followed from one definition (a
// cycle among them is reported where they are declared).
const maxUnitDepth = 64

// evalUnitDef evaluates a unit's definition or a scale's offset
// (R-02-UNIT-2) or, with expr set, a unit expression (R-02-UNIT-4): a
// unit expression names units only, and its spelling is the names it
// writes. The arithmetic is exact at every step.
func evalUnitDef(e *parse.UnitExpr, scope *Scope, expr bool, depth int) (unitValue, *unitErr) {
	if e == nil || depth > maxUnitDepth {
		return unitValue{}, unitErrSilent
	}
	switch e.Op {
	case parse.UnitName:
		sym := lookupUnitPath(scope, e.Name)
		switch {
		case isUnitSym(sym):
			if u := UnitOfSymbol(sym); u != nil {
				return unitValue{sign: 1, u: u}, nil
			}
			return unitValue{}, unitErrSilent // its own declaration says why
		case !expr && namedNumberDecl(sym) != nil:
			return evalUnitStatic(namedNumberInit(sym), homeOf(sym), depth+1)
		}
		return unitValue{}, unitErrSilent // reported by the names check
	case parse.UnitNumber:
		q, ok := unitLiteralRat(e.Text, e.Real)
		if !ok {
			return unitValue{}, unitErrSilent
		}
		return unitValueOf(q), nil
	case parse.UnitPi:
		return unitValue{sign: 1, u: UnitOne().Scaled(MagPi())}, nil
	case parse.UnitMul, parse.UnitDiv:
		a, err := evalUnitDef(e.Left, scope, expr, depth)
		if err != nil {
			return a, err
		}
		b, err := evalUnitDef(e.Right, scope, expr, depth)
		if err != nil {
			return b, err
		}
		if e.Op == parse.UnitMul {
			return a.mul(b), nil
		}
		inv, err := b.pow(big.NewRat(-1, 1))
		if err != nil {
			return inv, err
		}
		return a.mul(inv), nil
	case parse.UnitPow:
		a, err := evalUnitDef(e.Left, scope, expr, depth)
		if err != nil || e.Den == 0 {
			return a, err
		}
		return a.pow(big.NewRat(e.Num, e.Den))
	case parse.UnitNeg:
		a, err := evalUnitDef(e.Left, scope, expr, depth)
		a.sign = -a.sign
		return a, err
	}
	return unitValue{}, unitErrSilent
}

// unitLiteralRat is a literal's exact value.
func unitLiteralRat(text string, real bool) (*big.Rat, bool) {
	if !real {
		if n, ok := parseBigIntLiteral(text); ok {
			return new(big.Rat).SetInt(n), true
		}
	}
	return new(big.Rat).SetString(strings.ReplaceAll(text, "_", ""))
}

// evalUnitStatic evaluates the initialiser of a named number or a named
// quantity (R-02-NAMEDNUM-6) in the scope it was declared in: numeric
// literals, named numbers and quantities, unit names (the quantity one of
// the unit, R-02-UNIT-5), `+`, `-`, `*`, `/` and `**` with a static
// exponent, all exact. A named quantity's initialiser is read as written
// (namedNumberInit), its unit operands included.
func evalUnitStatic(e parse.Expr, scope *Scope, depth int) (unitValue, *unitErr) {
	if e == nil || depth > maxUnitDepth {
		return unitValue{}, unitErrSilent
	}
	notStatic := func(what string) (unitValue, *unitErr) {
		return unitValue{}, &unitErr{msg: "is not static: " + what + " is not a literal, a unit, a named number or a named quantity (R-02-UNIT-2)"}
	}
	named := func(sym *Symbol, name string) (unitValue, *unitErr) {
		switch {
		case sym == nil:
			return unitValue{}, unitErrSilent // unresolved: reported where it is written
		case isUnitSym(sym):
			if u := UnitOfSymbol(sym); u != nil {
				return unitValue{sign: 1, u: u}, nil
			}
			return unitValue{}, unitErrSilent
		case isScaleSym(sym):
			return unitValue{}, &unitErr{msg: "contains a point: " + name + " is a scale, and a unit is defined by amounts only (R-02-UNIT-2, R-02-SCALE-2)"}
		case namedNumberDecl(sym) != nil:
			return evalUnitStatic(namedNumberInit(sym), homeOf(sym), depth+1)
		}
		return notStatic(name)
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		q, ok := unitLiteralRat(x.Text, false)
		if !ok {
			return unitValue{}, unitErrSilent
		}
		return unitValueOf(q), nil
	case *parse.RealLiteral:
		q, ok := unitLiteralRat(x.Text, true)
		if !ok {
			return unitValue{}, unitErrSilent
		}
		return unitValueOf(q), nil
	case *parse.IdentExpr:
		return named(scope.Lookup(x.Name.Name), x.Name.Name)
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			path := []parse.Ident{id.Name, x.Member}
			return named(lookupUnitPath(scope, path), unitPathText(path))
		}
		return notStatic("a member")
	case *parse.UnaryExpr:
		a, err := evalUnitStatic(x.X, scope, depth)
		if err != nil {
			return a, err
		}
		switch x.Op {
		case scan.MINUS:
			a.sign = -a.sign
			return a, nil
		case scan.PLUS:
			return a, nil
		}
		return notStatic("an operator")
	case *parse.BinaryExpr:
		a, err := evalUnitStatic(x.Left, scope, depth)
		if err != nil {
			return a, err
		}
		b, err := evalUnitStatic(x.Right, scope, depth)
		if err != nil {
			return b, err
		}
		switch x.Op {
		case scan.STAR:
			return a.mul(b), nil
		case scan.SLASH:
			inv, err := b.pow(big.NewRat(-1, 1))
			if err != nil {
				return inv, err
			}
			return a.mul(inv), nil
		case scan.STARSTAR:
			exp, ok := unitValueRat(b)
			if !ok {
				return unitValue{}, &unitErr{msg: "is not static: an exponent is a plain rational number (R-02-UNIT-2)"}
			}
			return a.pow(exp)
		case scan.PLUS, scan.MINUS:
			if x.Op == scan.MINUS {
				b.sign = -b.sign
			}
			return unitValueSum(a, b)
		}
		return notStatic("an operator")
	}
	return notStatic("an expression")
}

// unitValueRat is v as a plain rational number.
func unitValueRat(v unitValue) (*big.Rat, bool) {
	if v.sign == 0 {
		return new(big.Rat), len(v.u.orOne().Dims) == 0
	}
	if len(v.u.orOne().Dims) != 0 {
		return nil, false
	}
	q, ok := v.u.orOne().Mag.Rat()
	if !ok {
		return nil, false
	}
	if v.sign < 0 {
		q.Neg(q)
	}
	return q, true
}

// unitValueSum is a + b: one dimension, and magnitudes whose ratio is
// rational, so the sum is exact.
func unitValueSum(a, b unitValue) (unitValue, *unitErr) {
	if !a.u.Commensurable(b.u) {
		return unitValue{}, &unitErr{msg: "adds " + a.u.Text() + " and " + b.u.Text() + ", which measure different things (R-02-UNIT-6)"}
	}
	if a.sign == 0 {
		return b, nil
	}
	if b.sign == 0 {
		return a, nil
	}
	r, ok := b.u.orOne().Mag.Div(a.u.orOne().Mag).Rat()
	if !ok {
		return unitValue{}, &unitErr{msg: "adds amounts whose ratio is irrational, which has no exact sum (R-02-UNIT-2)"}
	}
	c := new(big.Rat).Mul(r, big.NewRat(int64(b.sign), 1))
	c.Add(c, big.NewRat(int64(a.sign), 1))
	if c.Sign() == 0 {
		return unitValue{u: a.u}, nil
	}
	return unitValue{sign: c.Sign(), u: a.u.Scaled(MagOfRat(new(big.Rat).Abs(c)))}, nil
}
