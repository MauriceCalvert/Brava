package check

import (
	"math/big"
	"reflect"

	"bravac/parse"
	"bravac/scan"
)

// Units of measure: erasure (si_units_plan item 4; R-02-UNIT-5,
// R-02-UNIT-11).
//
// A unit name used as an expression is a unit operand: the quantity one of
// its unit (R-02-UNIT-5). Multiplying or dividing by it changes what a
// number counts and leaves the number unchanged, so the resolver removes
// every unit operand from the program before the type checker, the prover
// and the lowerer see it, and records the unit it carried on the node that
// takes its place (CheckResult.UnitFactors):
//
//	n * U, U * n   →  n * 1,  its factor multiplied by U
//	n / U          →  n * 1,  its factor divided by U
//	U / n          →  1 / n,  the quotient's factor U
//	U              →  1,      the literal's factor U (a unit operand alone)
//
// where U is a unit name (bare or qualified), or a product, quotient or
// static integer power of unit operands, and `1` is a literal marked
// parse.IntLiteral.UnitOne, which adopts the numeric type of its context,
// real types included, as the quantity one does. This is R-02-UNIT-11's
// program, every unit name replaced by `1`, with a division by one written
// as the product it equals (a division of integers is not defined,
// R-02-ARITH-2): `n * 1` is an intermediate (R-02-ARITH-5, R-02-UNIT-7),
// which binds to any numeric slot of its unit and is proven against it,
// as the spec makes `runway / Metre` and `reading * Metre`. Where n is a
// literal, a named number or already an arithmetic expression the product
// is left out (`2.0 * Metre` → `2.0`): n is an intermediate itself. Every
// rule of the type checker judges this program; the lowerer and the prover
// read `n * 1` as n (ErasedQuantity), so a unit costs no instruction (the
// guard of si_units_plan item 14); the unit checks (unit_expr.go) read the
// factors.
//
// A named quantity's initialiser loses its unit operands like any other
// expression; the written form is kept on its symbol (Symbol.unitInit,
// namedNumberInit) for the unit evaluator, which reads its unit and, in a
// unit's definition, its value (R-02-NAMEDNUM-6).
//
// A unit name where no quantity can stand — a callee, the object of a
// member access or a subscript, an attribute's prefix, an assignment
// target — is E_TYPE.
//
// A scale name S stands in an expression in two forms (R-02-SCALE-2), and
// both leave the number as it is, so both are erased the same way:
//
//	n * S  →  n (or n * 1),  the factor FactorPoint S: the point reading n on S
//	p / S  →  p (or p * 1),  the factor FactorReading S: the reading of p
//
// and after `to` (R-02-SCALE-4, unit_convert.go). A scale name anywhere
// else, `S * n` and `S` alone included, is E_TYPE. A factor of a point
// form is never merged with another: an expression that already carries a
// factor is wrapped in `e * 1` first, so the order of the forms is kept
// for the checks.

// UnitFactorKind is what an erased factor does to the number it carries.
type UnitFactorKind uint8

const (
	// FactorUnit multiplies the unit of the number by Unit (R-02-UNIT-5).
	FactorUnit UnitFactorKind = iota
	// FactorPoint reads the plain number on Scale: a point (`n * S`).
	FactorPoint
	// FactorReading is the reading on Scale of a point (`p / S`), plain.
	FactorReading
)

// UnitFactor is the unit an erased expression was multiplied by, or the
// point form it stood in, and the span of the expression as written.
type UnitFactor struct {
	Kind  UnitFactorKind
	Unit  *Unit
	Scale *Scale // FactorPoint, FactorReading: nil where the scale's declaration failed
	Span  parse.Span
}

// UnitWrittenSpan is the span of the expression e stood for before unit
// erasure (`2.0 * Metre` for the literal `2.0` left in its place), or e's
// own span.
func UnitWrittenSpan(cr *CheckResult, e parse.Expr) parse.Span {
	if cr != nil {
		if f := cr.UnitFactors[e]; f != nil {
			return f.Span
		}
	}
	return parse.NodeSpan(e)
}

// noteUnitRef records x, a unit name used as an expression.
func (r *resolver) noteUnitRef(x parse.Expr, sym *Symbol) {
	if r.unitRefs == nil {
		r.unitRefs = map[parse.Expr]*Symbol{}
	}
	r.unitRefs[x] = sym
}

// noteParamUnit records x when it is `U'unit` (R-02-UNIT-12), U a type
// parameter of the enclosing function that states no unit of its own: the
// unit operand of U, the quantity one in U's symbolic unit [U]
// (R-11-TYPEPARAM-5). Any other `'unit` is left to the attribute check.
func (r *resolver) noteParamUnit(x *parse.AttrExpr) {
	if x.Attr.Name != "unit" {
		return
	}
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym := r.scope.Lookup(id.Name.Name)
	if sym == nil || sym.Kind != SymTypeParam {
		return
	}
	for s := r.scope; s != nil; s = s.Parent {
		fd, ok := s.Owner.(*parse.FunctionDecl)
		if !ok || s.Kind != ScopeFunction {
			continue
		}
		if r.statesUnitClause(fd, id.Name.Name) {
			return // the clause names the unit: write it (`Watt`), `U'unit` would be a second spelling
		}
		if r.paramUnitRefs == nil {
			r.paramUnitRefs = map[parse.Expr]*Unit{}
		}
		r.paramUnitRefs[x] = typeParamUnit(fd, id.Name.Name)
		return
	}
}

// statesUnitClause reports whether fd's type parameter name is declared
// with a `unit` clause (R-11-TYPEPARAM-5).
func (r *resolver) statesUnitClause(fd *parse.FunctionDecl, name string) bool {
	for _, p := range fd.Params {
		if p.TypeParam != nil && p.TypeParam.Name.Name == name && p.TypeParam.Unit != nil {
			return true
		}
	}
	return false
}

// unitEraser rewrites one package's syntax tree.
type unitEraser struct {
	r    *resolver
	seen map[uintptr]bool
	memo map[parse.Expr]parse.Expr
	ops  map[parse.Expr]*Unit // unit operands met, with their units
}

// eraseUnits removes the unit operands of f's expressions (see above).
func (r *resolver) eraseUnits(f *parse.File) {
	if len(r.unitRefs) == 0 && len(r.paramUnitRefs) == 0 && len(r.toInfos) == 0 || f == nil {
		return
	}
	// a named quantity keeps its written initialiser for the evaluator
	parse.Walk(f, func(n parse.Node) {
		cd, ok := n.(*parse.ConstDecl)
		if !ok || cd.Typ != nil || cd.Init == nil || !r.mentionsUnit(cd.Init) {
			return
		}
		if sym := r.cr.Symbols[cd]; sym != nil {
			sym.unitInit = cloneStaticExpr(cd.Init)
		}
	})
	ue := &unitEraser{r: r, seen: map[uintptr]bool{}, memo: map[parse.Expr]parse.Expr{}, ops: map[parse.Expr]*Unit{}}
	ue.walk(reflect.ValueOf(f), posValue)
}

// mentionsUnit reports whether e has a unit name used as an expression.
func (r *resolver) mentionsUnit(e parse.Expr) bool {
	found := false
	parse.Walk(e, func(n parse.Node) {
		if x, ok := n.(parse.Expr); ok && (r.unitRefs[x] != nil || r.paramUnitRefs[x] != nil) {
			found = true
		}
	})
	return found
}

// cloneStaticExpr copies the nodes a static initialiser is made of
// (literals, names, unary and binary operators), so erasing the original
// leaves the copy as written. Any other node is shared: it holds no unit
// operand a static initialiser could use.
func cloneStaticExpr(e parse.Expr) parse.Expr {
	switch x := e.(type) {
	case *parse.IntLiteral:
		c := *x
		return &c
	case *parse.RealLiteral:
		c := *x
		return &c
	case *parse.IdentExpr:
		c := *x
		return &c
	case *parse.MemberExpr:
		c := *x
		c.Object = cloneStaticExpr(x.Object)
		return &c
	case *parse.UnaryExpr:
		c := *x
		c.X = cloneStaticExpr(x.X)
		return &c
	case *parse.BinaryExpr:
		c := *x
		c.Left = cloneStaticExpr(x.Left)
		c.Right = cloneStaticExpr(x.Right)
		return &c
	}
	return e
}

// position classes of an expression field
type erasePos uint8

const (
	posValue  erasePos = iota // a value: a unit operand alone is the quantity one
	posFactor                 // an operand of `*`, `/` or `**`: its operator decides
	posName                   // a callee, object, prefix or target: no quantity
)

// fieldPos is the position class of field name of the node type t.
func fieldPos(t reflect.Type, name string, v reflect.Value) erasePos {
	switch t {
	case reflect.TypeOf(parse.BinaryExpr{}):
		if name == "Left" || name == "Right" {
			switch v.FieldByName("Op").Interface().(scan.TokenKind) {
			case scan.STAR, scan.SLASH, scan.STARSTAR:
				return posFactor
			}
		}
	case reflect.TypeOf(parse.CallExpr{}):
		if name == "Func" {
			return posName
		}
	case reflect.TypeOf(parse.MemberExpr{}), reflect.TypeOf(parse.SafeNavExpr{}):
		if name == "Object" {
			return posName
		}
	case reflect.TypeOf(parse.IndexExpr{}):
		if name == "Array" {
			return posName
		}
	case reflect.TypeOf(parse.AttrExpr{}), reflect.TypeOf(parse.ExistenceExpr{}):
		if name == "X" {
			return posName
		}
	case reflect.TypeOf(parse.NameBindStmt{}), reflect.TypeOf(parse.CompoundAssignStmt{}):
		if name == "LHS" {
			return posName
		}
	}
	return posValue
}

// walk visits v, replacing every settable expression whose erasure
// differs from it; pos is the position class of v itself.
func (ue *unitEraser) walk(v reflect.Value, pos erasePos) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() || ue.seen[v.Pointer()] {
			return
		}
		ue.seen[v.Pointer()] = true
		ue.walk(v.Elem(), posValue)
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		e, isExpr := v.Interface().(parse.Expr)
		ue.walk(v.Elem(), posValue) // the operands first
		if !isExpr || !v.CanSet() {
			return
		}
		if nw := ue.erase(e, pos); nw != e && reflect.TypeOf(nw).AssignableTo(v.Type()) {
			v.Set(reflect.ValueOf(nw))
		}
	case reflect.Struct:
		t := v.Type()
		for i := 0; i < v.NumField(); i++ {
			if !t.Field(i).IsExported() {
				continue
			}
			ue.walk(v.Field(i), fieldPos(t, t.Field(i).Name, v))
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			ue.walk(v.Index(i), pos)
		}
	}
}

// erase is e without its unit operands, its operands already erased.
func (ue *unitEraser) erase(e parse.Expr, pos erasePos) parse.Expr {
	if nw, ok := ue.memo[e]; ok {
		return nw
	}
	nw := e
	switch x := e.(type) {
	case *parse.BinaryExpr:
		nw = ue.eraseBinary(x)
	case *parse.ToExpr:
		nw = ue.eraseTo(x) // R-02-UNIT-9 (unit_convert.go)
	}
	if u, ok := ue.operand(nw); ok {
		switch pos {
		case posName:
			ue.misplaced(nw)
		case posValue:
			nw = ue.one(nw, u, parse.NodeSpan(nw)) // the quantity one of U
		}
	} else if sym := ue.scaleRef(nw); sym != nil && pos != posFactor {
		ue.misplacedScale(sym, nw) // R-02-SCALE-2: no point stands here
		if pos == posValue {
			nw = ue.unknownLit(parse.NodeSpan(nw))
		}
	}
	ue.memo[e] = nw
	return nw
}

// scaleRef is the scale e names when it is a scale name used as an
// expression, else nil.
func (ue *unitEraser) scaleRef(e parse.Expr) *Symbol {
	switch e.(type) {
	case *parse.IdentExpr, *parse.MemberExpr:
		if sym := ue.r.unitRefs[e]; isScaleSym(sym) {
			return sym
		}
	}
	return nil
}

// erasePointForm erases `n * S` and `p / S` (R-02-SCALE-2); any other
// operation with a scale operand is reported, the scale replaced by a
// plain `1` so the mistake is reported once. ok is false when neither
// operand is a scale.
func (ue *unitEraser) erasePointForm(x *parse.BinaryExpr) (parse.Expr, bool) {
	ls, rs := ue.scaleRef(x.Left), ue.scaleRef(x.Right)
	if ls == nil && rs == nil {
		return nil, false
	}
	if ls == nil {
		if _, lunit := ue.operand(x.Left); !lunit {
			switch x.Op {
			case scan.STAR:
				return ue.pointFactor(x.Left, FactorPoint, ScaleOfSymbol(rs), x.Span, x.Parenthesised), true
			case scan.SLASH:
				return ue.pointFactor(x.Left, FactorReading, ScaleOfSymbol(rs), x.Span, x.Parenthesised), true
			}
		}
	}
	// misplaced: the other operand stands in, its unit unknown
	other := x.Right
	if ls != nil {
		ue.misplacedScale(ls, x.Left)
	}
	if rs != nil {
		ue.misplacedScale(rs, x.Right)
		other = x.Left
	}
	if ls != nil && rs != nil {
		return ue.unknownLit(x.Span), true
	}
	if u, ok := ue.operand(other); ok {
		other = ue.one(other, u, parse.NodeSpan(other)) // `Metre * Celsius`
	}
	return ue.pointFactor(other, FactorPoint, nil, x.Span, x.Parenthesised), true
}

// unknownLit is the literal 1 in place of a misplaced scale: a point of no
// scale, whose unit is not known, so the one mistake is reported once.
func (ue *unitEraser) unknownLit(span parse.Span) parse.Expr {
	return ue.pointFactor(ue.oneLit(span), FactorPoint, nil, span, false)
}

// pointFactor is n in place of a point form over the given span: n
// itself where it is an intermediate with no factor of its own, else
// `n * 1`, carrying the form's factor.
func (ue *unitEraser) pointFactor(n parse.Expr, kind UnitFactorKind, sc *Scale, span parse.Span, paren bool) parse.Expr {
	cr := ue.r.cr
	if cr.UnitFactors == nil {
		cr.UnitFactors = map[parse.Expr]*UnitFactor{}
	}
	if cr.UnitFactors[n] != nil || !ue.r.isIntermediate(n) {
		n = &parse.BinaryExpr{Span: span, Op: scan.STAR, Left: n, Right: ue.oneLit(span), Parenthesised: paren}
	}
	cr.UnitFactors[n] = &UnitFactor{Kind: kind, Scale: sc, Span: span}
	ue.ops[n] = nil
	return n
}

// misplacedScale reports the scale sym named where no point form stands.
func (ue *unitEraser) misplacedScale(sym *Symbol, e parse.Expr) {
	ue.r.errorf(parse.NodeSpan(e), "E_TYPE",
		"%s is a scale: it stands in an expression only as `n * %s`, the point that reads n on it, as `p / %s`, the reading of a point p, and after `to` (R-02-SCALE-2, R-02-SCALE-4)",
		sym.Name, sym.Name, sym.Name)
}

// eraseBinary erases a product, quotient or power with a unit operand.
func (ue *unitEraser) eraseBinary(x *parse.BinaryExpr) parse.Expr {
	if nw, ok := ue.erasePointForm(x); ok {
		return nw // R-02-SCALE-2
	}
	lu, lok := ue.operand(x.Left)
	ru, rok := ue.operand(x.Right)
	switch x.Op {
	case scan.STAR:
		switch {
		case lok && rok:
			return x // a unit operand: its context decides
		case rok:
			return ue.quantity(x.Left, ru, x, false)
		case lok:
			return ue.quantity(x.Right, lu, x, true)
		}
	case scan.SLASH:
		switch {
		case lok && rok:
			return x
		case rok:
			return ue.quantity(x.Left, ru.Pow(big.NewRat(-1, 1)), x, false)
		case lok:
			q := &parse.BinaryExpr{Span: x.Span, Op: scan.SLASH, Left: ue.oneLit(parse.NodeSpan(x.Left)),
				Right: x.Right, Parenthesised: x.Parenthesised}
			return ue.scale(q, lu, x.Span, true)
		}
	case scan.STARSTAR:
		if lok {
			if _, ok := ue.r.staticInt(x.Right); !ok {
				ue.r.errorf(x.Span, "E_UNIT_EXPONENT",
					"`%s ** …`: a power of a unit needs a static integer exponent, since the unit of the result cannot follow a run-time value (R-02-UNIT-7)",
					lu.Text())
				return ue.oneLit(x.Span)
			}
			return x
		}
		if rok {
			ue.r.errorf(parse.NodeSpan(x.Right), "E_UNIT_EXPONENT",
				"an exponent is a plain number, and this one is in %s (R-02-UNIT-7)", ru.Text())
			return x.Left
		}
	}
	return x
}

// operand reports whether e is a unit operand, with its unit.
func (ue *unitEraser) operand(e parse.Expr) (*Unit, bool) {
	if u, ok := ue.ops[e]; ok {
		return u, u != nil
	}
	var u *Unit
	switch x := e.(type) {
	case *parse.AttrExpr:
		u = ue.r.paramUnitRefs[x] // `U'unit` (R-02-UNIT-12)
	case *parse.IdentExpr, *parse.MemberExpr:
		if sym := ue.r.unitRefs[e]; sym != nil && !isScaleSym(sym) {
			if u = UnitOfSymbol(sym); u == nil {
				u = UnitOne() // the declaration says why it has no meaning
			}
		}
	case *parse.BinaryExpr:
		lu, lok := ue.operand(x.Left)
		ru, rok := ue.operand(x.Right)
		switch {
		case x.Op == scan.STAR && lok && rok:
			u = lu.Mul(ru)
		case x.Op == scan.SLASH && lok && rok:
			u = lu.Div(ru)
		case x.Op == scan.STARSTAR && lok:
			if n, ok := ue.r.staticInt(x.Right); ok {
				u = lu.Pow(n)
			}
		}
	}
	ue.ops[e] = u
	return u, u != nil
}

// quantity is n in place of the product or quotient x by a unit operand
// of unit u (written before n when first): n itself where it is an
// intermediate already, else `n * 1`.
func (ue *unitEraser) quantity(n parse.Expr, u *Unit, x *parse.BinaryExpr, first bool) parse.Expr {
	if !ue.r.isIntermediate(n) {
		n = &parse.BinaryExpr{Span: x.Span, Op: scan.STAR, Left: n, Right: ue.oneLit(parse.NodeSpan(x)),
			Parenthesised: x.Parenthesised}
	}
	return ue.scale(n, u, x.Span, first)
}

// isIntermediate reports whether e is a value with no type name of its
// own: a numeric literal, a named number, a negation or an arithmetic
// operation (R-02-ARITH-5, R-02-NAMEDNUM-1).
func (r *resolver) isIntermediate(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		return x.Op == scan.MINUS
	case *parse.BinaryExpr:
		return isArithOp(x.Op)
	case *parse.IdentExpr:
		return isNamedNumberSym(r.cr.Refs[x])
	}
	return false
}

// ErasedQuantity reports whether e is the product `n * 1` unit erasure
// wrote for a quantity `n * U` or `n / U` (above), and returns n. The
// lowerer and the prover read e as n: the product by the quantity one
// changes what the number counts and leaves the number as it is
// (R-02-UNIT-5, R-02-UNIT-11).
//
// It also reads a conversion between scales whose offset is not added,
// `c + 0` with the `0` marked UnitShift (unit_convert.go, R-02-SCALE-4),
// as c.
func ErasedQuantity(e parse.Expr) (parse.Expr, bool) {
	x, ok := e.(*parse.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch x.Op {
	case scan.STAR:
		if one, ok := x.Right.(*parse.IntLiteral); ok && one.UnitOne && !one.UnitConv && !one.UnitShift {
			return x.Left, true
		}
	case scan.PLUS:
		if zero, ok := x.Right.(*parse.IntLiteral); ok && zero.UnitShift && !zero.UnitConv {
			return x.Left, true
		}
	}
	return nil, false
}

// scale leaves n in place of an expression of the given span, multiplied
// by u (written before n when first).
func (ue *unitEraser) scale(n parse.Expr, u *Unit, span parse.Span, first bool) parse.Expr {
	cr := ue.r.cr
	if cr.UnitFactors == nil {
		cr.UnitFactors = map[parse.Expr]*UnitFactor{}
	}
	f := cr.UnitFactors[n]
	if f != nil && f.Kind != FactorUnit {
		// a point form's factor stays on its own node (R-02-SCALE-2)
		n = &parse.BinaryExpr{Span: span, Op: scan.STAR, Left: n, Right: ue.oneLit(span)}
		f = nil
	}
	if f == nil {
		f = &UnitFactor{Unit: u, Span: span}
	} else if first {
		f.Unit = u.Mul(f.Unit)
	} else {
		f.Unit = f.Unit.Mul(u)
	}
	f.Span = spanUnion(f.Span, span)
	cr.UnitFactors[n] = f
	ue.ops[n] = nil // a quantity, no longer a unit operand
	return n
}

// one is the literal 1 standing for the unit operand e, of unit u.
func (ue *unitEraser) one(e parse.Expr, u *Unit, span parse.Span) parse.Expr {
	return ue.scale(ue.oneLit(span), u, span, false)
}

func (ue *unitEraser) oneLit(span parse.Span) *parse.IntLiteral {
	return &parse.IntLiteral{Span: span, Text: "1", UnitOne: true}
}

// misplaced reports a unit operand where no quantity can stand.
func (ue *unitEraser) misplaced(e parse.Expr) {
	if sym := ue.r.unitRefs[e]; sym != nil {
		ue.r.errorf(parse.NodeSpan(e), "E_TYPE",
			"%s is a unit: it stands in an expression only as a quantity (`2.0 * %s`, `q / %s`), and a type of quantities is declared with `unit %s` (R-02-UNIT-4, R-02-UNIT-5)",
			sym.Name, sym.Name, sym.Name, sym.Name)
		return
	}
	ue.r.errorf(parse.NodeSpan(e), "E_TYPE",
		"a unit expression stands in an expression only as a quantity (`2.0 * Metre / Second`) (R-02-UNIT-5)")
}

func spanUnion(a, b parse.Span) parse.Span {
	if a == (parse.Span{}) {
		return b
	}
	if b.Start < a.Start {
		a.Start = b.Start
	}
	if b.End > a.End {
		a.End = b.End
	}
	return a
}

// staticInt is the value of e when it is a static integer: an integer
// literal, a negated one, or a named number with an integer value
// (R-02-UNIT-7).
func (r *resolver) staticInt(e parse.Expr) (*big.Rat, bool) {
	return staticIntExpr(e, func(id *parse.IdentExpr) *Symbol { return r.cr.Refs[id] })
}

// staticIntExpr is staticInt with the names resolved by ref.
func staticIntExpr(e parse.Expr, ref func(*parse.IdentExpr) *Symbol) (*big.Rat, bool) {
	switch x := e.(type) {
	case *parse.IntLiteral:
		if x.UnitOne {
			return nil, false
		}
		if n, ok := parseBigIntLiteral(x.Text); ok {
			return new(big.Rat).SetInt(n), true
		}
	case *parse.UnaryExpr:
		if v, ok := staticIntExpr(x.X, ref); ok {
			switch x.Op {
			case scan.MINUS:
				return v.Neg(v), true
			case scan.PLUS:
				return v, true
			}
		}
	case *parse.IdentExpr:
		sym := ref(x)
		if init := namedNumberInit(sym); init != nil {
			if v, err := evalUnitStatic(init, homeOf(sym), 0); err == nil {
				if q, ok := unitValueRat(v); ok && q.IsInt() {
					return q, true
				}
			}
		}
	}
	return nil, false
}
