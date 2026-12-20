package parse

// Units of measure (§2.14): the nodes of unit and scale declarations, of
// the measure clause that ends a numeric type declaration, of the unit
// clause of a type parameter, and of the conversion `x to U`.
//
// A unit expression (R-02-UNIT-4) and a unit's definition (R-02-UNIT-2)
// share one node, UnitExpr: the definition is the wider form (numbers,
// named numbers, `pi`), and the parser reports a number other than `1`
// in a unit expression (E_UNIT_DECL). A UnitExpr is a Node but neither an
// Expr nor a TypeExpr: a unit expression is not a value and not a type
// (R-02-UNIT-4), so no pass that types expressions or resolves types
// reads one by accident.

// UnitOp is the shape of a UnitExpr node.
type UnitOp uint8

const (
	// UnitName names a unit, a scale, a named number or quantity, or a
	// type parameter: Name, possibly qualified (`Si.Metre`).
	UnitName UnitOp = iota
	// UnitNumber is an integer or real literal: Text, as written. In a
	// unit expression only the integer `1`, the unit one, is legal.
	UnitNumber
	// UnitPi is the word `pi`, π exactly; only in a definition.
	UnitPi
	// UnitMul and UnitDiv are `Left * Right` and `Left / Right`.
	UnitMul
	UnitDiv
	// UnitPow is `Left ** (Num/Den)`; Den is 1 for an integer exponent.
	UnitPow
	// UnitNeg is `-Left`. The grammar has no negation in a definition;
	// the parser keeps it so the checker reports the definition as not
	// positive (E_UNIT_DECL, R-02-UNIT-2) rather than a syntax error.
	UnitNeg
)

// UnitExpr is one node of a unit expression or of a unit's definition.
type UnitExpr struct {
	Span Span
	Op   UnitOp
	// Name is a UnitName's path.
	Name []Ident
	// Text is a UnitNumber's literal text; Real marks a real literal.
	Text string
	Real bool
	// Left and Right are the operands of UnitMul and UnitDiv; Left is the
	// base of UnitPow and the operand of UnitNeg.
	Left, Right *UnitExpr
	// Num and Den are UnitPow's exponent, Num/Den in lowest terms as
	// written (the sign on Num); Den is 1 for an integer exponent.
	Num, Den int64
	// Parenthesised is true when the node was written in parentheses.
	Parenthesised bool
}

func (n *UnitExpr) nodeSpan() Span { return n.Span }

// UnitDecl is `unit Name [as "symbol"] [is definition]` (R-02-UNIT-1,
// R-02-UNIT-2). Def is nil for a base unit.
type UnitDecl struct {
	declMark
	Span   Span
	Name   Ident
	Symbol *StringLiteral // nil: the name is the symbol
	Def    *UnitExpr
}

// ScaleDecl is `scale Name [as "symbol"] unit U [modulo P [centred]]
// [from Other (+|-) q]` (R-02-SCALE-1, R-02-MOD-1). From is nil when the
// scale is related to none declared before it; Minus marks `from Other -
// q`. Modulo is the period P of a modular scale, nil for a straight one;
// Centred puts the residues in (-P/2, P/2].
type ScaleDecl struct {
	declMark
	Span    Span
	Name    Ident
	Symbol  *StringLiteral
	Unit    *UnitExpr
	Modulo  *UnitExpr
	Centred bool
	From    []Ident
	Minus   bool
	Offset  *UnitExpr
}

func (n *UnitDecl) nodeSpan() Span  { return n.Span }
func (n *ScaleDecl) nodeSpan() Span { return n.Span }

// Measure is the clause that ends a numeric type declaration: `unit U`
// (R-02-UNIT-4) or `scale S` (R-02-SCALE-2). For a scale, Unit is the
// UnitName node of S.
type Measure struct {
	Span  Span
	Scale bool
	Unit  *UnitExpr
}

func (n *Measure) nodeSpan() Span { return n.Span }

// ToExpr is `X to Unit` (R-02-UNIT-9, R-02-SCALE-4): the quantity X
// expressed in the unit, or the point X read on the scale, Unit names.
type ToExpr struct {
	exprMark
	Span          Span
	X             Expr
	Unit          *UnitExpr
	Parenthesised bool
}

func (n *ToExpr) nodeSpan() Span { return n.Span }

// String renders a unit expression or definition in source form, with
// the parentheses that were written.
func (n *UnitExpr) String() string {
	if n == nil {
		return ""
	}
	var s string
	switch n.Op {
	case UnitName:
		for i, id := range n.Name {
			if i > 0 {
				s += "."
			}
			s += id.Name
		}
	case UnitNumber:
		s = n.Text
	case UnitPi:
		s = "pi"
	case UnitMul:
		s = n.Left.String() + " * " + n.Right.String()
	case UnitDiv:
		s = n.Left.String() + " / " + n.Right.String()
	case UnitPow:
		s = n.Left.String() + " ** "
		if n.Den == 1 {
			s += itoa64(n.Num)
		} else {
			s += "(" + itoa64(n.Num) + "/" + itoa64(n.Den) + ")"
		}
	case UnitNeg:
		s = "-" + n.Left.String()
	}
	if n.Parenthesised {
		s = "(" + s + ")"
	}
	return s
}

func itoa64(v int64) string {
	if v < 0 {
		return "-" + itoa64(-v)
	}
	if v < 10 {
		return string(rune('0' + v))
	}
	return itoa64(v/10) + string(rune('0'+v%10))
}
