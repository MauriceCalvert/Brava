package lower

import (
	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// Intermediates (R-02-ARITH-5, R-02-FLOAT-INF, finding #2292). Only a value
// *bound* to a type — by assignment, initialisation, parameter passing, a
// function return or an explicit conversion — must lie in that type's
// range; an intermediate sub-expression is not so constrained. An
// approximate operation's range check (emitApproxResultChecks) therefore
// sits where its result is bound, never where it is an operand:
//
//   - an operand of an operator: arithmetic (finding #672), a comparison,
//     the subject and bounds of an `in` test, the operand of a unary minus,
//     the right-hand side of a compound assignment (`x op= e` is
//     `x = x op (e)`);
//   - the argument of an explicit conversion `T(x)` or a rounding
//     `round(x, ...)`: the conversion binds it to its destination and
//     checks it there;
//   - an argument of `abs`, `min`, `max`, `fma`, `quotient` and
//     `remainder` (§17.4): their results keep the argument's type and are
//     checked where they are bound (R-17-MATH-1; `Math.quotient(small * 3,
//     2)` is the example of R-02-ARITH-5).
//
// The marks are a property of the syntax tree, so both paths read the same
// ones: the old lowering marks an expression's operands as it lowers it,
// the OIR emitter walks the whole function first.

// markIntermediates marks the operands of n that are intermediates.
func (l *lowerer) markIntermediates(n parse.Node) {
	switch x := n.(type) {
	case *parse.CompoundAssignStmt:
		// `x op= e` is `x = x op (e)` (R-01-OP_COMPOUND-6): e is an operand
		if x.Op != scan.AMP_EQ {
			l.markIntermediate(x.RHS)
		}
	case *parse.BinaryExpr:
		if x.Op == scan.KW_AND || x.Op == scan.KW_OR || x.Op == scan.KW_XOR {
			return
		}
		l.markIntermediate(x.Left)
		if r, ok := x.Right.(*parse.RangeExpr); ok && x.Op == scan.KW_IN {
			l.markIntermediate(r.Low)
			l.markIntermediate(r.High)
			return
		}
		l.markIntermediate(x.Right)
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			l.markIntermediate(x.X)
		}
	case *parse.CallExpr:
		switch {
		case l.isConversionCall(x):
			l.markIntermediate(x.Args[0].Value)
		case l.isMathRoundCallee(x):
			for _, a := range x.Args {
				if a.Name.Name == "" || a.Name.Name == "x" {
					l.markIntermediate(a.Value)
					break
				}
			}
		case l.mathScalarCallee(x) != "":
			for _, a := range x.Args {
				l.markIntermediate(a.Value)
			}
		}
	}
}

func (l *lowerer) markIntermediate(e parse.Expr) {
	if e == nil {
		return
	}
	if l.intermediates == nil {
		l.intermediates = map[parse.Expr]bool{}
	}
	l.intermediates[e] = true
}

// isConversionCall: x is an explicit conversion `T(x)` to a scalar type
// (lowerTypeConversion's callees: a primitive type named bare or through a
// package, or an instance's type parameter).
func (l *lowerer) isConversionCall(x *parse.CallExpr) bool {
	if len(x.Args) != 1 || x.Args[0].Value == nil {
		return false
	}
	var sym *check.Symbol
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		sym = l.cr.Refs[f]
		if sym == nil {
			ti, ok := check.BuiltinTypes()[f.Name.Name]
			return ok && ti != nil && isPrimitiveKind(ti.Kind)
		}
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return false
		}
		ps := l.cr.Refs[obj]
		if ps == nil || ps.Members == nil {
			return false
		}
		if ms := ps.Members.Symbols[f.Member.Name]; len(ms) > 0 {
			sym = ms[0]
		}
	}
	if sym == nil {
		return false
	}
	switch sym.Kind {
	case check.SymType:
		return sym.Type != nil && isPrimitiveKind(sym.Type.Kind)
	case check.SymTypeParam:
		return true
	}
	return false
}

// mathScalarCallee: the name of the §17.4 function x calls when it is one
// whose arguments are intermediates (abs, min, max, fma, quotient,
// remainder), from Math or the universe; "" for any other call (a user
// function of the same name among them).
func (l *lowerer) mathScalarCallee(x *parse.CallExpr) string {
	var name string
	var sym *check.Symbol
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		name, sym = f.Name.Name, l.cr.Refs[f]
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Math" {
			return ""
		}
		if ps := l.cr.Refs[obj]; ps == nil || ps.Kind != check.SymPackage {
			return ""
		}
		name = f.Member.Name
	default:
		return ""
	}
	switch name {
	case "abs", "min", "max", "fma", "quotient", "remainder":
	default:
		return ""
	}
	if _, member := x.Func.(*parse.MemberExpr); member {
		return name
	}
	if s := l.cr.Overload[x]; s != nil {
		sym = s
	}
	if sym == nil {
		return ""
	}
	if sym.Kind == check.SymBuiltin || check.IsPackageMember(sym, "Math") {
		return name
	}
	for _, o := range sym.Overloads {
		if check.IsPackageMember(o, "Math") {
			return name
		}
	}
	return ""
}

// leavesRange: e is an approximate operation whose result is not checked
// against its type where it is an intermediate — an arithmetic operation,
// a negation, an `abs`, `min` or `max` — so its value may lie outside its
// type's range.
func (l *lowerer) leavesRange(e parse.Expr) bool {
	if !check.IsApproximate(l.cr.TypeOf[e]) {
		return false
	}
	switch x := e.(type) {
	case *parse.BinaryExpr:
		return isArithOp(x.Op)
	case *parse.UnaryExpr:
		return x.Op == scan.MINUS
	case *parse.CallExpr:
		switch l.mathScalarCallee(x) {
		case "abs", "min", "max":
			return true
		}
	}
	return false
}

// approxOpBindCheck checks the result r of a negation, an `abs`, a `min`
// or a `max` x of an approximate type (R-02-FLOAT-INF) where it is bound:
// when an operand is an intermediate that may lie outside its type
// (leavesRange), or when the operation itself can leave the type from
// operands inside theirs (outside: the negation of an asymmetric range,
// the absolute value of one whose negative part outreaches its positive
// one). An intermediate result is checked where it is bound in turn.
func (l *lowerer) approxOpBindCheck(x parse.Expr, r string, outside bool, operands ...parse.Expr) {
	ti := l.cr.TypeOf[x]
	if !check.IsApproximate(ti) || !ti.HasRealBounds || l.intermediates[x] {
		return
	}
	need := outside
	for _, op := range operands {
		need = need || l.leavesRange(op)
	}
	if need {
		l.emitApproxResultChecks(r, ti)
	}
}

// approxNegBindCheck: the bind check of a negation x of an approximate
// type, its result in r (approxOpBindCheck).
func (l *lowerer) approxNegBindCheck(x *parse.UnaryExpr, r string) {
	l.approxOpBindCheck(x, r, negLeaves(l.cr.TypeOf[x.X], l.cr.TypeOf[x]), x.X)
}

// negLeaves: the negation of a value of type op may lie outside res
// (-[a, b] = [-b, -a] is not inside res's range).
func negLeaves(op, res *check.TypeInfo) bool {
	if op == nil || !op.HasRealBounds || res == nil || !res.HasRealBounds {
		return false // a static value: the checker's (R-02-FLOAT-INF)
	}
	return -op.RealHigh < res.RealLow || -op.RealLow > res.RealHigh
}

// absLeaves: the absolute value of a value of type op may lie outside res.
func absLeaves(op, res *check.TypeInfo) bool {
	if op == nil || !op.HasRealBounds || res == nil || !res.HasRealBounds {
		return false
	}
	low := op.RealLow
	if low < 0 {
		low = 0
	}
	high := op.RealHigh
	if -op.RealLow > high {
		high = -op.RealLow
	}
	return low < res.RealLow || high > res.RealHigh
}
