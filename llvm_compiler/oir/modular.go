package oir

import (
	"bravac/check"
	"bravac/parse"
)

// Modular scales (docs/spec/design/modular_scales_design.md §7.7, finding
// #2635 item 4). The checker records each operation of the erased program
// that moves a point on a circle or measures one (check.CheckResult.
// ModularOps); the builder gives it one "modular" primitive that cannot
// raise: moving along a circle always lands (R-02-MOD-3). The emitter
// (lower/modular.go) writes the reduction from the operands' values and the
// scale's period.
//
//   - `p + d`, `d + p`, `p - d`: both operands, the sum is computed and
//     reduced by the emitter (no overflow check of the plain sum);
//   - `ahead`, `nearest`, `within`: their points;
//   - `n * S` and `p to S` of an exact operand (a stored integer times a
//     constant, plus one): the operand alone;
//   - any other `p to S`, and the form of `n * S` that is not a call: the
//     node built as the erased program writes it, then reduced.

// modular builds e when it is an operation on a circle.
func (b *fbuild) modular(e parse.Expr) (int, bool) {
	op := b.cr.ModularOps[e]
	if op == nil || op.Enum != nil || b.modActive[e] {
		return 0, false
	}
	var args []Arg
	switch x := e.(type) {
	case *parse.BinaryExpr:
		switch op.Kind {
		case check.ModAdd, check.ModSub:
			l := b.expr(x.Left)
			r := b.expr(x.Right)
			args = []Arg{{l, Val}, {r, Val}}
		case check.ModConvert:
			if uc := b.cr.UnitConversions[e]; uc != nil && uc.Shift != nil {
				return 0, false // the sum above it carries the reduction
			}
			if cv := check.ExactConversionOf(b.cr, e); cv != nil && cv.Kind == check.ExactBind {
				args = []Arg{{b.expr(cv.X), Val}}
				break
			}
			args = []Arg{{b.modInner(e), Val}}
		default:
			args = []Arg{{b.modInner(e), Val}}
		}
	case *parse.CallExpr:
		switch op.Kind {
		case check.ModAhead, check.ModNearest, check.ModWithin:
			for _, a := range x.Args {
				args = append(args, Arg{b.expr(a.Value), Val})
			}
		default:
			args = []Arg{{b.modInner(e), Val}}
		}
	default:
		if op.Kind != check.ModReduce {
			return 0, false
		}
		args = []Arg{{b.modInner(e), Val}}
	}
	k, unit := b.exprKind(e)
	if unit {
		b.refuse("unit-value-%s", nodeName(e))
	}
	return b.op1(CPrim, "modular", e, false, k, args...), true
}

// modInner builds e as the erased program writes it (the reduction above it
// is the caller's).
func (b *fbuild) modInner(e parse.Expr) int {
	if b.modActive == nil {
		b.modActive = map[parse.Expr]bool{}
	}
	b.modActive[e] = true
	v := b.expr(e)
	delete(b.modActive, e)
	return v
}
