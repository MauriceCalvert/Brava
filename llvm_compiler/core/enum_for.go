package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

func literalLoopStep(e parse.Expr) (size *big.Int, down, ok bool) {
	if e == nil {
		return big.NewInt(1), false, true
	}
	if u, yes := e.(*parse.UnaryExpr); yes && u.Op == scan.MINUS {
		e, down = u.X, true
	}
	lit, yes := e.(*parse.IntLiteral)
	if !yes {
		return nil, false, false
	}
	size, ok = parseInt(lit.Text)
	return size, down, ok && size.Sign() > 0
}

// forEnum walks the ranks of an enumeration, Boolean or glyph range. It advances
// before the body so next starts at the next member without skipping a step.
func (t *translator) forEnum(x *parse.ForStmt) ([]T, bool) {
	if t.proof || x.Var2.Name != "" || x.Label.Name != "" || len(x.Invariants) != 0 {
		return nil, false
	}
	var et *check.TypeInfo
	var bounds *parse.RangeExpr
	rt := t.typeOf(x.Iter)
	stored := check.IsRangeValue(rt)
	if stored {
		et = rt.Elem
	}
	switch iter := x.Iter.(type) {
	case *parse.RangeExpr:
		bounds, et, stored = iter, t.typeOf(iter.Low), false
		if elem := check.RangeValueElem(t.cr, iter); elem != nil && elem.Kind == check.TkChar {
			et = elem
		}
	case *parse.AttrExpr:
		if iter.Attr.Name == "range" {
			if id, ok := iter.X.(*parse.IdentExpr); ok {
				if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
					et, stored = sym.Type, false
				}
			}
		}
	}
	glyph := et != nil && et.Kind == check.TkChar
	if !glyph && !ordinalRangeElem(et) {
		return nil, false
	}
	step, down, literal := literalLoopStep(x.Step)
	runtimeSign := false
	if !literal {
		if !isIntLike(t.typeOf(x.Step)) {
			return nil, false
		}
		interval, ok := check.IntIntervalOf(t.cr, x.Step)
		runtimeSign = !ok || (interval.Lo.Sign() <= 0 && interval.Hi.Sign() >= 0)
		down = !runtimeSign && interval.Hi.Sign() < 0
	}
	ty := t.ty(et, x)
	number := func(n int64) T { return eVal(valInt(big.NewInt(n))) }
	var last int64
	var boundTy, rankTy T
	var rankFn, memberFn string
	if glyph {
		runs, _ := check.DiscreteMemberRuns(et)
		if len(runs) == 0 {
			return nil, false
		}
		last, rankFn, memberFn = t.glyphLoopConversions(et, ty, runs)
		boundTy, rankTy = tyIntegral, tyRange("", big.NewInt(0), big.NewInt(last))
	} else {
		last, rankTy = ordinalLast(et), ordinalRankTy(et)
		boundTy = rankTy
		rankFn, memberFn = t.ordinalLoopConversions(et, ty, rankTy)
	}
	low, high := number(0), number(last)
	rankBounds := func(lo, hi T) (T, T) {
		if !glyph {
			return eCall(rankFn, []T{lo}), eCall(rankFn, []T{hi})
		}
		// Count members strictly below each end of the half-open window.
		// Using an integral bound allows -1 for an empty upper prefix.
		start := eCall(rankFn, []T{lo})
		end := ePrim("sub", eCall(rankFn, []T{ePrim("add", hi, number(1))}), number(1))
		return start, end
	}
	if bounds != nil {
		low, high = rankBounds(t.expr(bounds.Low), t.expr(bounds.High))
	}
	t.fresh++
	id := t.fresh
	var pre []T
	if stored {
		name := fmt.Sprintf("enumRange__%d", id)
		pre = append(pre, sDecl(name, t.rangeValueTy(rt, x.Iter), t.expr(x.Iter)))
		low, high = eField(eVar(name), "lo"), eField(eVar(name), "hi")
		if glyph {
			low, high = rankBounds(low, high)
		}
	}
	lo, hi := fmt.Sprintf("enumLo__%d", id), fmt.Sprintf("enumHi__%d", id)
	rank, more := fmt.Sprintf("enumRank__%d", id), fmt.Sprintf("enumMore__%d", id)
	pre = append(pre, sDecl(lo, boundTy, low), sDecl(hi, boundTy, high))
	var delta T
	if literal {
		delta = eVal(valInt(step))
	} else {
		// Evaluate the stride once, after the range bounds.
		stride := fmt.Sprintf("enumStep__%d", id)
		pre = append(pre, sDecl(stride, tyIntegral, t.expr(x.Step)))
		delta = eVar(stride)
		if down {
			delta = ePrim("sub", number(0), delta)
		}
	}
	start := eVar(lo)
	done := ePrim("lt", ePrim("sub", eVar(hi), delta), eVar(rank))
	advance := ePrim("add", eVar(rank), delta)
	if down {
		start = eVar(hi)
		done = ePrim("lt", eVar(rank), ePrim("add", eVar(lo), delta))
		advance = ePrim("sub", eVar(rank), delta)
	}
	init := []T{sDecl(rank, rankTy, start)}
	if runtimeSign {
		// The signed stride advances both directions. Keep the addition
		// unbounded until it is known to fit within the captured range.
		pre = append(pre, sCond(ePrim("eq", delta, number(0)), []T{sRaise("stepZero")}, nil))
		init = append(init, sCond(ePrim("lt", delta, number(0)), []T{sAssign(rank, eVar(hi))}, nil))
		done = ePrim("or", ePrim("lt", advance, eVar(lo)), ePrim("lt", eVar(hi), advance))
	}
	body := []T{
		sDecl(local(x.Var.Name), ty, eCall(memberFn, []T{eVar(rank)})),
		sCond(done, []T{sAssign(more, eVal(valBool(false)))}, []T{sAssign(rank, advance)}),
	}
	body = append(body, t.loopBody(x.Body, false)...)
	var rankBoundsInv []T
	if glyph {
		// The saved rank either stays at the last visited member or advances
		// inside the captured bounds before the loop body runs.
		rankBoundsInv = []T{ePrim("le", eVar(lo), eVar(rank)), ePrim("le", eVar(rank), eVar(hi))}
	}
	init = append(init, sDecl(more, tyBoolean, eVal(valBool(true))), sWhile(eVar(more), rankBoundsInv, body))
	return append(pre, sCond(ePrim("le", eVar(lo), eVar(hi)), init, nil)), true
}

func ordinalLast(et *check.TypeInfo) int64 {
	if et.Kind == check.TkBoolean {
		return 1
	}
	return int64(len(et.EnumNames) - 1)
}

func ordinalRankTy(et *check.TypeInfo) T {
	return tyRange("", big.NewInt(0), big.NewInt(ordinalLast(et)))
}

func (t *translator) ordinalLoopConversions(et *check.TypeInfo, ty, rankTy T) (string, string) {
	enum := t.nameOf(et)
	rankFn, memberFn := "for_rank'"+enum, "for_member'"+enum
	if t.genDone[rankFn] {
		return rankFn, memberFn
	}
	t.genDone[rankFn] = true
	if et.Kind == check.TkBoolean {
		zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
		t.gen = append(t.gen,
			fn(rankFn, []T{param("member", tyBoolean, false)}, rankTy, nil, nil,
				[]T{sCond(eVar("member"), []T{sRet(one)}, nil), sRet(zero)}),
			fn(memberFn, []T{param("rank", rankTy, false)}, tyBoolean, nil, nil,
				[]T{sRet(ePrim("eq", eVar("rank"), one))}))
		return rankFn, memberFn
	}
	var pats []T
	var ranks [][]T
	var members []T
	last := len(et.EnumNames) - 1
	for i := range et.EnumNames {
		n := eVal(valInt(big.NewInt(int64(i))))
		member := eVal(valLit(enum, i))
		pats = append(pats, patLit(enum, i))
		ranks = append(ranks, []T{sRet(n)})
		if i < last {
			members = append(members, sCond(ePrim("eq", eVar("rank"), n), []T{sRet(member)}, nil))
		} else {
			members = append(members, sRet(member))
		}
	}
	t.gen = append(t.gen,
		fn(rankFn, []T{param("member", ty, false)}, rankTy, nil, nil,
			[]T{sCase(eVar("member"), pats, ranks)}),
		fn(memberFn, []T{param("rank", rankTy, false)}, ty, nil, nil, members))
	return rankFn, memberFn
}

// glyphLoopConversions indexes retained glyphs without changing how stored
// ranges represent their original bounds.
func (t *translator) glyphLoopConversions(et *check.TypeInfo, ty T, runs []check.DiscreteMemberRun) (int64, string, string) {
	rankFn, memberFn := "for_glyph_rank'"+t.nameOf(et), "for_glyph_member'"+t.nameOf(et)
	number := func(n int64) T { return eVal(valInt(big.NewInt(n))) }
	bound, rank := eVar("bound"), eVar("rank")
	var prefix, members []T
	var count int64
	for i, run := range runs {
		prefix = append(prefix,
			sCond(ePrim("le", bound, number(run.Low)), []T{sRet(number(count))}, nil),
			sCond(ePrim("le", bound, number(run.High)), []T{sRet(ePrim("add", bound, number(count-run.Low)))}, nil),
		)
		member := sRet(ePrim("add", rank, number(run.Low-count)))
		count += run.High - run.Low + 1
		if i == len(runs)-1 {
			members = append(members, member)
		} else {
			members = append(members, sCond(ePrim("lt", rank, number(count)), []T{member}, nil))
		}
	}
	if !t.genDone[rankFn] {
		t.genDone[rankFn] = true
		prefix = append(prefix, sRet(number(count)))
		rankTy := tyRange("", big.NewInt(0), big.NewInt(count-1))
		prefixTy := tyRange("", big.NewInt(0), big.NewInt(count))
		t.gen = append(t.gen,
			fn(rankFn, []T{param("bound", tyIntegral, false)}, prefixTy, nil, nil, prefix),
			fn(memberFn, []T{param("rank", rankTy, false)}, ty, nil, nil, members))
	}
	return count - 1, rankFn, memberFn
}
