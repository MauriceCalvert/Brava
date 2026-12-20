package lower

import (
	"bravac/check"
	"bravac/parse"
)

// clauseQuant emits a quantifier written in a contract clause
// (`all x in xs: p` / `some x in xs: p`, R-09-QUANT-1, #1363), or the chain
// it names written out (`xs.from(x).all(p)` / `xs.from(x).any(p)`), as a scan
// of the List's slots: `all` stops at the first element failing p, `some` at
// the first meeting it; the value is the Boolean the stop (or the end)
// decides. The predicate is evaluated by the clause evaluator with the binder
// bound to the element, as a query step's argument (queryOp). Only a scan over
// a List or Set held in a pointer is carried; any other form falls through to
// the caller's refusal.
//
// The scan may sit in the predicate of another scan (a nested query chain,
// R-09-QUERY-3: `xs.from(x).all(ys.from(y).any(y >= x))`): the inner scan is
// emitted in the outer scan's element block, the outer element stays bound by
// its name (qOuter) and the outer step's operands stay readable (qArgs). The
// inner scan's own temporaries are dropped per inner element; the outer's
// are restored when it ends.
func (e *oirEmitter) clauseQuant(c *parse.CallExpr) (value, *check.TypeInfo, bool) {
	if len(c.Args) != 1 {
		return value{}, nil, false
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || (m.Member.Name != "any" && m.Member.Name != "all") {
		return value{}, nil, false
	}
	if c.Quant == "" && (e.l.cr.MethodOverload[c] != nil || e.l.cr.Overload[c] != nil) {
		return value{}, nil, false // a class's own method of that name
	}
	// the source and the name its element is bound to: `xs.from(x).all(p)`
	// names it x, `xs.all(p)` leaves it the implicit `it`
	src, name := m.Object, "it"
	if from, ok := m.Object.(*parse.CallExpr); ok {
		if fm, ok := from.Func.(*parse.MemberExpr); ok && fm.Member.Name == "from" {
			if len(from.Args) != 1 {
				return value{}, nil, false
			}
			bind, ok := from.Args[0].Value.(*parse.IdentExpr)
			if !ok {
				return value{}, nil, false
			}
			src, name = fm.Object, bind.Name.Name
		}
	}
	lt := e.exprTI(src)
	if lt == nil || (lt.Kind != check.TkSequence && lt.Kind != check.TkSet) || e.llOf(lt) != "ptr" {
		return value{}, nil, false
	}
	et := setElemType(lt)
	if et == nil {
		return value{}, nil, false
	}
	l := e.l
	seq, sti := e.clause(src)
	if seq.ty != "ptr" || sti == nil {
		e.refuse("clause-quant-source")
	}
	all := m.Member.Name == "all"
	n := l.seqCount(seq.reg)
	pre := l.b.Block.Label
	head, body, cont, done := l.b.FreshLabel("o.qhead"), l.b.FreshLabel("o.qbody"), l.b.FreshLabel("o.qcont"), l.b.FreshLabel("o.qdone")
	hit, join := l.b.FreshLabel("o.qhit"), l.b.FreshLabel("o.qjoin")
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	i, nx := e.reg(), e.reg()
	e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, nx, cont)
	cc := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", cc, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", cc, body, done)
	l.b.StartBlock(body)
	raw := l.seqAt(seq.reg, i)
	ev := slotDecode(l.b, raw, e.llOf(et))
	outerElem, outerTemps, outerDepth := e.qElem, e.clauseTemps, len(e.qOuter)
	if outerElem != nil {
		e.qOuter = append(e.qOuter, outerElem)
	}
	e.qElem = &oirQElem{name: name, v: ev, ti: et}
	var temps []clauseTemp
	e.clauseTemps = &temps
	pv, _ := e.clause(c.Args[0].Value)
	e.clauseTemps = outerTemps
	if len(temps) > 0 {
		pv = value{reg: asI1(l.b, pv), ty: "i1"}
		e.dropClauseTemps(temps)
	}
	e.qElem, e.qOuter = outerElem, e.qOuter[:outerDepth]
	pc := asI1(l.b, pv)
	if all {
		e.emit("br i1 %s, label %%%s, label %%%s", pc, cont, hit)
	} else {
		e.emit("br i1 %s, label %%%s, label %%%s", pc, hit, cont)
	}
	l.b.StartBlock(cont)
	e.emit("%s = add i64 %s, 1", nx, i)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	e.emit("br label %%%s", join)
	l.b.StartBlock(hit)
	e.emit("br label %%%s", join)
	l.b.StartBlock(join)
	r := e.reg()
	hv, dv := "true", "false"
	if all {
		hv, dv = "false", "true"
	}
	e.emit("%s = phi i1 [ %s, %%%s ], [ %s, %%%s ]", r, hv, hit, dv, done)
	return value{reg: r, ty: "i1"}, boolTI, true
}
