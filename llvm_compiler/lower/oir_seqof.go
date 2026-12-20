package lower

import (
	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// seqOfInfo is how the OIR reads one operand of a Core collection call
// that is not a List (finding #1181): the List it is materialised into
// (prim:seq-of, owned, dropped after the call) and that List's element.
type seqOfInfo struct {
	elem *check.TypeInfo
	src  int // srcIterable or srcMap (nonSeqSource)
}

// oirSeqOf is the builder's hook (oir.Builder.SeqOf): the operands of the
// Core collection call x that are read as the List of their elements —
// a range value, an object of a class
// implementing Iterable, a Map read by an element accessor (its
// KeyValue entries) — as the old path's lowerCoreCallOnNonSeq makes
// them (#1175, FX8 #1026). The forms the OIR carries by its own means are
// not reported: a method-form query step on a range value
// (prim:range-list), a yield stream (the OIR's List already); a range's
// own count / ends / membership (rangeQuery, never a materialisation)
// stay refused.
func (l *lowerer) oirSeqOf(x *parse.CallExpr) map[parse.Expr]bool {
	recv, name := l.coreCallReceiver(x)
	if recv == nil {
		return nil
	}
	elem, src := l.nonSeqSource(x, recv, name)
	if elem == nil || src == srcYield {
		return nil
	}
	ti := l.cr.TypeOf[recv]
	if ti == nil {
		return nil
	}
	_, method := x.Func.(*parse.MemberExpr)
	if check.IsRangeValue(ti) && !l.isTypeRangeAttr(recv) {
		if method && oir.RangeQueryStep(name) {
			return nil
		}
		switch name {
		case "count", "is_empty", "first", "last", "min", "max", "contains":
			return nil // rangeQuery's, refused (core-call-non-seq)
		}
	}
	if l.oirSeqOfs == nil {
		l.oirSeqOfs = map[parse.Expr]seqOfInfo{}
	}
	ops := map[parse.Expr]bool{recv: true}
	if l.oirSeqCall == nil {
		l.oirSeqCall = map[*parse.CallExpr]map[parse.Expr]bool{}
	}
	l.oirSeqCall[x] = ops
	l.oirSeqOfs[recv] = seqOfInfo{elem: elem, src: src}
	if seqOperandFuncs[name] {
		for _, a := range x.Args {
			if a.Value == recv || a.Name.Name != "" {
				continue
			}
			if el := l.nonSeqElem(a.Value); el != nil {
				ops[a.Value] = true
				l.oirSeqOfs[a.Value] = seqOfInfo{elem: el, src: srcIterable}
			}
		}
	}
	return ops
}

// seqOfList is the List type an operand seq-of materialises.
func (l *lowerer) seqOfList(e parse.Expr) *check.TypeInfo {
	si, ok := l.oirSeqOfs[e]
	if !ok || si.elem == nil {
		return nil
	}
	return &check.TypeInfo{Kind: check.TkSequence, Elem: si.elem, Params: []*check.TypeInfo{si.elem}}
}

// seqOfV materialises the operand e, whose value the OIR holds as v, into
// the new List of its elements (lowerCoreCallOnNonSeq's materialisation):
// the operand is only read; each element of a counted type is the List's
// own reference.
func (l *lowerer) seqOfV(e parse.Expr, v value) value {
	si := l.oirSeqOfs[e]
	if l.exprOverride == nil {
		l.exprOverride = make(map[parse.Expr]value)
	}
	l.exprOverride[e] = v
	defer delete(l.exprOverride, e)
	var seq string
	if si.src == srcMap {
		seq = l.materialiseMapEntries(e, libView(l.cr.TypeOf[e]), si.elem)
	} else {
		seq = l.materialiseIterable(e)
	}
	return value{reg: seq, ty: "ptr"}
}

// oirFreeForm is the builder's hook (oir.Builder.FreeForm): the free call
// a Core method-form call stands for, as lowerCall rewrites it
// (methodQueryAsFree, coreMethodAsFree), made once per call.
func (l *lowerer) oirFreeForm(x *parse.CallExpr) *parse.CallExpr {
	if nx, ok := l.oirFree[x]; ok {
		return nx
	}
	if me, ok := x.Func.(*parse.MemberExpr); ok && (me.Member.Name == "count" || me.Member.Name == "is_empty") {
		// the measures in method form keep theirs (methodMeasure, the
		// universe's is_empty)
		if l.oirFree == nil {
			l.oirFree = map[*parse.CallExpr]*parse.CallExpr{}
		}
		l.oirFree[x] = nil
		return nil
	}
	nx := l.methodQueryAsFree(x)
	if nx == nil {
		nx = l.coreMethodAsFree(x)
	}
	if me, ok := x.Func.(*parse.MemberExpr); ok && nx == nil && coreSeqFuncs[me.Member.Name] {
		// the method form on a String, a range value or an Iterable class
		// object is the free form on the List it is read as (oirSeqOf
		// materialises it), as lowerCoreCallOnNonSeq lowers the method
		// on that List
		if el := l.nonSeqElem(me.Object); el != nil {
			saved := l.cr.TypeOf[me.Object]
			l.cr.TypeOf[me.Object] = &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
			nx = l.methodQueryAsFree(x)
			if nx == nil {
				nx = l.coreMethodAsFree(x)
			}
			if nx == nil && seqOperandFuncs[me.Member.Name] {
				// a Core operation with no free rewrite of its own (merge,
				// union, …): the free call of the overload the method form
				// resolved to, else the universe's
				sym := l.cr.CoreMethodOverload[x]
				if sym == nil {
					sym = l.cr.MethodOverload[x]
				}
				if sym == nil || !isCoreFunc(sym) {
					sym = l.universeFunc(me.Member.Name)
				}
				if sym != nil {
					id := &parse.IdentExpr{Span: me.Span, Name: me.Member}
					l.cr.Refs[id] = sym
					nx = l.bareCopy(x, id)
					delete(l.cr.MethodOverload, nx)
					delete(l.cr.Overload, nx)
					if sym.Decl != nil {
						l.cr.Overload[nx] = sym
					}
					nx.Args = append([]parse.Argument{{Value: me.Object}}, x.Args...)
				}
			}
			l.cr.TypeOf[me.Object] = saved
		}
	}
	if l.oirFree == nil {
		l.oirFree = map[*parse.CallExpr]*parse.CallExpr{}
	}
	if me, ok := x.Func.(*parse.MemberExpr); ok && nx == nil && boundedMethodFree[me.Member.Name] {
		// the method form on a bounded collection, which the checker
		// resolved to its Collections class function: the free call of
		// the universe operation (the counterpart's representation,
		// R-17-BOUNDED-2), as on the unbounded collection
		bt := libView(l.cr.TypeOf[me.Object])
		ok := bt != nil && isCollKind(bt.Kind) && (check.IsBounded(l.cr.TypeOf[me.Object]) || collMethodFree[me.Member.Name])
		if s := l.cr.MethodOverload[x]; s != nil && !isCoreFunc(s) {
			ok = false // a user method of the receiver's class
		}
		if ok {
			sym := l.universeFunc(me.Member.Name)
			counterpart := check.IsBounded(l.cr.TypeOf[me.Object]) && map[string]check.TypeKind{"to_list": check.TkSequence, "to_set": check.TkSet, "to_map": check.TkCollection}[me.Member.Name] == bt.Kind && bt.Kind != 0
			if !counterpart && (me.Member.Name == "to_list" || me.Member.Name == "to_set" || me.Member.Name == "to_map") {
				ok = false // a Query conversion, not the counterpart (lowerBoundedConversion's rule)
			}
			if ok && (sym != nil || collMethodFree[me.Member.Name] || counterpart) {
				// (an operation the compiler provides for every collection,
				// contains_key / merge / intersect / difference / union:
				// the free call collCall lowers, whatever the class
				// signature the method form resolved to)
				id := &parse.IdentExpr{Span: me.Span, Name: me.Member}
				if sym != nil {
					l.cr.Refs[id] = sym
				}
				nx = l.bareCopy(x, id)
				delete(l.cr.MethodOverload, nx)
				delete(l.cr.Overload, nx)
				delete(l.cr.CoreMethodOverload, nx)
				nx.Args = append([]parse.Argument{{Value: me.Object}}, x.Args...)
			}
		}
	}
	l.oirFree[x] = nx
	if nx != nil {
		l.oirFree[nx] = nil
		if t := l.cr.TypeOf[nx]; t == nil || t.Kind == check.TkBad {
			// the method form is typed by the checker's ExprTypes only
			if et := l.cr.ExprTypes[x]; et != nil {
				l.cr.TypeOf[nx] = et
			}
		}
		if et := l.cr.ExprTypes[x]; et != nil && l.cr.ExprTypes[nx] == nil {
			l.cr.ExprTypes[nx] = et
		}
	}
	return nx
}

// oirRangeQuery emits a range value's own count, emptiness, ends and
// membership (rangeQuery's operation on its bounds, R-09-RANGE-2): never
// a materialisation (a range may hold 2 ** 64 members).
func (e *oirEmitter) oirRangeQuery(in *oir.Instr, call *parse.CallExpr) bool {
	l := e.l
	r, name := l.coreCallReceiver(call)
	if r == nil || len(in.T) != 1 {
		return false
	}
	ti := l.cr.TypeOf[r]
	if !check.IsRangeValue(ti) || l.isTypeRangeAttr(r) {
		return false
	}
	_, method := call.Func.(*parse.MemberExpr)
	var src int
	var rest []int
	if method {
		if len(in.Args) == 0 {
			return false
		}
		src, rest = in.Args[0].V, in.Pos
	} else {
		if len(in.Pos) == 0 {
			return false
		}
		src, rest = in.Pos[0], in.Pos[1:]
	}
	switch name {
	case "count", "is_empty", "first", "last", "min", "max":
		if len(rest) != 0 {
			return false
		}
	case "contains":
		if runs, holed := memberRuns(l.rangeElemOf(r)); holed && len(runs) > 0 || len(rest) != 1 || rest[0] < 0 {
			return false
		}
	default:
		return false
	}
	if _, ok := e.rng[src]; !ok && !e.isRangeVal(e.ti[src]) {
		return false // the builder read the range as the List of its members (prim:range-list)
	}
	var p rangeParts
	if bd, ok := e.rng[src]; ok {
		lo, lt := e.plain(bd[0])
		hi, ht := e.plain(bd[1])
		if lo.ty != hi.ty || (lo.ty != "i64" && lo.ty != "i128") || check.IsWord(lt) || check.IsWord(ht) ||
			check.IsWideUnsigned(lt) || check.IsWideUnsigned(ht) {
			e.refuse("range-query-bounds")
		}
		if ir.RangeRep(ti.Elem) == ir.RangeRepWide && lo.ty == "i64" {
			// (a 128-bit range's bounds compare at 128 bits)
			lo, hi = value{reg: coerce(l.b, lo, "i128"), ty: "i128"}, value{reg: coerce(l.b, hi, "i128"), ty: "i128"}
		}
		p = rangeParts{lo: lo.reg, hi: hi.reg, bty: lo.ty, elem: ti.Elem, unsigned: rangeElemUnsigned(ti.Elem)}
		if p.unsigned {
			e.refuse("range-query-unsigned")
		}
	} else {
		p = e.rangePartsV(e.load(src), e.ti[src])
	}
	v := l.rangeQueryOn(p, name, func() value {
		x, _ := e.plain(rest[0])
		return x
	})
	switch name {
	case "count":
		e.store(in.T[0], e.fit(v, integralTI, e.ti[in.T[0]], e.ll[in.T[0]]))
	case "is_empty", "contains":
		if e.ll[in.T[0]] != "i1" {
			e.refuse("range-query-result")
		}
		e.store(in.T[0], v)
	default:
		if v.ty != e.ll[in.T[0]] {
			v = e.fit(v, ti.Elem, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], v)
	}
	return true
}

// oirToSet emits the Core `to_set` of a List, a Set or a stream (the
// operand borrowed): lowerToSet's Set, ordered by the element type
// (R-17-QUERY-30, R-07-COLL-4), owned; Query's instance would keep the
// List's order for an element it cannot order (FX7 #1192).
func (e *oirEmitter) oirToSet(in *oir.Instr, call *parse.CallExpr) bool {
	l := e.l
	recv, setTI, ok := l.toSetPlan(call)
	if mx, method := call.Func.(*parse.MemberExpr); !ok && method && mx.Member.Name == "to_set" && len(call.Args) == 0 && len(in.Args) > 0 {
		// `r.to_set()` of a range value the builder read as the List of
		// its members (prim:range-list): the Set of that List
		if rt := l.cr.TypeOf[mx.Object]; check.IsRangeValue(rt) && !l.isTypeRangeAttr(mx.Object) {
			if sym := l.cr.MethodOverload[call]; sym == nil || isCoreFunc(sym) {
				if st := e.ti[in.Args[0].V]; st != nil && st.Kind == check.TkSequence && setElemType(st) != nil {
					el := setElemType(st)
					recv, setTI, ok = mx.Object, &check.TypeInfo{Kind: check.TkSet, Elem: el, Params: []*check.TypeInfo{el}}, true
				}
			}
		}
	}
	if !ok || len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
		return false
	}
	v := -1
	if _, method := call.Func.(*parse.MemberExpr); method {
		if len(in.Args) > 0 {
			v = in.Args[0].V
		}
	} else if len(in.Pos) == 1 {
		v = in.Pos[0]
	}
	_ = recv
	if v < 0 || e.ll[v] != "ptr" {
		return false
	}
	st := e.ti[v]
	if st == nil || (st.Kind != check.TkSequence && st.Kind != check.TkSet) {
		return false
	}
	if fr := e.frame[v]; fr != nil {
		// a frame local's block: read through a heap copy of its own,
		// dropped once the Set is made (frameEscapes' form)
		c := fr.clone(l)
		e.p6Own(func() { e.drop(c, st) })
		r := l.toSetV(c.reg, setTI)
		e.p6OwnEnd()
		e.store(in.T[0], r)
		e.drop(c, st)
		return true
	}
	e.store(in.T[0], l.toSetV(e.load(v).reg, setTI))
	return true
}

// boundedMethodFree names the Core operations whose method form on a
// bounded collection oirFreeForm builds as the universe's free call.
var boundedMethodFree = map[string]bool{
	"first": true, "last": true, "append": true, "insert": true, "merge": true, "union": true,
	"intersect": true, "difference": true, "contains_key": true,
	"to_list": true, "to_set": true, "to_map": true, // the counterpart conversion (R-17-BOUNDED-2)
}

// collMethodFree names the collection operations whose method form on
// any collection oirFreeForm builds as the free call collCall lowers.
var collMethodFree = map[string]bool{
	"contains_key": true, "merge": true, "intersect": true, "difference": true, "union": true,
}

// collectList is the List type a storing binding collects the value e
// into (CollectBinds): a List slot's own type (bounded or not), an
// Iterable(T) slot's List(T), a Set slot's own type (a range value's
// members, a stream's or an Iterable object's elements, ordered and
// made distinct by the emitter's collect); nil for any other slot.
func (l *lowerer) collectList(e parse.Expr) *check.TypeInfo {
	dst := l.cr.CollectBinds[e]
	if dst != nil && dst.Kind == check.TkRef {
		dst = dst.Elem
	}
	switch {
	case dst == nil:
		return nil
	case dst.Kind == check.TkSequence && openTI(dst, 0):
		// a range, a String, an Iterable object or a Map collected into a
		// generic callee's List(T) parameter (`counted(1..hi)`): the List
		// of the source's elements, the type the call's instance binds T
		// to (argTypeForUnify)
		if el := l.collectSourceElem(e); el != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
		}
		return dst
	case dst.Kind == check.TkSequence:
		return dst
	case dst.Kind == check.TkSet && openTI(dst, 0):
		// the same collected into a generic callee's Set(T) parameter
		// (`gcount_set(2..4)`): the Set of the source's elements
		if el := l.collectSourceElem(e); el != nil {
			return &check.TypeInfo{Kind: check.TkSet, Elem: el, Params: []*check.TypeInfo{el}}
		}
		return dst
	case dst.Kind == check.TkSet && check.RangeValueElem(l.cr, e) != nil:
		// a range value collected into a Set: its members, ascending and
		// distinct already, are the Set's seq (reboxRange)
		return dst
	case dst.Kind == check.TkSet && !check.IsBounded(dst):
		// a stream (`tinies.distinct()`) or an Iterable object collected
		// into a Set: the Set of its elements (the emitter's seqToSet)
		return dst
	case l.isIterableSlot(dst) && len(dst.Params) == 1 && dst.Params[0] != nil:
		el := dst.Params[0]
		if openTI(el, 0) {
			// a generic callee's Iterable(T) parameter: the element the
			// call's instance binds T to
			if se := l.collectSourceElem(e); se != nil {
				el = se
			}
		}
		return &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
	}
	return nil
}

// collectSourceElem is the element type of a value a slot collects (a
// range's members, a String's code points, an Iterable object's elements,
// a Map's entries), when it is concrete: the type a generic callee's
// collecting parameter binds its T to (argTypeForUnify's rule).
func (l *lowerer) collectSourceElem(e parse.Expr) *check.TypeInfo {
	el := check.RangeValueElem(l.cr, e)
	if el == nil {
		el = l.nonSeqElem(e)
	}
	if el == nil {
		el = l.cr.MapEntries[e]
	}
	if el == nil || openTI(el, 0) {
		return nil
	}
	return el
}
