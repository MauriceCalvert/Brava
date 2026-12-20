package lower

// This file lowers a Core collection call (Collections, Query, a universe
// collection builtin) whose receiver is an Iterable that is not
// sequence-backed: a String, a range value, an object of a class
// implementing Iterable (finding #1175, the FX7 sweep).
//
// A String is the List of its code points (§17.3, R-02-SUBSET-3), a range
// value and an Iterable class are Iterable (R-09-RANGE-2, R-06-ITER-1),
// and Query takes any Iterable (§17.2). Their run-time representations
// are not a seq, and the List lowering of `first`, `reverse`, `where`, …
// read them as one (a ForeignFault). The receiver is materialised into a
// new List of its elements where it meets the call — the conversion
// R-02-SUBSET-3 names ("the compiler converts the representation where the
// two differ"), the one #1010 applies at an `Iterable(T)` slot — and the
// call is lowered on that List. A result the checker types String (the
// List(CodePoint) a String operation returns) is converted back.

import (
	"bravac/lower/facts"
	"sync"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// coreSeqFuncs names the Core functions over a List(T) receiver (§17.1.1,
// §17.2) this conversion serves.
var coreSeqFuncs = map[string]bool{
	"contains": true, "first": true, "last": true, "min": true, "max": true,
	"first_or": true, "last_or": true, "single": true, "single_or": true,
	"get": true, "index_of": true, "first_position": true, "last_position": true,
	"append": true, "prepend": true, "insert": true, "remove": true, "merge": true,
	"clear": true, "sort": true, "reverse": true, "skip": true, "take": true,
	"take_while": true, "skip_while": true, "to_list": true, "to_set": true,
	"distinct": true, "distinct_by": true, "where": true, "any": true, "all": true,
	"select": true, "flat_map": true, "sum": true, "average": true, "min_by": true,
	"max_by": true, "reduce": true, "order_by": true, "order_by_descending": true,
	"then_by": true, "chunk": true, "group_by": true, "to_collection": true,
	"indexed": true, "pairs": true, "windows": true, "zip": true, "union": true,
	"intersect": true, "difference": true, "count": true, "is_empty": true,
}

// coreCallReceiver returns the receiver expression of x when x is a call
// of a Core collection function of coreSeqFuncs (free form: its first
// argument; method form: the object), else nil.
func (l *lowerer) coreCallReceiver(x *parse.CallExpr) (parse.Expr, string) {
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if !coreSeqFuncs[fn.Name.Name] || len(x.Args) == 0 || x.Args[0].Name.Name != "" {
			return nil, ""
		}
		sym := l.cr.Overload[x]
		if sym == nil {
			sym = l.cr.Refs[fn]
		}
		if sym == nil || sym.Kind != check.SymFunction || !isCoreFunc(sym) {
			return nil, ""
		}
		return x.Args[0].Value, fn.Name.Name
	case *parse.MemberExpr:
		if !coreSeqFuncs[fn.Member.Name] {
			return nil, ""
		}
		if obj, ok := fn.Object.(*parse.IdentExpr); ok {
			if s := l.cr.Refs[obj]; s != nil && (s.Kind == check.SymPackage || s.Kind == check.SymType) {
				return nil, ""
			}
		}
		if sym := l.cr.MethodOverload[x]; sym != nil && !isCoreFunc(sym) {
			return nil, "" // a user method of the receiver's class
		}
		return fn.Object, fn.Member.Name
	}
	return nil, ""
}

// isCoreFunc reports a universe collection builtin or a function of
// Collections or Query.
func isCoreFunc(sym *check.Symbol) bool {
	if sym.Decl == nil {
		return true
	}
	return check.InCorePackage(sym, "Query", "Collections")
}

// nonSeqElem returns the element type of e's value when e is a
// range value or an object of an Iterable class (the receivers not
// sequence-backed), else nil.
func (l *lowerer) nonSeqElem(e parse.Expr) *check.TypeInfo {
	if isYieldCall(l.cr, e) {
		return nil
	}
	ti := l.cr.TypeOf[e]
	if ti == nil {
		return nil
	}
	switch {
	case check.IsRangeValue(ti) && !l.isTypeRangeAttr(e):
		return ti.Elem
	case ti.Kind == check.TkClass:
		if _, ok := l.userIterator(e); ok {
			if et := l.iterableClassElem(ti); et != nil {
				return et
			}
		}
	}
	return nil
}

// iterableClassElem is the element type of a class implementing Iterable:
// the yield type of its `iterator`.
func (l *lowerer) iterableClassElem(ti *check.TypeInfo) *check.TypeInfo {
	name := l.baseTypeName(ti)
	for fd := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "iterator" || len(fd.Params) != 1 || !fd.Yields {
			continue
		}
		if typeExprBaseName(fd.Params[0].Typ) != name {
			continue
		}
		if sym := l.symOf(fd); sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
			return sym.Type.Returns[0]
		}
	}
	return nil
}

// lowerCoreCallOnNonSeq lowers x on the List materialised from its
// receiver when x is a Core collection call on a receiver that is not
// sequence-backed; ok is false otherwise.
func (l *lowerer) lowerCoreCallOnNonSeq(x *parse.CallExpr) (value, bool) {
	recv, name := l.coreCallReceiver(x)
	if recv == nil {
		return value{}, false
	}
	elem, src := l.nonSeqSource(x, recv, name)
	if elem == nil {
		return value{}, false
	}
	if rt := l.cr.TypeOf[recv]; check.IsRangeValue(rt) && !l.isTypeRangeAttr(recv) {
		// A range's count, emptiness, ends and membership are its bounds'
		// (R-09-RANGE-2): never a materialisation (2 ** 64 elements).
		if v, ok := l.rangeQuery(x, recv, name); ok {
			return v, true
		}
	}
	var seq string
	switch src {
	case srcMap:
		seq = l.materialiseMapEntries(recv, libView(l.cr.TypeOf[recv]), elem) // R7j-a's (iterable_bind.go)
	case srcYield:
		// The stream is the new List of its elements (a yield call's
		// result is owned, D-RC-12): the call's temporary.
		seq = coerce(l.b, l.lowerExprV(recv), "ptr")
	default:
		seq = l.materialiseIterable(recv)
	}
	if name == "to_list" && len(x.Args) == map[bool]int{true: 1, false: 0}[isFreeCall(x)] {
		// The new List of the receiver's elements is the result (R-17-QUERY-7).
		return value{reg: seq, ty: "ptr"}, true
	}
	// The new List is the call's temporary, dropped after it. An element
	// result of a counted type takes its own reference first (ownNonSeqElem):
	// the caller owns it, so the List's drop leaves it alive.
	l.iterTemps = append(l.iterTemps, seq)
	listTy := &check.TypeInfo{Kind: check.TkSequence, Elem: elem, Params: []*check.TypeInfo{elem}}
	synth := &parse.IdentExpr{Name: parse.Ident{Name: "__fx7_seq"}}
	l.cr.TypeOf[synth] = listTy
	if l.exprOverride == nil {
		l.exprOverride = make(map[parse.Expr]value)
	}
	l.exprOverride[synth] = value{reg: seq, ty: "ptr"}
	nx := *x
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		nx.Args = append([]parse.Argument{{Value: synth}}, x.Args[1:]...)
	case *parse.MemberExpr:
		me := *fn
		me.Object = synth
		if t, ok := l.cr.TypeOf[fn]; ok {
			l.cr.TypeOf[&me] = t
		}
		nx.Func = &me
	}
	// The other sequence operand of merge / union / … is materialised
	// alike (a String's code points next to a String's).
	if seqOperandFuncs[name] {
		args := append([]parse.Argument(nil), nx.Args...)
		for i, a := range args {
			if a.Value == synth || a.Name.Name != "" || l.nonSeqElem(a.Value) == nil {
				continue
			}
			oseq := l.materialiseIterable(a.Value)
			l.iterTemps = append(l.iterTemps, oseq)
			os := &parse.IdentExpr{Name: parse.Ident{Name: "__fx7_seq"}}
			l.cr.TypeOf[os] = listTy
			l.exprOverride[os] = value{reg: oseq, ty: "ptr"}
			args[i] = parse.Argument{Value: os}
		}
		nx.Args = args
	}
	if t, ok := l.cr.TypeOf[x]; ok {
		l.cr.TypeOf[&nx] = t
	}
	owned := l.nonSeqOwnedElem(x)
	univ := l.universeFunc(name)
	if univ != nil && elemReturning[name] {
		// A universe element operation (first, last, min, max, get) on
		// the new List is the universe's, whatever
		// overload the checker picked (FX7's lowering of these): it reads
		// an element in place (borrowed), and an element result of a
		// counted type takes its own reference below.
		id := &parse.IdentExpr{Name: parse.Ident{Name: name}}
		l.cr.Refs[id] = univ
		nx.Func = id
		if _, free := x.Func.(*parse.IdentExpr); free {
			nx.Args = append([]parse.Argument{{Value: synth}}, x.Args[1:]...)
		} else {
			nx.Args = append([]parse.Argument{{Value: synth}}, x.Args...)
		}
	} else {
		if s, ok := l.cr.Overload[x]; ok {
			l.cr.Overload[&nx] = s
		}
		if s, ok := l.cr.MethodOverload[x]; ok {
			l.cr.MethodOverload[&nx] = s
		}
		if s, ok := l.cr.CoreMethodOverload[x]; ok {
			l.cr.CoreMethodOverload[&nx] = s
		}
	}
	v := l.lowerCall(&nx)
	delete(l.exprOverride, synth)
	if owned && (v.ty == "ptr" || v.ty == "i64") {
		// The result is owned (D-RC-12) and is the pointer its holder
		// binding tracks and drops (trackHolder), so the List's drop after
		// the call leaves it alive. A universe operation (first, last,
		// min, max, get) reads the element in place: it takes its own
		// reference here. A bodied Query function (first_or, min_by,
		// reduce, …) returned it owned already.
		v = value{reg: coerce(l.b, v, "ptr"), ty: "ptr"}
		if univ != nil {
			l.walkHeld("retain", v, l.cr.TypeOf[x])
		}
	}
	return v, true
}

// coreMethodFree names the Core functions whose method form `v.f(args)`
// is lowered as the free call `f(v, args)` it is (chain.md, the FX6
// rule): the method form of these had no lowering of its own (E_LOWER),
// or a wrong one (FX7 sweep).
var coreMethodFree = map[string]bool{
	"get": true, "index_of": true, "first_position": true, "last_position": true,
	"prepend": true, "clear": true, "sort": true, "remove": true,
	"count": true, "is_empty": true, "put": true,
	"keys": true, "values": true, "add": true, // FX8: no method lowering
	"intersect": true, "difference": true, // a Set's (Collections'), #1265: a List's are Query's (methodQueryAsFree)
}

// mapElemAccessors names the Query element accessors, which read a Map
// as the List it is not (the other Map operations, its own and the Query
// pipelines the DSL lowers over its entries, keep their lowering).
var mapElemAccessors = map[string]bool{
	"first": true, "last": true, "first_or": true, "last_or": true, "single": true, "single_or": true,
}

// coreMethodAsFree returns the free form of the method-form Core call x
// on a List, Set or Map, or nil.
func (l *lowerer) coreMethodAsFree(x *parse.CallExpr) *parse.CallExpr {
	me, ok := x.Func.(*parse.MemberExpr)
	if !ok || !coreMethodFree[me.Member.Name] {
		return nil
	}
	if obj, ok := me.Object.(*parse.IdentExpr); ok {
		if s := l.cr.Refs[obj]; s != nil && (s.Kind == check.SymPackage || s.Kind == check.SymType) {
			return nil
		}
	}
	if sym := l.cr.MethodOverload[x]; sym != nil && !isCoreFunc(sym) {
		return nil
	}
	ti := libView(l.cr.TypeOf[me.Object])
	if (ti == nil || !isCollKind(ti.Kind)) && !isYieldCall(l.cr, me.Object) {
		return nil
	}
	id := &parse.IdentExpr{Span: me.Span, Name: me.Member}
	// The free call binds the universe operation, as `f(v, args)` written
	// by hand does; the class signature the method form resolved to would
	// route it elsewhere.
	sym := l.universeFunc(me.Member.Name)
	universe := sym != nil
	if !universe {
		// A Collections class function (sort, index_of, …): the overload
		// the method form resolved to.
		if sym = l.cr.CoreMethodOverload[x]; sym == nil {
			sym = l.cr.MethodOverload[x]
		}
		if sym == nil {
			return nil
		}
	}
	l.cr.Refs[id] = sym
	nx := l.bareCopy(x, id)
	delete(l.cr.MethodOverload, nx)
	if universe {
		delete(l.cr.Overload, nx)
	} else {
		l.cr.Overload[nx] = sym
	}
	nx.Args = append([]parse.Argument{{Value: me.Object}}, x.Args...)
	return nx
}

var universeScope = sync.OnceValue(check.BuildUniverse)

// universeFunc is the universe's function symbol of the name, or nil.
func (l *lowerer) universeFunc(name string) *check.Symbol {
	for _, s := range universeScope().Symbols[name] {
		if s != nil && s.Kind == check.SymFunction {
			return s
		}
	}
	return nil
}

// lowerToSet lowers `to_set(s)` / `s.to_set()` of a List, a Set or a
// yield stream: the Set of its elements (R-17-QUERY-30), without
// duplicates and ascending (R-07-COLL-4). Query's erased instance added
// each element to a Set it could not order (FX7 sweep: the result kept
// the List's order). Built as the Set merge of s with itself, which
// drops duplicates by the element's equality and takes its references,
// then ordered by the element type.
func (l *lowerer) lowerToSet(x *parse.CallExpr) (value, bool) {
	recv, setTI, ok := l.toSetPlan(x)
	if !ok {
		return value{}, false
	}
	return l.toSetV(coerce(l.b, l.lowerExprV(recv), "ptr"), setTI), true
}

// toSetPlan reports the receiver of the Core `to_set` call x that
// lowerToSet lowers, and the Set type it makes.
func (l *lowerer) toSetPlan(x *parse.CallExpr) (parse.Expr, *check.TypeInfo, bool) {
	var recv parse.Expr
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "to_set" || len(x.Args) != 1 || x.Args[0].Name.Name != "" {
			return nil, nil, false
		}
		sym := l.cr.Overload[x]
		if sym == nil {
			sym = l.cr.Refs[fn]
		}
		if sym == nil || sym.Kind != check.SymFunction || !isCoreFunc(sym) {
			return nil, nil, false
		}
		recv = x.Args[0].Value
	case *parse.MemberExpr:
		if fn.Member.Name != "to_set" || len(x.Args) != 0 {
			return nil, nil, false
		}
		if sym := l.cr.MethodOverload[x]; sym != nil && !isCoreFunc(sym) {
			return nil, nil, false
		}
		recv = fn.Object
	default:
		return nil, nil, false
	}
	ti := check.AsList(l.cr.TypeOf[recv]) // a String is a List(CodePoint)
	if ti == nil {
		return nil, nil, false
	}
	if check.IsBounded(ti) && ti.Kind == check.TkSet {
		return nil, nil, false // the counterpart conversion (R-17-BOUNDED-2)
	}
	var elem *check.TypeInfo
	switch {
	case ti.Kind == check.TkSequence || ti.Kind == check.TkSet:
		elem = setElemType(ti)
	case isYieldCall(l.cr, recv):
		elem = l.yieldStreamElem(recv)
	}
	if elem == nil || elem.Kind == check.TkBad || elem.Kind == check.TkTypeParam {
		return nil, nil, false
	}
	setTI := &check.TypeInfo{Kind: check.TkSet, Elem: elem, Params: []*check.TypeInfo{elem}}
	return recv, setTI, true
}

// toSetV is the new Set of the elements of the seq src (lowerToSet's
// operation): the Set merge of src with itself, without duplicates by the
// element's equality, its own references taken, then ordered.
func (l *lowerer) toSetV(src string, setTI *check.TypeInfo) value {
	elem := setTI.Elem
	rtName, eqArg := "@brava_rt_set_merge", ""
	eqFn, ok := l.collKeyEq(setTI)
	if !ok && seqByContent(elem) {
		// a List element (a String among them) by content
		l.ensureExtern("@brava_rt_seq_eq")
		eqFn, ok = l.cmpClosure("@brava_rt_seq_eq"), true
	}
	if ok {
		rtName, eqArg = "@brava_rt_set_merge_eq", ", ptr "+eqFn
	}
	l.ensureExtern(rtName)
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, ptr %s%s)", r, rtName, src, src, eqArg)
	l.emitAscendingOrder(r, setTI)
	return value{reg: r, ty: "ptr"}
}

// yieldStreamElem is the element type of the yield function call e.
func (l *lowerer) yieldStreamElem(e parse.Expr) *check.TypeInfo {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	var sym *check.Symbol
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		if sym = l.cr.Overload[call]; sym == nil {
			sym = l.cr.Refs[id]
		}
	}
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != 1 {
		return nil
	}
	return sym.Type.Returns[0]
}

// elemReturning names the Core operations whose result is an element of
// their receiver (borrowed from it).
var elemReturning = map[string]bool{
	"first": true, "last": true, "min": true, "max": true, "single": true,
	"first_or": true, "last_or": true, "single_or": true, "get": true,
	"min_by": true, "max_by": true, "reduce": true,
}

// seqOperandFuncs names the Core operations with a second sequence operand.
var seqOperandFuncs = map[string]bool{
	"merge": true, "union": true, "intersect": true, "difference": true, "zip": true,
}

func isFreeCall(x *parse.CallExpr) bool {
	_, ok := x.Func.(*parse.IdentExpr)
	return ok
}

// optReceiverElem reports a call whose first argument is a sequence of
// optional elements.
func (l *lowerer) optReceiverElem(x *parse.CallExpr) bool {
	if len(x.Args) == 0 {
		return false
	}
	a := x.Args[0].Value
	if isYieldCall(l.cr, a) {
		return isOptElem(l.yieldStreamElem(a))
	}
	return isOptElem(setElemType(l.cr.TypeOf[a]))
}

// rangeQuery lowers count / is_empty / first / last / min / max /
// contains of the range value recv from its bounds; ok is false for any
// other operation.
func (l *lowerer) rangeQuery(x *parse.CallExpr, recv parse.Expr, name string) (value, bool) {
	switch name {
	case "count", "is_empty", "first", "last", "min", "max":
	case "contains":
		if runs, holed := memberRuns(l.rangeElemOf(recv)); holed && len(runs) > 0 {
			return value{}, false
		}
		if _, free := x.Func.(*parse.IdentExpr); free && len(x.Args) != 2 || !free && len(x.Args) != 1 {
			return value{}, false
		}
	default:
		return value{}, false
	}
	p := l.rangeBoundsOf(recv)
	return l.rangeQueryOn(p, name, func() value {
		var arg parse.Expr
		if _, free := x.Func.(*parse.IdentExpr); free {
			arg = x.Args[1].Value
		} else {
			arg = x.Args[0].Value
		}
		return l.lowerExprV(arg)
	}), true
}

// rangeQueryOn is rangeQuery's operation on the range's bounds p; arg
// gives the operand of `contains` (checked by rangeQuery's caller: one).
func (l *lowerer) rangeQueryOn(p rangeParts, name string, arg func() value) value {
	switch name {
	case "count":
		return l.rangeCount(p)
	case "is_empty":
		ne := l.rangeLE(p, p.lo, p.hi)
		r := l.b.FreshReg()
		l.b.Emit("%s = xor i1 %s, true", r, ne)
		return value{reg: r, ty: "i1"}
	case "contains":
		v := coerce(l.b, arg(), p.bty)
		a := l.rangeLE(p, p.lo, v)
		b := l.rangeLE(p, v, p.hi)
		r := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", r, a, b)
		return value{reg: r, ty: "i1"}
	}
	// first / last / min / max: `require count(s) >= 1` (R-17-QUERY-3).
	ne := l.rangeLE(p, p.lo, p.hi)
	okL, failL := l.b.FreshLabel("rng_nonempty"), l.b.FreshLabel("rng_empty")
	l.checkBranch(facts.CheckRequire, ne, true, okL, failL, panicWith("AssertError: require precondition violated in "+name+" (count(s) >= 1)"))
	l.b.StartBlock(okL)
	if name == "first" || name == "min" {
		return l.rangeElemValue(p, p.lo)
	}
	return l.rangeElemValue(p, p.hi)
}

// toSetType is the Set type of the Core `to_set` call e on a List or Set
// (lowerToSet's result), nil for any other expression: the checker leaves
// the method form untyped.
func (l *lowerer) toSetType(e parse.Expr) *check.TypeInfo {
	x, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	var recv parse.Expr
	switch fn := x.Func.(type) {
	case *parse.MemberExpr:
		if fn.Member.Name != "to_set" || len(x.Args) != 0 {
			return nil
		}
		if sym := l.cr.MethodOverload[x]; sym != nil && !isCoreFunc(sym) {
			return nil
		}
		recv = fn.Object
	case *parse.IdentExpr:
		if fn.Name.Name != "to_set" || len(x.Args) != 1 {
			return nil
		}
		recv = x.Args[0].Value
	default:
		return nil
	}
	ti := l.cr.TypeOf[recv]
	if ti == nil || (ti.Kind != check.TkSequence && ti.Kind != check.TkSet) || check.IsBounded(ti) {
		return nil
	}
	elem := setElemType(ti)
	if elem == nil || elem.Kind == check.TkBad || elem.Kind == check.TkTypeParam {
		return nil
	}
	return &check.TypeInfo{Kind: check.TkSet, Elem: elem, Params: []*check.TypeInfo{elem}}
}

// nonSeqOwnedElem reports a Core call whose result is an element of the
// List materialised from a receiver that is not sequence-backed, of a
// counted type: the call returns it owned (D-RC-12) — it takes its own
// reference before the List is dropped — so the value carries its
// references (ownedHeld) and its holder drops it.
func (l *lowerer) nonSeqOwnedElem(x *parse.CallExpr) bool {
	recv, name := l.coreCallReceiver(x)
	if recv == nil || !elemReturning[name] {
		return false
	}
	if elem, _ := l.nonSeqSource(x, recv, name); elem == nil {
		return false
	}
	if rt := l.cr.TypeOf[recv]; check.IsRangeValue(rt) && !l.isTypeRangeAttr(recv) && rangeQueryFuncs[name] {
		return false // read from the bounds (rangeQuery): no List
	}
	return l.holdsEnds(l.cr.TypeOf[x], 0)
}

// rangeQueryFuncs names the element operations rangeQuery reads from a
// range value's bounds.
var rangeQueryFuncs = map[string]bool{"first": true, "last": true, "min": true, "max": true}

// The kinds of non-sequence source nonSeqSource reports.
const (
	srcIterable = iota // a String, a range value, an Iterable class object
	srcMap             // a Map: the List of its KeyValue(K, V) entries
	srcYield           // a yield stream: already the new List of its elements
)

// nonSeqSource returns the element type of the List that the receiver
// recv of the Core call x (operation name) is materialised into, and the
// kind of source; elem is nil when x is lowered on recv itself.
//
// A Map is Iterable of its entries (R-17-MAP-9): a Query element
// accessor on it reads the List of its KeyValue(K, V) entries in
// ascending key order (finding #1026; the Map's own operations and the
// Query pipelines the DSL lowers over its entries keep their lowering). A
// yield stream is the new List of its elements; an element result taken
// from it takes its own reference before the stream is dropped (FX8: it
// was never dropped).
func (l *lowerer) nonSeqSource(x *parse.CallExpr, recv parse.Expr, name string) (*check.TypeInfo, int) {
	if ti := libView(l.cr.TypeOf[recv]); ti != nil && ti.Kind == check.TkCollection {
		if !mapElemAccessors[name] {
			return nil, 0
		}
		kv := l.cr.MapEntries[recv]
		if rt := l.cr.TypeOf[x]; kv == nil && rt != nil {
			// The accessor's result is an entry (`@KeyValue` for the
			// optional forms).
			if rt.Kind == check.TkRef {
				rt = rt.Elem
			}
			if rt != nil && rt.Kind == check.TkGroup {
				kv = rt
			}
		}
		if kv == nil {
			panic("lower: a Map Query source with no KeyValue entry type (finding #1026): " + check.DisplayName(l.cr, l.cr.TypeOf[x]))
		}
		return kv, srcMap
	}
	if isYieldCall(l.cr, recv) {
		if elemReturning[name] && l.holdsEnds(l.cr.TypeOf[x], 0) {
			return l.yieldStreamElem(recv), srcYield
		}
		if l.yieldCallOwned(recv) {
			// Any other Core operation over a stream: the stream is the
			// call's temporary, dropped after it (to_list's result is the
			// stream itself). FX9 sweep: `count(gen())`, `gen().where(p)`,
			// … never dropped it.
			if el := l.yieldStreamElem(recv); el != nil {
				return el, srcYield
			}
		}
		return nil, 0
	}
	return l.nonSeqElem(recv), srcIterable
}

// lowerOptElemAccess lowers first / last and the default forms
// first_or(s, d) / last_or(s, d) of a List, Set or yield stream whose
// element is an optional scalar `@T` (an inline option {i1, T} decoded
// from its slot's box): Query's instance is erased, and its slot does not
// carry the option (finding #1195: a compile-time refusal until FX8). The
// element is read from the slot as `for` reads it (R-17-QUERY-3: first /
// last need count(s) >= 1, checked at run time like a `require`).
func (l *lowerer) lowerOptElemAccess(x *parse.CallExpr) (value, bool) {
	var name string
	var recv parse.Expr
	var rest []parse.Argument
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if len(x.Args) == 0 || x.Args[0].Name.Name != "" {
			return value{}, false
		}
		name, recv, rest = f.Name.Name, x.Args[0].Value, x.Args[1:]
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if s := l.cr.Refs[obj]; s != nil && (s.Kind == check.SymPackage || s.Kind == check.SymType) {
				return value{}, false
			}
		}
		name, recv, rest = f.Member.Name, f.Object, x.Args
	default:
		return value{}, false
	}
	switch name {
	case "first", "last":
		if len(rest) != 0 {
			return value{}, false
		}
	case "first_or", "last_or":
		if len(rest) != 1 || rest[0].Name.Name != "" {
			return value{}, false
		}
		if at := l.cr.TypeOf[rest[0].Value]; at != nil && at.Kind == check.TkFunc {
			return value{}, false // the predicate form
		}
	default:
		return value{}, false
	}
	sym := l.cr.Overload[x]
	if sym == nil {
		sym = l.cr.CoreMethodOverload[x]
	}
	if sym == nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			sym = l.cr.Refs[id]
		}
	}
	if sym != nil && (sym.Kind != check.SymFunction || !isCoreFunc(sym)) {
		return value{}, false
	}
	if sym := l.cr.MethodOverload[x]; sym != nil && !isCoreFunc(sym) {
		return value{}, false
	}
	var elem *check.TypeInfo
	stream := isYieldCall(l.cr, recv)
	if stream {
		elem = l.yieldStreamElem(recv)
	} else if rt := libView(l.cr.TypeOf[recv]); rt != nil && (rt.Kind == check.TkSequence || rt.Kind == check.TkSet) {
		elem = setElemType(rt)
	}
	if !isOptElem(elem) || l.holdsEnds(elem, 0) {
		return value{}, false
	}
	optTy := ir.LLVMType(elem)
	src := coerce(l.b, l.lowerExprV(recv), "ptr")
	n := l.seqCount(src)
	read := func() string {
		idx := "0"
		if name == "last" || name == "last_or" {
			idx = l.b.FreshReg()
			l.b.Emit("%s = sub i64 %s, 1", idx, n)
		}
		raw := l.seqAt(src, idx)
		return coerce(l.b, slotDecode(l.b, raw, optTy), optTy)
	}
	var out string
	if name == "first" || name == "last" {
		l.emitEmptyGuard(n, name)
		out = read()
	} else {
		dflt := coerce(l.b, l.lowerExprV(rest[0].Value), optTy)
		ne := l.b.FreshReg()
		l.b.Emit("%s = icmp sgt i64 %s, 0", ne, n)
		hasL, endL := l.b.FreshLabel("opt_elem_has"), l.b.FreshLabel("opt_elem_end")
		from := l.b.Block.Label
		l.b.Emit("br i1 %s, label %%%s, label %%%s", ne, hasL, endL)
		l.b.StartBlock(hasL)
		got := read()
		hasEnd := l.b.Block.Label
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(endL)
		out = l.b.FreshReg()
		l.b.Emit("%s = phi %s [ %s, %%%s ], [ %s, %%%s ]", out, optTy, dflt, from, got, hasEnd)
	}
	if stream {
		// The stream is the call's new List; the option read out of it is
		// a value (R-11-YIELD-1, D-RC-12).
		l.iterTemps = append(l.iterTemps, src)
	}
	return value{reg: out, ty: optTy}, true
}

// seqToSet is FX13's name for toSetV's operation over an element type:
// the new Set of the elements of the seq src, ordered (R-07-COLL-4); src
// is only read.
func (l *lowerer) seqToSet(src string, elem *check.TypeInfo) string {
	return l.toSetV(src, &check.TypeInfo{Kind: check.TkSet, Elem: elem, Params: []*check.TypeInfo{elem}}).reg
}
