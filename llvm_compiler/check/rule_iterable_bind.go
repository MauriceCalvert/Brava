package check

import "bravac/parse"

// IsIterableContract reports whether ti is an instance `Iterable(T)` of
// the standard contract Iterable (§6.4.1).
func IsIterableContract(cr *CheckResult, ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkContract || len(ti.Params) != 1 {
		return false
	}
	base := ti
	if ti.InstanceOf != nil {
		base = ti.InstanceOf
	}
	if cr != nil && cr.BuiltinContracts != nil && base == cr.BuiltinContracts["Iterable"] {
		return true
	}
	return DisplayName(cr, base) == "Iterable"
}

// typeRangeIterableBinds judges `T'range` of a discrete type T bound to
// an `Iterable(U)` slot: its elements are T's members, so T must bind to
// U. handled is false for any other binding.
func (c *checker) typeRangeIterableBinds(e parse.Expr, to *TypeInfo) (ok, handled bool) {
	ax, isAttr := e.(*parse.AttrExpr)
	if !isAttr || ax.Attr.Name != "range" || !IsIterableContract(c.cr, to) {
		return false, false
	}
	id, isID := ax.X.(*parse.IdentExpr)
	if !isID {
		return false, false
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return false, false // a value's `xs'range`: its positions
	}
	want := to.Params[0]
	if want == nil || want.Kind == TkBad || want.Kind == TkTypeParam {
		return true, true
	}
	return sym.Type == want || c.typeArgMatch(sym.Type, want) && sym.Type.Kind == want.Kind, true
}

// iterableBinds judges a value e of type from bound to an `Iterable(T)`
// slot to (finding #1010); handled is false when to is no Iterable(T) or
// from is itself a contract value (instancesMatch judges those).
//
// The slot accepts exactly the Iterable sources of §6.4 whose elements
// are T's: a List or Set of T, a yield function's stream of T, a range of
// T's family (R-09-RANGE-2; a range literal is accepted earlier, its
// elements checked where it is materialised), a discrete type's
// `T'range`, a String when T is CodePoint (its code points,
// R-03-ITER_CHARS-3), and an object of a class declaring Iterable
// (R-06-ITER-1), a Map (its KeyValue(K, V) entries, R-17-MAP-9). A
// channel end is not Iterable (finding #1026). A value of any other type — a scalar, an enumeration
// value, a Boolean, a group, a union, an optional, a function — is not
// Iterable and is rejected (E_TYPE at the binding): it used to be
// accepted and fault when the callee walked it as a List.
func (c *checker) iterableBinds(e parse.Expr, from, to *TypeInfo) (ok, handled bool) {
	if !IsIterableContract(c.cr, to) || from.Kind == TkContract || from.Kind == TkTypeParam {
		return false, false
	}
	want := to.Params[0]
	if want == nil || want.Kind == TkBad || want.Kind == TkTypeParam {
		want = nil // a generic slot: any element binds the placeholder
	}
	elemFits := func(el *TypeInfo) bool {
		return want == nil || el == nil || c.typeArgMatch(el, want)
	}
	if call, isCall := e.(*parse.CallExpr); isCall {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			return elemFits(from), true // a stream of its yield type
		}
	}
	if from.Kind == TkChannel || c.channelEnd(from) != "" {
		// A channel end (`Receiver(T)`, `Sender(T)`) or a callback's
		// channel is not Iterable: §13 / §17.8.1 give a receive end
		// `receive`, `try_receive` and `select`, and neither end
		// declares Iterable (finding #1026).
		return false, true
	}
	switch from.Kind {
	case TkSequence, TkSet:
		el := seqElementType(from)
		if el == nil {
			// A literal `List(a, b)` typed by no element: its first
			// element's type.
			if lit, isLit := e.(*parse.CallExpr); isLit && isCollLiteral(lit) && len(lit.Args) > 0 {
				el = c.cr.TypeOf[lit.Args[0].Value]
			}
		}
		return elemFits(el), true
	case TkRange:
		if IsRangeValue(from) {
			return elemFits(from.Elem), true
		}
	case TkClass:
		return c.classTypeListsContract(from, "Iterable"), true
	case TkCollection:
		// A Map is Iterable of its entries, one KeyValue(K, V) per entry
		// in ascending key order (R-17-MAP-9): the slot receives the List
		// of them (finding #1026), as a Query source does.
		if v := c.querySourceView(e, from); v != nil {
			return elemFits(v.Elem), true
		}
		return false, true
	}
	return false, true
}

// channelSourceOps names the Core collection and Query operations (§17.1,
// §17.2) a source must be Iterable (or a collection) for.
var channelSourceOps = map[string]bool{
	"count": true, "length": true, "is_empty": true, "contains": true, "first": true, "last": true,
	"min": true, "max": true, "get": true, "index_of": true, "first_position": true, "last_position": true,
	"append": true, "prepend": true, "insert": true, "remove": true, "merge": true, "clear": true,
	"sort": true, "reverse": true, "skip": true, "take": true, "to_list": true, "to_set": true,
	"to_map": true, "to_sequence": true, "to_collection": true, "distinct": true, "distinct_by": true,
	"where": true, "select": true, "flat_map": true, "any": true, "all": true, "add": true,
	"intersect": true, "difference": true, "union": true, "contains_key": true, "keys": true,
	"values": true, "put": true, "first_or": true, "last_or": true, "single": true, "single_or": true,
	"sum": true, "average": true, "min_by": true, "max_by": true, "reduce": true, "order_by": true,
	"order_by_descending": true, "then_by": true, "take_while": true, "skip_while": true,
	"chunk": true, "windows": true, "group_by": true, "zip": true, "indexed": true, "from": true,
}

// ruleChannelNotIterable: a channel end is not Iterable (finding #1026).
// §13.1 / §17.8.1 give a `Receiver(T)` the operations `receive`,
// `try_receive` and `select`, and neither end declares Iterable, so a
// Core collection or Query operation over one (`first(rx)`,
// `rx.to_list()`) is E_TYPE, as a `for` over it (ruleForIter) and its
// binding to an `Iterable(T)` (iterableBinds) are.
func (c *checker) ruleChannelNotIterable(call *parse.CallExpr) {
	var recv parse.Expr
	var name string
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if len(call.Args) == 0 || call.Args[0].Name.Name != "" {
			return
		}
		name, recv = f.Name.Name, call.Args[0].Value
	case *parse.MemberExpr:
		if c.isPackageObject(f.Object) {
			if len(call.Args) == 0 || call.Args[0].Name.Name != "" {
				return
			}
			name, recv = f.Member.Name, call.Args[0].Value
		} else {
			name, recv = f.Member.Name, f.Object
		}
	default:
		return
	}
	if !channelSourceOps[name] {
		return
	}
	if fd := c.calleeDecl(call); fd != nil && fd.Body != nil && !c.coreCallee(call) {
		return // a user function of that name
	}
	if sym := c.cr.MethodOverload[call]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return // a user class's own operation
	}
	t := c.cr.TypeOf[recv]
	if t == nil || (t.Kind != TkChannel && c.channelEnd(t) == "") {
		return
	}
	c.errorf(parse.NodeSpan(recv), "E_TYPE",
		"%s takes a collection or an Iterable; %q is a channel end, which is not Iterable: receive from it with receive / try_receive / select until ChannelClosed (R-13-CHAN-4)",
		name, c.bindTypeName(t))
}

// noteCollectBind records in CollectBinds the value e that a storing
// binding of slot type to collects (finding #1232): a range value or an
// Iterable object bound to a List or Set, and any of those, a Map or a
// String bound to an Iterable(T). A List, a Set, a stream and a String
// bound to a List of code points (CodePointText) are left to their own
// lowering.
func (c *checker) noteCollectBind(e parse.Expr, to *TypeInfo) {
	to = unwrapRef(to)
	if e == nil || to == nil {
		return
	}
	iter := IsIterableContract(c.cr, to)
	if !iter && to.Kind != TkSequence && to.Kind != TkSet {
		return
	}
	from := c.cr.TypeOf[e]
	src := RangeValueElem(c.cr, e) != nil
	if !src && from != nil {
		switch from.Kind {
		case TkClass:
			src = c.classTypeListsContract(from, "Iterable")
		case TkCollection:
			src = iter
		}
		// (a String is a List(CodePoint), R-03-STRING-4: bound to a List
		// or an Iterable slot it is the value itself, as every List is)
		if to.Kind == TkSet && from.Kind != TkSet && (IsIterableContract(c.cr, from) || isPipelineExpr(e)) {
			src = true // a stream or Iterable value: the Set orders it
		}
	}
	// a yield function's stream or an Iterable(T) value bound to a List
	// (a concrete one: a generic callee's List(T) parameter reads it as it
	// is): the List of one iteration (a lazy stream runs, R-11-YIELD-12)
	listOf := to.Kind == TkSequence && !hasTypeParamTI(to)
	if from != nil && IsIterableContract(c.cr, from) && listOf {
		src = true
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			src = to.Kind == TkSet || listOf // a Set orders it
		}
	}
	if !src {
		return
	}
	if c.cr.CollectBinds == nil {
		c.cr.CollectBinds = map[parse.Expr]*TypeInfo{}
	}
	c.cr.CollectBinds[e] = to
}

// collectBinds judges a lazy Iterable bound to a List or Set slot, which
// the target collects (R-09-IDX-8: an Iterable(T) expression binds a
// concrete collection of T; R-09-RANGE-2: a range is Iterable anywhere an
// Iterable is accepted; finding #1232): a range value that is not a
// literal (a Range binding or result, `T'range`; a literal is judged
// above), an object of a class implementing Iterable, and a yield stream
// bound to a Set (a List is the stream itself). Its elements bind to the
// slot's element type — a range's as to a Range(T) slot's (R-09-RANGE-1),
// any other's exactly (R-02-VAR-1). A concrete collection (a List, a Set,
// a Map, a String, a bounded collection) is a value of its own type and
// binds no other collection type (R-02-VAR-1, R-17-BOUNDED-2).
func (c *checker) collectBinds(e parse.Expr, from, to *TypeInfo) (ok, handled bool) {
	tt := unwrapRef(to)
	if tt == nil || (tt.Kind != TkSequence && tt.Kind != TkSet) {
		return false, false
	}
	want := seqElementType(tt)
	if want != nil && (want.Kind == TkBad || want.Kind == TkTypeParam) {
		want = nil
	}
	if el := RangeValueElem(c.cr, e); el != nil {
		if want == nil {
			return true, true
		}
		return c.rangeElemBinds(el, want), true
	}
	if from == nil {
		return false, false
	}
	var el *TypeInfo
	switch {
	case from.Kind == TkClass && c.classTypeListsContract(from, "Iterable"):
		el = c.classIterElem(from)
	case tt.Kind == TkSet:
		call, isCall := e.(*parse.CallExpr)
		if !isCall {
			return false, false
		}
		fd := c.calleeDecl(call)
		if fd == nil || !fd.Yields {
			return false, false
		}
		el = from // the checker types the call by its yield type
	default:
		return false, false
	}
	return want == nil || el == nil || c.typeArgMatch(el, want), true
}
