package check

import "bravac/parse"

// ruleForIter enforces R-10-LOOP-2 / §10.3: the for loop requires an
// Iterable on the right-hand side. A bare scalar is rejected with
// E_TYPE. The check fires on any non-iterable kind; the iterable set
// is {TkSequence, TkSet, TkCollection, TkChannel, TkRange, TkString}.
// Unknown / contract / class / parameterised kinds are permitted —
// they may model Iterable(T) at the use site.
func (c *checker) ruleForIter(st *parse.ForStmt) {
	if st == nil || st.Iter == nil {
		return
	}
	if _, isRange := st.Iter.(*parse.RangeExpr); isRange {
		return
	}
	ti := c.iterableType(st.Iter)
	if ti == nil || ti.Kind == TkBad {
		return
	}
	// Finding #469 (R-17-MAP-9, R-10-LOOP-3): a Map's element is a
	// (key, value) pair, consumed by destructuring. A single loop
	// variable used to walk the Map's raw key and value slots in turn.
	if ti.Kind == TkCollection && st.Var2.Name == "" {
		c.errorf(st.Span, "E_TYPE",
			"a Map iterates as key-value pairs: write `for k, v in m` (use `_` for the part you don't need), or iterate keys(m) / values(m) (R-17-MAP-9)")
		return
	}
	if ti.Kind == TkChannel || c.channelEnd(ti) != "" {
		// A channel end is not Iterable (§13, §17.8.1; finding #1026): a
		// consumer receives until ChannelClosed (R-13-CLIFE-4).
		c.errorf(exprAnchor(st.Iter, st.Span), "E_FOR_NOT_ITERABLE",
			"for requires an iterable; %q is a channel end, not Iterable: receive from it with receive / try_receive / select until ChannelClosed (R-13-CHAN-4)", c.bindTypeName(ti))
		return
	}
	if !isNonIterableKind(ti.Kind) || IsRangeValue(ti) {
		return // a Range(T) value is Iterable (R-09-RANGE-2)
	}
	c.errorf(exprAnchor(st.Iter, st.Span), "E_FOR_NOT_ITERABLE",
		"for requires an iterable; %q is not iterable", c.typeName(ti))
}

// iterableType is the type a `for` iterates. A call to a yield function
// (`function evens() yield Integer`) produces a sequence of its yield
// type; the call is typed by the yield type alone, so `for x in evens()`
// was rejected as iterating an Integral (finding #420).
func (c *checker) iterableType(e parse.Expr) *TypeInfo {
	ti := c.cr.TypeOf[e]
	if call, ok := e.(*parse.CallExpr); ok && ti != nil {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			return &TypeInfo{Kind: TkSequence, Elem: ti}
		}
	}
	return ti
}

// ruleForStep enforces R-10-STEP-5 / §10.3.1: the `step` clause is
// valid only on discrete ranges. Iterating a collection with a step
// is rejected with E_TYPE.
func (c *checker) ruleForStep(st *parse.ForStmt) {
	if st == nil || st.Step == nil || st.Iter == nil {
		return
	}
	ti := c.cr.TypeOf[st.Iter]
	if ti == nil || ti.Kind == TkBad {
		return
	}
	switch ti.Kind {
	case TkSequence, TkSet, TkCollection, TkChannel:
		c.errorf(exprAnchor(st.Step, st.Span), "E_STEP_ON_COLLECTION",
			"`step` is valid only on discrete ranges; %q is a collection",
			c.typeName(ti))
	}
}

// bindForLoopVarTypes records the loop variable(s)' element type from the
// iterable so body references resolve to it (finding #261). The loop
// variable symbols are defined untyped during resolution; here, after the
// iterable's type is known, the single-variable form binds the element
// type of a List/Set, and the two-variable form binds the key and value
// types of a Map. Only an unset (nil) symbol type is filled, never
// overridden. Ranges, Strings, and contract/parameterised iterables are
// left as-is — their elements already format correctly from the LLVM value
// alone; the case that needs the type is a `delta` element (TkDecimal +
// DecScale), which the f-string fixed-point path reads off the symbol.
func (c *checker) bindForLoopVarTypes(st *parse.ForStmt, iterTy *TypeInfo) {
	if st == nil || iterTy == nil {
		return
	}
	if it := c.iterableType(st.Iter); it != nil && it.Kind == TkSequence {
		iterTy = it // finding #420: yield-function call
	}
	bs := c.cr.Scopes[st]
	if bs == nil {
		return
	}
	setIfUnset := func(name string, t *TypeInfo) {
		if name == "" || name == "_" || t == nil || t.Kind == TkBad {
			return
		}
		if sym := bs.Lookup(name); sym != nil && sym.Type == nil {
			sym.Type = t
		}
	}
	// A multi-value yield function (`yield T, U`, R-11-YIELD-2): the loop
	// variables bind the element types in order.
	if ts := c.multiYieldTypes(st.Iter); ts != nil {
		vars := st.Vars()
		if len(vars) != len(ts) {
			c.errorf(st.Span, "E_TYPE",
				"%s yields %d values per element; bind one loop variable per value (R-11-YIELD-2)",
				c.yieldCalleeName(st.Iter), len(ts))
			return
		}
		for i, v := range vars {
			setIfUnset(v.Name, ts[i])
		}
		return
	}
	// Three or more loop variables bind only a yield of as many values.
	if len(st.More) > 0 {
		c.errorf(st.Span, "E_TYPE",
			"a `for` binds %d loop variables only over a function yielding %d values per element (R-11-YIELD-2)",
			len(st.Vars()), len(st.Vars()))
		return
	}
	// Finding #276: a Query DSL chain (`xs.where(...).order_by(it)`) types
	// as BadType in the checker — its result-typing is not modelled — so
	// the switch below cannot recover the element. Walk the chain's
	// element-preserving combinators back to the source collection and
	// bind the loop variable from that element. A `delta` element needs
	// its TkDecimal + DecScale type for the f-string fixed-point path;
	// without it an inline-iterated query result printed the raw scaled
	// integer (350 instead of 3.50) where the materialised
	// `.to_list()` form already formatted correctly. Single-variable form
	// only — a Map destructure over a query chain is not expressible.
	// Finding #417: `for d in Day'range` binds d to the enumeration
	// (or enumeration subset), so `f"{d}"` prints the variant name and
	// comparisons against `Day.Monday` type-check.
	if et := enumTypeAttr(c.cr, st.Iter, "range"); et != nil && st.Var2.Name == "" {
		setIfUnset(st.Var.Name, et)
		return
	}
	// A Range(T) value iterates its elements, of type T (R-09-RANGE-2).
	// An enumeration keeps its member type in the surface `a..b`
	// form. Integer loop variables take their interval below.
	if _, lit := st.Iter.(*parse.RangeExpr); IsRangeValue(iterTy) && (!lit || iterTy.Elem.Kind == TkEnum) && st.Var2.Name == "" {
		setIfUnset(st.Var.Name, iterTy.Elem)
		return
	}
	// Finding #515: `for g in Digit'range` over a glyph subset (or
	// CodePoint) binds g to that type, so it formats as its glyph.
	if ax, ok := st.Iter.(*parse.AttrExpr); ok && ax.Attr.Name == "range" && st.Var2.Name == "" {
		if id, ok := ax.X.(*parse.IdentExpr); ok {
			if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType && sym.Type != nil && sym.Type.Kind == TkChar {
				setIfUnset(st.Var.Name, sym.Type)
				return
			}
		}
	}
	if iterTy.Kind == TkBad || iterTy.Kind == TkContract {
		if elem := c.queryChainElem(st.Iter); elem != nil && st.Var2.Name == "" {
			setIfUnset(st.Var.Name, elem)
			return
		}
	}
	// Over a range with static bounds (`0..99`) the loop variable is an
	// `Integral` with the range's bounds known to range analysis
	// (R-10-LOOP-3): an unnamed range of exact bounds (finding #950).
	if rx, ok := st.Iter.(*parse.RangeExpr); ok && st.Var2.Name == "" {
		lo, lok := c.staticIntValue(rx.Low, 0)
		hi, hok := c.staticIntValue(rx.High, 0)
		if lok && hok && lo.IsInt64() && hi.IsInt64() && lo.Cmp(hi) <= 0 {
			setIfUnset(st.Var.Name, &TypeInfo{Kind: TkRange, Low: lo.Int64(), High: hi.Int64(), BoundsExact: true})
			return
		}
	}
	switch iterTy.Kind {
	case TkSequence, TkSet:
		elem := iterTy.Elem
		if elem == nil && len(iterTy.Params) >= 1 {
			elem = iterTy.Params[0]
		}
		// Single-variable iteration binds the element; a Map destructure
		// over a seq-shaped value is not expressible, so Var2 is unused.
		if st.Var2.Name == "" {
			setIfUnset(st.Var.Name, elem)
		}
	case TkCollection:
		key := iterTy.Key
		val := iterTy.Value
		if key == nil && len(iterTy.Params) >= 2 {
			key = iterTy.Params[0]
			val = iterTy.Params[1]
		}
		if st.Var2.Name != "" {
			setIfUnset(st.Var.Name, key)
			setIfUnset(st.Var2.Name, val)
		}
	}
}

// queryChainElem recovers the element type of a value-backed Query DSL
// chain by walking element-preserving combinators back to the source
// collection. Returns nil when the expression is not such a chain or the
// source element type is unavailable. Finding #276.
func (c *checker) queryChainElem(e parse.Expr) *TypeInfo {
	if e == nil {
		return nil
	}
	// A directly-typed iterable (List/Set/Iterable) carries the element.
	if el := iterableElemType(c.cr.TypeOf[e]); el != nil {
		return el
	}
	// An element-preserving combinator (where/order_by/take/…) has the
	// same element type as its receiver; recurse into the receiver.
	if call, ok := e.(*parse.CallExpr); ok {
		if me, ok := call.Func.(*parse.MemberExpr); ok &&
			isElementPreservingDSL(me.Member.Name) {
			return c.queryChainElem(me.Object)
		}
	}
	return nil
}

// iterableElemType returns the element type of a List / Set / Iterable
// TypeInfo (Elem with a first-type-parameter fallback), or nil.
func iterableElemType(ti *TypeInfo) *TypeInfo {
	if ti == nil {
		return nil
	}
	switch ti.Kind {
	case TkSequence, TkSet, TkContract:
		el := ti.Elem
		if el == nil && len(ti.Params) >= 1 {
			el = ti.Params[0]
		}
		if el != nil && el.Kind != TkBad {
			return el
		}
	}
	return nil
}

// isElementPreservingDSL reports whether a Query DSL combinator yields a
// chain whose element type equals its receiver's (filtering / ordering /
// slicing — not projection (`select`), grouping, or aggregation, which
// change or collapse the element type). Finding #276.
func isElementPreservingDSL(name string) bool {
	switch name {
	case "from", "where", "order_by", "order_by_descending", "then_by",
		"then_by_descending", "take", "skip", "take_while", "drop_while",
		"skip_while", "distinct", "distinct_by", "reverse":
		return true
	}
	return false
}

// isNonIterableKind reports whether a TypeKind is a scalar / leaf
// kind that cannot be iterated. The iterable kinds (sequence, set,
// collection, channel, range, string) fall through; everything else
// — booleans, scalars, enums, refs, function types — is non-iterable.
// Class and contract kinds are excluded because they may model
// Iterable(T) through structural conformance.
// IsRangeValue reports whether ti is the type of a range value declared
// `Range(T)` (§9.5): an unnamed TkRange carrying its element type.
func IsRangeValue(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRange && !ti.Named && ti.Elem != nil
}

func isNonIterableKind(k TypeKind) bool {
	switch k {
	case TkBoolean, TkIntegral, TkCountable, TkReal, TkDecimal,
		TkChar, TkByte, TkUnit, TkRef, TkFunc, TkEnum, TkRange:
		return true
	}
	return false
}

// enumTypeAttr returns the enumeration TypeInfo T when e is `T'<attr>`
// with T an enumeration (or enumeration subset) type name; else nil.
func enumTypeAttr(cr *CheckResult, e parse.Expr, attrs ...string) *TypeInfo {
	ax, ok := e.(*parse.AttrExpr)
	if !ok {
		return nil
	}
	id, ok := ax.X.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := cr.Refs[id]
	if sym == nil || sym.Kind != SymType || sym.Type == nil || sym.Type.Kind != TkEnum {
		return nil
	}
	for _, a := range attrs {
		if ax.Attr.Name == a {
			return sym.Type
		}
	}
	return nil
}
