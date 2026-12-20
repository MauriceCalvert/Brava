package check

import "bravac/parse"

// isBareCollLiteral reports a List, Set or Map literal (`List()`,
// `Map(k = v)`) whose own type names no element type.
func (c *checker) isBareCollLiteral(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	switch id.Name.Name {
	case "List", "Set", "Map":
	default:
		return false
	}
	t := c.cr.TypeOf[e]
	if t == nil {
		return true
	}
	switch t.Kind {
	case TkSequence, TkSet:
		return t.Elem == nil && (len(t.Params) == 0 || t.Params[0] == nil || t.Params[0].Kind == TkBad)
	case TkCollection:
		return (t.Key == nil && len(t.Params) < 2) || (len(t.Params) >= 2 && (t.Params[0] == nil || t.Params[1] == nil))
	}
	// The name resolved to the Collections class itself (the universe
	// type stands in for it, lower.lowerConstructor).
	return t.Kind == TkClass || t.Kind == TkBad
}

// isCollLiteral reports a List, Set or Map literal call.
func isCollLiteral(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	switch id.Name.Name {
	case "List", "Set", "Map":
		return true
	}
	return false
}

// inferDiscardedMap gives a context-free Map literal the types its entries
// agree on. A discard still evaluates the literal and can raise DuplicateKey.
func (c *checker) inferDiscardedMap(e parse.Expr) {
	call, ok := e.(*parse.CallExpr)
	if !ok || len(call.Args) == 0 {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "Map" {
		return
	}
	var key, value *TypeInfo
	for _, a := range call.Args {
		k, v := c.cr.TypeOf[a.KeyExpr], c.cr.TypeOf[a.Value]
		if a.Mutable || a.From || k == nil || v == nil || k.Kind == TkBad || v.Kind == TkBad ||
			(key != nil && (key != k || value != v)) {
			return
		}
		key, value = k, v
	}
	if isApprox(key) || !c.typeIsKey(key) || mentionsTypeParam(key) || mentionsTypeParam(value) {
		return
	}
	typ := &TypeInfo{Kind: TkCollection, Key: key, Value: value, Params: []*TypeInfo{key, value}}
	c.recordLiteralColl(call, typ)
	c.cr.TypeOf[call] = typ
}

// optionalSlotParts reports a collection type whose element (a Map's
// value) is an optional `@T`: a literal bound to it holds options, not
// the plain values its elements read as (`List(0, NONE)` of `@Small`), so
// the lowerer needs the slot's type (finding #1005).
func optionalSlotParts(to *TypeInfo) bool {
	var part *TypeInfo
	switch to.Kind {
	case TkSequence, TkSet:
		part = seqElementType(to)
	case TkCollection:
		part = to.Value
		if part == nil && len(to.Params) >= 2 {
			part = to.Params[1]
		}
	}
	return part != nil && part.Kind == TkRef
}

// recordLiteralColl records the slot type to of a bare collection literal
// e bound to it, or of any collection literal bound to a slot of optional
// parts (LiteralColls).
func (c *checker) recordLiteralColl(e parse.Expr, to *TypeInfo) {
	c.recordNoneDest(e, to)
	c.recordResultDest(e, to)
	c.recordGenericDest(e, to)
	c.recordInstanceCtorArgs(e, to)
	if to == nil {
		return
	}
	c.checkMapLiteralParts(e, to)
	switch to.Kind {
	case TkSequence, TkSet, TkCollection:
	default:
		return
	}
	if !c.isBareCollLiteral(e) && !(isCollLiteral(e) && optionalSlotParts(to)) {
		return
	}
	if c.cr.LiteralColls == nil {
		c.cr.LiteralColls = map[parse.Expr]*TypeInfo{}
	}
	if old := c.cr.LiteralColls[e]; old != nil && !mentionsTypeParamDeep(old, 0) && mentionsTypeParamDeep(to, 0) {
		return // a closed instance's field type stands over the generic's open one (finding #1331)
	}
	c.cr.LiteralColls[e] = to
}

// recordLiteralArgs records, for the call x of a function or of a group
// or class constructor, the parameter or field type of each argument that
// is a bare collection literal.
func (c *checker) recordLiteralArgs(x *parse.CallExpr) {
	c.recordGenericArgDests(x)
	bare := false
	for _, a := range x.Args {
		if c.isBareCollLiteral(a.Value) || isCollLiteral(a.Value) || isNoneRef(a.Value) || ResultCtorTag(c.cr, a.Value) >= 0 {
			bare = true
		}
	}
	if !bare {
		return
	}
	// A collection operation's element argument (`append(big, List(i))`):
	// the element, value or key type of its source.
	if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) >= 2 {
		if src := c.cr.TypeOf[x.Args[0].Value]; src != nil {
			var elem *TypeInfo
			switch src.Kind {
			case TkSequence, TkSet:
				elem = seqElementType(src)
			case TkCollection:
				if len(src.Params) >= 2 {
					elem = src.Params[1]
				}
			}
			switch id.Name.Name {
			case "append", "prepend", "insert", "add", "put", "contains", "index_of":
				if elem != nil {
					c.recordLiteralColl(x.Args[len(x.Args)-1].Value, elem)
				}
			}
		}
	}
	sym := c.cr.Overload[x]
	if sym == nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	if sym == nil {
		return
	}
	if sym.Kind == SymType && sym.Type != nil {
		ft := sym.Type
		for i, a := range x.Args {
			if !c.isBareCollLiteral(a.Value) && !isCollLiteral(a.Value) && !isNoneRef(a.Value) && ResultCtorTag(c.cr, a.Value) < 0 {
				continue
			}
			var want *TypeInfo
			if a.Name.Name != "" {
				for _, f := range ft.Fields {
					if f.Name == a.Name.Name {
						want = f.Type
					}
				}
			} else if i < len(ft.Fields) {
				want = ft.Fields[i].Type
			}
			c.recordLiteralColl(a.Value, want)
		}
		return
	}
	params := callParamTypes(x, sym)
	for i, pt := range params {
		if pt != nil && i < len(x.Args) {
			c.recordLiteralColl(x.Args[i].Value, pt)
		}
	}
}

// recordNoneDest types a NONE bound to a slot of an `@T` type (a
// declaration, an assignment, a return, an argument, a field, a
// collection element) as that type, in ExprTypes: NONE has no type of
// its own (R-08-NONE-2), its destination gives it one. Read by the
// ownership IR only (ExprTypes), so the old lowering is unchanged.
func (c *checker) recordNoneDest(e parse.Expr, to *TypeInfo) {
	if to == nil || to.Kind != TkRef || !isNoneRef(e) {
		return
	}
	if c.cr.ExprTypes == nil {
		c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.ExprTypes[e] = to
}

const resultOkTag = 0

// ResultCtorTag is the variant a construction of the universe's
// Result(T, E) builds (`Ok(v)`, `Err(e)`, `Result.Ok(v)`): 0 for Ok, 1
// for Err, -1 for any other expression. A union of the program that
// declares its own `Ok` resolves to its own symbol, which has a type.
func ResultCtorTag(cr *CheckResult, e parse.Expr) int {
	call, ok := e.(*parse.CallExpr)
	if !ok || len(call.Args) != 1 {
		return -1
	}
	name := ""
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		sym := cr.Refs[f]
		if sym == nil || sym.Kind != SymConstant || sym.Type != nil {
			return -1
		}
		name = f.Name.Name
	case *parse.MemberExpr:
		id, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return -1
		}
		sym := cr.Refs[id]
		if sym == nil || sym.Kind != SymType || sym.Type == nil || sym.Type.Kind != TkContract || sym.Type.InstanceOf != nil ||
			len(sym.Type.Cases) != 2 || sym.Type.Cases[0].Name != "Ok" || sym.Type.Cases[1].Name != "Err" {
			return -1
		}
		name = f.Member.Name
	default:
		return -1
	}
	switch name {
	case "Ok":
		return resultOkTag
	case "Err":
		return 1
	}
	return -1
}

// recordResultDest types a construction of Result(T, E) (`Ok(v)`,
// `Err(e)`) bound to a slot of a Result instance as that instance, in
// ExprTypes: the variant names one of the two type arguments, its
// destination gives the other (as a NONE's, recordNoneDest). Read by the
// ownership IR only.
func (c *checker) recordResultDest(e parse.Expr, to *TypeInfo) {
	if to == nil || to.Kind != TkContract || to.InstanceOf == nil || len(to.Cases) != 2 || ResultCtorTag(c.cr, e) < 0 {
		return
	}
	if c.cr.ExprTypes == nil {
		c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.ExprTypes[e] = to
}

// recordGenericDest types a construction or call whose own type is a
// generic group or class with an open type parameter (`Bounded(low = 1,
// high = 100)`, `priority_queue()`) and that is bound to a slot of an
// instance of the same generic as that instance, in ExprTypes: the
// destination fixes the type arguments the operands leave open, as it
// types a NONE (recordNoneDest). Read by the ownership IR only.
func (c *checker) recordGenericDest(e parse.Expr, to *TypeInfo) {
	call, ok := e.(*parse.CallExpr)
	if !ok || to == nil || (to.Kind != TkGroup && to.Kind != TkClass && to.Kind != TkContract) || len(to.Params) == 0 {
		return
	}
	t := c.cr.TypeOf[call]
	if t == nil || t.Kind == TkBad {
		t = c.cr.ExprTypes[call]
	}
	if t == nil || t.Kind != to.Kind {
		return
	}
	if to.Kind == TkContract {
		// A Result whose payload type is fixed by its destination. In a
		// generic body the destination can itself name type parameters.
		if len(t.Params) == len(to.Params) && mentionsTypeParamDeep(t, 0) && isResultShape(t) && isResultShape(to) {
			if c.cr.ExprTypes == nil {
				c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
			}
			c.cr.ExprTypes[e] = to
		}
		return
	}
	if mentionsTypeParamDeep(to, 0) {
		// inside a generic body: a construction typed as the bare generic
		// (`KeyValue(key = e, value = q.issued)` bound to a
		// KeyValue(T, Ticket)) takes its destination's open instance, which
		// each instance of the body substitutes (finding #977: no erased
		// body)
		if len(t.Params) == 0 && c.cr.GenericBase(to) == t {
			if c.cr.ExprTypes == nil {
				c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
			}
			c.cr.ExprTypes[e] = to
		}
		return
	}
	bt, bto := c.cr.GenericBase(t), c.cr.GenericBase(to)
	if bt == nil {
		bt = t
	}
	// open: an instance over a type parameter, or the generic itself
	if bto == nil || bt != bto || (!mentionsTypeParam(t) && t != bto) {
		return
	}
	if c.cr.ExprTypes == nil {
		c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.ExprTypes[e] = to
}

// recordGenericArgDests types an argument of a generic call that is itself
// a call of a generic whose own type is open (`enqueue(priority_queue(),
// Small(8))`): the parameter's type over the type arguments the call's
// other arguments and its destination bind, through recordGenericDest.
// Read by the lowering, which instantiates every generic call (finding
// #977: no erased body).
func (c *checker) recordGenericArgDests(x *parse.CallExpr) {
	open := false
	for _, a := range x.Args {
		if ac, ok := a.Value.(*parse.CallExpr); ok && mentionsTypeParam(c.cr.TypeOf[ac]) {
			open = true
		}
	}
	if !open {
		return
	}
	sym := c.cr.Overload[x]
	if sym == nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	if sym == nil || sym.Kind != SymFunction || sym.Type == nil {
		return
	}
	params := callParamTypes(x, sym)
	subst := map[string]*TypeInfo{}
	for i, pt := range params {
		if pt != nil && i < len(x.Args) {
			if at := c.cr.TypeOf[x.Args[i].Value]; at != nil && !mentionsTypeParam(at) {
				unifyTypeParams(libraryCollectionViewDeep(pt, 0), at, subst)
			}
		}
	}
	if len(sym.Type.Returns) == 1 {
		if dt := c.cr.ExprTypes[x]; dt != nil && !mentionsTypeParam(dt) {
			unifyTypeParams(libraryCollectionViewDeep(sym.Type.Returns[0], 0), dt, subst)
		}
	}
	if len(subst) == 0 {
		return
	}
	for i, pt := range params {
		if pt == nil || i >= len(x.Args) {
			continue
		}
		ac, ok := x.Args[i].Value.(*parse.CallExpr)
		if !ok || !mentionsTypeParam(c.cr.TypeOf[ac]) {
			continue
		}
		if want := c.substituteInstance(pt, subst); want != nil && !mentionsTypeParam(want) {
			c.recordGenericDest(ac, want)
		}
	}
}

// mentionsTypeParamDeep is mentionsTypeParam through the type arguments
// of every parameterised type, a Result's included.
func mentionsTypeParamDeep(t *TypeInfo, depth int) bool {
	if t == nil || depth > 8 {
		return false
	}
	if mentionsTypeParam(t) {
		return true
	}
	for _, p := range t.Params {
		if mentionsTypeParamDeep(p, depth+1) {
			return true
		}
	}
	return false
}

// isResultShape reports an instance of the universe's Result(T, E): the
// two cases Ok and Err.
func isResultShape(t *TypeInfo) bool {
	return t != nil && t.Kind == TkContract && len(t.Cases) == 2 && t.Cases[0].Name == "Ok" && t.Cases[1].Name == "Err"
}

// collElemOf returns the element type of the List or Set e: its own
// type's element, or, for a bare literal (`List(a, b)` in a position that
// names no element type), the declared type every element shares. An
// element of an untyped numeric type, or two elements of different types,
// name no element type: nil (finding #1148: `last(List(w1, w2))` of
// Word64 elements read its value signed).
func (c *checker) collElemOf(e parse.Expr) *TypeInfo {
	t := LibraryCollectionView(c.cr.TypeOf[e])
	if call, ok := e.(*parse.CallExpr); ok {
		// A yield stream's elements are its yield type (§11.5).
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			sym := c.cr.Overload[call]
			if sym == nil {
				sym = c.cr.Refs[id]
			}
			if sym != nil && sym.Kind == SymFunction && sym.Type != nil && len(sym.Type.Returns) == 1 {
				if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Yields {
					return sym.Type.Returns[0]
				}
			}
		}
	}
	if t != nil && IsText(t) {
		// A String is the List of its code points (§17.3, finding #1175);
		// a yield stream of Strings (above) is a sequence of Strings.
		return typeChar
	}
	if t != nil && t.Kind == TkCollection {
		// A Map's elements are its entries, KeyValue(K, V) (R-17-MAP-9,
		// finding #1026).
		if k, v := mapKeyValue(t); k != nil && v != nil && k.Kind != TkBad && v.Kind != TkBad {
			if kv := c.keyValueType([]*TypeInfo{k, v}); kv != nil {
				return kv
			}
		}
		return nil
	}
	if t != nil && IsRangeValue(t) && t.Elem != nil {
		return t.Elem // a range value's elements (R-09-RANGE-2)
	}
	if t != nil && t.Kind == TkClass {
		if el := c.classIterElem(t); el != nil {
			return el // an Iterable class's (R-06-ITER-1)
		}
	}
	if t != nil && (t.Kind == TkSequence || t.Kind == TkSet) {
		if el := seqElementType(t); el != nil && el.Kind != TkBad {
			return el
		}
	}
	if !isCollLiteral(e) {
		return nil
	}
	call := e.(*parse.CallExpr)
	if id := call.Func.(*parse.IdentExpr); id.Name.Name == "Map" {
		return nil
	}
	var elem *TypeInfo
	for _, a := range call.Args {
		if a.Name.Name != "" || a.KeyExpr != nil {
			return nil
		}
		et := c.cr.TypeOf[a.Value]
		if et == nil || et.Kind == TkBad || isUntypedNumeric(et) || mentionsTypeParam(et) {
			return nil
		}
		if elem == nil {
			elem = et
		} else if !c.sameNominal(elem, et) {
			return nil
		}
	}
	return elem
}

// checkMapLiteralParts binds each key of a Map literal e to the key type
// K, and each value to the value type V, of the Map(K, V) slot `to` it is
// bound to, as a declaration binds its value (R-07-LIT-3, R-07-LIT-4,
// R-02-CONV-1): a key of another type is E_TYPE, a constant key outside K
// is a compile-time range error (R-07-LIT-5). Finding #1147: a key named
// by an identifier (`Map(alice = 30)`) was never typed against K. A
// literal key (`"a" = v`, `1 = v`) carries no expression and is judged by
// the literal rules. Each literal is checked once.
func (c *checker) checkMapLiteralParts(e parse.Expr, to *TypeInfo) {
	call, ok := e.(*parse.CallExpr)
	if !ok || to == nil {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	switch {
	case to.Kind == TkCollection && id.Name.Name == "Map":
	case (to.Kind == TkSequence && id.Name.Name == "List") || (to.Kind == TkSet && id.Name.Name == "Set"):
		c.checkSeqLiteralParts(call, to)
		return
	default:
		return
	}
	if c.mapPartsChecked == nil {
		c.mapPartsChecked = map[*parse.CallExpr]bool{}
	}
	if c.mapPartsChecked[call] {
		return
	}
	c.mapPartsChecked[call] = true
	k, v := mapKeyValue(to)
	for _, a := range call.Args {
		if a.KeyExpr == nil && !a.KeyText {
			continue
		}
		known := k != nil && k.Kind != TkBad && !mentionsTypeParam(k)
		switch {
		case a.KeyExpr != nil && known:
			c.checkBinding(a.KeyExpr, k, "a key of the Map literal")
		case a.KeyString && known && !IsText(k):
			c.errorf(a.Name.Span, "E_TYPE",
				"a key of the Map literal expects %s, got String; there is no implicit conversion (R-02-CONV-1)",
				c.bindTypeName(k))
		case a.KeyText && !a.KeyString && known && (IsText(k) || k.Kind == TkEnum ||
			k.Kind == TkGroup || k.Kind == TkClass || k.Kind == TkSequence || k.Kind == TkChar):
			c.errorf(a.Name.Span, "E_TYPE",
				"a key of the Map literal expects %s, got a number; there is no implicit conversion (R-02-CONV-1)",
				c.bindTypeName(k))
		}
		if v != nil && v.Kind != TkBad && !mentionsTypeParam(v) {
			c.checkBinding(a.Value, v, "a value of the Map literal")
		}
	}
}

// checkSeqLiteralParts binds each element of a List or Set literal to the
// element type of the slot it is bound to (R-07-LIT-10, R-02-CONV-1):
// `List("a")` bound to a List(Small) is E_TYPE (finding #1147 survey; it
// was rejected only by the prover, as an unproven range).
func (c *checker) checkSeqLiteralParts(call *parse.CallExpr, to *TypeInfo) {
	if c.mapPartsChecked == nil {
		c.mapPartsChecked = map[*parse.CallExpr]bool{}
	}
	if c.mapPartsChecked[call] {
		return
	}
	c.mapPartsChecked[call] = true
	el := seqElementType(to)
	if el == nil || el.Kind == TkBad || mentionsTypeParam(el) {
		return
	}
	for _, a := range call.Args {
		if a.Name.Name != "" || a.KeyExpr != nil || a.KeyText || a.From {
			continue
		}
		c.checkBinding(a.Value, el, "an element of the "+call.Func.(*parse.IdentExpr).Name.Name+" literal")
	}
}

// classIterElem is the element type of a class implementing Iterable: the
// yield type of its `iterator` function (R-06-ITER-1), or nil.
func (c *checker) classIterElem(ti *TypeInfo) *TypeInfo {
	return IterableClassElement(c.cr, ti)
}

// IterableClassElement returns the element of a class's checked iterator
// generator. It does not describe the separate next-based Iterator protocol.
func IterableClassElement(cr *CheckResult, ti *TypeInfo) *TypeInfo {
	if sym := IterableClassIterator(cr, ti); sym != nil {
		return sym.Type.Returns[0]
	}
	return nil
}

// IterableClassIterator finds the checked generator for the Iterable class.
func IterableClassIterator(cr *CheckResult, ti *TypeInfo) *Symbol {
	name := DisplayName(cr, ti)
	for n, sym := range cr.Symbols {
		fd, ok := n.(*parse.FunctionDecl)
		if !ok || fd.Name.Name != "iterator" || !fd.Yields || len(fd.Params) != 1 || sym == nil || sym.Type == nil {
			continue
		}
		if len(sym.Type.Params) != 1 || len(sym.Type.Returns) != 1 {
			continue
		}
		if p := sym.Type.Params[0]; p == ti || DisplayName(cr, p) == name {
			return sym
		}
	}
	return nil
}

// recordInstanceCtorArgs re-records the bare collection literals of a
// group constructor bound to a slot of a closed generic instance
// (`leaf: Box(Small) = Box(value = 4, items = List())`) against the
// instance's substituted field types (`List(Small)`), not the generic
// group's open ones (finding #1331).
func (c *checker) recordInstanceCtorArgs(e parse.Expr, to *TypeInfo) {
	call, ok := e.(*parse.CallExpr)
	if !ok || to == nil || to.Kind != TkGroup || mentionsTypeParamDeep(to, 0) {
		return
	}
	base := c.cr.GenericBase(to)
	if base == nil {
		return
	}
	t := c.cr.TypeOf[call]
	if t == nil || (t != base && c.cr.GenericBase(t) != base) {
		return
	}
	for i, a := range call.Args {
		if !c.isBareCollLiteral(a.Value) && !isCollLiteral(a.Value) {
			continue
		}
		var want *TypeInfo
		if a.Name.Name != "" {
			for _, f := range to.Fields {
				if f.Name == a.Name.Name {
					want = f.Type
				}
			}
		} else if i < len(to.Fields) {
			want = to.Fields[i].Type
		}
		if want != nil && !mentionsTypeParamDeep(want, 0) {
			c.recordLiteralColl(a.Value, want)
		}
	}
}

// isListLiteral reports a `List(...)` literal call.
func isListLiteral(e parse.Expr) bool {
	return isCollLiteral(e) && e.(*parse.CallExpr).Func.(*parse.IdentExpr).Name.Name == "List"
}

// knownSeqElem reports a List or Set type whose element type is fixed: not
// missing, not unresolved, not an untyped numeric of literal elements.
func knownSeqElem(t *TypeInfo) bool {
	el := seqElementType(t)
	return el != nil && el.Kind != TkBad && !isUntypedNumeric(el)
}

// concatNeedsContext reports an operand of `&` whose List type nothing in
// it fixes: a List literal naming no element type (`List()`, `List(13, 0)`),
// or a join of such operands.
func (c *checker) concatNeedsContext(e parse.Expr, t *TypeInfo) bool {
	switch e.(type) {
	case *parse.CallExpr:
		return isListLiteral(e) && c.isBareCollLiteral(e)
	case *parse.ConcatExpr:
		return t == nil || t.Kind == TkBad || (t.Kind == TkSequence && !IsText(t) && !knownSeqElem(t))
	}
	return false
}

// concatListContext is the List type that fixes the literal operands of
// the join x (R-02-GLYPH-4: the other operand of `&` is a literal's
// context): the type of an operand whose element type is fixed, else the
// element type the elements of a literal operand share (`List(Byte(9)) &
// List(3, 4)`). nil when no operand needs a context or none gives one
// (a declaration's type may still give it, propagateDeltaCollectionLiteral).
// Findings #2229, #2230.
func (c *checker) concatListContext(x *parse.ConcatExpr, lt, rt *TypeInfo) *TypeInfo {
	if !c.concatNeedsContext(x.Left, lt) && !c.concatNeedsContext(x.Right, rt) {
		return nil
	}
	for _, t := range []*TypeInfo{lt, rt} {
		if t != nil && t.Kind == TkSequence && !IsText(t) && knownSeqElem(t) {
			return t
		}
	}
	for _, e := range []parse.Expr{x.Left, x.Right} {
		if isListLiteral(e) {
			if el := c.collElemOf(e); el != nil && el.Kind != TkBad && !isUntypedNumeric(el) {
				return &TypeInfo{Kind: TkSequence, Elem: el}
			}
		}
	}
	return nil
}

// adoptConcatContext gives the List type ctx to an operand of `&` that
// needs one (concatNeedsContext): a bare List literal is bound to it as a
// declaration's initialiser is (its elements checked against the element
// type, its slot type recorded for the lowerer), and a join passes it to
// its own operands.
func (c *checker) adoptConcatContext(e parse.Expr, ctx *TypeInfo) {
	switch x := e.(type) {
	case *parse.CallExpr:
		if !isListLiteral(x) || !c.isBareCollLiteral(x) {
			return
		}
		c.recordLiteralColl(x, ctx)
		c.propagateDeltaCollectionLiteral(x, ctx)
	case *parse.ConcatExpr:
		if !c.concatNeedsContext(x, c.cr.TypeOf[x]) {
			return
		}
		c.adoptConcatContext(x.Left, ctx)
		c.adoptConcatContext(x.Right, ctx)
		c.cr.TypeOf[x] = ctx
	}
}

// isConcat reports a `&` join.
func isConcat(e parse.Expr) bool {
	_, ok := e.(*parse.ConcatExpr)
	return ok
}
