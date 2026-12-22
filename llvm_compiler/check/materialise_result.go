package check

import "bravac/parse"

// materialiserResult types `to_list(s)` / `s.to_list()` and `to_set` of
// a Core collection, a String, a range or a yield stream by its source:
// the List (the Set) of the source's elements (finding #1215). The call
// carries no type of its own — materialisation is directed by the
// target (§9.6) — and a binding of the wrong type (`flag: Boolean =
// to_list(xs)`) is rejected; typed, ordinary assignability applies (R-02-CONV-1),
// and a List(CodePoint) is a String (R-02-SUBSET-3). A bounded operand's
// to_list / to_set / to_map is its counterpart (R-17-BOUNDED-2). A
// user's function of the name is untouched. Returns nil when the call
// is none of these.
func (c *checker) materialiserResult(x *parse.CallExpr) *TypeInfo {
	var name string
	var operand parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
			return nil
		}
		name, operand = f.Name.Name, x.Args[0].Value
	case *parse.MemberExpr:
		if c.isPackageObject(f.Object) {
			if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
				return nil
			}
			name, operand = f.Member.Name, x.Args[0].Value
		} else {
			if len(x.Args) != 0 {
				return nil
			}
			name, operand = f.Member.Name, f.Object
		}
	default:
		return nil
	}
	if name != "to_list" && name != "to_set" && name != "to_map" {
		return nil
	}
	if sym := c.callTargetSym(x); sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return nil // a user's function of that name
	}
	if sym := c.cr.MethodOverload[x]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return nil
	}
	ot := LibraryCollectionView(c.cr.TypeOf[operand])
	if ot == nil || ot.Kind == TkBad {
		return nil
	}
	if IsBounded(ot) && boundedConversionFits(name, ot) {
		ut := *ot
		ut.BoundedCap = 0
		return &ut // the counterpart (R-17-BOUNDED-2)
	}
	if name == "to_map" {
		return nil // a bounded Map's counterpart only (R-17-BOUNDED-2)
	}
	switch ot.Kind {
	case TkSequence, TkSet, TkCollection:
	default:
		if !IsRangeValue(ot) && c.collElemOf(operand) == nil {
			return nil
		}
	}
	elem := c.collElemOf(operand)
	if elem == nil || elem.Kind == TkBad {
		return nil
	}
	if name == "to_set" {
		return &TypeInfo{Kind: TkSet, Elem: elem}
	}
	return &TypeInfo{Kind: TkSequence, Elem: elem}
}

// universeStubResult types a call of a universe operation the checker
// left without a result type (finding #1215's survey): the measures
// `size(c)` / `length(c)` of a collection or String are Integral, as
// `count(c)` is (§17.3: "as count(s) does"); `image(v)` and
// `to_string(v)` are a String; `abs(x)` of a number is x's type
// (§17.1 `abs(x: T: Numeric) return T`). Untyped, a binding of any
// type accepted the call. Returns nil for any other call, and for a
// declared function of these names (a user's or a Core package's,
// typed by its declaration).
func (c *checker) universeStubResult(x *parse.CallExpr) *TypeInfo {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || len(x.Args) == 0 || x.Args[0].Name.Name != "" {
		return nil
	}
	if len(x.Args) != 1 && id.Name.Name != "min" && id.Name.Name != "max" {
		return nil
	}
	sym := c.cr.Overload[x]
	if sym == nil {
		sym = c.cr.Refs[id]
	}
	if sym == nil || sym.Kind != SymFunction || sym.Decl != nil || sym.Scope == nil || sym.Scope.Kind != ScopeUniverse {
		return nil
	}
	at := c.cr.TypeOf[x.Args[0].Value]
	if at == nil || at.Kind == TkBad {
		return nil
	}
	switch id.Name.Name {
	case "size", "length":
		switch LibraryCollectionView(at).Kind {
		case TkSequence, TkSet, TkCollection:
			return typeIntegral
		}
	case "image", "to_string":
		return typeString
	case "abs":
		switch at.Kind {
		case TkIntegral, TkCountable, TkRange, TkReal, TkDecimal:
			return at
		}
	case "min", "max":
		// The scalar form `min(a, b)` keeps its arguments' type (§17.4;
		// FX14: a delta's was untyped and printed its scaled value).
		if len(x.Args) == 2 && !IsRangeValue(at) {
			switch at.Kind {
			case TkIntegral, TkCountable, TkRange, TkByte, TkReal, TkDecimal, TkChar, TkEnum:
				return at
			}
		}
	}
	return nil
}

// methodFormResult types the method form `v.f(args)` of a Core
// collection operation as its free form `f(v, args)` (chain.md, FX7)
// where the checker left it untyped (finding #1215's survey: a binding
// of any type accepted `items.count()`, `items.first()`, `m.keys()`):
// count / length / size are Integral; contains / any / all / is_empty
// Boolean; first / last the element (a Map's entry); keys / values the
// List of a Map's keys / values; merge the receiver's type; reverse (of an
// unbounded receiver) the List of the elements a binding of the free
// form's stream holds (R-17-QUERY-20). A user's method of the
// name, and a receiver that is not a Core collection or String, are
// left alone.
func (c *checker) methodFormResult(x *parse.CallExpr) *TypeInfo {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || c.isPackageObject(mem.Object) {
		return nil
	}
	if sym := c.callTargetSym(x); sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return nil
	}
	if sym := c.cr.MethodOverload[x]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return nil
	}
	rt := LibraryCollectionView(c.cr.TypeOf[mem.Object])
	if rt == nil {
		return nil
	}
	switch rt.Kind {
	case TkSequence, TkSet, TkCollection:
	default:
		// Another Iterable (a range value, an Iterable class object, a
		// yield stream) is a Query source (§17.2, FX8): Query's own
		// operations only.
		if !IsRangeValue(rt) && c.collElemOf(mem.Object) == nil {
			return nil
		}
		switch mem.Member.Name {
		case "count", "contains", "any", "all", "first", "last", "reverse":
		default:
			return nil
		}
	}
	switch mem.Member.Name {
	case "count", "length", "size":
		if len(x.Args) == 0 {
			return typeIntegral
		}
	case "contains", "any", "all":
		if len(x.Args) == 1 {
			return typeBoolean
		}
	case "is_empty":
		if len(x.Args) == 0 {
			return typeBoolean
		}
	case "first", "last":
		if len(x.Args) == 0 {
			if el := c.collElemOf(mem.Object); el != nil && el.Kind != TkBad {
				return el
			}
		}
	case "keys", "values":
		if rt.Kind == TkCollection && len(x.Args) == 0 {
			k, v := mapKeyValue(rt)
			el := k
			if mem.Member.Name == "values" {
				el = v
			}
			if el != nil && el.Kind != TkBad {
				return &TypeInfo{Kind: TkSequence, Elem: el}
			}
		}
	case "merge":
		if len(x.Args) >= 1 {
			return c.cr.TypeOf[mem.Object]
		}
	case "reverse":
		if len(x.Args) == 0 && !IsBounded(rt) {
			if el := c.collElemOf(mem.Object); el != nil && el.Kind != TkBad {
				// The List of the elements, which a binding of the
				// free form's stream holds (Query's reverse,
				// R-17-QUERY-20; a bounded receiver's is
				// boundedMethodResult's).
				return &TypeInfo{Kind: TkSequence, Elem: el}
			}
		}
	}
	return nil
}
