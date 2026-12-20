package check

import (
	"fmt"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// The element type of a Query chain step in method form (finding #1217).
//
// A lazy step written as a method (`items.where(it > 10)`,
// `items.take(2)`, `items.select(score)`) is typed by no declaration the
// checker binds: the DSL lowers it in place. Untyped, its stream bound to
// any slot — a `List(Tiny)` from a `List(Whole)` source held values
// outside Tiny once built without the proof layer, and a `String` or a
// `List(Point)` accepted it too. The free form `where(items, p)` binds
// through Query's declaration (`yield T`) and so already met R-02-VAR-1.
//
// The rule is the one every collection binding follows (R-02-VAR-1,
// invariance): a step that keeps its source's elements (where, take,
// skip, distinct, order_by, …) gives a stream of the source's element
// type, which binds only to a List, Set, bounded collection, Map (of
// KeyValue entries), Iterable(T) or String of exactly that element type.
// A `select` bound directly to the slot makes its elements there: its
// projection binds to the slot's element type as each element of a List
// literal does (R-02-SUBTYPE_ASSIGN-1: a narrower type of the chain
// widens; R-02-SUBTYPE_ASSIGN-4: an exact intermediate such as
// `it + 1` is committed with a run-time range check, recorded in
// CheckResult.SelectNarrow for the lowering). A select whose stream
// another step consumes first gives that step elements of the
// projection's own type, so an exact-intermediate projection there has
// no element type to bind and is E_TYPE: convert it explicitly
// (`select(Small(it + 1))`); so are the elements of an Integral range
// (`(1..20).where(…)`): give the range a type (`Small(1)..Small(20)`).

// pipelineKeepOps are the lazy steps whose elements are their source's.
var pipelineKeepOps = map[string]bool{
	"where": true, "take": true, "skip": true, "distinct": true, "distinct_by": true,
	"order_by": true, "order_by_descending": true, "then_by": true,
	"take_while": true, "skip_while": true, "reverse": true,
	"union": true, "intersect": true, "difference": true,
}

// pipeElem describes the stream of an untyped Query step.
type pipeElem struct {
	el *TypeInfo // the element type (nil for a top select's projection)
	// sel is the select bound directly to the slot (the step itself):
	// its projection proj binds element-wise, its source elements are src.
	sel  *parse.CallExpr
	proj parse.Expr
	src  *TypeInfo
	// courierInside: an inner select's projection is an exact
	// intermediate, so the stream's elements have no type.
	courierInside bool
}

// pipelineStep reports whether e is a Core Query step in method form
// (or an `xs.at(keys)` selection) the checker leaves untyped, and the
// step's name and source.
func (c *checker) pipelineStep(e parse.Expr) (name string, src parse.Expr, call *parse.CallExpr, ok bool) {
	if ix, isIx := e.(*parse.IndexExpr); isIx && ix.Via == "at" {
		if t := c.cr.TypeOf[ix]; t != nil && t.Kind != TkBad {
			return "", nil, nil, false
		}
		return "at", ix.Array, nil, true
	}
	x, isCall := e.(*parse.CallExpr)
	if !isCall {
		return "", nil, nil, false
	}
	mem, isMem := x.Func.(*parse.MemberExpr)
	if !isMem || c.isPackageObject(mem.Object) {
		return "", nil, nil, false
	}
	n := mem.Member.Name
	if !pipelineKeepOps[n] && n != "select" && n != "chunk" && n != "windows" && n != "flat_map" {
		return "", nil, nil, false
	}
	// A user's method of the name keeps its declaration.
	if sym := c.callTargetSym(x); sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return "", nil, nil, false
	}
	if sym := c.cr.MethodOverload[x]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return "", nil, nil, false
	}
	// A step typed by the checker (a bounded receiver's, a Set's or a
	// String's own operation) is judged by that type.
	if t := c.cr.TypeOf[x]; t != nil && t.Kind != TkBad {
		return "", nil, nil, false
	}
	return n, mem.Object, x, true
}

// pipelineElem describes the stream of the untyped Query step e; ok is
// false when e is no such step or its element type is unknown.
func (c *checker) pipelineElem(e parse.Expr) (pipeElem, bool) {
	name, src, call, isStep := c.pipelineStep(e)
	if !isStep {
		return pipeElem{}, false
	}
	// srcElem is the element type of the step's source as a stream
	// another step consumes.
	srcElem := func() (pipeElem, bool) {
		if inner, ok := c.pipelineElem(src); ok {
			if inner.sel != nil {
				// The inner select's elements are its projection's own.
				pt := c.projectionType(inner.proj, inner.src)
				if c.isExactIntermediate(inner.proj, inner.src) {
					return pipeElem{courierInside: true}, true
				}
				if pt == nil || pt.Kind == TkBad || pt.Kind == TkFunc || mentionsTypeParam(pt) {
					return pipeElem{}, false
				}
				return pipeElem{el: pt}, true
			}
			return inner, true
		}
		if _, _, _, inner := c.pipelineStep(src); inner {
			return pipeElem{}, false // an inner step of unknown element
		}
		el := c.collElemOf(src)
		if el == nil || el.Kind == TkBad || mentionsTypeParam(el) {
			return pipeElem{}, false
		}
		return pipeElem{el: el}, true
	}
	switch {
	case name == "at" || pipelineKeepOps[name]:
		s, ok := srcElem()
		if ok && s.el != nil && isCourierType(s.el) {
			// An Integral range's elements (`(1..20).where(…)`) are exact
			// intermediates: no element type to bind.
			return pipeElem{courierInside: true}, true
		}
		return s, ok
	case name == "chunk" || name == "windows":
		s, ok := srcElem()
		if !ok || s.courierInside {
			return s, ok
		}
		if s.el != nil && isCourierType(s.el) {
			return pipeElem{courierInside: true}, true
		}
		return pipeElem{el: &TypeInfo{Kind: TkSequence, Elem: s.el}}, true
	case name == "select":
		if len(call.Args) != 1 || call.Args[0].Value == nil {
			return pipeElem{}, false
		}
		s, ok := srcElem()
		if !ok || s.courierInside {
			return s, ok
		}
		proj := call.Args[0].Value
		if !c.isExactIntermediate(proj, s.el) {
			pt := c.projectionType(proj, s.el)
			if pt == nil || pt.Kind == TkBad || pt.Kind == TkFunc || mentionsTypeParam(pt) {
				return pipeElem{}, false
			}
		}
		return pipeElem{sel: call, proj: proj, src: s.el}, true
	case name == "flat_map":
		if len(call.Args) != 1 {
			return pipeElem{}, false
		}
		el := c.collElemOf(call.Args[0].Value)
		if el == nil || el.Kind == TkBad || mentionsTypeParam(el) {
			return pipeElem{}, false
		}
		return pipeElem{el: el}, true
	}
	return pipeElem{}, false
}

// pipelineBinds judges the binding of the untyped Query step e to a slot
// of type to (finding #1217). handled is false when e is no such step or
// its element type is unknown.
func (c *checker) pipelineBinds(e parse.Expr, to *TypeInfo) (ok, handled bool) {
	if to == nil || to.Kind == TkBad {
		return false, false
	}
	pe, known := c.pipelineElem(e)
	if !known {
		return false, false
	}
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem // the implicit optional promotion of the collection
	}
	var want *TypeInfo
	switch {
	case to.Kind == TkTypeParam || to.Kind == TkContract && !IsIterableContract(c.cr, to):
		return true, true // a generic slot: the generic rules judge it
	case IsIterableContract(c.cr, to):
		want = to.Params[0]
	case to.Kind == TkSequence || to.Kind == TkSet:
		want = seqElementType(to)
	case IsText(to):
		want = typeChar
	case to.Kind == TkCollection:
		if k, v := mapKeyValue(to); k != nil && v != nil {
			want = c.keyValueType([]*TypeInfo{k, v})
		}
	default:
		if lib := LibraryCollectionView(to); lib != nil && lib != to {
			return c.pipelineBinds(e, lib)
		}
		// A single value (R-09-IDX-8), a group, a class: no stream binds.
		return false, true
	}
	if want == nil || want.Kind == TkBad || mentionsTypeParam(want) {
		return true, true
	}
	if pe.courierInside {
		return false, true
	}
	if pe.sel != nil {
		return c.projectionBinds(pe, want), true
	}
	el := pe.el
	if IsText(to) {
		return el.Kind == TkChar && !el.CharSubset, true
	}
	if to.Kind == TkSequence && isEnumSubsetOf(el, want) {
		return true, true // R-02-SUBSET-3, as for a List
	}
	return c.typeArgMatch(el, want), true
}

// projectionBinds judges a select bound directly to a slot of element
// type want: its projection binds there as a List literal's element does.
// An exact intermediate of the integer family commits to an integer
// element type, and one of a delta type to a delta type of the same
// step, each with a run-time range check (recorded for the lowering);
// any other mix of families is E_TYPE (convert explicitly).
func (c *checker) projectionBinds(pe pipeElem, want *TypeInfo) bool {
	if c.isExactIntermediate(pe.proj, pe.src) {
		fam, ok := c.operandFamily(pe.proj, pe.src)
		if !ok {
			return false
		}
		switch tf := bindFamily(want); {
		case fam == nil && tf == "integer":
		case fam != nil && bindFamily(fam) == "integer" && tf == "integer":
		case fam != nil && bindFamily(fam) == "delta" && tf == "delta" && fam.DecScale == want.DecScale:
		case (fam == nil || bindFamily(fam) == "digits") && tf == "digits":
			return true // no stored range to check
		default:
			return false
		}
		c.recordSelectNarrow(pe.sel, want)
		return true
	}
	pt := c.projectionType(pe.proj, pe.src)
	if pt.Kind == TkRef || want.Kind == TkRef {
		return c.typeArgMatch(pt, want)
	}
	return c.bindCompatible(&parse.IdentExpr{}, pt, want)
}

// isExactIntermediate reports whether the projection arg (over elements
// of type elem) is an exact intermediate: an arithmetic expression, a
// numeric literal or a named number (isUniversalNumeric), or an
// expression the checker typed as the Integral courier.
func (c *checker) isExactIntermediate(arg parse.Expr, elem *TypeInfo) bool {
	if c.isUniversalNumeric(arg) {
		return true
	}
	pt := c.projectionType(arg, elem)
	return pt != nil && isCourierType(pt)
}

// operandFamily returns the typed numeric operand type of the exact
// intermediate arg (nil when every operand is untyped: a literal, a
// named number, an Integral); ok is false when its operands mix families
// or are not numeric.
func (c *checker) operandFamily(arg parse.Expr, elem *TypeInfo) (*TypeInfo, bool) {
	var found *TypeInfo
	ok := true
	var walk func(e parse.Expr)
	walk = func(e parse.Expr) {
		if !ok {
			return
		}
		switch x := e.(type) {
		case *parse.BinaryExpr:
			if isArithOp(x.Op) {
				walk(x.Left)
				if x.Op != scan.STARSTAR {
					walk(x.Right) // an exponent is a count, not an operand's type
				}
				return
			}
		case *parse.UnaryExpr:
			if x.Op == scan.MINUS || x.Op == scan.PLUS {
				walk(x.X)
				return
			}
		case *parse.IntLiteral, *parse.RealLiteral:
			return
		}
		t := c.projectionType(e, elem)
		if t == nil || t.Kind == TkBad || isUntypedNumeric(t) {
			return
		}
		if !isNumericFamily(bindFamily(t)) {
			ok = false
			return
		}
		if found == nil {
			found = t
			return
		}
		if bindFamily(found) != bindFamily(t) || bindFamily(t) == "delta" && found.DecScale != t.DecScale {
			ok = false
		}
	}
	walk(arg)
	return found, ok
}

// recordSelectNarrow records the element type the exact-intermediate
// projection of the select call is committed to.
func (c *checker) recordSelectNarrow(call *parse.CallExpr, want *TypeInfo) {
	if c.cr.SelectNarrow == nil {
		c.cr.SelectNarrow = map[*parse.CallExpr]*TypeInfo{}
	}
	c.cr.SelectNarrow[call] = want
}

// pipelineDisplay names the stream of the untyped Query step e for a
// diagnostic: `Iterable(E)`.
func (c *checker) pipelineDisplay(e parse.Expr) string {
	pe, ok := c.pipelineElem(e)
	if !ok {
		return ""
	}
	switch {
	case pe.courierInside:
		return "Iterable of exact intermediates (convert the projection, or type the range, explicitly)"
	case pe.sel != nil:
		if c.isExactIntermediate(pe.proj, pe.src) {
			return "Iterable of exact intermediates"
		}
		return "Iterable(" + c.bindTypeName(c.projectionType(pe.proj, pe.src)) + ")"
	}
	return "Iterable(" + c.bindTypeName(pe.el) + ")"
}

// projectionType is the type of a select projection over elements of
// type elem: the element `it`, a field of the element (bare or `it.f`),
// or the expression's own type (ruleQueryAverageReal's reading).
func (c *checker) projectionType(arg parse.Expr, elem *TypeInfo) *TypeInfo {
	if elem != nil {
		switch a := arg.(type) {
		case *parse.IdentExpr:
			if a.Name.Name == "it" && c.cr.Refs[a] == nil {
				return elem
			}
			if c.cr.Refs[a] == nil {
				for _, f := range elem.Fields {
					if f.Name == a.Name.Name {
						return f.Type
					}
				}
			}
		case *parse.MemberExpr:
			if id, ok := a.Object.(*parse.IdentExpr); ok && id.Name.Name == "it" && c.cr.Refs[id] == nil {
				for _, f := range elem.Fields {
					if f.Name == a.Member.Name {
						return f.Type
					}
				}
			}
		}
	}
	return c.cr.TypeOf[arg]
}

// genericCtorMismatch names the instance a generic construction e stands for
// and the member of e that does not bind (finding #1237): the construction
// of a generic group bound to an instance `to` of its base `from` (the
// binding genericCtorBinds judges) is displayed with the type arguments its
// members give, `Box(List(Small))`, not as the bare base, and why names the
// first member whose value does not bind to the member type of `to`. why is
// empty for any other binding.
func (c *checker) genericCtorMismatch(e parse.Expr, from, to *TypeInfo) (got, why string) {
	call, isCall := e.(*parse.CallExpr)
	if !isCall || from == nil || to == nil || from.Kind != TkGroup || to.Kind != TkGroup || from == to ||
		c.cr.GenericBase(to) != from || c.cr.GenericBase(from) != nil || len(to.Params) == 0 {
		return "", ""
	}
	if _, isIdent := call.Func.(*parse.IdentExpr); !isIdent {
		return "", ""
	}
	field := func(fs []Field, name string) *TypeInfo {
		for _, f := range fs {
			if f.Name == name {
				return f.Type
			}
		}
		return nil
	}
	show := func(ti *TypeInfo) string {
		if IsBounded(ti) {
			return c.boundedTypeName(ti)
		}
		return c.bindTypeName(ti)
	}
	args := make([]string, len(to.Params))
	for i, p := range to.Params {
		args[i] = show(p)
	}
	for _, a := range call.Args {
		if a.Name.Name == "" || a.Value == nil {
			continue
		}
		ft, want, at := field(from.Fields, a.Name.Name), field(to.Fields, a.Name.Name), c.cr.TypeOf[a.Value]
		if ft == nil || want == nil || at == nil || at.Kind == TkBad || ft.Kind != TkTypeParam {
			continue
		}
		if want.Kind == TkRef && want.Elem != nil && at.Kind != TkRef {
			want = want.Elem
		}
		bounded := c.boundedMismatch(a.Value, at, want)
		if !bounded && c.bindCompatible(a.Value, at, want) {
			continue
		}
		for i, p := range to.Params {
			if p == want || len(to.Params) == 1 {
				args[i] = show(at)
				break
			}
		}
		name := to.GenericName
		if name == "" {
			name = c.typeName(from)
		}
		reason := "there is no implicit conversion (R-02-CONV-1)"
		if bounded {
			reason = "a bounded type is distinct from its counterpart (R-17-BOUNDED-2)"
		}
		return name + "(" + strings.Join(args, ", ") + ")",
			fmt.Sprintf("%s member %s expects %s, got %s; %s", name, a.Name.Name, show(want), show(at), reason)
	}
	return "", ""
}

// genericCtorBinds judges the construction e of a generic group (typed by
// its generic base, from) bound to an instance to of that base (finding
// #1217's survey): the construction takes its type arguments from the slot
// (R-04-PARAM-1: `limits: Bounded(Quantity) = Bounded(low = 1, high =
// 100)`), so each member value binds to its member type with those
// arguments substituted, as it would to a member of a plain group: a wider
// named type is E_TYPE, an exact intermediate is range-checked
// (PromoteChecks). Untyped, `Box(val = whole)` bound to a Box(Tiny) held a
// value outside Tiny. handled is false for any other binding.
func (c *checker) genericCtorBinds(e parse.Expr, from, to *TypeInfo) (ok, handled bool) {
	call, isCall := e.(*parse.CallExpr)
	if !isCall || from == nil || to == nil || from.Kind != TkGroup || to.Kind != TkGroup || from == to {
		return false, false
	}
	if c.cr.GenericBase(to) != from || c.cr.GenericBase(from) != nil {
		return false, false
	}
	if _, isIdent := call.Func.(*parse.IdentExpr); !isIdent {
		return false, false
	}
	// A template construction `G(from t, …)` copies t's fields, so it
	// builds t's own instance: binding it to another instance of the same
	// generic group would carry t's member types into the slot
	// (R-04-TEMPLATE-2, finding #2269; #461 accepted the instance).
	if len(call.Args) > 0 && call.Args[0].From {
		tt := c.cr.TypeOf[call.Args[0].Value]
		if tt != nil && tt.Kind != TkBad && tt != to && c.bindTypeName(tt) != c.bindTypeName(to) {
			return false, true
		}
	}
	// The instance's members are the base's with the slot's type
	// arguments substituted (instantiate).
	member := func(fs []Field, name string) *TypeInfo {
		for _, f := range fs {
			if f.Name == name {
				return f.Type
			}
		}
		return nil
	}
	for _, a := range call.Args {
		if a.Name.Name == "" || a.Value == nil {
			continue // a template or positional form is judged elsewhere
		}
		ft := member(from.Fields, a.Name.Name)
		if ft == nil || !mentionsTypeParam(ft) {
			continue
		}
		want := member(to.Fields, a.Name.Name)
		if want == nil || want.Kind == TkBad || mentionsTypeParam(want) {
			continue
		}
		at := c.cr.TypeOf[a.Value]
		if want.Kind == TkRef && want.Elem != nil && (at == nil || at.Kind != TkRef) {
			want = want.Elem // §4.1.1: a bare value initialises an @T member
		}
		if c.boundedMismatch(a.Value, at, want) {
			return false, true // R-17-BOUNDED-2 (finding #1232's survey)
		}
		if !c.bindCompatible(a.Value, at, want) {
			return false, true
		}
		c.noteCollectBind(a.Value, want) // finding #1232
		if at != nil && at.Kind != TkRef {
			c.notePromoteCheck(a.Value, at, want)
		}
	}
	return true, true
}

// isCourierType reports whether t is the Integral courier (an exact
// intermediate, R-02-SUBTYPE_ASSIGN-4) or an untyped real: a value with no
// storage type of its own. Count, a storage type, is not one.
func isCourierType(t *TypeInfo) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case TkIntegral:
		return !IsWord(t) && !IsWide(t) && t.HwBits == 0
	case TkReal:
		return isGenericReal(t)
	}
	return false
}
