package check

import (
	"fmt"
	"unicode/utf8"

	"bravac/parse"
)

// Bounded collections (§17.1.5, finding #530).
//
// R-17-BOUNDED-1: `Collections` provides BoundedList(T, Capacity),
// BoundedSet(T, Capacity), BoundedMap(K, V, Capacity),
// BoundedPriorityQueue(T, Capacity) (#554) and BoundedString(Capacity),
// whose capacity — a static positive integer, a
// literal or named number, at most MAX_LENGTH — is part of the type.
//
// A bounded type is its counterpart's TypeInfo kind (TkSequence, TkSet,
// TkCollection, TkString) with BoundedCap set, so it has the operations,
// iteration, equality and ordering of the counterpart (R-17-BOUNDED-2)
// and shares its run-time representation. What it adds:
//
//   - distinctness (checkBoundedBinding): a bounded value binds only to
//     the same bounded type; an unbounded value binds to a bounded slot
//     only as a literal (`BoundedList()`, `List(1, 2)`, `"abc"`) whose
//     size fits the capacity — a literal that cannot fit is E_UNPROVEN
//     (R-17-BOUNDED-3), any other counterpart value E_TYPE;
//   - operations keep the type (boundedCallResult): a counterpart
//     operation on a bounded first operand whose declared result is the
//     operand's own family (append, insert, add, put, remove, sort, `&`,
//     …) yields the operand's bounded type, and its size is checked
//     against the capacity where the value is made (cr.BoundedChecks; the
//     lowerer panics RangeOverflow when it does not fit — the run-time
//     form of the R-17-BOUNDED-3 obligation the prover discharges);
//   - to_list / to_set / to_map / to_string give the unbounded
//     counterpart.

// boundedFamilies maps each bounded type name to its counterpart's kind
// and its number of element type arguments (the capacity comes last).
var boundedFamilies = map[string]struct {
	kind  TypeKind
	elems int
}{
	"BoundedList": {TkSequence, 1},
	"BoundedSet":  {TkSet, 1},
	"BoundedMap":  {TkCollection, 2},
	// BoundedString(N) is BoundedList(CodePoint, N) (R-17-BOUNDED-1);
	// TkString tags the family here only, no type has that kind.
	"BoundedString": {TkString, 0},
	// The counterpart is Collections' PriorityQueue class (finding #554).
	"BoundedPriorityQueue": {TkClass, 1},
}

// maxBoundedCapacity is Core's MAX_LENGTH (R-07-COLL-6).
const maxBoundedCapacity = 4_294_967_296

// IsBounded reports whether ti is a bounded collection type.
func IsBounded(ti *TypeInfo) bool { return ti != nil && ti.BoundedCap > 0 }

// MaxFrameStorageWords is the largest element storage, in 8-byte words,
// of a bounded value this compiler holds in frame (or group) storage:
// about 32 KB (R-17-BOUNDED-2). A bounded value above it lives on the
// heap, which the certified no-allocation profile rejects
// (R-14-NOALLOC-3, finding #1480).
const MaxFrameStorageWords = 4096

// BoundedStorageWords is the element storage of the bounded type ti in
// words: Capacity for a BoundedList, BoundedSet and BoundedString,
// 2 x Capacity for a BoundedMap (key and value), 5 x Capacity for a
// BoundedPriorityQueue (a slot and a four-word entry, finding #1530),
// 0 for any other type.
func BoundedStorageWords(ti *TypeInfo) int64 {
	if !IsBounded(ti) {
		return 0
	}
	if v := AsList(ti); IsBounded(v) {
		ti = v
	}
	switch ti.Kind {
	case TkCollection:
		return 2 * ti.BoundedCap
	case TkClass:
		return BoundedPQEntryWords * ti.BoundedCap
	}
	return ti.BoundedCap
}

// BoundedAboveFrameStorage reports a bounded type whose storage exceeds
// MaxFrameStorageWords.
func BoundedAboveFrameStorage(ti *TypeInfo) bool {
	return BoundedStorageWords(ti) > MaxFrameStorageWords
}

// boundedTypeName renders a bounded type for a diagnostic.
func (c *checker) boundedTypeName(ti *TypeInfo) string {
	if !IsBounded(ti) {
		return c.bindTypeName(ti)
	}
	switch ti.Kind {
	case TkSequence:
		if IsText(ti) {
			return fmt.Sprintf("BoundedString(%d)", ti.BoundedCap)
		}
		return fmt.Sprintf("BoundedList(%s, %d)", c.bindTypeName(seqElementType(ti)), ti.BoundedCap)
	case TkSet:
		return fmt.Sprintf("BoundedSet(%s, %d)", c.bindTypeName(seqElementType(ti)), ti.BoundedCap)
	case TkCollection:
		k, v := BadType, BadType
		if len(ti.Params) >= 2 {
			k, v = ti.Params[0], ti.Params[1]
		}
		return fmt.Sprintf("BoundedMap(%s, %s, %d)", c.bindTypeName(k), c.bindTypeName(v), ti.BoundedCap)
	case TkClass:
		el := BadType
		if len(ti.Params) >= 1 {
			el = ti.Params[0]
		}
		return fmt.Sprintf("BoundedPriorityQueue(%s, %d)", c.bindTypeName(el), ti.BoundedCap)
	}
	return c.bindTypeName(ti)
}

// resolveBoundedType resolves `BoundedList(T, Capacity)` & co. in a type
// position, or returns nil when t names no bounded type (a declaration of
// the program's own wins).
func (r *resolver) resolveBoundedType(t *parse.ParamType) *TypeInfo {
	nt, ok := t.Base.(*parse.NamedType)
	if !ok || len(nt.Name) != 1 {
		return nil
	}
	name := nt.Name[0].Name
	fam, ok := boundedFamilies[name]
	if !ok {
		return nil
	}
	if sym := r.scope.Lookup(name); sym == nil || sym.Kind != SymType || !isBoundedUniverseType(sym.Type) {
		return nil
	}
	if pkg := r.scope.Lookup("Collections"); pkg == nil || pkg.Kind != SymPackage {
		r.errorf(parse.NodeSpan(nt), "E_UNRESOLVED_IDENTIFIER",
			"%s is provided by Collections; add `use Collections` (R-17-BOUNDED-1)", name)
		return BadType
	}
	if len(t.Args) != fam.elems+1 {
		r.errorf(parse.NodeSpan(t), "E_TYPE",
			"%s takes %d element type argument(s) and a capacity, got %d argument(s) (R-17-BOUNDED-1)",
			name, fam.elems, len(t.Args))
		return BadType
	}
	capArg := t.Args[len(t.Args)-1]
	capacity, ok := r.boundedCapacity(capArg)
	if !ok {
		r.errorf(parse.NodeSpan(capArg), "E_TYPE",
			"the capacity of %s is a static positive integer — a literal or named number — at most MAX_LENGTH (R-17-BOUNDED-1)", name)
		return BadType
	}
	var counterpart *TypeInfo
	switch fam.kind {
	case TkString:
		return boundedStringType(capacity)
	case TkClass:
		// PriorityQueue(T) is Collections' class (R-17-BOUNDED-1).
		pq := r.scope.Lookup("PriorityQueue")
		if pq == nil || pq.Kind != SymType || pq.Type == nil || pq.Type.Kind != TkClass {
			r.errorf(parse.NodeSpan(nt), "E_UNRESOLVED_IDENTIFIER",
				"%s is the bounded PriorityQueue of Collections; PriorityQueue is not visible (R-17-BOUNDED-1)", name)
			return BadType
		}
		counterpart = instantiate(r.cr, pq.Type, []*TypeInfo{r.resolveTypeExpr(t.Args[0])})
	default:
		base := map[TypeKind]*TypeInfo{TkSequence: typeList, TkSet: typeSet, TkCollection: typeMap}[fam.kind]
		args := make([]*TypeInfo, 0, fam.elems)
		for _, a := range t.Args[:fam.elems] {
			args = append(args, r.resolveTypeExpr(a))
		}
		counterpart = instantiate(r.cr, base, args)
	}
	if counterpart == nil || counterpart.Kind == TkBad {
		return BadType
	}
	bt := *counterpart
	bt.BoundedCap = capacity
	return &bt
}

// isBoundedUniverseType reports the universe's own BoundedList & co.
func isBoundedUniverseType(ti *TypeInfo) bool {
	return ti == typeBoundedList || ti == typeBoundedSet || ti == typeBoundedMap || ti == typeBoundedString ||
		ti == typeBoundedPriorityQueue
}

// boundedCapacity evaluates a capacity argument: a value argument (an
// integer literal or a static expression of named numbers) or a bare
// named number.
func (r *resolver) boundedCapacity(a parse.TypeExpr) (int64, bool) {
	nt, ok := a.(*parse.NamedType)
	if !ok {
		return 0, false
	}
	var e parse.Expr
	switch {
	case nt.Value != nil:
		e = nt.Value
	case len(nt.Name) == 1:
		sym := r.scope.Lookup(nt.Name[0].Name)
		if sym == nil || sym.Kind != SymConstant {
			return 0, false
		}
		e = &parse.IdentExpr{Name: nt.Name[0]}
	default:
		return 0, false
	}
	v, ok := r.resolveRangeBound(e)
	if !ok || v < 1 || v > maxBoundedCapacity {
		return 0, false
	}
	return v, true
}

// boundedFamilyName is the counterpart family of a bounded-capable kind,
// as a declared parameter or result type spells it.
func boundedFamilyName(k TypeKind) string {
	switch k {
	case TkSequence:
		return "List"
	case TkSet:
		return "Set"
	case TkCollection:
		return "Map"
	}
	return ""
}

// typeExprFamily returns the family name a declared type spells
// (`List(T)` → "List", `String` → "String"), or "".
func typeExprFamily(te parse.TypeExpr) string {
	if pt, ok := te.(*parse.ParamType); ok {
		te = pt.Base
	}
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[len(nt.Name)-1].Name
}

// boundedStubOps are the universe's collection operations whose result
// is their first operand's type (R-17-BOUNDED-2).
var boundedStubOps = map[string]bool{
	"append": true, "prepend": true, "insert": true, "put": true,
	"add": true, "remove": true, "reverse": true, "merge": true,
	// PriorityQueue's enqueue, bound through its universe stub (#580).
	"enqueue": true,
}

// boundedConversions give the unbounded counterpart (R-17-BOUNDED-2).
var boundedConversions = map[string]bool{
	"to_list": true, "to_set": true, "to_map": true, "to_string": true,
}

// boundedConversionFits reports whether conversion name applies to the
// bounded type at: to_list a BoundedList, to_set a BoundedSet, to_map a
// BoundedMap, to_string a BoundedString.
func boundedConversionFits(name string, at *TypeInfo) bool {
	switch name {
	case "to_list":
		return at.Kind == TkSequence
	case "to_set":
		return at.Kind == TkSet
	case "to_map":
		return at.Kind == TkCollection
	case "to_string":
		return IsText(at)
	}
	return false
}

// boundedCallResult types a counterpart operation on a bounded operand
// as the operand's bounded type (append(xs, e) on a BoundedList is that
// BoundedList) and records the result for the capacity check; e is a
// call or a `&`.
func (c *checker) boundedCallResult(e parse.Expr, t *TypeInfo) *TypeInfo {
	if _, join := e.(*parse.ConcatExpr); IsBounded(t) && !join {
		return t // (a `&` typed by its bounded operand still records its check)
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if id, ok := call.Func.(*parse.IdentExpr); ok && boundedConversions[id.Name.Name] && len(call.Args) == 1 {
			if at := c.cr.TypeOf[call.Args[0].Value]; IsBounded(at) && boundedConversionFits(id.Name.Name, at) {
				ut := *at
				ut.BoundedCap = 0
				return &ut
			}
		}
	}
	var operand parse.Expr
	if x, ok := e.(*parse.CallExpr); ok {
		if rt, done := c.boundedMethodResult(x, t); done {
			return rt
		}
	}
	switch x := e.(type) {
	case *parse.ConcatExpr:
		operand = x.Left
	case *parse.CallExpr:
		fd := c.siteCallee(x)
		if fd == nil || fd.Body == nil && boundedStubOps[fd.Name.Name] {
			// The universe's collection operations (append, put, …)
			// keep their operand's type.
			// The method form `xs.append(e)` passes its receiver first
			// (§0.4).
			switch f := x.Func.(type) {
			case *parse.IdentExpr:
				if !boundedStubOps[f.Name.Name] || len(x.Args) == 0 {
					return t
				}
				operand = x.Args[0].Value
			case *parse.MemberExpr:
				if !boundedStubOps[f.Member.Name] {
					return t
				}
				if !c.isPackageObject(f.Object) {
					operand = f.Object
				} else if len(x.Args) > 0 {
					operand = x.Args[0].Value
				} else {
					return t
				}
			default:
				return t
			}
			if ot := c.cr.TypeOf[operand]; IsBounded(ot) && (t == nil || t.Kind == TkBad || t.Kind == ot.Kind) {
				t = ot
			}
			break
		}
		if boundedConversions[fd.Name.Name] || len(fd.Params) == 0 || len(fd.Returns) != 1 {
			return t
		}
		fam := typeExprFamily(fd.Params[0].Typ)
		if fam == "" || fam != typeExprFamily(fd.Returns[0]) {
			return t
		}
		operand = c.argForParam(x, fd, 0)
	default:
		return t
	}
	if operand == nil || t == nil || t.Kind == TkBad {
		return t
	}
	ot := c.cr.TypeOf[operand]
	if !IsBounded(ot) || ot.Kind != t.Kind {
		return t
	}
	bt := *t
	bt.BoundedCap = ot.BoundedCap
	if IsText(ot) || t.Kind == TkBad {
		bt = *ot
	}
	if c.cr.BoundedChecks == nil {
		c.cr.BoundedChecks = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.BoundedChecks[e] = &bt
	return &bt
}

// boundedLiteralSize returns the number of elements (code points) of a
// literal that may initialise a bounded slot — `BoundedList()`,
// `List(1, 2)`, `Map("a" = 1)`, `"abc"` — or ok=false for any other
// expression.
func boundedLiteralSize(e parse.Expr) (int64, bool) {
	switch x := e.(type) {
	case *parse.StringLiteral:
		text, ok := parse.GlyphText(x)
		if !ok {
			return 0, false
		}
		return int64(utf8.RuneCountInString(text)), true
	case *parse.CallExpr:
		id, ok := x.Func.(*parse.IdentExpr)
		if !ok {
			return 0, false
		}
		switch id.Name.Name {
		case "List", "Set", "Map", "BoundedList", "BoundedSet", "BoundedMap":
			return int64(len(x.Args)), true
		case "priority_queue":
			// The empty PriorityQueue (R-17-BOUNDED-1, finding #554).
			if len(x.Args) == 0 {
				return 0, true
			}
		}
	}
	return 0, false
}

// checkBoundedBinding judges a binding to or from a bounded type
// (R-17-BOUNDED-2, R-17-BOUNDED-3). It returns true when it reported a
// diagnostic, so the ordinary binding check is skipped.
func (c *checker) checkBoundedBinding(e parse.Expr, from, to *TypeInfo, what string) bool {
	if to != nil && to.Kind == TkRef {
		to = to.Elem
	}
	// A pipeline builds the bounded value its target names (R-09-QUERY-7,
	// the target directs the collect) — a BoundedList, a BoundedSet or a
	// BoundedMap (finding #580): its size is checked against the capacity
	// where it is collected (R-17-BOUNDED-3).
	if IsBounded(to) && (from == nil || !IsBounded(from)) && isPipelineExpr(e) &&
		(to.Kind == TkSequence || to.Kind == TkSet || to.Kind == TkCollection) {
		if c.cr.BoundedChecks == nil {
			c.cr.BoundedChecks = make(map[parse.Expr]*TypeInfo)
		}
		c.cr.BoundedChecks[e] = to
		return false
	}
	if from == nil || to == nil || from.Kind == TkBad || to.Kind == TkBad {
		return false
	}
	if !IsBounded(from) && !IsBounded(to) {
		return false
	}
	if c.isYieldCallExpr(e) {
		// a yield call is typed by its stream's element (a String
		// element is a List): the binding collects the stream, as the
		// ordinary check judges
		return false
	}
	if from.Kind != to.Kind {
		return false // the ordinary check reports it
	}
	// A literal builds the bounded value: it must fit (a literal may
	// already carry the slot's type from its context).
	if IsBounded(to) {
		if n, ok := boundedLiteralSize(e); ok {
			if n <= to.BoundedCap {
				return false
			}
			c.errorf(parse.NodeSpan(e), "E_UNPROVEN",
				"%s holds at most %d, and this literal has %d (R-17-BOUNDED-3)",
				c.boundedTypeName(to), to.BoundedCap, n)
			return true
		}
	}
	if IsBounded(from) && IsBounded(to) && from.BoundedCap == to.BoundedCap {
		return false
	}
	c.errorf(parse.NodeSpan(e), "E_TYPE",
		"%s expects %s, got %s; a bounded type is distinct from its counterpart and from another capacity (R-17-BOUNDED-2)",
		what, c.boundedTypeName(to), c.boundedTypeName(from))
	return true
}

// stringCallResult types a universe collection operation on a String
// operand (append, prepend, insert, remove, merge, reverse, clear, sort):
// a String is the List of its code points (§17.3, R-02-SUBSET-3) and the
// operation keeps its operand's type, as on any List (finding #1175, the
// FX7 sweep: the call was untyped, so its List result bound to anything).
func (c *checker) stringCallResult(e parse.Expr, t *TypeInfo) *TypeInfo {
	x, ok := e.(*parse.CallExpr)
	if !ok {
		return t
	}
	c.stringElementArgs(x)
	if t != nil && t.Kind != TkBad {
		return t
	}
	var operand parse.Expr
	var name string
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[f]
		if sym == nil || sym.Kind != SymFunction || sym.Decl != nil || len(x.Args) == 0 {
			return t
		}
		operand, name = x.Args[0].Value, f.Name.Name
	case *parse.MemberExpr:
		if c.isPackageObject(f.Object) {
			return t
		}
		operand, name = f.Object, f.Member.Name
	default:
		return t
	}
	if !boundedStubOps[name] && name != "clear" && name != "sort" {
		return t
	}
	if ot := c.cr.TypeOf[operand]; ot != nil && IsText(ot) && !c.isYieldCall(operand) {
		return ot
	}
	return t
}

// stringElemArg gives, per Core operation, the position (free form, the
// receiver first) of its element argument.
var stringElemArg = map[string]int{
	"contains": 1, "index_of": 1, "append": 1, "prepend": 1, "insert": 2,
	"first_or": 1, "last_or": 1,
}

// stringElementArgs checks the element argument of a Core operation on a
// String operand: the String's elements are CodePoints (§17.3), so a
// one-glyph literal there is that CodePoint (R-02-GLYPH-4) and any other
// String is E_TYPE (a substring test is not `contains`; finding #1175).
func (c *checker) stringElementArgs(x *parse.CallExpr) {
	var operand parse.Expr
	var name string
	args := x.Args
	shift := 0
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[f]
		if sym == nil || sym.Kind != SymFunction || len(x.Args) == 0 || x.Args[0].Name.Name != "" {
			return
		}
		if sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
			return
		}
		operand, name = x.Args[0].Value, f.Name.Name
	case *parse.MemberExpr:
		if c.isPackageObject(f.Object) {
			return
		}
		operand, name, shift = f.Object, f.Member.Name, 1
	default:
		return
	}
	pos, ok := stringElemArg[name]
	if !ok {
		return
	}
	if ot := c.cr.TypeOf[operand]; ot == nil || !IsText(ot) || c.isYieldCall(operand) {
		return // (a yield stream of Strings is no String)
	}
	i := pos - shift
	if i < 0 || i >= len(args) || args[i].Name.Name != "" {
		return
	}
	a := args[i].Value
	at := c.cr.TypeOf[a]
	if at == nil || !IsText(at) {
		return
	}
	if GlyphLiteralCode(a) >= 0 {
		c.markGlyphLiteral(a, typeChar)
		return
	}
	c.errorf(parse.NodeSpan(a), "E_TYPE",
		"argument of %q on a String expects a CodePoint (a String is the List of its code points, §17.3), got String; there is no implicit conversion (R-02-CONV-1)", name)
}

// InCorePackage reports whether sym is declared in one of the named
// single-segment packages, a class's function included (IsPackageMember
// sees only the package's own declarations).
func InCorePackage(sym *Symbol, pkgs ...string) bool {
	if sym == nil || sym.File == nil || sym.Decl == nil {
		return false
	}
	for _, d := range sym.File.Decls {
		pd, ok := d.(*parse.PackageDecl)
		if !ok || len(pd.Name) != 1 {
			continue
		}
		for _, p := range pkgs {
			if pd.Name[0].Name == p {
				return true
			}
		}
	}
	return false
}

// boundedCountOps are the counterpart operations whose method form keeps a
// bounded receiver's type, as their free form does (R-17-BOUNDED-2: the
// counterpart's operations; chain.md: `v.f(args)` is `f(v, args)`).
var boundedCountOps = map[string]bool{
	"clear": true, "sort": true, "intersect": true, "difference": true, "merge": true,
	"append": true, "prepend": true, "insert": true, "remove": true, "add": true, "put": true,
}

// boundedMethodResult types the two calls whose bounded result the
// general rule misses (FX8): the method form of a counterpart operation on
// a bounded receiver (`bl.clear()`, `bs.intersect(o)`) is the receiver's
// bounded type, as `clear(bl)` is; and `reverse` of a bounded List or Set
// is Query's (§17.2): the List of its elements, never bounded, in both
// forms (a List operation it is not, so R-17-BOUNDED-2 does not keep the
// type). done is false when x is neither.
func (c *checker) boundedMethodResult(x *parse.CallExpr, t *TypeInfo) (*TypeInfo, bool) {
	var name string
	var operand parse.Expr
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		if c.isPackageObject(f.Object) {
			return nil, false
		}
		name, operand = f.Member.Name, f.Object
	case *parse.IdentExpr:
		if len(x.Args) == 0 || x.Args[0].Name.Name != "" {
			return nil, false
		}
		name, operand = f.Name.Name, x.Args[0].Value
	default:
		return nil, false
	}
	ot := c.cr.TypeOf[operand]
	if ot == nil {
		return nil, false
	}
	if sym := c.callTargetSym(x); sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return nil, false // a user's function of that name
	}
	if sym := c.cr.MethodOverload[x]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return nil, false
	}
	if fd := c.calleeDecl(x); name == "reverse" && fd != nil && fd.Yields {
		// Query's reverse is a yield function: its call types as its
		// stream's element (R-11-YIELD-1), the binding reads the stream.
		return nil, false
	}
	if name == "reverse" && IsBounded(ot) && !IsText(ot) && len(x.Args) == map[bool]int{true: 0, false: 1}[isMemberCall(x)] {
		if el := c.collElemOf(operand); el != nil && el.Kind != TkBad {
			return &TypeInfo{Kind: TkSequence, Elem: el}, true
		}
		return nil, false
	}
	if !isMemberCall(x) || !boundedCountOps[name] || !IsBounded(ot) || t == nil {
		return nil, false
	}
	if t.Kind != TkBad && LibraryCollectionView(t).Kind != ot.Kind {
		return nil, false
	}
	bt := *ot
	if c.cr.BoundedChecks == nil {
		c.cr.BoundedChecks = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.BoundedChecks[x] = &bt
	return &bt, true
}

func isMemberCall(x *parse.CallExpr) bool {
	_, ok := x.Func.(*parse.MemberExpr)
	return ok
}

// isYieldCall reports a call of a yield function: its value is its
// stream, which the checker types by the yield type (R-11-YIELD-1).
func (c *checker) isYieldCall(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	fd := c.calleeDecl(call)
	return fd != nil && fd.Yields
}

// boundedMismatch reports a collection value bound across the bounded
// line — a bounded value into its counterpart or another capacity, an
// unbounded one into a bounded slot (R-17-BOUNDED-2) — that no literal,
// pipeline or range builds in place: checkBoundedBinding's rule as a
// predicate, for a binding judged inside another (a generic group's
// member, finding #1232's survey).
func (c *checker) boundedMismatch(e parse.Expr, from, to *TypeInfo) bool {
	from, to = unwrapRef(from), unwrapRef(to)
	if from == nil || to == nil || from.Kind == TkBad || to.Kind == TkBad || (!IsBounded(from) && !IsBounded(to)) {
		return false
	}
	if IsBounded(from) && IsBounded(to) && from.BoundedCap == to.BoundedCap {
		return false
	}
	if IsBounded(to) {
		if _, lit := boundedLiteralSize(e); lit || isPipelineExpr(e) || c.isYieldCallExpr(e) || RangeValueElem(c.cr, e) != nil {
			return false
		}
		if from.Kind == TkClass && c.classTypeListsContract(from, "Iterable") {
			return false
		}
	}
	return from.Kind == to.Kind || IsText(from) && !c.isYieldCallExpr(e)
}

// isYieldCallExpr reports a call of a yield function (typed by its yield
// type, not as a String or collection value).
func (c *checker) isYieldCallExpr(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	fd := c.calleeDecl(call)
	return fd != nil && fd.Yields
}
