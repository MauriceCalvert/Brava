package lower

// DSL element-binding context for Query combinator argument lowering.
// Finding #47 M8a — when a Query DSL combinator method call (where /
// select / order_by / ...) is lowered, the predicate / projection
// argument is evaluated against an implicit "current element" of the
// source iterable. Bare identifiers in that argument resolve as
// fields of the element type (or as the element itself when the
// element type is scalar).
//
// The resolver already runs in DSL-permissive mode inside the
// argument (check/resolve.go:145 dslPermissive); unresolved bare
// identifiers stay un-Ref'd rather than triggering
// E_UNRESOLVED_IDENTIFIER. The lowerer's dsl stack is the corresponding
// run-time piece: it carries the current-element value so lowerIdent
// can emit a field load against it.

import (
	"bravac/check"
	"bravac/parse"
)

// dslContext is one entry in the DSL element-binding stack. Pushed
// before evaluating a DSL combinator's predicate / projection arg
// and popped after.
type dslContext struct {
	// elemTypeName is the source-level element-type name (e.g.
	// "Student", "Index"). lowerDSLIdent uses it to key into
	// l.groupLayouts when resolving a bare field reference. Empty
	// when the element type could not be recovered — bare-identifier
	// resolution falls back to the unresolved-name error in that
	// case.
	elemTypeName string
	// elemType, when non-nil, is the source-level element TypeInfo
	// (used by M8d's alias-form binding and by future kind dispatch).
	elemType *check.TypeInfo
	// elemValue is the current element's IR value: a ptr for group /
	// class elements (the object pointer), an i64 / i8 / double for
	// scalar elements. lowerIdent reads this when it resolves a bare
	// identifier against the element context.
	elemValue value
	// Map two-binder form (§9.6.3 rule 4, finding #302): a Map source
	// binds its entry as `.from(k, v)`. keyName/valName are the binder
	// names; keyValue/keyType carry the key's per-iteration value and
	// resolved type. elemValue/elemType remain the VALUE side (so the
	// implicit `it` over a Map denotes the value, mirroring the
	// single-value combinator surface).
	keyName  string
	valName  string
	keyValue value
	keyType  *check.TypeInfo
	// isMap marks a Map source: its element is the entry, a
	// KeyValue(K, V) (R-17-MAP-9), so `it.key` / `it.value` and the bare
	// fields `key` / `value` (R-09-QUERY-4) name its key and value
	// (finding #594: `it.value` read a field of the value and crashed).
	isMap bool
}

// dslMapEntryField returns the key or value of the current Map entry that
// e names: `it.key`, `it.value` (or through `current`), or a bare `key` /
// `value` that resolves to no symbol.
func (l *lowerer) dslMapEntryField(e parse.Expr) (value, *check.TypeInfo, bool) {
	ctx, ok := l.currentDSL()
	if !ok || !ctx.isMap {
		return value{}, nil, false
	}
	name := ""
	switch x := e.(type) {
	case *parse.IdentExpr:
		if _, hasRef := l.cr.Refs[x]; hasRef {
			return value{}, nil, false
		}
		name = x.Name.Name
	case *parse.MemberExpr:
		obj, ok := x.Object.(*parse.IdentExpr)
		if !ok || (obj.Name.Name != "it" && obj.Name.Name != "current") {
			return value{}, nil, false
		}
		if _, hasRef := l.cr.Refs[obj]; hasRef {
			return value{}, nil, false
		}
		name = x.Member.Name
	default:
		return value{}, nil, false
	}
	switch name {
	case "key":
		return ctx.keyValue, ctx.keyType, true
	case "value":
		return ctx.elemValue, ctx.elemType, true
	}
	return value{}, nil, false
}

func (l *lowerer) pushDSL(ctx dslContext) {
	l.dslStack = append(l.dslStack, ctx)
}

func (l *lowerer) popDSL() {
	l.dslStack = l.dslStack[:len(l.dslStack)-1]
}

func (l *lowerer) currentDSL() (dslContext, bool) {
	if len(l.dslStack) == 0 {
		return dslContext{}, false
	}
	return l.dslStack[len(l.dslStack)-1], true
}

// dslIdentTypeOf returns the effective TypeInfo of a bare identifier
// inside a DSL combinator argument, mirroring lowerDSLIdent's value
// resolution: the element type for the implicit `it` / `current` and
// for the un-Ref'd whole-element alias (#253), or the field's type
// when the name matches a declared field of a group / class element.
// The checker leaves these identifiers un-typed (dslPermissive), so
// lowerBinary's kind dispatch saw nil and fell through to the integer
// compare — a String element predicate compared header POINTERS
// (finding #308). Returns nil when e is not a DSL element reference.
func (l *lowerer) dslIdentTypeOf(e parse.Expr) *check.TypeInfo {
	ctx, ok := l.currentDSL()
	if !ok {
		return nil
	}
	if _, ti, ok := l.dslMapEntryField(e); ok {
		return ti
	}
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	if id.Name.Name == "it" || id.Name.Name == "current" {
		return ctx.elemType
	}
	// Map two-binder form (finding #302).
	if ctx.keyName != "" && id.Name.Name == ctx.keyName {
		return ctx.keyType
	}
	if ctx.valName != "" && id.Name.Name == ctx.valName {
		return ctx.elemType
	}
	if ctx.elemType != nil {
		for i := range ctx.elemType.Fields {
			if ctx.elemType.Fields[i].Name == id.Name.Name {
				return ctx.elemType.Fields[i].Type
			}
		}
	}
	if _, hasRef := l.cr.Refs[id]; !hasRef {
		return ctx.elemType
	}
	return nil
}

// isQueryDSLMethodLower mirrors check.isQueryDSLMethod. Kept private
// to the lower package so the check package stays free of lower-side
// dependencies; the two lists are deliberately identical and changes
// must be paired.
func isQueryDSLMethodLower(name string) bool {
	switch name {
	case "where", "select", "order_by", "order_by_descending", "then_by",
		"group_by",
		"min_by", "max_by",
		"any", "all",
		"take_while", "skip_while",
		"distinct_by", "flat_map":
		return true
	}
	return false
}

// isQueryAggregateLower covers the terminal aggregate operators that
// lowerQueryDSLCall lowers inline rather than routing to the linked
// Query stdlib body. Finding #123 M3: `single` (no argument), `sum`
// and `average` (element-bound projection). `min_by` / `max_by` also
// lower inline but already live in isQueryDSLMethodLower, so they need
// no entry here. These names are NOT in isQueryDSLMethodLower because
// the checker's dslPermissive gate is keyed off that list; `it` (the
// only bound identifier the fixtures use) is tolerated unconditionally
// by isIntrinsicallyResolvedIdent, so the aggregates resolve without
// the permissive push.
func isQueryAggregateLower(name string) bool {
	switch name {
	case "single", "sum", "average", "min", "max":
		return true
	}
	return false
}

// isQueryPassthroughOp covers Query method names that take no
// element-bound argument and lower to either an identity on the
// eager List substrate or a direct runtime call. Distinguished from
// isQueryDSLMethodLower because they need no DSL element-binding
// context push — only a receiver value.
//
// `take(n)` carries a non-element-bound integer argument; it sits
// here rather than alongside the DSL combinators because the arg
// resolves through the normal name-resolution path. Finding #47 M8e
// (2026-05-21).
func isQueryPassthroughOp(name string) bool {
	switch name {
	case "from", "to_list", "to_sequence", "take":
		return true
	}
	return false
}

// sequenceElemType returns the element type of a sequence / iterable
// TypeInfo. Handles TkSequence (List(T)) and TkSet (Set(T)) by
// returning Params[0] for instantiated forms; falls back to Elem for
// the legacy base-type slot. Returns nil for non-sequence shapes or
// uninstantiated bare base types.
func sequenceElemType(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet:
		if len(ti.Params) > 0 && ti.Params[0] != nil {
			return ti.Params[0]
		}
		return ti.Elem
	}
	return nil
}

// receiverElemInfo resolves the element-type name and TypeInfo of a
// DSL combinator receiver. Tries cr.TypeOf and the bound Symbol's
// Type first; on miss, walks the AST of the receiver's declaration
// (TypedVarDecl, parameter) to extract the type-annotation's element
// name and looks it up in the symbol table via cr.Symbols. Returns
// ("", nil) when neither path resolves.
func (l *lowerer) receiverElemInfo(e parse.Expr) (string, *check.TypeInfo) {
	if ti, ok := l.cr.TypeOf[e]; ok && ti != nil {
		if et := sequenceElemType(ti); et != nil {
			return check.DisplayName(l.cr, et), et
		}
		if check.IsRangeValue(ti) { // a range value: its element (finding #1075)
			return check.DisplayName(l.cr, ti.Elem), ti.Elem
		}
		if ti.Kind == check.TkRange {
			return check.DisplayName(l.cr, ti), ti
		}
		// An `Iterable(T)` (a yield function's stream, a lazy selection
		// bound to an Iterable) lowers to the List it accumulates; its
		// element is T (finding #686).
		if et := iterableElemType(l.cr, ti); et != nil {
			return check.DisplayName(l.cr, et), et
		}
	}
	if isYieldCall(l.cr, e) {
		if et := l.yieldElemType(e.(*parse.CallExpr)); et != nil {
			return check.DisplayName(l.cr, et), et
		}
	}
	// A Range receiver — `lo..hi`, `T'range`, or an identifier bound to a
	// Range — iterates its discrete element domain, so the element type is
	// the range subtype itself. Mirrors queryRangeBounds' shapes (query.go)
	// so a range query source dispatches like any other Iterable (#293).
	if rt := l.rangeReceiverElemType(e); rt != nil {
		return check.DisplayName(l.cr, rt), rt
	}
	// Chained DSL receivers: `xs.where(p).order_by(k)` — the
	// element type is preserved across `where` / `order_by` /
	// `to_list` / `to_sequence`, so recurse into the inner
	// receiver. `select` rebinds the element type to the
	// projection's type; that recursion is deferred to a
	// follow-on milestone (QUERY-2's chain happens to terminate
	// with select).
	// A selection `xs.at(keys)` (an IndexExpr, R-09-IDX-13) yields xs's
	// elements, so it carries xs's element type.
	if ix, ok := e.(*parse.IndexExpr); ok && (ix.Via == "at" || ix.Via == "slice") {
		return l.receiverElemInfo(ix.Array)
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if mem, ok := call.Func.(*parse.MemberExpr); ok {
			switch mem.Member.Name {
			case "from",
				"where", "order_by", "order_by_descending", "then_by",
				"reverse", "to_list", "to_sequence",
				"distinct", "distinct_by",
				"skip", "take", "take_while", "skip_while":
				return l.receiverElemInfo(mem.Object)
			}
		}
	}
	// A bare `List(a, b)` / `Set(a, b)` literal names no element type of
	// its own: the type its elements share does (finding #1148).
	if call, ok := e.(*parse.CallExpr); ok {
		if id, ok := call.Func.(*parse.IdentExpr); ok && (id.Name.Name == "List" || id.Name.Name == "Set") && len(call.Args) > 0 {
			var et *check.TypeInfo
			for _, a := range call.Args {
				t := l.cr.TypeOf[a.Value]
				if a.Name.Name != "" || a.KeyExpr != nil || t == nil || t.Kind == check.TkBad ||
					(et != nil && check.DisplayName(l.cr, et) != check.DisplayName(l.cr, t)) {
					et = nil
					break
				}
				et = t
			}
			if et != nil {
				return check.DisplayName(l.cr, et), et
			}
		}
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Type != nil {
			if et := sequenceElemType(sym.Type); et != nil {
				return check.DisplayName(l.cr, et), et
			}
			if et := iterableElemType(l.cr, sym.Type); et != nil {
				return check.DisplayName(l.cr, et), et
			}
		}
		// Fallback: walk the bound declaration's AST type annotation.
		// Mirrors layoutForObject's NameBindStmt fallback (lower.go:900)
		// — the checker's TypeInfo population is patchy for several
		// declaration shapes (notably TypedVarDecl when the element
		// type is in scope as a user group, and function parameters
		// whose container type fails to resolve to a usable TkSequence
		// — sym.Type stays BadType), so the AST is the authoritative
		// source for the spelled-out type name.
		if sym, ok := l.cr.Refs[id]; ok && sym != nil {
			if name := l.elemNameForSym(sym, id.Name.Name); name != "" {
				if ts := l.symbolForTypeName(name); ts != nil && ts.Type != nil {
					return name, ts.Type
				}
				if _, ok := l.groupLayouts[name]; ok {
					return name, nil
				}
			}
		}
	}
	return "", nil
}

// rangeReceiverElemType returns the element type of a range-valued query
// receiver — `lo..hi` (RangeExpr), `T'range` (AttrExpr), or an identifier
// bound to a Range — or nil. The element type is the range subtype itself
// (a discrete scalar domain). Kept in lockstep with queryRangeBounds
// (query.go), which materialises the same three shapes into a seq (#293).
func (l *lowerer) rangeReceiverElemType(e parse.Expr) *check.TypeInfo {
	return l.rangeElemOf(e) // finding #1075: the element of any range value
}

// elemNameForSym extracts the element-type name from the AST type
// annotation bound to a Symbol. TypedVarDecl and MutableVarDecl have
// their type annotation on the Decl directly; function parameters
// (Kind=SymParameter) carry the *parse.FunctionDecl as Decl, so the
// matching Parameter is located by scanning fd.Params for one with
// the given name. Returns "" when the annotation does not match the
// supported `<Container>(<Element>)` shape with a bare-NamedType
// element.
func (l *lowerer) elemNameForSym(sym *check.Symbol, name string) string {
	var te parse.TypeExpr
	switch d := sym.Decl.(type) {
	case *parse.TypedVarDecl:
		te = d.Typ
	case *parse.MutableVarDecl:
		te = d.Typ
	case *parse.FunctionDecl:
		if sym.Kind != check.SymParameter {
			return ""
		}
		for i := range d.Params {
			p := &d.Params[i]
			if p.Name.Name == name {
				te = p.Typ
				break
			}
		}
	}
	return elemNameFromTypeExpr(te)
}

// elemNameFromTypeExpr extracts the element-type name from a type
// expression of shape `<Container>(<Element>)` where Element is a
// bare NamedType. Returns "" for any other shape.
func elemNameFromTypeExpr(te parse.TypeExpr) string {
	pt, ok := te.(*parse.ParamType)
	if !ok || len(pt.Args) == 0 {
		return ""
	}
	nt, ok := pt.Args[0].(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[0].Name
}

// receiverMapInfo resolves a query-chain receiver to its Map source's
// key and value TypeInfos, recursing through the pair-preserving chain
// ops (`from`, `where`). Returns ok=false when the chain does not root
// in a Map(K, V). Part of finding #302 (query-over-Map).
func (l *lowerer) receiverMapInfo(e parse.Expr) (keyTI, valTI *check.TypeInfo, ok bool) {
	if ti := l.cr.TypeOf[e]; ti != nil && ti.Kind == check.TkCollection {
		return mapKeyValTypes(ti)
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym, found := l.cr.Refs[x]; found && sym != nil && sym.Type != nil &&
			sym.Type.Kind == check.TkCollection {
			return mapKeyValTypes(sym.Type)
		}
	case *parse.CallExpr:
		if mem, isMem := x.Func.(*parse.MemberExpr); isMem {
			switch mem.Member.Name {
			case "from", "where":
				return l.receiverMapInfo(mem.Object)
			}
		}
	}
	return nil, nil, false
}

// mapKeyValTypes unpacks a TkCollection TypeInfo's key/value pair
// (instantiated generics carry them on Params).
func mapKeyValTypes(ti *check.TypeInfo) (keyTI, valTI *check.TypeInfo, ok bool) {
	keyTI = ti.Key
	valTI = ti.Value
	if keyTI == nil && len(ti.Params) > 0 {
		keyTI = ti.Params[0]
	}
	if valTI == nil && len(ti.Params) > 1 {
		valTI = ti.Params[1]
	}
	return keyTI, valTI, true
}

// chainFromBinders walks a query-chain receiver to its `.from(...)`
// head and returns the binder names in argument order ("" when the
// chain has no .from). Part of finding #302: the two-binder Map form
// needs the key/value names distinguished at the combinator site.
func chainFromBinders(e parse.Expr) []string {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	if mem.Member.Name == "from" {
		var names []string
		for _, a := range call.Args {
			if id, isID := a.Value.(*parse.IdentExpr); isID {
				names = append(names, id.Name.Name)
			} else {
				names = append(names, "")
			}
		}
		return names
	}
	return chainFromBinders(mem.Object)
}

// symbolForTypeName returns the SymType bound to the given simple
// type name, by scanning the checker's per-Decl Symbol table for a
// SymType whose Name matches. Returns nil on miss. The scan is O(N)
// in the program's declaration count; M8a is the only caller so the
// linear cost is acceptable.
func (l *lowerer) symbolForTypeName(name string) *check.Symbol {
	for _, sym := range l.cr.Symbols {
		if sym != nil && sym.Kind == check.SymType && sym.Name == name {
			return sym
		}
	}
	return nil
}

// iterableElemType returns T of an `Iterable(T)` TypeInfo, else nil.
// Iterable is the one parameterised contract (§17.0), so a contract
// TypeInfo with one parameter is an Iterable.
func iterableElemType(cr *check.CheckResult, ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || ti.Kind != check.TkContract || len(ti.Params) != 1 || ti.Params[0] == nil {
		return nil
	}
	return ti.Params[0]
}

// yieldElemType returns the element type of a single-value yield
// function's stream (`function evs() yield Ev`), else nil.
func (l *lowerer) yieldElemType(call *parse.CallExpr) *check.TypeInfo {
	var sym *check.Symbol
	if ov, ok := l.cr.Overload[call]; ok && ov != nil {
		sym = ov
	} else if id, ok := call.Func.(*parse.IdentExpr); ok {
		sym = l.cr.Refs[id]
	}
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != 1 {
		return nil
	}
	return sym.Type.Returns[0]
}

// dslElemLayout is the layout of the group or class element of the DSL
// context ctx: its type's (an instance of a generic group or class has
// its own cell, inst_layout.go), else the layout its name keys.
func (l *lowerer) dslElemLayout(ctx dslContext) (groupLayout, bool) {
	if ctx.elemType != nil {
		if gl, ok := l.layoutForTypeInfo(ctx.elemType); ok {
			return gl, true
		}
	}
	gl, ok := l.groupLayouts[ctx.elemTypeName]
	return gl, ok
}
