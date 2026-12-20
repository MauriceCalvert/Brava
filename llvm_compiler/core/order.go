package core

import (
	"bravac/check"
	"bravac/parse"
	"bravac/scan"
	"slices"
)

// Derived ordering of groups (R-04-CONTRACT-6, finding #477; rationale 27 §4,
// "Derived `==` and `<`").
//
// `<` `<=` `>` `>=` on a group with a derived `Comparable(f1, …, fn)` become
// calls of generated core functions `lt'G` / `le'G`, lexicographic over the
// listed fields in the listed order, each field compared by its own order
// (a nested derived group by its own generated function).
//
// A Set element or Map key of such a group is ordered by the core itself:
// Lean's `cmpVal` orders records lexicographically over their fields in their
// stored order, and the translation lays out a derived-Comparable group with
// its listed fields first, in the listed order (`layout`). The two orders
// agree when the list covers every field, which a key type needs anyway
// (an order consistent with `==`, R-07-COLL-KEY-1 / R-06-HASH-6); a key whose
// list leaves a field out is rejected (`keyOrdered`).

// groupDecl is the declaration of a group type, or nil.
func (t *translator) groupDecl(ti *check.TypeInfo) *parse.GroupDecl {
	if gd, ok := t.gdecl[ti]; ok {
		return gd
	}
	var gd *parse.GroupDecl
	if sym := t.cr.SymbolForType(ti); sym != nil {
		gd, _ = sym.Decl.(*parse.GroupDecl)
	}
	if gd == nil {
		for _, s := range t.cr.Refs {
			if s != nil && s.Kind == check.SymType && s.Type == ti {
				if d, ok := s.Decl.(*parse.GroupDecl); ok {
					gd = d
					break
				}
			}
		}
	}
	if gd == nil {
		for _, cr := range t.otherCRs {
			if sym := cr.SymbolForType(ti); sym != nil {
				if d, ok := sym.Decl.(*parse.GroupDecl); ok {
					gd = d
					t.gdeclCR[gd] = cr
					break
				}
			}
		}
	}
	t.gdecl[ti] = gd
	return gd
}

// derives returns the field list of the group's derived contract `name`
// (nil for a contract with no list) and whether the group derives it.
func (t *translator) derives(ti *check.TypeInfo, name string) ([]string, bool) {
	gd := t.groupDecl(ti)
	if gd == nil || gd.Derives == nil {
		return nil, false
	}
	for _, it := range gd.Derives.Contracts {
		var cn string
		switch c := it.Contract.(type) {
		case *parse.NamedType:
			if len(c.Name) > 0 {
				cn = c.Name[len(c.Name)-1].Name
			}
		}
		if cn != name {
			continue
		}
		var fs []string
		for _, f := range it.Fields {
			fs = append(fs, f.Name)
		}
		return fs, true
	}
	return nil, false
}

// orderFields: the fields a derived `Comparable` compares, in comparison
// order — the listed ones, or every field in declaration order when the
// clause has no list. ok is false for a group with no derived `Comparable`
// or a list naming an unknown field.
func (t *translator) orderFields(ti *check.TypeInfo) ([]check.Field, bool) {
	if ti == nil || ti.Kind != check.TkGroup {
		return nil, false
	}
	names, ok := t.derives(ti, "Comparable")
	if !ok {
		return nil, false
	}
	if len(names) == 0 {
		return ti.Fields, true
	}
	out := make([]check.Field, 0, len(names))
	for _, n := range names {
		found := false
		for _, f := range ti.Fields {
			if f.Name == n {
				out, found = append(out, f), true
				break
			}
		}
		if !found {
			return nil, false
		}
	}
	return out, true
}

// layout: the order of a group's fields in its core record — the fields of
// its derived `Comparable` list first, in that order, then the rest in
// declaration order. Field order is not observable in the core (fields are
// read by name; R-04-CONTRACT-6: reordering the declaration does not change
// the order), so this only makes the core's record order the derived one.
func (t *translator) layout(ti *check.TypeInfo) []check.Field {
	ord, ok := t.orderFields(ti)
	if !ok {
		return ti.Fields
	}
	out := append([]check.Field(nil), ord...)
	in := map[string]bool{}
	for _, f := range ord {
		in[f.Name] = true
	}
	for _, f := range ti.Fields {
		if !in[f.Name] {
			out = append(out, f)
		}
	}
	return out
}

// keyOrdered: a type the core's own order (`cmpVal`, `Ty.ordered`) orders
// as Brava orders it — an ordered scalar, or a group whose derived
// `Comparable` covers every field (so it is the record order of `layout`),
// whose equality is structural (no `Equatable` list leaving a field out),
// and whose fields are key-ordered too.
func (t *translator) keyOrdered(ti *check.TypeInfo) bool {
	if !t.proof && ti != nil {
		// the core orders decimals (`Ty.ordered`); a Set element or Map key may be one
		switch ti.Kind {
		case check.TkDecimal:
			return true
		case check.TkSequence:
			return t.keyOrdered(typeArg(ti, ti.Elem, 0))
		}
	}
	if ordered(ti) {
		return true
	}
	if !t.proof && ti != nil && ti.Kind == check.TkClass {
		return t.classKeyLayout(ti) != nil
	}
	if ti == nil || ti.Kind != check.TkGroup || !t.plainGroup(ti) {
		return false
	}
	ord, ok := t.orderFields(ti)
	if !ok || len(ord) != len(ti.Fields) {
		return false
	}
	if eq, ok := t.derives(ti, "Equatable"); ok && len(eq) > 0 && len(eq) != len(ti.Fields) {
		return false
	}
	for _, f := range ti.Fields {
		if !t.keyOrdered(f.Type) {
			return false
		}
	}
	return true
}

// classKeyLayout recognises a pure projection that compares every scalar field
// exactly once. The returned field order is also the order of the Core record.
func (t *translator) classKeyLayout(ti *check.TypeInfo) []check.Field {
	c := t.classOf(ti)
	if c == nil || c.releasable || ti.InstanceOf != nil || len(ti.Fields) == 0 {
		return nil
	}
	saved := t.cr
	t.cr = c.checked
	defer func() { t.cr = saved }()
	for _, field := range ti.Fields {
		if field.Type == nil || (!ordered(field.Type) && field.Type.Kind != check.TkDecimal) {
			return nil
		}
	}
	var key *parse.FunctionDecl
	var result *check.TypeInfo
	for _, member := range slices.Concat(c.decl.Public, c.decl.Private) {
		fd, ok := member.(*parse.FunctionDecl)
		if !ok {
			continue
		}
		if fd.Name.Name != "equality_key" && fd.Name.Name != "order_key" {
			continue
		}
		sym := t.cr.Symbols[fd]
		if sym == nil || sym.Type == nil || len(sym.Type.Params) != 1 || sym.Type.Params[0] != ti {
			continue
		}
		if fd.Name.Name == "equality_key" || key != nil ||
			len(sym.Type.Returns) != 1 || sym.Type.Returns[0] == nil {
			return nil
		}
		key, result = fd, sym.Type.Returns[0]
	}
	if key == nil || key.Body == nil || len(key.Params) != 1 || key.Params[0].Mutable ||
		len(key.Locals) != 0 || len(key.Body.Stmts) != 1 {
		return nil
	}
	for _, r := range key.Requires {
		if _, ok := r.(*parse.NoneLit); !ok {
			return nil
		}
	}
	for _, e := range key.Ensures {
		if _, ok := e.(*parse.NoneLit); !ok {
			return nil
		}
	}
	ret, ok := key.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return nil
	}
	if len(ti.Fields) == 1 {
		field := ti.Fields[0]
		if keyFieldOrderPreserved(field.Type, result) && t.keyField(ret.Values[0], key, result) == field.Name {
			return ti.Fields
		}
	}
	return t.keyGroupLayout(ret.Values[0], key, result, ti.Fields)
}

// keyGroupLayout reads the class fields in the order of the result group's
// derived comparison, accepting only a permutation with the same value order.
func (t *translator) keyGroupLayout(e parse.Expr, key *parse.FunctionDecl, group *check.TypeInfo, fields []check.Field) []check.Field {
	call, ok := e.(*parse.CallExpr)
	if !ok || group.Kind != check.TkGroup || len(group.Fields) != len(fields) || len(call.Args) != len(fields) {
		return nil
	}
	sym, _ := t.calleeSym(call)
	if sym == nil || sym.Kind != check.SymType || sym.Type != group {
		return nil
	}
	order, ok := t.orderFields(group)
	if !ok || len(order) != len(fields) {
		return nil
	}
	args := make(map[string]parse.Expr, len(fields))
	for i, a := range call.Args {
		if a.Mutable || a.From || a.KeyExpr != nil {
			return nil
		}
		name := a.Name.Name
		if name == "" {
			name = group.Fields[i].Name
		}
		args[name] = a.Value
	}
	remaining := make(map[string]check.Field, len(fields))
	for _, field := range fields {
		remaining[field.Name] = field
	}
	layout := make([]check.Field, 0, len(fields))
	for _, f := range order {
		name := t.keyField(args[f.Name], key, f.Type)
		source, ok := remaining[name]
		if !ok || !keyFieldOrderPreserved(source.Type, f.Type) {
			return nil
		}
		layout = append(layout, source)
		delete(remaining, name)
	}
	if !t.keyOrdered(group) {
		return nil
	}
	return layout
}

// keyFieldOrderPreserved accepts identity and an exact declared integer
// widening. Such a widening preserves both equality and numeric order.
func keyFieldOrderPreserved(source, target *check.TypeInfo) bool {
	if source == nil || target == nil {
		return false
	}
	if source == target {
		return true
	}
	if source.Kind != check.TkRange || target.Kind != check.TkRange ||
		!source.BoundsExact || !target.BoundsExact ||
		source.Low < target.Low || source.High > target.High {
		return false
	}
	for parent := source.Parent; parent != nil && parent.Kind == check.TkRange; parent = parent.Parent {
		if parent == target {
			return true
		}
	}
	return false
}

// keyField identifies a field read from the checked receiver, with an
// optional explicit integer conversion to the expected projection type.
func (t *translator) keyField(e parse.Expr, key *parse.FunctionDecl, target *check.TypeInfo) string {
	if target != nil {
		if arg, ok := t.bindingConversion(e, target); ok {
			e = arg
		}
	}
	sel, ok := e.(*parse.MemberExpr)
	if !ok {
		return ""
	}
	id, ok := sel.Object.(*parse.IdentExpr)
	if !ok {
		return ""
	}
	param := t.cr.Refs[id]
	if param == nil || param.Kind != check.SymParameter || param.Decl != key {
		return ""
	}
	return sel.Member.Name
}

// derivedGroup: the group type of an operand of `<` with a derived
// `Comparable`, or nil.
func (t *translator) derivedGroup(e parse.Expr) *check.TypeInfo {
	ti := t.typeOf(e)
	if ti == nil {
		if c, ok := e.(*parse.CallExpr); ok && len(c.Args) == 1 {
			if sym, name := t.calleeSym(c); (name == "first" || name == "last") && (sym == nil || t.fnName[declFn(sym)] == "") {
				if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == check.TkSequence {
					ti = typeArg(at, at.Elem, 0)
				}
			}
		}
	}
	if _, ok := t.orderFields(ti); ok {
		return ti
	}
	return nil
}

// orderFn returns the core name of the generated comparison of group gt —
// `lt'G` (strict) or `le'G` — generating it on first use.
func (t *translator) orderFn(gt *check.TypeInfo, strict bool, at parse.Node) string {
	prefix := "le'"
	if strict {
		prefix = "lt'"
	}
	name := prefix + t.nameOf(gt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	if !t.plainGroup(gt) {
		t.unsupported(at, "an ordering comparison of a generic group instance")
		return name
	}
	ty := t.ty(gt, at)
	a, b := eVar("a"), eVar("b")
	var body []T
	if !strict {
		// a <= b is not (b < a); a and b are values here, so the swap does
		// not change any evaluation order.
		body = []T{sRet(ePrim("not", eCall(t.orderFn(gt, true, at), []T{b, a})))}
	} else {
		ord, _ := t.orderFields(gt)
		for _, f := range ord {
			x, y := eField(a, f.Name), eField(b, f.Name)
			less := func(l, r T) T { return t.fieldLess(f.Type, l, r, at) }
			body = append(body,
				sCond(less(x, y), []T{sRet(eVal(valBool(true)))}, nil),
				sCond(less(y, x), []T{sRet(eVal(valBool(false)))}, nil))
		}
		body = append(body, sRet(eVal(valBool(false))))
	}
	t.gen = append(t.gen, fn(name, []T{param("a", ty, false), param("b", ty, false)}, tyBoolean, nil, nil, body))
	return name
}

// fieldLess: `l < r` for two values of a field's type.
func (t *translator) fieldLess(ft *check.TypeInfo, l, r T, at parse.Node) T {
	if ordered(ft) || (!t.proof && (kindOf(ft) != nkNone)) {
		return ePrim("lt", l, r)
	}
	if _, ok := t.orderFields(ft); ok {
		return eCall(t.orderFn(ft, true, at), []T{l, r})
	}
	if !t.proof {
		if k := t.orderKeyForType(ft); k != "" {
			// a class ordered by its `order_key` (R-06-HASH-4)
			return ePrim("lt", eCall(k, []T{l}), eCall(k, []T{r}))
		}
	}
	if !t.proof && ft != nil && ft.Kind == check.TkSequence && t.keyOrdered(typeArg(ft, ft.Elem, 0)) {
		// a List of ordered elements: the core's lexicographic order (R-17-LIST-9), a prefix first
		return ePrim("lt", l, r)
	}
	name := "<unresolved>"
	if ft != nil {
		name = check.DisplayName(t.cr, ft)
	}
	if t.proof {
		// proof mode: a Boolean of no known value (comparing raises no logic
		// panic); the generated function must stay a well-formed term
		return eOpaque(tyBoolean, []T{l, r}, "a derived `Comparable` over a field of type "+name, "", true)
	}
	t.unsupported(at, "a derived `Comparable` over a field of type %s", name)
	return bad
}

// groupOrder lowers an ordering comparison of two derived-Comparable group
// values. Like the scalar case, `a > b` is `not (a <= b)`: the operands keep
// their evaluation order.
func (t *translator) groupOrder(x *parse.BinaryExpr, gt *check.TypeInfo, l, r T) T {
	args := []T{l, r}
	switch x.Op {
	case scan.LT:
		return eCall(t.orderFn(gt, true, x), args)
	case scan.LTEQ:
		return eCall(t.orderFn(gt, false, x), args)
	case scan.GT:
		return ePrim("not", eCall(t.orderFn(gt, false, x), args))
	default:
		return ePrim("not", eCall(t.orderFn(gt, true, x), args))
	}
}

// orderKeyOf: the core function of the order key of two class
// operands of one class with a derived order (R-06-HASH-4: `a < b` is
// `order_key(a) < order_key(b)`, and `>`, `<=`, `>=` follow from `<`), when
// the key is an integer (run mode: any ordered scalar), so the operator compares the two keys (finding
// #828). "" otherwise.
func (t *translator) orderKeyOf(a, b parse.Expr) string {
	if t.proof && t.px == nil {
		return ""
	}
	at, bt := t.typeOf(a), t.typeOf(b)
	if at == nil || at != bt {
		return ""
	}
	return t.orderKeyForType(at)
}

// orderKeyForType: the `order_key` function of the class at (R-06-HASH-4), as a core function name, or "".
func (t *translator) orderKeyForType(at *check.TypeInfo) string {
	if t.proof && t.px == nil {
		return ""
	}
	if at == nil || at.Kind != check.TkClass || at.InstanceOf != nil {
		return ""
	}
	key := func(fd *parse.FunctionDecl, cr *check.CheckResult) bool {
		if fd.Name.Name != "order_key" || len(fd.Params) != 1 || cr == nil {
			return false
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) != 1 ||
			sym.Type.Params[0] != at || len(sym.Type.Returns) != 1 {
			return false
		}
		k := sym.Type.Returns[0]
		return k != nil && (k.Kind == check.TkRange || k.Kind == check.TkIntegral || !t.proof && t.keyOrdered(k))
	}
	for fd, name := range t.fnName {
		if key(fd, t.cr) {
			if !t.proof {
				// the callee is emitted with the unit (equalityKey does the same)
				if core, ok := t.callee(fd); ok {
					return core
				}
			}
			return name
		}
	}
	if t.px == nil {
		if t.proof {
			return ""
		}
		// run mode: the `order_key` of a class another unit declares (Clock's Duration), emitted
		// with the unit like the function a call reaches
		for fd, cr := range t.others {
			if key(fd, cr) {
				if core, ok := t.callee(fd); ok {
					return core
				}
			}
		}
		return ""
	}
	for fd, cr := range t.px.others {
		if key(fd, cr) {
			return t.extern(fd)
		}
	}
	return ""
}
