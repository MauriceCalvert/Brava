package lower

import (
	"bravac/check"
	"bravac/parse"
)

// builtinCollection is the built-in List, Set or Map type a collection
// class's own type names inside the package that declares it, or ti.
//
// Collections declares `class List(T)`, `class Set(T)` and `class Map(K,
// V)` (CollectionClasses, R-12-PROVIDED-1): fieldless classes whose
// operations the compiler provides. Inside that package a type written
// `List(X)` resolves to the class (its scope shadows the universe's
// List), everywhere else to the universe's built-in List; the value is
// the same List in both, one header and one count (R-00-PERF-3). The
// emitter carries the class's type as the built-in one, so a List the
// package's own code holds (PriorityQueue's heap) is counted like every
// other List. The other collection class, PriorityQueue, has fields and
// is an ordinary class.
func (l *lowerer) builtinCollection(ti *check.TypeInfo) *check.TypeInfo {
	// a String is lowered as the List(CodePoint) it is (R-03-STRING-4)
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkClass || len(ti.Fields) != 0 || hasTypeParam(ti) {
		return ti
	}
	if c, ok := l.facadeTypes[ti]; ok {
		return c
	}
	out := ti
	switch l.facadeName(ti) {
	case "List":
		if len(ti.Params) == 1 {
			// the element too: Collections' own signatures nest the
			// library class (`List(List(T))` of List's split and join)
			el := l.builtinCollection(ti.Params[0])
			out = &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
			if check.IsText(out) {
				out = check.StringType() // List(CodePoint): one type (R-03-STRING-1)
			}
		}
	case "Set":
		if len(ti.Params) == 1 {
			el := l.builtinCollection(ti.Params[0])
			out = &check.TypeInfo{Kind: check.TkSet, Elem: el, Params: []*check.TypeInfo{el}}
		}
	case "Map":
		if len(ti.Params) == 2 {
			out = &check.TypeInfo{Kind: check.TkCollection, Key: ti.Params[0], Value: ti.Params[1], Params: ti.Params}
		}
	}
	if l.facadeTypes == nil {
		l.facadeTypes = map[*check.TypeInfo]*check.TypeInfo{}
	}
	l.facadeTypes[ti] = out
	return out
}

// facadeName is the name of the collection class (List, Set or Map,
// without fields) ti is an instance of, or "": the class is found by
// its declaration in this unit or in a consumed package.
func (l *lowerer) facadeName(ti *check.TypeInfo) string {
	base := ti.InstanceOf
	if base == nil {
		base = l.cr.GenericBase(ti)
	}
	if base == nil {
		return ""
	}
	if cd, ok := l.typeDecl(base).(*parse.ClassDecl); ok && check.CollectionClasses[cd.Name.Name] && cd.Name.Name != "PriorityQueue" && len(base.Fields) == 0 {
		return cd.Name.Name
	}
	return ""
}

// typeDecl is the declaration of the group or class ti (a generic's base
// for an instance), in this unit or in a consumed package, or nil.
func (l *lowerer) typeDecl(ti *check.TypeInfo) parse.Node {
	if ti == nil {
		return nil
	}
	if ti.InstanceOf != nil {
		ti = ti.InstanceOf
	} else if base := l.cr.GenericBase(ti); base != nil {
		ti = base
	}
	if d, ok := l.typeDecls[ti]; ok {
		return d
	}
	var out parse.Node
	crs := []*check.CheckResult{l.cr}
	for _, ext := range l.externs {
		if ext.CR != nil {
			crs = append(crs, ext.CR)
		}
	}
	for _, cr := range crs {
		if sym := cr.DeclaringSymbolForType(ti); sym != nil {
			out = sym.Decl
			break
		}
	}
	if l.typeDecls == nil {
		l.typeDecls = map[*check.TypeInfo]parse.Node{}
	}
	l.typeDecls[ti] = out
	return out
}

// declaresNoField: the declaration of the group or class ti names no
// field in any zone (a class's field the checker does not record, one in
// its public zone, still makes it no fieldless object).
func (l *lowerer) declaresNoField(ti *check.TypeInfo) bool {
	switch d := l.typeDecl(ti).(type) {
	case *parse.GroupDecl:
		return len(d.Fields) == 0
	case *parse.ClassDecl:
		for _, m := range append(append([]parse.Node{}, d.Public...), d.Private...) {
			if _, ok := m.(*parse.TypedVarDecl); ok {
				return false
			}
		}
		return true
	}
	// a class of a consumed package whose declaration no unit's symbols
	// reach: the flag the checker recorded on the type (#1282)
	return ti != nil && ti.Kind == check.TkClass && ti.DeclaresNoField
}

// ordinalUnion: ti is a union whose variants are all nullary and that has
// no variant layout (a universe union no declaration lays out:
// Panic.SinkOutcome); its value is the variant's ordinal.
func (l *lowerer) ordinalUnion(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkUnion || len(ti.Cases) == 0 {
		return false
	}
	if len(l.unionLayouts[ti]) > 0 {
		return false
	}
	for _, c := range ti.Cases {
		if c.Member || c.Type != nil || len(c.Fields) > 0 {
			return false
		}
		if _, ok := l.variantLayouts[c.Name]; ok {
			return false
		}
	}
	return true
}

// layoutTI names the layout of a group or class type ("" without one): two
// records of one type share it.
func (l *lowerer) layoutTI(ti *check.TypeInfo) string {
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok {
		return ""
	}
	return gl.typeName
}
