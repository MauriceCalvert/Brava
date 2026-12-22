package lower

// Per-instantiation cells (value-representation step 5,
// docs/implement/value_representation_plan.md; value_representation_design.md
// 7): each instance of a generic group or class is laid out by the cell
// layout of step 4 (cell_layout.go) over its own field types, the type
// arguments substituted: `Pair(Count, Boolean)` holds an i64 and a
// Boolean byte, `Box(0..255)` one byte. The declaration's layout (marked
// generic) only names the fields: no field of it is ever addressed, and
// an access through it fails loudly (slot), so a site that reaches an
// instance's value without knowing the instance cannot read it at the
// wrong place.
//
// An instance body's type-parameter nodes are overwritten with the type
// arguments while it is lowered (lowerGenericInstanceBody), so one
// TypeInfo names a different instance in each body: the layouts are
// keyed by what the instance is (its base, its arguments' names and its
// fields' storage), never by the TypeInfo's address, and the owner a
// layout records is a snapshot that outlives the body.

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
)

// instanceLayout is the cell of the instance ti of the generic group or
// class whose declaration's layout is base; false when ti is not a
// concrete instance (an erased body's type, or the declaration itself
// outside an instance body).
func (l *lowerer) instanceLayout(base groupLayout, ti *check.TypeInfo) (groupLayout, bool) {
	inst := l.concreteInstanceOf(ti)
	if inst == nil {
		return groupLayout{}, false
	}
	if len(inst.Fields) != len(base.fieldNames) {
		return groupLayout{}, false
	}
	// The fields' types, the type arguments substituted.
	tis := make([]*check.TypeInfo, len(inst.Fields))
	for i, f := range inst.Fields {
		if f.Name != base.fieldNames[i] {
			panic(fmt.Sprintf("lower: instance layout of %s: field %d is %s, declared %s", base.typeName, i, f.Name, base.fieldNames[i]))
		}
		ft := l.instParamField(inst, l.instFieldType(inst, f.Type))
		if (ft == nil || ft.Kind == check.TkBad) && i < len(base.paramOf) && base.paramOf[i] >= 0 && base.paramOf[i] < len(inst.Params) {
			// a class field the resolver left untyped (finding #50)
			ft = inst.Params[base.paramOf[i]]
		}
		if !layoutConcrete(ft, 0) {
			return groupLayout{}, false
		}
		tis[i] = ft
	}
	working := make([]string, len(tis))
	for i, ft := range tis {
		working[i] = ir.LLVMType(ft)
	}
	var key strings.Builder
	key.WriteString(base.typeName)
	key.WriteString("(")
	for i, p := range inst.Params {
		if i > 0 {
			key.WriteString(",")
		}
		key.WriteString(l.instanceTypeName(p))
	}
	key.WriteString(")")
	argNames := key.String()[len(base.typeName):]
	key.WriteString("|" + strings.Join(working, ","))
	k := key.String()
	if gl, ok := l.instLayouts[k]; ok {
		return gl, true
	}
	// The owner a layout records outlives this body: a snapshot.
	snap := *inst
	snap.Params = make([]*check.TypeInfo, len(inst.Params))
	for i, p := range inst.Params {
		snap.Params[i] = l.snapInstType(p, 0)
	}
	snap.Fields = make([]check.Field, len(inst.Fields))
	for i, f := range inst.Fields {
		snap.Fields[i] = f
		snap.Fields[i].Type = l.snapInstType(tis[i], 0)
	}
	if snap.InstanceOf == nil {
		snap.InstanceOf = l.cr.GenericBase(inst)
	}
	gl := base
	gl.generic = false
	gl.paramOf = nil
	gl.instKey = k
	gl.fieldTypes = working
	gl.typeName = l.instLayoutName(base.typeName + "." + sanitizeTypeName(strings.Trim(argNames, "()")))
	cell := check.CellLayoutOf(&snap, cellTarget)
	gl.slots, gl.storeTypes, gl.storeSigned, gl.storeNone = planCell(cell, gl.fieldNames, snapFieldTypes(&snap), gl.fieldTypes, 0)
	gl.align = cell.Align
	if l.instLayouts == nil {
		l.instLayouts = map[string]groupLayout{}
	}
	l.instLayouts[k] = gl
	if l.layoutOwner == nil {
		l.layoutOwner = make(map[string]*check.TypeInfo)
	}
	l.layoutOwner[gl.typeName] = &snap
	fields := strings.Join(cellStructTypes(gl.slots, gl.storeTypes, 0), ", ")
	for _, c := range gl.inlineCaps {
		if c != 0 {
			fields += ", " + inlineBlockType(c)
		}
	}
	l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { %s }", gl.typeName, fields))
	return gl, true
}

// instLayoutName is a fresh LLVM type name for an instance's cell, want
// when no other layout has it.
func (l *lowerer) instLayoutName(want string) string {
	if l.instLayoutNames == nil {
		l.instLayoutNames = map[string]bool{}
	}
	name := want
	for n := 2; l.instLayoutNames[name] || l.layoutOwner[name] != nil || hasGroupLayout(l, name); n++ {
		name = fmt.Sprintf("%s.%d", want, n)
	}
	l.instLayoutNames[name] = true
	return name
}

func hasGroupLayout(l *lowerer, name string) bool {
	_, ok := l.groupLayouts[name]
	return ok
}

// instParamField is the field type ft of the instance inst with a bare type
// parameter replaced by its type argument: an instance the lowerer built (a
// Collection's element type, a bounded queue's entries) keeps the checker's
// declaration field types, whose bare parameters were never substituted.
func (l *lowerer) instParamField(inst, ft *check.TypeInfo) *check.TypeInfo {
	if ft == nil || ft.Kind != check.TkTypeParam {
		return ft
	}
	for k, n := range l.typeParamNames(l.cr.GenericBase(inst)) {
		if n == ft.ParamName && k < len(inst.Params) {
			return inst.Params[k]
		}
	}
	return ft
}

// concreteInstanceOf is ti as a concrete instance: an erased body's
// instance (an argument a type parameter) is substituted by the instance
// body's arguments, and the declaration named inside its own instance
// body (a class's constructor building a `Box`) is the instance of that
// body's arguments; nil when the arguments are not all known.
func (l *lowerer) concreteInstanceOf(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if len(ti.Params) == 0 {
		// The declaration itself: the instance its own body builds.
		if l.instSubst == nil {
			return nil
		}
		base := ti
		names := l.typeParamNames(base)
		if len(names) == 0 {
			return nil
		}
		args := make([]*check.TypeInfo, len(names))
		subst := map[string]*check.TypeInfo{}
		for i, n := range names {
			a, ok := l.instSubst[n]
			if !ok || a == nil {
				return nil
			}
			args[i] = a
			subst[n] = a
		}
		c := *base
		c.Params = args
		c.InstanceOf = base
		c.Fields = make([]check.Field, len(base.Fields))
		copy(c.Fields, base.Fields)
		for i := range c.Fields {
			c.Fields[i].Type = l.substInstance(c.Fields[i].Type, subst, 0)
		}
		ti = &c
	}
	if hasTypeParam(ti) && l.instSubst != nil {
		ti = l.substInstance(ti, l.instSubst, 0)
	}
	if hasTypeParam(ti) {
		return nil
	}
	return ti
}

// layoutConcrete reports whether the storage of a field of type ft is
// known: no type parameter decides its LLVM type. A reference to an
// aggregate is a pointer whatever its arguments.
func layoutConcrete(ft *check.TypeInfo, depth int) bool {
	if ft == nil || depth > 8 {
		return false
	}
	switch {
	case ft.Kind == check.TkTypeParam, ft.Kind == check.TkBad:
		return false
	case check.IsRangeValue(ft):
		return layoutConcrete(ft.Elem, depth+1)
	case ft.Kind == check.TkRef:
		if ft.RawAddress || ft.Elem == nil {
			return true
		}
		return layoutConcrete(ft.Elem, depth+1) || isAggregateKind(ft.Elem.Kind)
	}
	return true
}

func isAggregateKind(k check.TypeKind) bool {
	switch k {
	case check.TkGroup, check.TkClass, check.TkUnion, check.TkString, check.TkSequence,
		check.TkSet, check.TkCollection, check.TkChannel, check.TkFunc, check.TkContract:
		return true
	}
	return false
}

// snapInstType is t as it is now, kept past the instance body that
// overwrote the type-parameter nodes it names (lowerGenericInstanceBody):
// an overwritten node is copied (named as its type argument, as
// queueInstance's snapshot is), and so is every type that reaches one
// through its element, key, value or arguments. Any other type is t.
func (l *lowerer) snapInstType(t *check.TypeInfo, depth int) *check.TypeInfo {
	if t == nil || depth > 8 {
		return t
	}
	if name, ok := l.instTypeNames[t]; ok {
		c := *t
		if l.instCopyNames == nil {
			l.instCopyNames = map[*check.TypeInfo]string{}
		}
		l.instCopyNames[&c] = name
		return &c
	}
	elem := l.snapInstType(t.Elem, depth+1)
	key := l.snapInstType(t.Key, depth+1)
	val := l.snapInstType(t.Value, depth+1)
	changed := elem != t.Elem || key != t.Key || val != t.Value
	var params []*check.TypeInfo
	if t.Kind != check.TkFunc && len(t.Params) > 0 {
		params = make([]*check.TypeInfo, len(t.Params))
		for i, p := range t.Params {
			params[i] = l.snapInstType(p, depth+1)
			if params[i] != p {
				changed = true
			}
		}
	}
	if !changed {
		return t
	}
	c := *t
	c.Elem, c.Key, c.Value = elem, key, val
	if params != nil {
		c.Params = params
		if c.InstanceOf == nil && len(t.Params) > 0 {
			c.InstanceOf = l.cr.GenericBase(t)
		}
	}
	return &c
}

// snapFieldTypes are the types of ti's fields, in declaration order.
func snapFieldTypes(ti *check.TypeInfo) []*check.TypeInfo {
	out := make([]*check.TypeInfo, len(ti.Fields))
	for i, f := range ti.Fields {
		out[i] = f.Type
	}
	return out
}

// resultVariant is the layout of variant tag (0 Ok, 1 Err) of the
// instance ti of Core's Result(T, E): the tag, then the payload at its
// type argument's storage (planPayload); false when ti is not a concrete
// instance. The declaration's layouts (registerBuiltinResultLayout) are
// never addressed.
func (l *lowerer) resultVariant(ti *check.TypeInfo, tag int) (variantLayout, bool) {
	if ti != nil && hasTypeParam(ti) && l.instSubst != nil {
		ti = l.substInstance(ti, l.instSubst, 0)
	}
	if !resultInst(ti) || tag < 0 || tag > 1 {
		return variantLayout{}, false
	}
	base, ok := l.variantLayouts[[]string{"Result.Ok", "Result.Err"}[tag]]
	if !ok || !base.builtinResult {
		return variantLayout{}, false
	}
	pt := ti.Cases[tag].Fields[0].Type
	if !layoutConcrete(pt, 0) {
		return variantLayout{}, false
	}
	working := ir.LLVMType(pt)
	args := l.instanceTypeName(ti.Cases[0].Fields[0].Type) + "," + l.instanceTypeName(ti.Cases[1].Fields[0].Type)
	k := base.typeName + "(" + args + ")|" + working
	if vl, ok := l.instVariants[k]; ok {
		return vl, true
	}
	vl := base
	vl.generic = false
	vl.fieldTypes = []string{working}
	vl.fieldTypeInfos = []*check.TypeInfo{l.snapInstType(pt, 0)}
	vl.typeName = l.instLayoutName(base.typeName + "." + sanitizeTypeName(args))
	vl.planPayload()
	if l.instVariants == nil {
		l.instVariants = map[string]variantLayout{}
	}
	l.instVariants[k] = vl
	l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { %s }", vl.typeName, strings.Join(append([]string{vl.tagType()}, cellStructTypes(vl.slots, vl.storeTypes, 1)...), ", ")))
	return vl, true
}

// resultVariantOf is resultVariant, loud when ti is not a concrete
// instance: a Result's payload is never addressed without its instance.
func (l *lowerer) resultVariantOf(ti *check.TypeInfo, tag int, where string) variantLayout {
	vl, ok := l.resultVariant(ti, tag)
	if !ok {
		panic(fmt.Sprintf("lower: %s: a Result payload with no concrete instance (%s; value-representation step 5)", where, check.DisplayName(l.cr, ti)))
	}
	return vl
}
