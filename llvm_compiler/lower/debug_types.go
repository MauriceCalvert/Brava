package lower

import (
	"fmt"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

func (e *oirEmitter) debugLocals(root debugFrame) {
	d := e.l.debug
	type binding struct {
		v    int
		call *oir.InlineCall
	}
	seen := make(map[binding]bool)
	declare := func(v int, name string, pos, scopePos, arg int, call *oir.InlineCall, copy *oir.ScopeCopy) {
		key := binding{v, call}
		if seen[key] || name == "" || name == "_" || (e.slot[v] == "" && (arg == 0 || call != nil)) {
			return
		}
		ti := e.ti[v]
		if ti == nil {
			return
		}
		typ := e.debugType(ti, e.ll[v])
		if typ == "" {
			return
		}
		seen[key] = true
		fn := e.fn
		frame := d.copyScope(e.l, d.frameAt(e.l, root, call), copy)
		line, _ := e.l.sourcePosition(frame.file, pos)
		scope := frame.scopeAt(scopePos)
		param := ""
		if arg != 0 {
			param = fmt.Sprintf(", arg: %d", arg)
		}
		slot, valueType := e.slot[v], ""
		if slot == "" {
			slot = paramReg(name)
			if !e.f.Params[arg-1].Loan {
				valueType = e.ll[v]
			}
		}
		id := d.unique(fmt.Sprintf("!DILocalVariable(name: %s%s, scope: %s, file: %s, line: %d, type: %s)", debugQuote(name), param, scope, d.file(frame.file), line, typ))
		fn.DebugDeclares = append(fn.DebugDeclares, ir.DebugDeclare{Slot: slot, Variable: id, Location: d.frameLocation(e.l, frame, pos, scopePos), ValueType: valueType})
	}
	for i, p := range e.f.Params {
		if i < len(e.fd.Params) && !p.TypeArg {
			name := e.fd.Params[i].Name
			declare(p.V, name.Name, name.Span.Start, name.Span.Start, i+1, nil, nil)
		}
	}
	for _, args := range e.f.InlineArgs {
		for i, v := range args.Vars {
			name := args.Call.Decl.Params[i].Name
			declare(v, name.Name, name.Span.Start, name.Span.Start, i+1, args.Call, nil)
		}
	}
	for _, binding := range e.f.HandlerBindings {
		declare(binding.Var, binding.Name.Name, binding.Name.Span.Start, parse.NodeSpan(binding.Scope).Start, 0,
			binding.Inline, binding.ScopeCopy)
	}
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, v := range in.T {
				name := e.f.Vars[v].Name
				if seen[binding{v, in.Inline}] || name == "" {
					continue
				}
				var id parse.Ident
				var scope *parse.Block
				switch n := in.Src.(type) {
				case *parse.TypedVarDecl:
					id = n.Name
				case *parse.MutableVarDecl:
					id = n.Name
				case *parse.DestructureStmt:
					id = findDebugIdent(n.Names, name)
				case *parse.ForStmt:
					id, scope = findDebugIdent(n.Vars(), name), n.Body
				case *parse.WithStmt:
					for _, binding := range n.Bindings {
						if binding.Name.Name == name {
							id, scope = binding.Name, n.Body
							break
						}
					}
					if n.Fail != nil && n.Fail.Var.Name == name {
						id, scope = n.Fail.Var, n.Fail.Body
					}
				}
				if id.Name == name {
					scopePos := id.Span.Start
					if scope != nil {
						scopePos = scope.Span.Start
					}
					declare(v, name, id.Span.Start, scopePos, 0, in.Inline, in.ScopeCopy)
				}
			}
		}
	}
}

func findDebugIdent(names []parse.Ident, name string) parse.Ident {
	for _, id := range names {
		if id.Name == name {
			return id
		}
	}
	return parse.Ident{}
}

// debugType describes the actual slot representation. Opaque pointer-backed
// values retain their Brava type name even when the pointee has no description.
func (e *oirEmitter) debugType(ti *check.TypeInfo, llvm string) string {
	return e.debugTypeAtDepth(ti, llvm, 0)
}

func (e *oirEmitter) debugTypeAtDepth(ti *check.TypeInfo, llvm string, depth int) string {
	if depth > 8 || ti == nil {
		return ""
	}
	d := e.l.debug
	name := debugQuote(e.debugTypeName(ti, 0))
	if llvm == "ptr" {
		pointee := "null"
		if depth < 4 {
			switch ti.Kind {
			case check.TkSequence, check.TkSet, check.TkCollection:
				pointee = e.debugCollection(ti, e.debugTypeName(ti, 0), depth)
			case check.TkUnion:
				pointee = e.debugVariantType(ti, e.debugTypeName(ti, 0), depth)
			case check.TkContract:
				if resultInst(ti) {
					pointee = e.debugVariantType(ti, e.debugTypeName(ti, 0), depth)
				}
			default:
				if gl, ok := e.l.layoutForTypeInfo(ti); ok && !gl.generic {
					// (an erased body's instance has no cell it knows:
					// opaque, inst_layout.go)
					pointee = e.debugGroup(ti, gl, depth)
				}
			}
		}
		address := d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: %s, size: 64)", pointee))
		return d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_typedef, name: %s, baseType: %s)", name, address))
	}
	if parts := splitAggregate(llvm); len(parts) == 2 && ti.Elem != nil {
		if check.IsRangeValue(ti) {
			return e.debugPair(name, "first", "last", ti.Elem, ti.Elem, parts, depth)
		}
		if ti.Kind == check.TkRef {
			return e.debugPair(name, "present", "value", check.BuiltinTypes()["Boolean"], ti.Elem, parts, depth)
		}
	}
	bits, encoding := 0, "DW_ATE_signed"
	switch llvm {
	case "double":
		bits, encoding = 64, "DW_ATE_float"
	case "float":
		bits, encoding = 32, "DW_ATE_float"
	default:
		if !strings.HasPrefix(llvm, "i") {
			return ""
		}
		bits, _ = strconv.Atoi(llvm[1:])
		if bits <= 0 {
			return ""
		}
		switch ti.Kind {
		case check.TkBoolean:
			bits, encoding = 8, "DW_ATE_boolean"
		case check.TkByte, check.TkChar, check.TkEnum:
			encoding = "DW_ATE_unsigned"
		case check.TkRange:
			if ti.Low >= 0 || check.IsWord(ti) || check.IsWideUnsigned(ti) {
				encoding = "DW_ATE_unsigned"
			}
		}
	}
	if ti.Kind == check.TkEnum && len(ti.EnumNames) != 0 {
		members := make([]string, 0, len(ti.EnumNames))
		for i, member := range ti.EnumNames {
			members = append(members, d.unique(fmt.Sprintf("!DIEnumerator(name: %s, value: %d, isUnsigned: true)", debugQuote(member), i)))
		}
		elements := d.unique("!{" + strings.Join(members, ", ") + "}")
		base := d.unique(fmt.Sprintf("!DIBasicType(name: \"ordinal\", size: %d, encoding: DW_ATE_unsigned)", bits))
		return d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_enumeration_type, name: %s, baseType: %s, size: %d, elements: %s)", name, base, bits, elements))
	}
	// The storage name tells the debugger's formatters how Brava prints
	// the value (R-17-FORMAT-2, -3): the precision of a real, the scale of
	// a delta.
	storageName := llvm
	switch {
	case ti.Kind == check.TkReal && encoding == "DW_ATE_float":
		storageName = "__BravaReal 64"
		if check.IsSingle(ti) {
			storageName = "__BravaReal 32"
		}
	case ti.Kind == check.TkDecimal && llvm == "i128":
		storageName = fmt.Sprintf("__BravaDelta %d", ti.DecScale)
	}
	// A quantity or a point carries its symbol in the marker (a unit has
	// no run-time representation, R-02-UNIT-11, so the debugger cannot
	// read it from the value): "<marker> | <symbol>", the symbol as
	// R-17-FORMAT-6 prints it.
	if storageName != llvm {
		if sym := debugUnitSymbol(ti); sym != "" {
			storageName += debugUnitSep + sym
		}
	}
	storage := d.unique(fmt.Sprintf("!DIBasicType(name: %s, size: %d, encoding: %s)", debugQuote(llvm), bits, encoding))
	if storageName != llvm {
		// LLDB replaces a base type's name with its own builtin's; a
		// typedef keeps the name the formatters match.
		storage = d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_typedef, name: %s, baseType: %s)", debugQuote(storageName), storage))
	}
	return d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_typedef, name: %s, baseType: %s)", name, storage))
}

// debugUnitSep separates a formatter marker from the unit symbol that
// follows it (brava_lldb splits on it).
const debugUnitSep = " | "

// debugUnitSymbol is the symbol R-17-FORMAT-6 prints after a value of ti:
// that of its scale for a point, of its unit for a quantity, "" for a
// plain number.
func debugUnitSymbol(ti *check.TypeInfo) string {
	if ti == nil {
		return ""
	}
	if ti.Scale != nil {
		return ti.Scale.Text()
	}
	if u := check.UnitOfType(ti); !u.IsOne() {
		return u.Text()
	}
	return ""
}

func (e *oirEmitter) debugTypeName(ti *check.TypeInfo, depth int) string {
	return e.debugTypeNameFrom(ti, check.DisplayName(e.l.cr, ti), depth)
}

func (e *oirEmitter) debugTypeNameFrom(ti *check.TypeInfo, name string, depth int) string {
	if ti == nil || depth == 8 {
		return name
	}
	element := func(t *check.TypeInfo) string { return e.debugTypeName(t, depth+1) }
	if check.IsRangeValue(ti) {
		// A range value's type, however it was declared, is named as
		// written in a declaration, which the debugger's range view reads.
		return "Range(" + element(ti.Elem) + ")"
	}
	switch name {
	case "List", "Set":
		if elem := setElemType(ti); elem != nil {
			if ti.BoundedCap > 0 {
				return fmt.Sprintf("Bounded%s(%s, %d)", name, element(elem), ti.BoundedCap)
			}
			return name + "(" + element(elem) + ")"
		}
	case "Map":
		key, value := collKeyType(ti), collValueType(ti)
		if key != nil && value != nil {
			parts := element(key) + ", " + element(value)
			if ti.BoundedCap > 0 {
				return fmt.Sprintf("BoundedMap(%s, %d)", parts, ti.BoundedCap)
			}
			return "Map(" + parts + ")"
		}
	}
	if ti.Kind == check.TkRef && ti.Elem != nil && ti.Elem != ti {
		return "@" + element(ti.Elem)
	}
	if base := e.l.cr.GenericBase(ti); base != nil && len(ti.Params) > 0 {
		names := make([]string, len(ti.Params))
		for i, arg := range ti.Params {
			names[i] = element(arg)
		}
		name = check.DisplayName(e.l.cr, base)
		if resultInst(ti) {
			name = "Result"
		}
		return name + "(" + strings.Join(names, ", ") + ")"
	}
	return name
}

func (e *oirEmitter) debugCollection(ti *check.TypeInfo, name string, depth int) string {
	d := e.l.debug
	var cell string
	if ti.Kind == check.TkCollection {
		key := e.debugCollectionSlot(collKeyType(ti), 8, depth)
		value := e.debugCollectionSlot(collValueType(ti), 8, depth)
		if key == "" || value == "" {
			return "null"
		}
		cell = d.debugStruct(debugQuote("__BravaEntry "+name), 128,
			d.debugMember("key", key, 64, 0), d.debugMember("value", value, 64, 64))
	} else {
		elem := setElemType(ti)
		width := 8
		if ti.Kind == check.TkSequence {
			width = check.SlotBytes(check.SlotTag(elem))
		}
		cell = e.debugCollectionSlot(elem, width, depth)
		if cell == "" {
			return "null"
		}
	}
	word := d.unique("!DIBasicType(name: \"i64\", size: 64, encoding: DW_ATE_unsigned)")
	data := d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: %s, size: 64)", cell))
	return d.debugStruct(debugQuote("__BravaStore "+name), 192,
		d.debugMember("length", word, 64, 0), d.debugMember("capacity_word", word, 64, 64),
		d.debugMember("data", data, 64, 128))
}

func (e *oirEmitter) debugCollectionSlot(ti *check.TypeInfo, width, depth int) string {
	if ti == nil {
		return ""
	}
	storage := e.llOf(ti)
	if width < 8 && storage != "ptr" {
		storage = fmt.Sprintf("i%d", width*8)
	}
	id := e.debugTypeAtDepth(ti, storage, depth+1)
	if id == "" {
		return ""
	}
	if storage == "i128" || isInlineOpt(storage) || ir.IsRangeRep(storage) {
		d := e.l.debug
		pointer := d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: %s, size: 64)", id))
		return d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_typedef, name: \"__BravaBox\", baseType: %s)", pointer))
	}
	return id
}

func (d *debugInfo) debugMember(name, typ string, bits, offset int) string {
	return d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_member, name: %s, baseType: %s, size: %d, offset: %d)",
		debugQuote(name), typ, bits, offset))
}

func (d *debugInfo) debugStruct(quotedName string, bits int, fields ...string) string {
	list := d.unique("!{" + strings.Join(fields, ", ") + "}")
	return d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_structure_type, name: %s, size: %d, elements: %s)", quotedName, bits, list))
}

func (e *oirEmitter) debugObjectStorage(name string) string {
	prefix := "%" + name + " = type "
	for _, decl := range e.l.b.Mod.Types {
		if tail, ok := strings.CutPrefix(decl, prefix); ok {
			return tail
		}
	}
	return ""
}

func (e *oirEmitter) debugGroup(ti *check.TypeInfo, gl groupLayout, depth int) string {
	storage := e.debugObjectStorage(gl.typeName)
	parts := splitAggregate(storage)
	if parts == nil || len(parts) < len(gl.fieldNames) {
		return "null"
	}
	types := make(map[string]*check.TypeInfo, len(ti.Fields))
	for _, field := range ti.Fields {
		types[field.Name] = e.l.instFieldType(ti, field.Type)
	}
	d := e.l.debug
	// the offsets of the struct's members, in the cell's order
	// (cell_layout.go); the members are listed in declaration order, each
	// at its offset and storage
	offsets := make([]int, len(gl.fieldNames))
	offset := 0
	for k, part := range parts[:len(gl.fieldNames)] {
		size, align := llvmSizeAlign(part)
		offset = (offset + align - 1) / align * align
		offsets[k] = offset
		offset += size
	}
	fields := make([]string, 0, len(gl.fieldNames))
	for i, name := range gl.fieldNames {
		ft := types[name]
		if ft == nil {
			return "null"
		}
		k := gl.slot(i)
		id, bits := e.debugFieldType(ft, parts[k], depth+1, len(ti.Params) != 0)
		if id == "" {
			return "null"
		}
		fields = append(fields, d.debugMember(name, id, bits, offsets[k]*8))
	}
	// Embedded collection storage follows the declared fields. Its size
	// contributes to the object, while the field still points at its header.
	size, _ := llvmSizeAlign(storage)
	list := d.unique("!{" + strings.Join(fields, ", ") + "}")
	return d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_structure_type, name: %s, size: %d, elements: %s)", debugQuote(e.debugTypeName(ti, 0)), size*8, list))
}

// debugFieldType accounts for a generic word-sized slot whose bits describe
// a scalar, a reference, or a pointer to a boxed wide value.
func (e *oirEmitter) debugFieldType(ti *check.TypeInfo, storage string, depth int, generic bool) (string, int) {
	if generic && ti != nil && (storage == "ptr" || storage == "i64") {
		actual := e.llOf(ti)
		if isBoxedWide(actual) {
			if value := e.debugTypeAtDepth(ti, actual, depth); value != "" {
				return e.l.debug.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: %s, size: 64)", value)), 64
			}
		}
		if actual == "ptr" || slotWord(actual) {
			storage = actual
		}
	}
	bytes, _ := llvmSizeAlign(storage)
	return e.debugTypeAtDepth(ti, storage, depth), bytes * 8
}

func (e *oirEmitter) debugPair(name, first, second string, firstType, secondType *check.TypeInfo, parts []string, depth int) string {
	a, b := e.debugTypeAtDepth(firstType, parts[0], depth+1), e.debugTypeAtDepth(secondType, parts[1], depth+1)
	if a == "" || b == "" {
		return ""
	}
	as, aa := llvmSizeAlign(parts[0])
	bs, ba := llvmSizeAlign(parts[1])
	off := (as + ba - 1) / ba * ba
	align := max(aa, ba)
	size := (off + bs + align - 1) / align * align
	d := e.l.debug
	left := d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_member, name: %s, baseType: %s, size: %d)", debugQuote(first), a, as*8))
	right := d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_member, name: %s, baseType: %s, size: %d, offset: %d)", debugQuote(second), b, bs*8, off*8))
	fields := d.unique("!{" + left + ", " + right + "}")
	return d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_structure_type, name: %s, size: %d, elements: %s)", name, size*8, fields))
}
