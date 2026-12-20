package lower

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Every package constant with a static value is visible in the debugger
// with its type and value. A value the program holds in registers (a
// scalar, a real, a delta or wide integer, a range, an inline Option) is
// a DWARF constant: one DW_OP_stack_value piece per word of its
// representation. A value held as static data (a String, List, Set, Map
// or group, or an Option of one) is described at its read-only store,
// which emitConstantStores emits for every such constant.
func (l *lowerer) emitDebuggerConstants(pkg *parse.Package) {
	globals := map[string]int{}
	for i, raw := range l.b.Mod.Globals {
		if strings.HasPrefix(raw, "@.cst.") || strings.HasPrefix(raw, "@.strh.") {
			name, _, _ := strings.Cut(raw, " = ")
			globals[name] = i
		}
	}
	e := &oirEmitter{l: l}
	d := l.debug
	annotate := func(node parse.Node, file string) {
		decl, ok := node.(*parse.ConstDecl)
		if !ok {
			return
		}
		sv := l.staticConstDecl(decl)
		if sv == nil || sv.Type == nil {
			return
		}
		line, _ := l.sourcePosition(file, parse.NodeSpan(decl).Start)
		if !sv.IsWide && !sv.IsReal && !sv.IsRange && sv.Big == nil && sv.Type.Kind != check.TkRef {
			llvm := ir.LLVMType(sv.Type)
			if isIntType(llvm) && llvm != "i128" {
				typ := e.debugType(sv.Type, llvm)
				if typ != "" {
					op := "DW_OP_consts"
					if lo, _, ok := boundsOf(sv.Type); ok && lo >= 0 || check.IsWord(sv.Type) {
						op = "DW_OP_constu"
					}
					expr := fmt.Sprintf("!DIExpression(%s, %d, DW_OP_stack_value)", op, uint64(sv.Word))
					d.globalLocation(decl.Name.Name, d.file(file), typ, line, true, expr)
				}
				return
			}
		}
		if l.describeConstantValue(e, decl.Name.Name, d.file(file), line, sv) {
			return
		}
		store, pointer := sv, false
		if sv.Type.Kind == check.TkRef && sv.Present != nil && ir.LLVMType(sv.Type) == "ptr" {
			store, pointer = sv.Present, true
		}
		i, ok := globals[l.staticStoreGlobal(store)]
		if !ok {
			return
		}
		if pointer {
			// An Option of static data holds the address of its store. A
			// pointer global carries it: the loader relocates the address,
			// which LLDB does not do for an address computed in a DWARF
			// stack value.
			typ := e.debugType(sv.Type, "ptr")
			if typ == "" {
				return
			}
			symbol := fmt.Sprintf("brava_debug_constant_%d_%s", len(l.b.Mod.Globals), decl.Name.Name)
			expr := d.global(decl.Name.Name, d.file(file), typ, line, true, 0)
			l.b.Mod.AddGlobal(fmt.Sprintf("@%s = internal constant ptr getelementptr (i8, ptr %s, i64 16), align 8, !dbg %s",
				symbol, l.staticStoreGlobal(store), expr))
			return
		}
		// The checked value can be named after the constant itself. Its
		// debug type should name the collection that the constant stores.
		name := e.debugTypeNameFrom(sv.Type, check.DisplayName(nil, sv.Type), 0)
		var header string
		switch check.AsList(sv.Type).Kind {
		case check.TkCollection, check.TkSequence, check.TkSet:
			header = e.debugCollection(check.AsList(sv.Type), name, 0)
		case check.TkGroup, check.TkClass:
			layout, exists := l.layoutForTypeInfo(sv.Type)
			if !exists {
				return
			}
			header = e.debugGroup(sv.Type, layout, 0)
			name = layout.typeName
		default:
			return
		}
		if header == "null" {
			return
		}
		typ := d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_typedef, name: %s, baseType: %s)", debugQuote(name), header))
		expr := d.global(decl.Name.Name, d.file(file), typ, line, true, 16)
		l.b.Mod.Globals[i] += ", !dbg " + expr
	}
	forEachConstant(pkg, annotate)
}

func forEachConstant(pkg *parse.Package, visit func(parse.Node, string)) {
	if pkg.IsProgramUnit {
		for _, node := range pkg.Files[0].Decls {
			visit(node, pkg.Files[0].Name)
		}
		return
	}
	for _, zone := range [][]parse.PackageEntry{pkg.Public, pkg.Internal, pkg.Private} {
		for _, entry := range zone {
			if entry.File != nil {
				visit(entry.Decl, entry.File.Name)
			}
		}
	}
}

// emitConstantStores gives every package constant whose value is static
// data its read-only store, whether the program reads it or not, so that
// the debugger can describe it. Every build emits the same stores (a debug
// build changes only debug information); optimisation drops the stores
// nothing references.
func (l *lowerer) emitConstantStores(pkg *parse.Package) {
	if l.runtime {
		return
	}
	forEachConstant(pkg, func(node parse.Node, _ string) {
		decl, ok := node.(*parse.ConstDecl)
		if !ok {
			return
		}
		sv := l.staticConstDecl(decl)
		if sv != nil && sv.Type != nil && sv.Type.Kind == check.TkRef && sv.Present != nil && ir.LLVMType(sv.Type) == "ptr" {
			sv = sv.Present
		}
		if sv == nil || sv.Type == nil || !staticHeapKind(sv.Type) || !l.staticStorable(sv, 0) {
			return
		}
		l.staticPtr(sv)
	})
}

// staticStorable reports whether the static value sv has a store layout
// in this unit: every group in it has a counted layout of its fields.
func (l *lowerer) staticStorable(sv *check.StaticValue, depth int) bool {
	if sv == nil || sv.Type == nil || depth > 16 {
		return false
	}
	if sv.Type.Kind == check.TkRef {
		return sv.None || l.staticStorable(sv.Present, depth+1)
	}
	if sv.IsFunc {
		return false
	}
	switch check.AsList(sv.Type).Kind {
	case check.TkGroup, check.TkClass:
		gl, ok := l.layoutForTypeInfo(sv.Type)
		if !ok || !gl.counted || len(gl.fieldTypes) != len(sv.Fields) {
			return false
		}
		for i, field := range sv.Fields {
			if gl.inlineCap(i) != 0 || !l.staticStorable(field, depth+1) {
				return false
			}
		}
	case check.TkSequence, check.TkSet, check.TkCollection:
		for _, item := range sv.Items {
			if !l.staticStorable(item, depth+1) {
				return false
			}
		}
	}
	return true
}

// staticStoreGlobal names the global holding the static data sv, "" when
// the unit has not emitted it.
func (l *lowerer) staticStoreGlobal(sv *check.StaticValue) string {
	if text, ok := l.staticText(sv); ok {
		if index, interned := l.stringIdx[text]; interned && l.staticStrs[index] {
			return "@.strh." + itoa(index)
		}
		return ""
	}
	return l.staticLists[sv].global
}

// describeConstantValue emits a constant the program holds in registers
// as DWARF constant pieces of its representation. It reports whether sv
// is such a constant.
func (l *lowerer) describeConstantValue(e *oirEmitter, name, file string, line int, sv *check.StaticValue) bool {
	d := l.debug
	llvm := ir.LLVMType(sv.Type)
	var typ string
	switch {
	case sv.Big != nil:
		// An Integral named number past the signed word.
		llvm = "i128"
		storage := d.unique("!DIBasicType(name: \"i128\", size: 128, encoding: DW_ATE_signed)")
		typ = d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_typedef, name: %s, baseType: %s)",
			debugQuote(check.DisplayName(l.cr, sv.Type)), storage))
	case staticAggregate(sv), sv.Type.Kind == check.TkRef && sv.None && llvm == "ptr":
		typ = e.debugType(sv.Type, llvm)
	default:
		return false
	}
	if typ == "" {
		return false
	}
	pieces, ok := constantPieces(sv, llvm)
	if !ok || len(pieces) == 0 {
		return false
	}
	size, _ := llvmSizeAlign(llvm)
	if len(pieces) > 1 {
		// LLDB lists a global in a frame's statics only when it has an
		// address, and a value composed of several pieces has none. Such a
		// constant is described at a read-only copy of its representation.
		raw := make([]string, size)
		for i := range raw {
			raw[i] = "i8 0"
		}
		for _, p := range pieces {
			for b := 0; b < p.bits/8; b++ {
				raw[p.offset/8+b] = fmt.Sprintf("i8 %d", byte(p.word>>(8*b)))
			}
		}
		symbol := fmt.Sprintf("brava_debug_constant_%d_%s", len(l.b.Mod.Globals), name) // unique across packages
		expr := d.global(name, file, typ, line, true, 0)
		l.b.Mod.AddGlobal(fmt.Sprintf("@%s = internal constant [%d x i8] [%s], align 16, !dbg %s",
			symbol, size, strings.Join(raw, ", "), expr))
		return true
	}
	exprs := make([]string, 0, len(pieces))
	for _, p := range pieces {
		expr := fmt.Sprintf("DW_OP_constu, %d, DW_OP_stack_value", p.word)
		if p.bits != size*8 {
			expr += fmt.Sprintf(", DW_OP_LLVM_fragment, %d, %d", p.offset, p.bits)
		}
		exprs = append(exprs, "!DIExpression("+expr+")")
	}
	d.globalPieces(name, file, typ, line, true, exprs)
	return true
}

// constantPiece is one word of a constant's representation, at a bit
// offset into it.
type constantPiece struct {
	offset, bits int
	word         uint64
}

// constantPieces lays out the static value sv as the words of its LLVM
// representation llvm.
func constantPieces(sv *check.StaticValue, llvm string) ([]constantPiece, bool) {
	switch {
	case sv.Type.Kind == check.TkRef && llvm == "ptr":
		if !sv.None {
			return nil, false
		}
		return []constantPiece{{0, 64, 0}}, true
	case sv.IsRange && ir.IsRangeRep(llvm):
		bound := ir.RangeBoundTy(llvm)
		size, _ := llvmSizeAlign(bound)
		low, ok := scalarPieces(0, bound, &check.StaticValue{Word: sv.RangeLo})
		high, ok2 := scalarPieces(size*8, bound, &check.StaticValue{Word: sv.RangeHi})
		return append(low, high...), ok && ok2
	case sv.Type.Kind == check.TkRef && isInlineOpt(llvm):
		parts := splitAggregate(llvm)
		if len(parts) != 2 {
			return nil, false
		}
		// The presence tag is the byte the debugger's Option view reads.
		if sv.None {
			return []constantPiece{{0, 8, 0}}, true
		}
		size, _ := llvmSizeAlign(parts[0])
		_, align := llvmSizeAlign(parts[1])
		offset := (size + align - 1) / align * align
		payload, ok := scalarPieces(offset*8, parts[1], sv.Present)
		return append([]constantPiece{{0, 8, 1}}, payload...), ok
	}
	return scalarPieces(0, llvm, sv)
}

func scalarPieces(offset int, llvm string, v *check.StaticValue) ([]constantPiece, bool) {
	switch {
	case v == nil:
		return nil, false
	case llvm == "double" && v.IsReal:
		return []constantPiece{{offset, 64, math.Float64bits(v.Real)}}, true
	case llvm == "float" && v.IsReal:
		return []constantPiece{{offset, 32, uint64(math.Float32bits(float32(v.Real)))}}, true
	case llvm == "i128":
		value := v.Wide
		switch {
		case v.Big != nil:
			value = v.Big
		case value == nil:
			value = big.NewInt(v.Word)
		}
		mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
		bits := new(big.Int).And(value, mask)
		low := new(big.Int).And(bits, new(big.Int).SetUint64(math.MaxUint64)).Uint64()
		high := new(big.Int).Rsh(bits, 64).Uint64()
		return []constantPiece{{offset, 64, low}, {offset + 64, 64, high}}, true
	case isIntType(llvm) && !v.IsReal && !v.IsWide && !v.IsRange:
		size, _ := llvmSizeAlign(llvm)
		word := uint64(v.Word)
		if size < 8 {
			word &= 1<<(size*8) - 1
		}
		return []constantPiece{{offset, size * 8, word}}, true
	}
	return nil, false
}
