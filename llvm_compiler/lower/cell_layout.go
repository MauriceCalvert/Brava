package lower

// The cell layout of plan step 4 (docs/implement/value_representation_plan.md;
// value_representation_design.md 2.1, 2.2): a group's or class's Store cell,
// and a union member's, holds every scalar field at its storage (the
// narrowest addressable width holding its range, check.StorageOf) and
// orders its fields as check.CellLayoutOf does (decreasing alignment,
// declaration order among equals; declaration order for a group of
// Hardware fields, R-16-CIF-4). A field that is not a scalar keeps the
// form it has today (a pointer, an optional scalar's `{i1, T}`, a Range
// value's bounds) until step 7 holds aggregates inline.
//
// A layout keeps its fields in declaration order (fieldNames, fieldTypes:
// the working type a value of the field has in a register); slots gives
// each field's index in the LLVM struct and storeTypes its type there.
// Every access to a field goes through fieldGEP / variantGEP for the
// address and loadCell / storeCell for the value: a load extends the
// storage to the working width, a store truncates a value bindStore
// already checked to lie in the field's range (N1, design 11).

import (
	"fmt"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
)

// cellTarget is the layout target of every cell (64-byte lines).
var cellTarget = check.DefaultTarget

// cellStoreType is the LLVM type a field of type ti whose working type is
// working takes in a cell, and whether a load of it sign-extends: a
// narrower integer for a scalar whose storage is narrower than its
// working width; for an optional scalar (working `{i1, T}`), T at its
// storage with NONE in a niche (cellNone) or after a presence byte
// (`{ i8, S }`); for a Range value (working `{T, T}`), its two bounds at
// their storage (`{ S, S }`), plan step 7; working itself otherwise. A
// Boolean keeps i1, which LLVM stores as the byte StorageOf gives it.
func cellStoreType(ti *check.TypeInfo, working string) (string, bool) {
	if elem, ok := optWorkingElem(working); ok {
		if es, flag, _, ok := check.CellOptional(ti); ok {
			st, signed := storageLLVM(es, elem)
			if flag {
				return "{ i8, " + st + " }", signed
			}
			return st, signed
		}
		return working, false
	}
	if elem, ok := rangeWorkingElem(working); ok {
		if es, ok := check.CellRange(ti); ok {
			st, signed := storageLLVM(es, elem)
			return "{ " + st + ", " + st + " }", signed
		}
		return working, false
	}
	s, ok := check.CellStorage(ti)
	if !ok || ti.Kind == check.TkBoolean {
		return working, false
	}
	switch s.Kind {
	case check.SkInt:
		n := intBits(working)
		if n == 0 || s.Bytes == 0 || s.Bytes*8 >= n {
			return working, false
		}
		return "i" + strconv.Itoa(s.Bytes*8), s.Signed
	case check.SkReal:
		if working == "double" && s.Bytes == 4 {
			return "float", false // a binary32 value held in a double (check.IsSingle)
		}
	}
	return working, false
}

// storageLLVM is the LLVM type of the storage s of a scalar whose working
// type is working, and whether a load of it sign-extends: working when
// the storage is not narrower, except a Boolean, a byte in a cell
// (design 2.1).
func storageLLVM(s check.Storage, working string) (string, bool) {
	switch s.Kind {
	case check.SkInt:
		if working == "i1" {
			return "i8", false
		}
		n := intBits(working)
		if n == 0 || s.Bytes == 0 || s.Bytes*8 >= n {
			return working, false
		}
		return "i" + strconv.Itoa(s.Bytes*8), s.Signed
	case check.SkReal:
		if working == "double" && s.Bytes == 4 {
			return "float", false
		}
	}
	return working, false
}

// optWorkingElem is T of the working type `{i1, T}` of an optional
// scalar, T itself a scalar LLVM type.
func optWorkingElem(working string) (string, bool) {
	inner, ok := strings.CutPrefix(working, "{i1, ")
	if !ok || !strings.HasSuffix(inner, "}") {
		return "", false
	}
	inner = inner[:len(inner)-1]
	if strings.ContainsAny(inner, "{,") {
		return "", false
	}
	return inner, true
}

// rangeWorkingElem is T of the working type `{T, T}` of a Range value
// (ir.RangeRep), T an integer type.
func rangeWorkingElem(working string) (string, bool) {
	inner, ok := strings.CutPrefix(working, "{")
	if !ok || !strings.HasSuffix(inner, "}") {
		return "", false
	}
	parts := strings.Split(inner[:len(inner)-1], ",")
	if len(parts) != 2 {
		return "", false
	}
	a, b := strings.TrimSpace(parts[0]), strings.TrimSpace(parts[1])
	if a != b || intBits(a) == 0 {
		return "", false
	}
	return a, true
}

// cellNone is the pattern that is NONE in the cell of a field of the
// optional scalar type ti held with a niche (cellStoreType); 0 for any
// other field.
func cellNone(ti *check.TypeInfo) uint64 {
	if _, flag, pat, ok := check.CellOptional(ti); ok && !flag {
		return pat
	}
	return 0
}

// intBits is N of the LLVM integer type iN, 0 for any other type.
func intBits(ty string) int {
	if !strings.HasPrefix(ty, "i") {
		return 0
	}
	n, err := strconv.Atoi(ty[1:])
	if err != nil {
		return 0
	}
	return n
}

// planCell gives the fields (declaration order: names, their Brava types
// tis, their working types) of a cell laid out by lay their struct
// indexes, first being the index of the first field, and their storage
// types. lay's components are the same fields, by name.
func planCell(lay *check.Layout, names []string, tis []*check.TypeInfo, working []string, first int) (slots []int, store []string, signed []bool, none []uint64) {
	n := len(names)
	slots = make([]int, n)
	store = make([]string, n)
	signed = make([]bool, n)
	none = make([]uint64, n)
	for i := range names {
		var ti *check.TypeInfo
		if i < len(tis) {
			ti = tis[i]
		}
		store[i], signed[i] = cellStoreType(ti, working[i])
		if store[i] != working[i] {
			none[i] = cellNone(ti)
		}
	}
	byName := make(map[string]int, n)
	for i, nm := range names {
		if _, dup := byName[nm]; dup {
			panic(fmt.Sprintf("lower: cell layout: field %q twice", nm))
		}
		byName[nm] = i
	}
	if lay == nil || len(lay.Components) != n {
		panic(fmt.Sprintf("lower: cell layout of %v: %d components for %d fields", names, componentsOf(lay), n))
	}
	seen := make([]bool, n)
	for pos, c := range lay.Components {
		i, ok := byName[c.Name]
		if !ok || seen[i] {
			panic(fmt.Sprintf("lower: cell layout of %v: component %q", names, c.Name))
		}
		seen[i] = true
		slots[i] = first + pos
		// a scalar field the layout widened (check.separateNarrowRuns)
		// is stored at the width the layout gives it
		if c.Storage != nil && c.Storage.Kind == check.SkInt && c.Storage.Bytes > 0 && store[i] != working[i] {
			if n := intBits(working[i]); n > 0 {
				if c.Storage.Bytes*8 < n {
					store[i], signed[i] = "i"+strconv.Itoa(c.Storage.Bytes*8), c.Storage.Signed
				} else {
					store[i], signed[i] = working[i], false
				}
			}
		}
	}
	return slots, store, signed, none
}

func componentsOf(lay *check.Layout) int {
	if lay == nil {
		return -1
	}
	return len(lay.Components)
}

// cellStructTypes are the struct's member types in struct order, from
// first on: field i's storage type at slots[i]-first.
func cellStructTypes(slots []int, store []string, first int) []string {
	out := make([]string, len(store))
	for i, s := range slots {
		out[s-first] = store[i]
	}
	return out
}

// slot is the struct index of field i of gl.
func (gl groupLayout) slot(i int) int {
	if gl.generic {
		// a generic declaration's layout: each instance has its own cell
		// (inst_layout.go), and this one is never addressed
		panic(fmt.Sprintf("lower: field %d of the generic %s addressed through its declaration's layout, not its instance's (value-representation step 5)", i, gl.typeName))
	}
	if gl.slots == nil {
		return i
	}
	return gl.slots[i]
}

// storeTy is the LLVM type of field i of gl in its cell.
func (gl groupLayout) storeTy(i int) string {
	if i < len(gl.storeTypes) && gl.storeTypes[i] != "" {
		return gl.storeTypes[i]
	}
	return gl.fieldTypes[i]
}

func (gl groupLayout) storeSign(i int) bool {
	return i < len(gl.storeSigned) && gl.storeSigned[i]
}

// noneOf is the niche pattern of field i of gl (cellNone), 0 for a field
// without one.
func (gl groupLayout) noneOf(i int) uint64 {
	if i < len(gl.storeNone) {
		return gl.storeNone[i]
	}
	return 0
}

// slot is the struct index of payload field j of vl (the tag is at 0).
func (vl variantLayout) slot(j int) int {
	if vl.generic {
		panic(fmt.Sprintf("lower: payload field %d of %s addressed through the generic declaration's layout, not its instance's (value-representation step 5)", j, vl.typeName))
	}
	if vl.slots == nil {
		return j + 1
	}
	return vl.slots[j]
}

// storeTy is the LLVM type of payload field j of vl in its cell.
func (vl variantLayout) storeTy(j int) string {
	if j < len(vl.storeTypes) && vl.storeTypes[j] != "" {
		return vl.storeTypes[j]
	}
	return vl.fieldTypes[j]
}

func (vl variantLayout) storeSign(j int) bool {
	return j < len(vl.storeSigned) && vl.storeSigned[j]
}

func (vl variantLayout) noneOf(j int) uint64 {
	if j < len(vl.storeNone) {
		return vl.storeNone[j]
	}
	return 0
}

// cellExtend converts raw, a field's value as loaded at its storage type
// store, to its working type working, by the emitter emit with fresh
// register names from fresh; raw itself when the two are the same. An
// optional scalar's storage (cellStoreType) becomes its `{i1, T}`: with a
// niche, present when the storage is not none; with a presence byte,
// present when the byte is not 0. A Range value's bounds extend each.
func cellExtend(emit func(string, ...any), fresh func() string, raw, store, working string, signed bool, none uint64) string {
	if store == working {
		return raw
	}
	if elem, ok := optWorkingElem(working); ok {
		var present, x, xs string
		if fs, ok := strings.CutPrefix(store, "{ i8, "); ok {
			xs = strings.TrimSuffix(fs, " }")
			f := fresh()
			emit("%s = extractvalue %s %s, 0", f, store, raw)
			present = fresh()
			emit("%s = icmp ne i8 %s, 0", present, f)
			x = fresh()
			emit("%s = extractvalue %s %s, 1", x, store, raw)
		} else {
			xs, x = store, raw
			present = fresh()
			emit("%s = icmp ne %s %s, %d", present, store, raw, int64(none))
		}
		v := cellExtendScalar(emit, fresh, x, xs, elem, signed)
		a := fresh()
		emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", a, working, present)
		r := fresh()
		emit("%s = insertvalue %s %s, %s %s, 1", r, working, a, elem, v)
		return r
	}
	if elem, ok := rangeWorkingElem(working); ok {
		xs := strings.TrimSuffix(strings.TrimPrefix(store, "{ "), " }")
		xs = strings.TrimSpace(strings.Split(xs, ",")[0])
		acc := "zeroinitializer"
		for k := 0; k < 2; k++ {
			x := fresh()
			emit("%s = extractvalue %s %s, %d", x, store, raw, k)
			v := cellExtendScalar(emit, fresh, x, xs, elem, signed)
			a := fresh()
			emit("%s = insertvalue %s %s, %s %s, %d", a, working, acc, elem, v, k)
			acc = a
		}
		return acc
	}
	return cellExtendScalar(emit, fresh, raw, store, working, signed)
}

// cellExtendScalar extends the scalar raw from its storage store to its
// working type working.
func cellExtendScalar(emit func(string, ...any), fresh func() string, raw, store, working string, signed bool) string {
	if store == working {
		return raw
	}
	r := fresh()
	switch {
	case store == "float" && working == "double":
		emit("%s = fpext float %s to double", r, raw)
	case store == "i8" && working == "i1":
		emit("%s = trunc i8 %s to i1", r, raw) // a Boolean byte, 0 or 1
	case intBits(store) > 0 && intBits(working) > intBits(store):
		op := "zext"
		if signed {
			op = "sext"
		}
		emit("%s = %s %s %s to %s", r, op, store, raw, working)
	default:
		panic(fmt.Sprintf("lower: cell load of %s as %s", store, working))
	}
	return r
}

// cellNarrow converts v, a value of the working type working, to the
// storage type store of its field: the value is in the field's range
// (bindStore), so the truncation keeps it whole. An optional scalar
// absent is stored as none in its niche, or as a 0 presence byte with a
// 0 payload.
func cellNarrow(emit func(string, ...any), fresh func() string, v, working, store string, none uint64) string {
	if store == working {
		return v
	}
	if elem, ok := optWorkingElem(working); ok {
		present := fresh()
		emit("%s = extractvalue %s %s, 0", present, working, v)
		x := fresh()
		emit("%s = extractvalue %s %s, 1", x, working, v)
		if fs, ok := strings.CutPrefix(store, "{ i8, "); ok {
			xs := strings.TrimSuffix(fs, " }")
			n := cellNarrowScalar(emit, fresh, x, elem, xs)
			kept := fresh()
			emit("%s = select i1 %s, %s %s, %s %s", kept, present, xs, n, xs, zeroOf(xs))
			f := fresh()
			emit("%s = zext i1 %s to i8", f, present)
			a := fresh()
			emit("%s = insertvalue %s zeroinitializer, i8 %s, 0", a, store, f)
			r := fresh()
			emit("%s = insertvalue %s %s, %s %s, 1", r, store, a, xs, kept)
			return r
		}
		n := cellNarrowScalar(emit, fresh, x, elem, store)
		r := fresh()
		emit("%s = select i1 %s, %s %s, %s %d", r, present, store, n, store, int64(none))
		return r
	}
	if elem, ok := rangeWorkingElem(working); ok {
		xs := strings.TrimSuffix(strings.TrimPrefix(store, "{ "), " }")
		xs = strings.TrimSpace(strings.Split(xs, ",")[0])
		acc := "zeroinitializer"
		for k := 0; k < 2; k++ {
			x := fresh()
			emit("%s = extractvalue %s %s, %d", x, working, v, k)
			n := cellNarrowScalar(emit, fresh, x, elem, xs)
			a := fresh()
			emit("%s = insertvalue %s %s, %s %s, %d", a, store, acc, xs, n, k)
			acc = a
		}
		return acc
	}
	return cellNarrowScalar(emit, fresh, v, working, store)
}

// cellNarrowScalar truncates the scalar v from its working type working
// to its storage store.
func cellNarrowScalar(emit func(string, ...any), fresh func() string, v, working, store string) string {
	if store == working {
		return v
	}
	r := fresh()
	switch {
	case store == "float" && working == "double":
		emit("%s = fptrunc double %s to float", r, v)
	case store == "i8" && working == "i1":
		emit("%s = zext i1 %s to i8", r, v)
	case intBits(store) > 0 && intBits(working) > intBits(store):
		emit("%s = trunc %s %s to %s", r, working, v, store)
	default:
		panic(fmt.Sprintf("lower: cell store of %s as %s", working, store))
	}
	return r
}

// fieldGEP emits the address of field i of the cell obj of gl.
func (l *lowerer) fieldGEP(gl groupLayout, obj string, i int) string {
	fp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", fp, gl.typeName, obj, gl.slot(i))
	return fp
}

// fieldGEPText is the address expression of field i of gl at obj, for a
// caller that emits it itself (a function written as text).
func (gl groupLayout) fieldGEPText(obj string, i int) string {
	return fmt.Sprintf("getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", gl.typeName, obj, gl.slot(i))
}

// variantGEP emits the address of payload field j of the variant cell obj.
func (l *lowerer) variantGEP(vl variantLayout, obj string, j int) string {
	fp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", fp, vl.typeName, obj, vl.slot(j))
	return fp
}

// variantGEPText is variantGEP's address expression.
func (vl variantLayout) variantGEPText(obj string, j int) string {
	return fmt.Sprintf("getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", vl.typeName, obj, vl.slot(j))
}

// loadField loads field i of gl from its address fp at its working type,
// with the promises of a field load (fieldLoad) when ti is given.
func (l *lowerer) loadField(gl groupLayout, fp string, i int, ti *check.TypeInfo) string {
	return l.loadCell(fp, gl.storeTy(i), gl.fieldTypes[i], gl.storeSign(i), gl.noneOf(i), ti)
}

// storeField stores v, of field i's working type, into field i of gl at fp.
func (l *lowerer) storeField(gl groupLayout, fp string, i int, v string) {
	l.storeCell(fp, gl.storeTy(i), gl.fieldTypes[i], gl.noneOf(i), v)
}

// loadPayload loads payload field j of vl from fp at its working type.
func (l *lowerer) loadPayload(vl variantLayout, fp string, j int, ti *check.TypeInfo) string {
	return l.loadCell(fp, vl.storeTy(j), vl.fieldTypes[j], vl.storeSign(j), vl.noneOf(j), ti)
}

// storePayload stores v, of payload field j's working type, at fp.
func (l *lowerer) storePayload(vl variantLayout, fp string, j int, v string) {
	l.storeCell(fp, vl.storeTy(j), vl.fieldTypes[j], vl.noneOf(j), v)
}

// loadCell loads a field stored as store at fp and extends it to working.
func (l *lowerer) loadCell(fp, store, working string, signed bool, none uint64, ti *check.TypeInfo) string {
	r := l.b.FreshReg()
	ld := ir.Load{Dst: r, Ty: store, Addr: fp}
	if ti != nil {
		ld = l.fieldLoad(ld, ti)
	}
	l.b.EmitLoad(ld)
	return cellExtend(l.b.Emit, l.b.FreshReg, r, store, working, signed, none)
}

// storeCell narrows v from working to store and stores it at fp.
func (l *lowerer) storeCell(fp, store, working string, none uint64, v string) {
	n := cellNarrow(l.b.Emit, l.b.FreshReg, v, working, store, none)
	l.b.Emit("store %s %s, ptr %s", store, n, fp)
}

// textEmitter adapts a function written as text (held walks, debugger
// edits) to cellExtend and cellNarrow: emit appends a line, fresh names
// a register by prefix and a counter.
type textEmitter struct {
	b      *strings.Builder
	prefix string
	n      int
}

func (t *textEmitter) emit(format string, a ...any) {
	t.b.WriteString("  " + fmt.Sprintf(format, a...) + "\n")
}

func (t *textEmitter) fresh() string {
	t.n++
	return fmt.Sprintf("%%%s.c%d", t.prefix, t.n)
}

// planPayload gives vl's payload fields their cell layout (check's
// CellPayloadLayout): struct indexes from 1, after the tag, and storage
// types. A field whose Brava type is unknown keeps its working type.
func (vl *variantLayout) planPayload() {
	if len(vl.fieldNames) == 0 {
		return
	}
	fields := make([]check.Field, len(vl.fieldNames))
	tis := make([]*check.TypeInfo, len(vl.fieldNames))
	for j, nm := range vl.fieldNames {
		if j < len(vl.fieldTypeInfos) {
			tis[j] = vl.fieldTypeInfos[j]
		}
		fields[j] = check.Field{Name: nm, Type: tis[j]}
	}
	lay := check.CellPayloadLayout(fields, cellTarget)
	vl.slots, vl.storeTypes, vl.storeSigned, vl.storeNone = planCell(lay, vl.fieldNames, tis, vl.fieldTypes, 1)
	vl.align = lay.Align
}
