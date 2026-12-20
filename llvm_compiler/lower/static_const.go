package lower

import (
	"fmt"
	"math"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// A package constant whose value is static data (check.StaticConst,
// R-12-CONST-1, finding #1076) is emitted once per module as a read-only
// global laid out exactly as the run-time value: for a List, the Store's
// uniform header (its descriptor, the immortal count; D-RC-1), the seq
// header (length, capacity, data pointer) and the element words, the data
// pointer pointing into the global itself; a String element is a static
// String (staticString's layout). A read is the global's address: no
// allocation, no count traffic (the immortal count is one no dup or drop
// changes, and nothing frees it). Every operation that would change a
// List in place first asks whether its holder is the sole one (D-RC-4);
// the immortal count never is, so a derived List is a fresh copy and the
// constant stays what it is. The global is `constant`: a write through it
// would fault, never silently change the constant.

// staticConstOf is the static-data value of the package constant src reads
// (`NAME`, `Pkg.NAME`), with the CheckResult that checked it; nil when src
// names none or its value is not a static List.
func (l *lowerer) staticConstOf(src parse.Node) *check.StaticValue {
	sv := l.staticConstAny(src)
	if sv == nil || !staticHeapKind(sv.Type) {
		return nil
	}
	return sv
}

// staticAggregateOf is the static value of the package constant src reads
// when it is held in a register as a constant of its LLVM type and not
// read by address: a range value (its two bounds), an optional scalar
// (`{i1, T}`), an approximate real (`double`) or a delta (`i128`) the
// evaluator computed; nil otherwise (findings #1475, #1476).
func (l *lowerer) staticAggregateOf(src parse.Node) *check.StaticValue {
	sv := l.staticConstAny(src)
	if sv == nil || !staticAggregate(sv) {
		return nil
	}
	return sv
}

// staticAggregate: the static value sv is a constant of its LLVM type (a
// range's `{i64, i64}` or `{i128, i128}`, an optional scalar's `{i1, T}`,
// a real's `double`, a delta's `i128`), not a pointer to static data.
func staticAggregate(sv *check.StaticValue) bool {
	if sv == nil || sv.Type == nil {
		return false
	}
	ll := ir.LLVMType(sv.Type)
	switch {
	case sv.IsRange:
		return ir.IsRangeRep(ll)
	case sv.IsReal:
		return ll == "double"
	case sv.IsWide:
		return ll == "i128"
	}
	return sv.Type.Kind == check.TkRef && strings.HasPrefix(ll, "{i1, ")
}

// staticAggregateValue is the constant of the static value sv
// (staticAggregate's values) as a value of its LLVM type.
func (l *lowerer) staticAggregateValue(sv *check.StaticValue) value {
	ll := ir.LLVMType(sv.Type)
	switch {
	case sv.IsRange, sv.IsReal, sv.IsWide:
		return value{reg: l.staticScalarConst(sv, ll), ty: ll}
	case sv.Type.Kind == check.TkRef:
		return value{reg: l.staticOptConst(ll, sv), ty: ll}
	}
	panic(fmt.Sprintf("lower: %s is no static aggregate (finding #1475)", check.DisplayName(l.cr, sv.Type)))
}

// staticConstAny is the static value of the package constant src reads
// (`NAME`, `Pkg.NAME`), whatever its type, nil when src names none or it
// has no static value.
func (l *lowerer) staticConstAny(src parse.Node) *check.StaticValue {
	var sym *check.Symbol
	switch x := src.(type) {
	case *parse.IdentExpr:
		sym = l.cr.Refs[x]
	case *parse.MemberExpr:
		id, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		ps := l.cr.Refs[id]
		if ps == nil || (ps.Kind != check.SymPackage && ps.Kind != check.SymGateway) || ps.Members == nil {
			return nil
		}
		if ms := ps.Members.Symbols[x.Member.Name]; len(ms) == 1 {
			sym = ms[0]
		}
	}
	if sym == nil || sym.Kind != check.SymConstant {
		return nil
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok {
		return nil
	}
	return l.staticConstDecl(cd)
}

// staticConstDecl is cd's static List value, nil when it has none.
func (l *lowerer) staticConstDecl(cd *parse.ConstDecl) *check.StaticValue {
	if cd == nil || cd.Init == nil {
		return nil
	}
	return check.StaticConstOf(l.cr, cd)
}

// staticHeapKind: a static value laid out as a Store object (a List, Set,
// Map or group; finding #1090), read by its address; an optional of one
// is that address or null.
func staticHeapKind(ti *check.TypeInfo) bool {
	if ti != nil && ti.Kind == check.TkRef {
		return !ti.RawAddress && ti.Elem != nil && ti.Elem.Kind != check.TkRef && ir.LLVMType(ti) == "ptr" && staticHeapKind(ti.Elem)
	}
	switch check.AsList(ti).Kind { // a String is a List(CodePoint)
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkGroup, check.TkClass:
		return true
	}
	return false
}

// staticList is a static List's global and its address.
type staticList struct{ global, ref string }

// staticListRead emits the read of the static List sv: its address.
func (l *lowerer) staticListRead(sv *check.StaticValue) value {
	if sv.Type.Kind == check.TkRef {
		// an optional of a static pointer value: NONE is null
		if sv.None {
			return value{reg: "null", ty: "ptr"}
		}
		if sv.Present == nil {
			panic("lower: a static optional holds no value (finding #1476)")
		}
		return l.staticListRead(sv.Present)
	}
	if text, ok := l.staticText(sv); ok {
		if el := subsetListElem(sv.Type); el != nil {
			return l.staticSubsetList(text, el) // a literal of a glyph subset's List
		}
		return l.staticString(text) // a text literal: its static List(CodePoint)
	}
	l.staticListRef(sv)
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 16", r, l.staticLists[sv].global)
	return value{reg: r, ty: "ptr"}
}

// staticListRef is the constant address of the static value sv (16 bytes
// into its global, past the Store header), the global emitted once per
// module: a List's, Set's or Map's seq header, or a group's fields.
func (l *lowerer) staticListRef(sv *check.StaticValue) string {
	if g, ok := l.staticLists[sv]; ok {
		return g.ref
	}
	if l.staticLists == nil {
		l.staticLists = map[*check.StaticValue]staticList{}
	}
	name := fmt.Sprintf("@.cst.%d", len(l.staticLists))
	ref := "getelementptr " + pInbStatic + " (i8, ptr " + name + ", i64 16)"
	l.staticLists[sv] = staticList{global: name, ref: ref}
	if sv.Type.Kind == check.TkGroup || sv.Type.Kind == check.TkClass {
		l.staticGroupGlobal(sv, name)
		return ref
	}
	// a Set's members in ascending order without repeats, a Map's pairs
	// key then value in ascending key order (check.StaticConst ordered
	// them): one word per slot, as a List's
	words := l.staticSlotWords(sv)
	// the slots have the width the List's element type gives (finding
	// #1540): the data is an array of that width, the capacity word carries
	// the tag
	tag := listSlotTag(sv.Type)
	et := slotLLVMType(tag)
	for i := range words {
		words[i] = et + " " + words[i]
	}
	desc := fmt.Sprint(storeKindCollection)
	if d := l.collDescriptor(sv.Type); d != "" {
		desc = "ptrtoint (ptr " + d + " to i64)"
	}
	n := len(words)
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant <{ i64, i64, i64, i64, ptr, [%d x %s] }> "+
		"<{ i64 %s, i64 %d, i64 %d, i64 %d, ptr getelementptr "+pInbStatic+" (i8, ptr %s, i64 %d), [%d x %s] [%s] }>, "+pAl8+"",
		name, n, et, desc, storeImmortal, n, capWord(int64(n), tag), name, 16+seqHeaderBytes, n, et, strings.Join(words, ", ")))
	return ref
}

// staticGroupGlobal emits the static group sv as the global name: the
// Store header (the group's descriptor, the immortal count) and its
// fields in its layout, each a constant of its field type.
func (l *lowerer) staticGroupGlobal(sv *check.StaticValue, name string) {
	gl, ok := l.layoutForTypeInfo(sv.Type)
	if !ok || !gl.counted || len(gl.fieldTypes) != len(sv.Fields) {
		panic(fmt.Sprintf("lower: the static group %s has no counted layout of %d fields (finding #1090)", check.DisplayName(l.cr, sv.Type), len(sv.Fields)))
	}
	fields := make([]string, len(sv.Fields))
	align := 8
	// A bounded List field of non-holding elements is stored inline: the
	// declared field's slot points at its [5+c x i64] block after the
	// declared fields (#839 stage 4, emitInlineHeader): the Store header
	// {STORE_RAW_SEQ, immortal}, the seq header {length, capacity c,
	// data}, then the slots padded with zeros to c. The block addresses
	// are constant expressions into this global.
	outer := fmt.Sprintf("<{ i64, i64, %%%s }>", gl.typeName)
	var blocks []string
	nextBlock := len(gl.fieldTypes)
	for i, f := range sv.Fields {
		ft := gl.fieldTypes[i]
		if c := gl.inlineCap(i); c != 0 {
			slots := l.staticSlotWords(f)
			if ft != "ptr" || !staticHeapKind(f.Type) || int64(len(slots)) > c {
				panic(fmt.Sprintf("lower: a static group's inline bounded field of %d slots exceeds code %d (finding #1090)", len(slots), c))
			}
			blockAt := func(word int) string {
				return fmt.Sprintf("getelementptr "+pInbStatic+" (%s, ptr %s, i32 0, i32 2, i32 %d, i64 %d)", outer, name, nextBlock, word)
			}
			tag := listSlotTag(f.Type)
			words := []string{
				fmt.Sprintf("i64 %d", storeKindRawSeq), fmt.Sprintf("i64 %d", storeImmortal),
				fmt.Sprintf("i64 %d", len(slots)), fmt.Sprintf("i64 %d", capWord(c, tag)),
				"i64 ptrtoint (ptr " + blockAt(inlineHeaderWords+inlineElemWord) + " to i64)",
			}
			// the slots at the width of the field's element type, packed
			// into the block's words (finding #1540)
			if tag != check.SlotTagWord {
				slots = packSlots(slots, tag, c)
			}
			for k := int64(0); k < c; k++ {
				if k < int64(len(slots)) {
					words = append(words, "i64 "+slots[k])
				} else {
					words = append(words, "i64 0")
				}
			}
			blocks = append(blocks, fmt.Sprintf("%s [%s]", inlineBlockType(c), strings.Join(words, ", ")))
			fields[i] = "ptr " + blockAt(inlineHeaderWords)
			nextBlock++
			continue
		}
		switch {
		case f.Type.Kind == check.TkRef:
			// an optional field: NONE or the value of its T, in the
			// field's own representation
			fields[i] = ft + " " + l.staticOptConst(ft, f)
			if st := gl.storeTy(i); st != ft {
				// at its cell storage (cellStoreType, plan step 7)
				fields[i] = st + " " + l.staticCellOpt(ft, st, gl.noneOf(i), f)
			}
			if strings.Contains(ft, "i128") {
				align = 16
			}
		case f.IsRange && ir.IsRangeRep(ft):
			// a range field: its two bounds inline (finding #1475)
			fields[i] = ft + " " + l.staticScalarConst(f, ft)
			if st := gl.storeTy(i); st != ft {
				// its bounds at their cell storage (cellStoreType, plan
				// step 7)
				bt := strings.TrimSpace(strings.Split(strings.TrimPrefix(st, "{ "), ",")[0])
				fields[i] = fmt.Sprintf("%s { %s %d, %s %d }", st, bt, f.RangeLo, bt, f.RangeHi)
			}
			if strings.Contains(ft, "i128") {
				align = 16
			}
		case ft == "i128" && f.IsWide:
			// a delta field: its scaled value as the i128 the run-time
			// field holds; the object is then 16-aligned
			fields[i] = "i128 " + f.Wide.String()
			align = 16
		case ft == "ptr" && f.IsFunc:
			// a function value: the constant closure record of a top-level
			// function (finding #1474)
			fields[i] = "ptr " + l.staticFuncRecord(f)
		case ft == "ptr":
			if !staticHeapKind(f.Type) {
				panic("lower: a static group's pointer field of a scalar (finding #1090)")
			}
			fields[i] = "ptr " + l.staticPtr(f)
		case ft == "double" && f.IsReal:
			// (a binary32 field stored as float: the same value, exact)
			fields[i] = gl.storeTy(i) + " " + staticDouble(f.Real)
		case isIntType(ft) && ft != "i128":
			if staticHeapKind(f.Type) {
				panic("lower: a static group's word field of a reference (finding #1090)")
			}
			fields[i] = gl.storeTy(i) + " " + staticNarrowWord(f.Word, gl.storeTy(i))
		default:
			panic(fmt.Sprintf("lower: a static group's field of LLVM type %s (finding #1090)", ft))
		}
	}
	desc := "ptrtoint (ptr " + l.objectDescriptor(gl) + " to i64)"
	// the fields in the cell's order (cell_layout.go)
	ordered := make([]string, len(fields))
	for i := range fields {
		ordered[gl.slot(i)] = fields[i]
	}
	all := append(ordered, blocks...)
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant %s <{ i64 %s, i64 %d, %%%s { %s } }>, align %d",
		name, outer, desc, storeImmortal, gl.typeName, strings.Join(all, ", "), align))
}

// staticPtr is the constant address of the static String, collection or
// group sv.
func (l *lowerer) staticPtr(sv *check.StaticValue) string {
	if text, ok := l.staticText(sv); ok {
		// a text literal: the static List(CodePoint) of its code points
		_, _ = l.internString(text)
		idx := l.stringIdx[text]
		if l.staticStrs == nil {
			l.staticStrs = make(map[int]bool)
		}
		l.staticStrs[idx] = true
		return staticStringRef(itoa(idx))
	}
	return l.staticListRef(sv)
}

// staticText is the text of the static value sv when it is a text
// literal (a String literal, a Map literal's key token).
func (l *lowerer) staticText(sv *check.StaticValue) (string, bool) {
	if !check.IsCodePointList(check.AsList(sv.Type)) || (sv.Lit == nil && !sv.IsText) || check.IsBounded(sv.Type) {
		return "", false
	}
	return l.staticTextOf(sv), true
}

// staticTextOf is the text of the static text value sv.
func (l *lowerer) staticTextOf(sv *check.StaticValue) string {
	if sv.IsText {
		return sv.Text
	}
	return l.stringLiteralText(sv.Lit)
}

// staticSlotWords are the slot words of the static List, Set or Map sv: its
// items, or the code points of a BoundedString (a bounded List(CodePoint),
// not a pool String, whose descriptor is List(CodePoint)'s: it is emitted
// as every bounded List is).
func (l *lowerer) staticSlotWords(sv *check.StaticValue) []string {
	if check.IsBounded(sv.Type) && check.IsCodePointList(check.AsList(sv.Type)) && (sv.Lit != nil || sv.IsText) {
		var words []string
		for _, c := range l.staticTextOf(sv) {
			words = append(words, fmt.Sprint(int64(c)))
		}
		return words
	}
	words := make([]string, len(sv.Items))
	for i, it := range sv.Items {
		words[i] = l.staticWord(it)
	}
	return words
}

// staticWord is the slot word of the static element sv: a scalar's word,
// a String's, a collection's or a group's address.
func (l *lowerer) staticWord(sv *check.StaticValue) string {
	if sv.Type.Kind == check.TkRef {
		return l.staticOptWord(sv)
	}
	switch check.AsList(sv.Type).Kind {
	case check.TkSet, check.TkCollection, check.TkGroup, check.TkClass:
		return "ptrtoint (ptr " + l.staticListRef(sv) + " to i64)"
	case check.TkSequence:
		return "ptrtoint (ptr " + l.staticPtr(sv) + " to i64)"
	}
	if sv.IsReal {
		return fmt.Sprint(int64(math.Float64bits(sv.Real)))
	}
	if sv.IsRange {
		// a range element of a List or a Map value: the slot holds the
		// address of a box of the two bounds (slotEncode, finding #1075)
		return "ptrtoint (ptr " + l.staticRangeBoxRef(sv) + " to i64)"
	}
	if sv.IsWide {
		// a delta element of a List: its slot holds the address of a
		// wide box (STORE_WIDE: the Store header, then the i128)
		return "ptrtoint (ptr " + l.staticWideRef(sv) + " to i64)"
	}
	return fmt.Sprint(sv.Word)
}

// An optional `@T` value as static data (finding #1090). A T that is a
// pointer (a String, collection or group) is its own pointer, NONE the null
// pointer, in a slot and in a field alike. A scalar T is the inline option
// `{i1, T}` in a field and a box behind the slot's pointer word in a List,
// Set or Map slot (slotEncode: a STORE_WIDE box holding the `{i1, T}`; a
// null slot is NONE).

// staticOptConst is the constant of the optional field value sv of LLVM
// type ft (`ptr` or `{i1, T}`).
func (l *lowerer) staticOptConst(ft string, sv *check.StaticValue) string {
	if ft == "ptr" {
		if sv.None {
			return "null"
		}
		if sv.Present == nil || !staticHeapKind(sv.Present.Type) {
			panic("lower: a static optional pointer field holds no pointer value (finding #1090)")
		}
		return l.staticPtr(sv.Present)
	}
	if !strings.HasPrefix(ft, "{i1, ") || !strings.HasSuffix(ft, "}") {
		panic(fmt.Sprintf("lower: a static optional field of LLVM type %s (finding #1090)", ft))
	}
	if sv.None {
		return "zeroinitializer"
	}
	payload := ft[len("{i1, ") : len(ft)-1]
	return "{ i1 1, " + payload + " " + l.staticScalarConst(sv.Present, payload) + " }"
}

// staticCellOpt is the constant of the optional scalar field sv, whose
// working type is ft, at its cell storage st (cellStoreType): with a
// presence byte, `{ i8 1, S v }` or zeroes; with a niche, v or none.
func (l *lowerer) staticCellOpt(ft, st string, none uint64, sv *check.StaticValue) string {
	elem, ok := optWorkingElem(ft)
	if !ok {
		panic(fmt.Sprintf("lower: a static optional field of LLVM type %s stored as %s", ft, st))
	}
	if fs, ok := strings.CutPrefix(st, "{ i8, "); ok {
		if sv.None {
			return "zeroinitializer"
		}
		xs := strings.TrimSuffix(fs, " }")
		return "{ i8 1, " + xs + " " + l.staticCellScalar(sv.Present, elem, xs) + " }"
	}
	if sv.None {
		return fmt.Sprint(int64(none))
	}
	return l.staticCellScalar(sv.Present, elem, st)
}

// staticCellScalar is the constant of the scalar sv, of working type
// working, at its storage store.
func (l *lowerer) staticCellScalar(sv *check.StaticValue, working, store string) string {
	if store == "float" || store == "double" {
		return l.staticScalarConst(sv, working)
	}
	c := l.staticScalarConst(sv, working)
	if store == "i8" && working == "i1" {
		switch c {
		case "true":
			return "1"
		case "false":
			return "0"
		}
	}
	return c
}

// staticScalarConst is the constant of the scalar sv held as LLVM type ty.
func (l *lowerer) staticScalarConst(sv *check.StaticValue, ty string) string {
	switch {
	case sv == nil:
		panic("lower: a static optional holds no value (finding #1090)")
	case sv.IsRange && ir.IsRangeRep(ty):
		// a range value: its bounds low then high, each in the bound type
		// of the representation (finding #1475)
		bt := ir.RangeBoundTy(ty)
		return fmt.Sprintf("{ %s %d, %s %d }", bt, sv.RangeLo, bt, sv.RangeHi)
	case ty == "double" && sv.IsReal:
		return staticDouble(sv.Real)
	case ty == "i128" && sv.IsWide:
		return sv.Wide.String()
	case isIntType(ty) && ty != "i128" && !sv.IsReal && !sv.IsWide && !sv.IsRange:
		return fmt.Sprint(sv.Word)
	}
	panic(fmt.Sprintf("lower: a static optional scalar of LLVM type %s (finding #1090)", ty))
}

// staticOptWord is the slot word of the optional element sv.
func (l *lowerer) staticOptWord(sv *check.StaticValue) string {
	if sv.None {
		return "0"
	}
	if sv.Present == nil {
		panic("lower: a static optional holds no value (finding #1090)")
	}
	ft := ir.LLVMType(sv.Type)
	if ft == "ptr" {
		return l.staticWord(sv.Present)
	}
	return "ptrtoint (ptr " + l.staticOptBoxRef(ft, sv) + " to i64)"
}

// staticOptBoxRef is the constant address of the static box of the present
// optional scalar sv (16 bytes into its global, past the Store header), the
// global emitted once per module and value: kind STORE_WIDE, the immortal
// count, the `{i1, T}`.
func (l *lowerer) staticOptBoxRef(ft string, sv *check.StaticValue) string {
	payload := ft[len("{i1, ") : len(ft)-1]
	konst := "{ i1 1, " + payload + " " + l.staticScalarConst(sv.Present, payload) + " }"
	key := ft + " " + konst
	if g, ok := l.staticOptBoxes[key]; ok {
		return g
	}
	if l.staticOptBoxes == nil {
		l.staticOptBoxes = map[string]string{}
	}
	name := fmt.Sprintf("@.cstb.%d", len(l.staticOptBoxes))
	ref := "getelementptr " + pInbStatic + " (i8, ptr " + name + ", i64 16)"
	l.staticOptBoxes[key] = ref
	align := 8
	if payload == "i128" {
		align = 16
	}
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant <{ i64, i64, %s }> <{ i64 %d, i64 %d, %s %s }>, align %d",
		name, ft, storeKindWide, storeImmortal, ft, konst, align))
	return ref
}

// staticRangeBoxRef is the constant address of the static box of the range
// value sv (16 bytes into its global, past the Store header), the global
// emitted once per module and value: kind STORE_WIDE, the immortal count,
// the bounds in the representation `{i64, i64}` or `{i128, i128}`.
func (l *lowerer) staticRangeBoxRef(sv *check.StaticValue) string {
	ft := ir.LLVMType(sv.Type)
	if !ir.IsRangeRep(ft) {
		panic(fmt.Sprintf("lower: the static range of LLVM type %s (finding #1475)", ft))
	}
	konst := l.staticScalarConst(sv, ft)
	key := ft + " " + konst
	if g, ok := l.staticOptBoxes[key]; ok {
		return g
	}
	if l.staticOptBoxes == nil {
		l.staticOptBoxes = map[string]string{}
	}
	name := fmt.Sprintf("@.cstb.%d", len(l.staticOptBoxes))
	ref := "getelementptr " + pInbStatic + " (i8, ptr " + name + ", i64 16)"
	l.staticOptBoxes[key] = ref
	align := 8
	if ft == ir.RangeRepWide {
		align = 16
	}
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant <{ i64, i64, %s }> <{ i64 %d, i64 %d, %s %s }>, align %d",
		name, ft, storeKindWide, storeImmortal, ft, konst, align))
	return ref
}

// staticWideRef is the constant address of the static wide box of the
// delta sv (16 bytes into its global, past the Store header), the global
// emitted once per module and value: kind STORE_WIDE, the immortal count,
// the scaled i128, 16-aligned as the i128 is.
func (l *lowerer) staticWideRef(sv *check.StaticValue) string {
	key := sv.Wide.String()
	if g, ok := l.staticWides[key]; ok {
		return g
	}
	if l.staticWides == nil {
		l.staticWides = map[string]string{}
	}
	name := fmt.Sprintf("@.cstw.%d", len(l.staticWides))
	ref := "getelementptr " + pInbStatic + " (i8, ptr " + name + ", i64 16)"
	l.staticWides[key] = ref
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant <{ i64, i64, i128 }> <{ i64 %d, i64 %d, i128 %s }>, align 16",
		name, storeKindWide, storeImmortal, key))
	return ref
}

// staticDouble is the LLVM hexadecimal constant of the double d.
func staticDouble(d float64) string {
	return fmt.Sprintf("0x%016X", math.Float64bits(d))
}

// staticNarrowWord is the constant w of a field stored as the integer
// type ty: its low bits, written as a signed value of that width (the
// value lies in the field's range, so the bits are the whole value).
func staticNarrowWord(w int64, ty string) string {
	n := intBits(ty)
	if n <= 0 || n >= 64 {
		return fmt.Sprint(w)
	}
	shift := uint(64 - n)
	return fmt.Sprint((w << shift) >> shift)
}
