package lower

import (
	"fmt"
	"strings"

	"bravac/check"
)

// emitStringTable adds one `@.str.N = private constant [N x i8] c"..."`
// line per interned string literal (the bytes of a name some runtime
// table keys on: stringGEP). Each index in l.strings maps to the
// canonical name `@.str.N`. A pool entry a String value reads
// (staticStrs) is also a static List(CodePoint) (R-03-STRING-4): its
// code points in `@.strd.N`, and `@.strh.N` the uniform header (D-RC-1:
// the List(CodePoint) descriptor record, the immortal count) and the seq
// { length, capacity, data } (Runtime/sequences.brava), the String's
// address 16 bytes in (staticStringRef). The loop runs to the pool's end
// as it grows: the descriptor record's own name is a pool entry.
func (l *lowerer) emitStringTable() {
	for i := 0; i < len(l.strings); i++ {
		s := l.strings[i]
		bytes, length := encodeStringBytes(s)
		line := "@.str." + itoa(i) + " = private constant [" +
			itoa(length) + " x i8] c\"" + bytes + "\""
		l.b.Mod.AddGlobal(line)
		if l.staticStrs[i] {
			l.emitStaticText(i, s)
		}
	}
}

// emitStaticText emits the static List(CodePoint) of the pool entry idx,
// whose text is s (emitStringTable).
func (l *lowerer) emitStaticText(idx int, s string) {
	cps := []rune(s)
	n := itoa(len(cps))
	data := "null"
	if len(cps) > 0 {
		var b strings.Builder
		for k, c := range cps {
			if k > 0 {
				b.WriteString(", ")
			}
			b.WriteString(textSlotType + " ")
			b.WriteString(itoa(int(c)))
		}
		l.b.Mod.AddGlobal("@.strd." + itoa(idx) + " = private constant [" + n + " x " + textSlotType + "] [" + b.String() + "], align 8")
		data = "@.strd." + itoa(idx)
	}
	desc := fmt.Sprint(storeKindRawSeq)
	if d := l.collDescriptorOf(check.TkSequence, check.CodePointType()); d != "" {
		desc = "ptrtoint (ptr " + d + " to i64)"
	}
	l.b.Mod.AddGlobal("@.strh." + itoa(idx) + " = private constant <{ i64, i64, i64, i64, ptr }> <{ i64 " +
		desc + ", i64 " + itoa(storeImmortal) + ", i64 " + n + ", i64 " + fmt.Sprint(capWord(int64(len(cps)), textSlotTag)) + ", ptr " + data + " }>, " + pAl8 + "")
}

// A String's slots are CodePoint's (finding #1540): the tag and the LLVM
// type of one slot.
var (
	textSlotTag  = check.SlotTag(check.CodePointType())
	textSlotType = slotLLVMType(textSlotTag)
)

// subsetListElem is the element type of the List type ti when it is a glyph
// subset of CodePoint (an Ascii's AsciiChar, a Digit), else nil. Such a List
// is stored in slots of the subset's own width (check.SlotTag), a String's
// four bytes only when the subset reaches past 0xFFFF (finding #1540,
// R-17-LIST-15).
func subsetListElem(ti *check.TypeInfo) *check.TypeInfo {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return nil
	}
	if el := setElemType(ti); el != nil && el.Kind == check.TkChar && el.CharSubset {
		return el
	}
	return nil
}

// staticSubsetList is the static List of the glyph subset elem whose text is
// text: as staticString, but its code points sit in slots of the subset's
// width (a one-byte slot for an AsciiChar) and its header carries the
// List(elem) descriptor, whose tag a seq made from it takes. A subset that
// reaches the String's width is the String's own static List.
func (l *lowerer) staticSubsetList(text string, elem *check.TypeInfo) value {
	tag := slotTagOf(elem)
	if tag == textSlotTag {
		return l.staticString(text)
	}
	d := l.collDescriptorOf(check.TkSequence, elem)
	if d == "" {
		return l.staticString(text)
	}
	l.internString(text)
	key := itoa(l.stringIdx[text]) + "|" + d
	g, ok := l.staticSubset[key]
	if !ok {
		if l.staticSubset == nil {
			l.staticSubset = map[string]string{}
		}
		g = "@.strs." + itoa(len(l.staticSubset))
		l.staticSubset[key] = g
		cps := []rune(text)
		n := itoa(len(cps))
		ty := slotLLVMType(tag)
		data := "null"
		if len(cps) > 0 {
			var b strings.Builder
			for k, c := range cps {
				if k > 0 {
					b.WriteString(", ")
				}
				b.WriteString(ty + " " + itoa(int(c)))
			}
			l.b.Mod.AddGlobal(g + ".d = private constant [" + n + " x " + ty + "] [" + b.String() + "], align 8")
			data = g + ".d"
		}
		l.b.Mod.AddGlobal(g + ".h = private constant <{ i64, i64, i64, i64, ptr }> <{ i64 ptrtoint (ptr " +
			d + " to i64), i64 " + itoa(storeImmortal) + ", i64 " + n + ", i64 " + fmt.Sprint(capWord(int64(len(cps)), tag)) + ", ptr " + data + " }>, " + pAl8 + "")
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s.h, i64 16", r, g)
	return value{reg: r, ty: "ptr"}
}

// staticStringRef is the constant address of the String of the header
// global `@.strh.<idx>`: 16 bytes in, past its uniform header.
func staticStringRef(idx string) string {
	return "getelementptr " + pInbStatic + " (i8, ptr @.strh." + idx + ", i64 16)"
}

// staticString returns a register holding a String whose text is known
// at compile time. The String is static constant data — a List(CodePoint)
// laid out exactly as every List's seq behind the uniform header with the
// immortal mark (D-RC-1) — so evaluating it allocates nothing
// (R-14-NOALLOC-3, finding #592). An immortal List is never written in
// place (R-00-MUTABLE-18: only a sole holder's count of 1 is) and never
// freed, so a static String keeps value semantics for the whole run.
func (l *lowerer) staticString(text string) value {
	name, _ := l.internString(text)
	idx := l.stringIdx[text]
	if l.staticStrs == nil {
		l.staticStrs = make(map[int]bool)
	}
	l.staticStrs[idx] = true
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInbStatic+" i8, ptr @.strh.%s, i64 16", r, name[len("@.str."):])
	return value{reg: r, ty: "ptr"}
}

// internString returns the `@.str.N` name for a literal, adding it to
// the pool if not already present. Equal literals share one entry.
// The second return value is the payload length in bytes, i.e. len(text).
func (l *lowerer) internString(text string) (name string, payload int) {
	if i, ok := l.stringIdx[text]; ok {
		return "@.str." + itoa(i), len(text)
	}
	idx := len(l.strings)
	l.strings = append(l.strings, text)
	l.stringIdx[text] = idx
	return "@.str." + itoa(idx), len(text)
}

// stringGEP interns a string literal and returns a register holding a
// ptr to the first byte of the corresponding global constant.
func (l *lowerer) stringGEP(text string) (ptr string, length int) {
	name, payload := l.internString(text)
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" [%d x i8], ptr %s, i64 0, i64 0",
		r, payload, name)
	return r, payload
}

// encodeStringBytes returns the LLVM IR encoding of a byte string
// (backslash-hex for non-printable bytes) and the byte length of the
// payload. No NUL terminator is appended — Brava strings are
// length-delimited; the runtime never treats the backing bytes as a
// C string.
func encodeStringBytes(s string) (string, int) {
	var b []byte
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '"' || c == '\\' || c < 0x20 || c >= 0x7f {
			b = append(b, '\\')
			b = append(b, hexNibble(c>>4), hexNibble(c&0xf))
		} else {
			b = append(b, c)
		}
	}
	return string(b), len(s)
}

func hexNibble(n byte) byte {
	if n < 10 {
		return '0' + n
	}
	return 'A' + (n - 10)
}

// itoa is a tiny int-to-string helper so we do not pull strconv into
// every generated-IR line.
func itoa(n int) string {
	if n == 0 {
		return "0"
	}
	var digits [20]byte
	i := len(digits)
	neg := n < 0
	if neg {
		n = -n
	}
	for n > 0 {
		i--
		digits[i] = byte('0' + n%10)
		n /= 10
	}
	if neg {
		i--
		digits[i] = '-'
	}
	return string(digits[i:])
}

// stringTI is the type a String value is lowered as: List(CodePoint)
// (check.AsList, R-03-STRING-4); its walks are every List's.
var stringTI = check.StringType()

// dupString takes a new reference to the String reg (a String is counted
// in its Store header as every List is; an immortal literal's count is
// never changed).
func (l *lowerer) dupString(reg string) {
	l.walkHeld("retain", value{reg: reg, ty: "ptr"}, stringTI)
}

// dropString gives back an owned reference to the String reg: its last
// holder's drop frees it.
func (l *lowerer) dropString(reg string) {
	l.walkHeld("release", value{reg: reg, ty: "ptr"}, stringTI)
}

// concatOwned is `a & b` of two owned Strings (List concatenation,
// R-17-LIST-6), both given back once the result is made: the result is
// owned (a literal operand is immortal, its drop changes nothing).
func (l *lowerer) concatOwned(a, b string) string {
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_concat(ptr %s, ptr %s)", a, b)
	l.dropString(a)
	l.dropString(b)
	return r
}
