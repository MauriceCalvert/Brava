package check

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"
)

// A static value carried across units (finding #1090, item B): a unit read
// from its interface states each static package constant as a literal
// initialiser (StaticSource) next to the digest of the value it stands for
// (StaticDigest). The reading unit parses the literal like any source, and
// StaticConst folds it to the StaticValue the lowerer emits, the same way a
// unit compiled from source does, so the two units agree on the layout by
// construction; the digest is the check that the rebuilt value is the
// recorded one (same types, same words), a mismatch sending the unit back
// to its source.

// StaticSource renders sv as the Brava expression StaticConst folds back to
// sv: a literal scalar, a String literal, `List(...)`, `Set(...)`,
// `Map(k = v, ...)` or a named-argument group construction. nameOf gives the
// name an enumeration or group type is written by in the declaring unit.
// ok is false for a value with no such rendering (an approximate real, a
// delta, a String with a line break or control character, a type nameOf does
// not know): its unit is read from source.
func StaticSource(sv *StaticValue, nameOf func(*TypeInfo) (string, bool)) (string, bool) {
	var b strings.Builder
	if !staticSourceInto(&b, sv, nameOf, 0) {
		return "", false
	}
	return b.String(), true
}

func staticSourceInto(b *strings.Builder, sv *StaticValue, nameOf func(*TypeInfo) (string, bool), depth int) bool {
	if sv == nil || sv.Type == nil || depth > 64 {
		return false
	}
	ti := sv.Type
	switch {
	case sv.None:
		b.WriteString("NONE")
		return true
	case sv.Present != nil:
		return staticSourceInto(b, sv.Present, nameOf, depth+1)
	case sv.IsReal:
		// the value's own digits: the double, exactly, as a decimal literal
		// (a binary32 value is a double that rounds back to itself)
		if math.IsNaN(sv.Real) || math.IsInf(sv.Real, 0) {
			return false
		}
		txt := strconv.FormatFloat(sv.Real, 'f', -1, 64)
		if !strings.Contains(txt, ".") {
			txt += ".0"
		}
		b.WriteString(txt)
		return true
	case sv.IsWide:
		// a delta: its scaled integer written at its own places
		if ti.Kind != TkDecimal || sv.Wide == nil {
			return false
		}
		digits := new(big.Int).Abs(sv.Wide).String()
		if sv.Wide.Sign() < 0 {
			b.WriteString("-")
		}
		if ti.DecScale == 0 {
			b.WriteString(digits)
			return true
		}
		for len(digits) <= ti.DecScale {
			digits = "0" + digits
		}
		b.WriteString(digits[:len(digits)-ti.DecScale] + "." + digits[len(digits)-ti.DecScale:])
		return true
	}
	if sv.IsRange {
		// `lo..hi` of integer bounds, or of an enumeration's members; a
		// range of code points has no rendering here (its unit is read
		// from source)
		switch {
		case ti.Elem == nil:
			return false
		case ti.Elem.Kind == TkEnum:
			name, ok := nameOf(ti.Elem)
			if !ok || sv.RangeLo < 0 || sv.RangeHi < 0 || sv.RangeLo >= int64(len(ti.Elem.EnumNames)) || sv.RangeHi >= int64(len(ti.Elem.EnumNames)) {
				return false
			}
			b.WriteString(name + "." + ti.Elem.EnumNames[sv.RangeLo] + ".." + name + "." + ti.Elem.EnumNames[sv.RangeHi])
			return true
		case ti.Elem.Kind == TkChar:
			return false
		}
		b.WriteString(strconv.FormatInt(sv.RangeLo, 10) + ".." + strconv.FormatInt(sv.RangeHi, 10))
		return true
	}
	if IsText(ti) {
		text, ok := staticText(sv)
		if !ok {
			return false
		}
		// (a BoundedString is the literal text bound to its declared type,
		// which the unit's own `use Collections` names in the interface)
		for _, r := range text {
			if r < 0x20 || r == 0x7f || r == 0xfffd {
				return false
			}
		}
		b.WriteString(`"` + strings.ReplaceAll(text, `"`, `""`) + `"`)
		return true
	}
	switch ti.Kind {
	case TkBoolean:
		if sv.Word == 1 {
			b.WriteString("TRUE")
		} else {
			b.WriteString("FALSE")
		}
		return true
	case TkEnum:
		name, ok := nameOf(ti)
		if !ok || sv.Word < 0 || sv.Word >= int64(len(ti.EnumNames)) {
			return false
		}
		b.WriteString(name + "." + ti.EnumNames[sv.Word])
		return true
	case TkSequence:
		b.WriteString("List(")
		for i, it := range sv.Items {
			if i > 0 {
				b.WriteString(", ")
			}
			if !staticSourceInto(b, it, nameOf, depth+1) {
				return false
			}
		}
		b.WriteString(")")
		return true
	case TkSet:
		b.WriteString("Set(")
		for i, it := range sv.Items {
			if i > 0 {
				b.WriteString(", ")
			}
			if !staticSourceInto(b, it, nameOf, depth+1) {
				return false
			}
		}
		b.WriteString(")")
		return true
	case TkCollection:
		b.WriteString("Map(")
		for i := 0; i+1 < len(sv.Items); i += 2 {
			if i > 0 {
				b.WriteString(", ")
			}
			if !staticKeySource(b, sv.Items[i], nameOf) {
				return false
			}
			b.WriteString(" = ")
			if !staticSourceInto(b, sv.Items[i+1], nameOf, depth+1) {
				return false
			}
		}
		b.WriteString(")")
		return true
	case TkGroup:
		name, ok := nameOf(ti)
		if !ok || len(sv.Fields) != len(ti.Fields) || len(ti.Fields) == 0 {
			return false
		}
		b.WriteString(name + "(")
		for i, f := range sv.Fields {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(ti.Fields[i].Name + " = ")
			if !staticSourceInto(b, f, nameOf, depth+1) {
				return false
			}
		}
		b.WriteString(")")
		return true
	}
	if _, _, ok := staticIntBounds(ti); ok {
		b.WriteString(strconv.FormatInt(sv.Word, 10))
		return true
	}
	return false
}

// staticKeySource renders a Map key as its literal token (`"a"`, `10`,
// `Monday`), the form staticKeyToken reads back.
func staticKeySource(b *strings.Builder, k *StaticValue, nameOf func(*TypeInfo) (string, bool)) bool {
	if k == nil || k.Type == nil || k.IsReal {
		return false
	}
	if k.IsWide {
		return staticSourceInto(b, k, nameOf, 0) // a delta key: its decimal text
	}
	if IsText(k.Type) {
		return staticSourceInto(b, k, nameOf, 0)
	}
	switch k.Type.Kind {
	case TkEnum:
		if k.Word < 0 || k.Word >= int64(len(k.Type.EnumNames)) {
			return false
		}
		b.WriteString(k.Type.EnumNames[k.Word])
		return true
	}
	if _, _, ok := staticIntBounds(k.Type); ok {
		b.WriteString(strconv.FormatInt(k.Word, 10))
		return true
	}
	return false
}

// StaticDigest is the canonical fingerprint of sv: its type's shape (kind,
// bounds, capacity, enumeration names, a group's field names and types, a
// List's element type) and its words, texts, elements and fields. Equal
// digests mean the lowerer emits the same global for both.
func StaticDigest(sv *StaticValue) string {
	var b strings.Builder
	digestInto(&b, sv, 0)
	sum := sha256.Sum256([]byte(b.String()))
	return hex.EncodeToString(sum[:])
}

func digestInto(b *strings.Builder, sv *StaticValue, depth int) {
	if sv == nil {
		b.WriteString("nil;")
		return
	}
	if depth > 64 {
		b.WriteString("deep;")
		return
	}
	digestType(b, sv.Type, 0)
	switch {
	case sv.IsText || sv.Lit != nil:
		t, ok := staticText(sv)
		fmt.Fprintf(b, "T%v%q;", ok, t)
	case sv.IsReal:
		fmt.Fprintf(b, "R%x;", math.Float64bits(sv.Real))
	case sv.IsWide:
		fmt.Fprintf(b, "D%s;", sv.Wide.String())
	}
	if sv.IsRange {
		fmt.Fprintf(b, "G%d,%d;", sv.RangeLo, sv.RangeHi)
	}
	fmt.Fprintf(b, "W%d;", sv.Word)
	if sv.None {
		b.WriteString("N;")
	}
	if sv.Present != nil {
		b.WriteString("P[")
		digestInto(b, sv.Present, depth+1)
		b.WriteString("]")
	}
	if len(sv.Items) > 0 {
		fmt.Fprintf(b, "I%d[", len(sv.Items))
		for _, it := range sv.Items {
			digestInto(b, it, depth+1)
		}
		b.WriteString("]")
	}
	if len(sv.Fields) > 0 {
		fmt.Fprintf(b, "F%d{", len(sv.Fields))
		for _, f := range sv.Fields {
			digestInto(b, f, depth+1)
		}
		b.WriteString("}")
	}
}

// digestType writes the layout-relevant shape of ti.
func digestType(b *strings.Builder, ti *TypeInfo, depth int) {
	if ti == nil {
		b.WriteString("T?;")
		return
	}
	if depth > 8 {
		b.WriteString("T..;")
		return
	}
	fmt.Fprintf(b, "<k%d c%d lo%d hi%d n%v", ti.Kind, ti.BoundedCap, ti.Low, ti.High, ti.Named)
	if ti.Kind == TkEnum {
		fmt.Fprintf(b, " e%q s%v", ti.EnumNames, ti.EnumSubset)
	}
	if e := staticListElem(ti); e != nil && (ti.Kind == TkSequence || ti.Kind == TkSet) {
		b.WriteString(" el")
		digestType(b, e, depth+1)
	}
	if ti.Kind == TkCollection {
		kt, vt := ti.Key, ti.Value
		if kt == nil && len(ti.Params) >= 2 {
			kt, vt = ti.Params[0], ti.Params[1]
		}
		b.WriteString(" kv")
		digestType(b, kt, depth+1)
		digestType(b, vt, depth+1)
	}
	if ti.Kind == TkRef {
		b.WriteString(" opt")
		digestType(b, ti.Elem, depth+1)
	}
	if ti.Kind == TkGroup {
		for _, f := range ti.Fields {
			b.WriteString(" f" + f.Name)
			digestType(b, f.Type, depth+1)
		}
	}
	b.WriteString(">")
}
