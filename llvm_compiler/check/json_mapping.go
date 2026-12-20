package check

import (
	"fmt"
	"math"
	"strings"
	"unicode/utf8"

	"bravac/parse"
)

// The JSON mapping of a bounded type (§17.25, R-17-JSON-7..12; finding
// #2320). Json.decode_as(T, text) and Json.encode_as(value), and
// HttpServer.decode / reply over them, read and write a value of T as
// JSON by T's declared type alone: a group is an object keyed by field
// name, an enumeration a string, a range / delta / digits a number, an @T
// an absent member or null, a bounded list an array, a bounded string a
// string, a union a one-member object. Every other type has no mapping
// (E_JSON_MAPPING). The mapping does not depend on a type's layout.
//
// The work is split between ordinary Brava in package Json and the
// lowerer. JsonSchema renders T as a schema text (a compile-time String)
// that Json's codec walks beside the parsed JSON value; the codec checks
// every member and value and hands the lowerer a flat tape of leaves (one
// word per scalar, a real per digits value, a String per text), from which
// the lowerer builds the value of T; encoding runs the other way. Neither
// side trusts input: the Brava side checks the JSON, and the tape is the
// Brava side's own output.

// JsonCallOp identifies the compiler-provided JSON operations: the Json
// package's private intrinsics ("json_schema", "from_tape", "to_tape"),
// its typed surface ("decode_as", "encode_as") and HttpServer's
// ("http_decode", "http_reply"). "" for any other call.
func JsonCallOp(cr *CheckResult, x *parse.CallExpr) string {
	pkg, name := calleePackageFunction(cr, x)
	switch {
	case pkg == "Json" && (name == "json_schema" || name == "from_tape" || name == "to_tape" ||
		name == "decode_as" || name == "encode_as"):
		return name
	case pkg == "HttpServer" && name == "decode":
		return "http_decode"
	case pkg == "HttpServer" && name == "reply":
		return "http_reply"
	}
	return ""
}

// calleePackageFunction is the package and name of the package function
// a call reaches, or "", "".
func calleePackageFunction(cr *CheckResult, x *parse.CallExpr) (string, string) {
	var sym *Symbol
	var name string
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return "", ""
		}
		ps := cr.Refs[obj]
		if ps == nil || ps.Kind != SymPackage {
			return "", ""
		}
		name = f.Member.Name
		if s := cr.Overload[x]; s != nil {
			sym = s
		} else {
			return ps.Name, name
		}
	case *parse.IdentExpr:
		sym = cr.Overload[x]
		if sym == nil {
			sym = cr.Refs[f]
		}
		name = f.Name.Name
	default:
		return "", ""
	}
	if sym == nil || sym.Kind != SymFunction {
		return "", ""
	}
	if _, ok := sym.Decl.(*parse.FunctionDecl); !ok {
		return "", ""
	}
	if sym.Scope != nil {
		if pd, ok := sym.Scope.Owner.(*parse.PackageDecl); ok {
			return declName(pd), name
		}
	}
	if sym.File != nil {
		for _, decl := range sym.File.Decls {
			if pd, ok := decl.(*parse.PackageDecl); ok {
				return declName(pd), name
			}
		}
	}
	return "", ""
}

// JsonCallType is the domain type T of a JSON operation, or nil.
func JsonCallType(cr *CheckResult, x *parse.CallExpr, op string) *TypeInfo {
	switch op {
	case "json_schema", "from_tape", "decode_as":
		return LayoutCallType(cr, x, "decode")
	case "to_tape", "encode_as":
		if len(x.Args) == 0 {
			return nil
		}
		return cr.TypeOf[x.Args[0].Value]
	case "http_reply":
		for i, a := range x.Args {
			if a.Name.Name == "value" || (a.Name.Name == "" && i == 1) {
				return cr.TypeOf[a.Value]
			}
		}
	case "http_decode":
		// T appears only in the result, so it is the type the call's
		// context expects (the binding's declared type, R-17-LINK-1), as
		// the lowerer's callDestType reads it.
		var found *TypeInfo
		for _, rt := range []*TypeInfo{cr.ExprTypes[x], cr.TypeOf[x]} {
			if t := resultValueType(rt); t != nil {
				if !mentionsTypeParam(t) {
					return t
				}
				if found == nil {
					found = t
				}
			}
		}
		return found
	}
	return nil
}

// resultValueType is the type of the Ok value of a Result type, or nil.
func resultValueType(rt *TypeInfo) *TypeInfo {
	if rt == nil {
		return nil
	}
	for _, f := range rt.Fields {
		if f.Name == "value" {
			return f.Type
		}
	}
	for _, uc := range rt.Cases {
		if uc.Name == "Ok" {
			for _, f := range uc.Fields {
				if f.Name == "value" {
					return f.Type
				}
			}
		}
	}
	return nil
}

// checkJsonCalls rejects a JSON operation whose type has no JSON mapping
// (R-17-JSON-12, E_JSON_MAPPING). A type parameter is judged where the
// generic is called with a concrete type.
func (c *checker) checkJsonCalls() {
	for _, d := range c.file.Decls {
		parse.Walk(d, func(n parse.Node) {
			x, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			op := JsonCallOp(c.cr, x)
			if op == "" || op == "json_schema" || op == "from_tape" || op == "to_tape" {
				return
			}
			t := JsonCallType(c.cr, x, op)
			if t == nil || t.Kind == TkBad || mentionsTypeParam(t) {
				return
			}
			if what := JsonUnmapped(t); what != "" {
				c.errorf(parse.NodeSpan(x), "E_JSON_MAPPING",
					"%s has no JSON mapping: it holds %s; only groups, enumerations, integer ranges, delta and digits types, Boolean, optionals, bounded lists and strings and unions of them map to JSON (R-17-JSON-12)",
					DisplayName(c.cr, t), what)
			}
		})
	}
}

// JsonUnmapped is "" when ti has a JSON mapping (R-17-JSON-7..12), else a
// description of the part that has none.
func JsonUnmapped(ti *TypeInfo) string {
	return jsonUnmapped(ti, map[*TypeInfo]bool{}, 0)
}

func jsonUnmapped(ti *TypeInfo, path map[*TypeInfo]bool, depth int) string {
	if ti == nil || ti.Kind == TkBad {
		return ""
	}
	if depth > 64 || path[ti] {
		return "a recursive type"
	}
	path[ti] = true
	defer delete(path, ti)
	if v := AsList(ti); v != nil && v.Kind == TkSequence {
		capacity := ti.BoundedCap
		if capacity == 0 {
			capacity = v.BoundedCap
		}
		if capacity <= 0 {
			if IsCodePointList(v) {
				return "an unbounded String"
			}
			return "an unbounded List"
		}
		el := seqElementType(v)
		if el == nil {
			return "a List of unknown element type"
		}
		if IsCodePointList(v) {
			return ""
		}
		return jsonUnmapped(el, path, depth+1)
	}
	switch ti.Kind {
	case TkTypeParam:
		return ""
	case TkBoolean, TkByte, TkChar, TkEnum:
		if ti.Kind == TkEnum && len(ti.EnumNames) == 0 {
			return "an enumeration without literals"
		}
		return ""
	case TkRange:
		if ti.HardwareName != "" {
			return "a Hardware type"
		}
		return ""
	case TkIntegral, TkCountable:
		if ti.HardwareName != "" {
			return "a Hardware type"
		}
		if IsWideUnsigned(ti) {
			return "an integer range past the signed 128-bit word"
		}
		if IsWide(ti) || IsWord(ti) {
			return ""
		}
		return "Integral, which is not a stored type"
	case TkDecimal:
		if !ti.HasRealBounds {
			return "a delta type without bounds"
		}
		return ""
	case TkReal:
		if ti.FloatDigits <= 0 || !ti.HasRealBounds {
			return "a Hardware float"
		}
		return ""
	case TkRef:
		if ti.Elem != nil && ti.Elem.Kind == TkRef {
			return "an optional of an optional"
		}
		return jsonUnmapped(ti.Elem, path, depth+1)
	case TkGroup:
		for _, f := range ti.Fields {
			if what := jsonUnmapped(f.Type, path, depth+1); what != "" {
				return what
			}
		}
		return ""
	case TkUnion:
		for _, uc := range ti.Cases {
			if uc.Member {
				if what := jsonUnmapped(uc.Type, path, depth+1); what != "" {
					return what
				}
				continue
			}
			for _, f := range uc.Fields {
				if what := jsonUnmapped(f.Type, path, depth+1); what != "" {
					return what
				}
			}
		}
		return ""
	case TkSet:
		return "a Set"
	case TkCollection:
		return "a Map"
	case TkClass:
		return "a class"
	case TkFunc:
		return "a function value"
	case TkChannel:
		return "a channel"
	}
	return "a type of this kind"
}

// JsonSchema renders ti as the schema text Json's codec walks
// (standard_source/Json/json.brava). A text is `<length>:<text>`,
// its length in code points; every other token is a decimal integer or a
// kind letter, tokens separated by one space:
//
//	G n (name schema)*n            group, fields in declaration order
//	U n (name schema)*n            union: each case's name and payload (a
//	                               variant's fields as a group, a member's
//	                               own schema)
//	E n (stored name)*n            enumeration: stored ordinal and name
//	C lo hi h (hole)*h             code point
//	I lo hi w                      integer range; w = 2 for 128-bit storage
//	D k lo hi                      delta: scale and bounds in units of 10^-k
//	F p ls lb hs hb                digits: significand bits (24, 53), each
//	                               bound as sign and IEEE 754 magnitude bits
//	B                              Boolean
//	O schema                       optional
//	L cap schema                   bounded list
//	S cap C...                     bounded string: its capacity and code point
func JsonSchema(ti *TypeInfo) string {
	var b strings.Builder
	jsonSchemaOf(&b, ti, 0)
	return strings.TrimSpace(b.String())
}

func jsonText(b *strings.Builder, s string) {
	fmt.Fprintf(b, "%d:%s ", utf8.RuneCountInString(s), s)
}

func jsonSchemaOf(b *strings.Builder, ti *TypeInfo, depth int) {
	if ti == nil || depth > 64 {
		panic("json mapping: a type without a schema (finding #2320)")
	}
	if v := AsList(ti); v != nil && v.Kind == TkSequence {
		capacity := ti.BoundedCap
		if capacity == 0 {
			capacity = v.BoundedCap
		}
		el := seqElementType(v)
		if IsCodePointList(v) {
			fmt.Fprintf(b, "S %d ", capacity)
			jsonSchemaOf(b, el, depth+1)
			return
		}
		fmt.Fprintf(b, "L %d ", capacity)
		jsonSchemaOf(b, el, depth+1)
		return
	}
	switch ti.Kind {
	case TkBoolean:
		b.WriteString("B ")
	case TkChar:
		lo, hi := int64(0), int64(0x10FFFF)
		if ti.CharSubset {
			lo, hi = ti.Low, ti.High
		}
		fmt.Fprintf(b, "C %d %d %d ", lo, hi, len(ti.CharHoles))
		for _, h := range ti.CharHoles {
			fmt.Fprintf(b, "%d ", h)
		}
	case TkEnum:
		names, _ := EnumLayoutMembers(ti)
		base := int64(0)
		if ti.EnumSubset {
			base = ti.Low
		}
		fmt.Fprintf(b, "E %d ", len(names))
		for i, n := range names {
			display := n
			if strings.HasPrefix(n, `"`) {
				display = strings.Trim(n, `"`)
			} else if display == "" && i < len(ti.EnumGlyphs) {
				display = ti.EnumGlyphs[i]
			}
			fmt.Fprintf(b, "%d ", base+int64(i))
			jsonText(b, display)
		}
	case TkByte, TkRange, TkIntegral, TkCountable:
		lo, hi, ok := LayoutScalarBounds(ti)
		if !ok {
			panic("json mapping: an integer type without bounds (finding #2320)")
		}
		words := 1
		if IsWide(ti) {
			words = 2
		}
		fmt.Fprintf(b, "I %s %s %d ", lo.String(), hi.String(), words)
	case TkDecimal:
		lo, hi := ti.DecimalUnits()
		fmt.Fprintf(b, "D %d %s %s ", ti.DecScale, lo.String(), hi.String())
	case TkReal:
		p := 53
		if IsSingle(ti) {
			p = 24
		}
		bound := func(f float64) string {
			sign := 0
			if math.Signbit(f) {
				sign = 1
			}
			return fmt.Sprintf("%d %d", sign, math.Float64bits(math.Abs(f)))
		}
		fmt.Fprintf(b, "F %d %s %s ", p, bound(ti.RealLow), bound(ti.RealHigh))
	case TkRef:
		b.WriteString("O ")
		jsonSchemaOf(b, ti.Elem, depth+1)
	case TkGroup:
		fmt.Fprintf(b, "G %d ", len(ti.Fields))
		for _, f := range ti.Fields {
			jsonText(b, f.Name)
			jsonSchemaOf(b, f.Type, depth+1)
		}
	case TkUnion:
		fmt.Fprintf(b, "U %d ", len(ti.Cases))
		for _, uc := range ti.Cases {
			jsonText(b, uc.Name)
			if uc.Member {
				jsonSchemaOf(b, uc.Type, depth+1)
				continue
			}
			fmt.Fprintf(b, "G %d ", len(uc.Fields))
			for _, f := range uc.Fields {
				jsonText(b, f.Name)
				jsonSchemaOf(b, f.Type, depth+1)
			}
		}
	default:
		panic(fmt.Sprintf("json mapping: no schema for a type of kind %d (finding #2320)", ti.Kind))
	}
}
