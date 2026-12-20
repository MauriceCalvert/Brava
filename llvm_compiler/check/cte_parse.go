package check

import (
	"sort"
	"strings"

	"bravac/parse"
)

// Parse's compiler-lowered surfaces in the compile-time evaluator
// (R-17-PARSE-4, R-17-PARSE-24, finding #1474): a Parser constant is built
// by ordinary Brava functions of package Parse, except for the few forms the
// lowerer rewrites — `a & b` of Parsers (sequence_of), member_of /
// boundary_of over a glyph type (glyph_set / glyph_boundary), and map(p, f)
// (typed_map) — which the evaluator rewrites the same way.

// cteParseFunc is Parse's function of that name taking nparams parameters.
func cteParseFunc(env *cteEnv, name string, nparams int) *parse.FunctionDecl {
	if env.cr == nil || env.cr.Effects == nil {
		return nil
	}
	for _, fd := range env.cr.Effects.PackageFuncs["Parse"][name] {
		if len(fd.Params) == nparams {
			return fd
		}
	}
	return nil
}

// cteBuildParser converts v, a Parser bound to a BuiltParser constant of
// type ti, into the BuiltParser Parse's prebuilt gives (R-17-PARSE-24):
// the parser and its linked node table, computed by running Parse's link
// (R-17-GRAMMAR-3, finding #2089). Any other value is returned unchanged.
func cteBuildParser(env *cteEnv, v cteValue, ti *TypeInfo) (cteValue, *cteError) {
	if ti == nil || !IsBuiltParserClass(ti) || !cteIsParser(v) {
		return v, nil
	}
	linkFn := cteParseFunc(env, "link", 1)
	if linkFn == nil {
		return v, cteErr(cteUnsupported, "cte: Parse's link is not loaded")
	}
	linked, err := cteRunFunction(env, linkFn, []cteValue{v}, []bool{true})
	if err != nil {
		return v, err
	}
	return cteValue{kind: cvGroup, typeName: "BuiltParser",
		fields: map[string]cteValue{"built_from": v, "linked": linked}}, nil
}

// cteIsParser: v is a Parser object (Parse's class, identified by its
// fields kids and thunk).
func cteIsParser(v cteValue) bool {
	if v.kind != cvGroup {
		return false
	}
	_, kids := v.fields["kids"]
	_, thunk := v.fields["thunk"]
	return kids && thunk
}

// cteParserSequence is `a & b` of two Parsers: the lowerer routes it to
// Parse's sequence_of (lowerParserSequence).
func cteParserSequence(env *cteEnv, l, r cteValue) (cteValue, *cteError) {
	fd := cteParseFunc(env, "sequence_of", 2)
	if fd == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: Parse.sequence_of is not available")
	}
	return cteRunFunction(env, fd, []cteValue{l, r}, []bool{true, true})
}

// cteParseGlyphCall evaluates member_of(Glyphs) and boundary_of(Glyphs),
// and the chained member_of(p, Glyphs): Parse's glyph_set / glyph_boundary
// over the glyph type's intervals, which the compiler knows (the type
// argument has no run-time value; lower.lowerParseGlyphCall).
func cteParseGlyphCall(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError, bool) {
	name := ""
	var operands []parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
		if sym := env.cr.Refs[f]; sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Body != nil {
				return cteValue{}, nil, false // the program's own function
			}
		}
	case *parse.MemberExpr:
		name = f.Member.Name
		if obj, ok := f.Object.(*parse.IdentExpr); !ok || env.cr.Refs[obj] == nil || env.cr.Refs[obj].Kind != SymPackage {
			operands = append(operands, f.Object)
		}
	default:
		return cteValue{}, nil, false
	}
	if name != "member_of" && name != "boundary_of" {
		return cteValue{}, nil, false
	}
	for _, a := range x.Args {
		operands = append(operands, a.Value)
	}
	if len(operands) == 0 {
		return cteValue{}, nil, false
	}
	ti := GlyphClassType(env.cr, operands[len(operands)-1])
	if ti == nil || ti.Kind != TkChar {
		return cteValue{}, nil, false
	}
	helper := "glyph_set"
	if name == "boundary_of" {
		helper = "glyph_boundary"
	}
	fd := cteParseFunc(env, helper, 2)
	if fd == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: Parse.%s is not available", helper), true
	}
	spans, neg := GlyphSpans(ti)
	set, err := cteRunFunction(env, fd, []cteValue{cteString(spans), cteBool(neg)}, []bool{true, true})
	if err != nil {
		return cteValue{}, err, true
	}
	if len(operands) == 1 {
		return set, nil, true
	}
	p, err := cteInterpret(env, operands[0])
	if err != nil {
		return cteValue{}, err, true
	}
	v, err := cteParserSequence(env, p, set)
	return v, err, true
}

// GlyphSpans renders a CodePoint type as glyph_set's spans: the first and
// last character of each interval of members, ascending. CodePoint itself
// is every code point (empty spans, neg TRUE). Surrogates are not
// characters of a String and are left out; so is code point 0.
func GlyphSpans(ti *TypeInfo) (string, bool) {
	if !ti.CharSubset {
		return "", true
	}
	holes := append([]int64(nil), ti.CharHoles...)
	for c := int64(0xD800); c <= 0xDFFF; c++ {
		if c >= ti.Low && c <= ti.High {
			holes = append(holes, c)
		}
	}
	if ti.Low <= 0 && ti.High >= 0 {
		holes = append(holes, 0)
	}
	sort.Slice(holes, func(i, j int) bool { return holes[i] < holes[j] })
	var b strings.Builder
	lo := ti.Low
	emit := func(a, z int64) {
		if a <= z {
			b.WriteRune(rune(a))
			b.WriteRune(rune(z))
		}
	}
	for _, h := range holes {
		if h < lo || h > ti.High {
			continue
		}
		emit(lo, h-1)
		lo = h + 1
	}
	emit(lo, ti.High)
	return b.String(), false
}
