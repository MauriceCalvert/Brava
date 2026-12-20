package core

import (
	"encoding/json"
	"fmt"
	"math/big"
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// The typed Parse surface in the run mode (finding #2031, rationale 27 section 8, "The Parse
// package").
//
// A Parser(T) matches the same way whatever its T: Parse's matcher is ordinary Brava over
// Parser(Match) nodes (nameOf gives every Parser(T) and BuiltParser(T) the one core type), and T only
// says what value a match produces. Parse computes that value as a ParsedValue, "the one machine word a
// value of any type travels in". The core has no machine words: `ParsedValue` is one recursive
// group per program, a union with a member for each type a typed parser of the program carries
// (`m` the Match, `l` a List of ParsedValues, `n` no value, `t1`, `t2`, ... the other types), the
// members the program's typed calls register. A conversion between a T and its ParsedValue is the
// injection of T's member, or the projection out of it (a `case` whose other arms are the
// unreachable `'ended` panic: the value of a Parser(T) is a T by construction). The group's
// member list is complete only when the translation is (it is written when the term is encoded,
// `pvGroup.MarshalJSON`, and the projections are generated at the end, finishParsed).

const pvName = "ParsedValue"

type pvMember struct {
	tag string
	ty  T
}

// pvGroup is the core type `ParsedValue`: `named ParsedValue [(ParsedValue, union ...)]`.
type pvGroup struct {
	members []pvMember
	byKey   map[string]string
}

func openPV() T { return ctor("named", map[string]T{"name": pvName, "group": list(nil)}) }

func (g *pvGroup) MarshalJSON() ([]byte, error) {
	tags := make([]string, len(g.members))
	tys := make([]T, len(g.members))
	for i, m := range g.members {
		tags[i], tys[i] = m.tag, m.ty
	}
	return json.Marshal(ctor("named", map[string]T{"name": pvName,
		"group": list([]T{pair(pvName, tyUnion(pvName, tags, tys))})}))
}

// pvState is the translation's ParsedValue group and the conversions it asked for.
type pvState struct {
	g       *pvGroup
	outs    []pvOut // projections to generate at the end
	outDone map[string]bool
	inDone  map[string]bool
}

type pvOut struct {
	name string
	tag  string
	ty   T // the payload type
}

func (t *translator) pv() *pvState {
	if t.pvs == nil {
		t.pvs = &pvState{g: &pvGroup{byKey: map[string]string{}}, outDone: map[string]bool{}, inDone: map[string]bool{}}
		t.pvListOut = map[string]pvListOut{}
		t.pvs.g.members = []pvMember{{"n", tyBoolean}, {"l", tyList(openPV())}}
	}
	return t.pvs
}

// pvTy is the core type of ParsedValue.
func (t *translator) pvTy() T { return t.pv().g }

func (t *translator) isParsedValue(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkClass && ti.ClassName == pvName && t.hasLibPkg("Parse")
}

func isMatchTy(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkClass && ti.ClassName == "Match"
}

// pvTag is the member of ParsedValue that carries a value of type ti, registered on first use, with
// the payload type; a List of anything but text is the `l` member (its elements converted one by one).
func (t *translator) pvTag(ti *check.TypeInfo, at parse.Node) (tag string, isList bool) {
	g := t.pv().g
	if ti.Kind == check.TkSequence && !check.IsText(ti) {
		return "l", true
	}
	pty := t.ty(ti, at)
	enc, _ := Encode(pty)
	key := string(enc)
	if tag, ok := g.byKey[key]; ok {
		return tag, false
	}
	tag = fmt.Sprintf("t%d", len(g.byKey)+1)
	if isMatchTy(ti) {
		tag = "m"
	}
	g.byKey[key] = tag
	g.members = append(g.members, pvMember{tag, pty})
	return tag, false
}

func (t *translator) pvFnName(kind string, ti *check.TypeInfo, at parse.Node) string {
	enc, _ := Encode(t.ty(ti, at))
	return fmt.Sprintf("pv'%s'%x", kind, hashOf(string(enc)))
}

// pvIn is the function converting a value of ti to a ParsedValue.
func (t *translator) pvIn(ti *check.TypeInfo, at parse.Node) string {
	name := t.pvFnName("in", ti, at)
	tag, isList := t.pvTag(ti, at)
	if t.pv().inDone[name] {
		return name
	}
	t.pv().inDone[name] = true
	pty := t.ty(ti, at)
	if !isList {
		t.gen = append(t.gen, fn(name, []T{param("x", pty, false)}, t.pvTy(), nil, nil, []T{sRet(eInject(tag, eVar("x")))}))
		return name
	}
	el := typeArg(ti, ti.Elem, 0)
	inEl := t.pvIn(el, at)
	body := []T{sDecl("r", tyList(t.pvTy()), eVal(valList(nil)))}
	body = append(body, t.eachOf("x", t.ty(el, at), "e", []T{sAssign("r", ePrim("append", eVar("r"), eCall(inEl, []T{eVar("e")})))})...)
	body = append(body, sRet(eInject("l", eVar("r"))))
	t.gen = append(t.gen, fn(name, []T{param("x", pty, false)}, t.pvTy(), nil, nil, body))
	return name
}

// pvOutFn is the function converting a ParsedValue to a value of ti: a projection generated at
// the end of the translation, when the group's members are all known.
func (t *translator) pvOutFn(ti *check.TypeInfo, at parse.Node) string {
	name := t.pvFnName("out", ti, at)
	tag, isList := t.pvTag(ti, at)
	if t.pv().outDone[name] {
		return name
	}
	t.pv().outDone[name] = true
	pty := t.ty(ti, at)
	if !isList {
		t.pv().outs = append(t.pv().outs, pvOut{name, tag, pty})
		return name
	}
	el := typeArg(ti, ti.Elem, 0)
	outEl := t.pvOutFn(el, at)
	t.pv().outs = append(t.pv().outs, pvOut{name, "l", pty})
	t.pvListOut[name] = pvListOut{el: t.ty(el, at), outEl: outEl}
	return name
}

type pvListOut struct {
	el    T
	outEl string
}

// finishParsed generates the projections, now that ParsedValue's members are known.
func (t *translator) finishParsed() {
	if t.pvs == nil {
		return
	}
	g := t.pvs.g
	ended := ctor("panic", map[string]T{"e": eVal(valStr("a parsed value of another member")), "record": "'ended"})
	for _, o := range t.pvs.outs {
		pats := make([]T, len(g.members))
		bodies := make([][]T, len(g.members))
		for i, m := range g.members {
			pats[i] = patTag(m.tag, "x")
			if m.tag == o.tag {
				if lo, ok := t.pvListOut[o.name]; ok {
					body := []T{sDecl("r", o.ty, eVal(valList(nil)))}
					body = append(body, t.eachOf("x", t.pvTy(), "e", []T{sAssign("r", ePrim("append", eVar("r"), eCall(lo.outEl, []T{eVar("e")})))})...)
					body = append(body, sRet(eVar("r")))
					bodies[i] = body
				} else {
					bodies[i] = []T{sRet(eVar("x"))}
				}
			} else {
				bodies[i] = []T{ended}
			}
		}
		t.gen = append(t.gen, fn(o.name, []T{param("v", t.pvTy(), false)}, o.ty, nil, nil, []T{sCase(eVar("v"), pats, bodies)}))
	}
}

// ---- the conversions Parse's bodies make ---------------------------------------------------

// pvConversion: a call of match_value, list_value or no_value (`brava.as_word` into ParsedValue)
// is the injection of its argument's member.
func (t *translator) pvConversion(c *parse.CallExpr, fd *parse.FunctionDecl) (T, bool) {
	switch fd.Name.Name {
	case "no_value":
		return eInject("n", eVal(valBool(false))), true
	case "match_value":
		if len(c.Args) == 1 {
			if at := t.typeOf(c.Args[0].Value); at != nil {
				return eCall(t.pvIn(at, c), []T{t.expr(c.Args[0].Value)}), true
			}
		}
	case "list_value":
		if len(c.Args) == 1 {
			return eInject("l", t.expr(c.Args[0].Value)), true
		}
	}
	return nil, false
}

// ---- the typed surface -----------------------------------------------------------------------

var parseTypedSurfaces = map[string]int{
	"parse": 2, "map": 2, "combine": 3, "find": 2, "find_after": 3, "find_all": 2, "replace_first": 3, "replace_all": 3,
}

// parseFn: the function `name` with a body of the Parse package.
func (t *translator) parseFn(name string) *parse.FunctionDecl {
	var best *parse.FunctionDecl
	for fd, p := range t.libPkg {
		if p == "Parse" && fd.Name.Name == name && fd.Body != nil {
			if best == nil || fd.Name.Span.Start < best.Name.Span.Start {
				best = fd
			}
		}
	}
	return best
}

// parseTypedCall translates a call of a typed surface function of Parse (a bodiless declaration: the
// compiler lowers the call to Parse's ParsedValue body and converts the result, parse_typed.go).
func (t *translator) parseTypedCall(c *parse.CallExpr, sym *check.Symbol, name string) (T, bool) {
	if t.proof || !t.hasLibPkg("Parse") {
		return nil, false
	}
	if name == "member_of" || name == "boundary_of" {
		// the type argument has no value, so the call may carry no symbol (a program's own
		// function of the name has a body)
		if sym != nil {
			if fd := declFn(sym); fd != nil && fd.Body != nil && t.libPkg[fd] != "Parse" {
				return nil, false
			}
		}
		return t.parseGlyphCall(c, name)
	}
	if sym == nil {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil || fd.Body != nil || t.libPkg[fd] != "Parse" {
		return nil, false
	}
	n, ok := parseTypedSurfaces[name]
	if !ok {
		return nil, false
	}
	var operands []parse.Expr
	if m, ok := c.Func.(*parse.MemberExpr); ok {
		if obj, ok := m.Object.(*parse.IdentExpr); !ok || t.cr.Refs[obj] == nil || t.cr.Refs[obj].Kind != check.SymPackage {
			operands = append(operands, m.Object)
		}
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			t.unsupported(c, "a named or `mutable` argument to %s", name)
			return bad, true
		}
		operands = append(operands, a.Value)
	}
	if len(operands) != n {
		return nil, false
	}
	rt := t.typeOf(c)
	switch name {
	case "find", "find_after":
		if rt == nil || rt.Kind != check.TkRef {
			t.unsupported(c, "%s with no resolved result type", name)
			return bad, true
		}
		el := typeArg(rt, rt.Elem, 0)
		tf := "typed_" + name
		start := eVal(valInt(bigOne()))
		if name == "find_after" {
			start = t.expr(operands[2])
		}
		body := t.parseFn(tf)
		if body == nil {
			t.unsupported(c, "%s: Parse's %s is not loaded", name, tf)
			return bad, true
		}
		callee, ok := t.callee(body)
		if !ok {
			t.unsupported(c, "%s: Parse's %s is not a function of this program", name, tf)
			return bad, true
		}
		optFn := t.pvFirstFn(rt, el, c)
		return eCall(optFn, []T{eCall(callee, []T{t.expr(operands[0]), t.expr(operands[1]), start})}), true
	case "find_all":
		if rt == nil || rt.Kind != check.TkSequence {
			t.unsupported(c, "find_all with no resolved result type")
			return bad, true
		}
		body := t.parseFn("typed_find_all")
		if body == nil {
			t.unsupported(c, "find_all: Parse's typed_find_all is not loaded")
			return bad, true
		}
		callee, ok := t.callee(body)
		if !ok {
			t.unsupported(c, "find_all: Parse's typed_find_all is not a function of this program")
			return bad, true
		}
		return eCall(t.pvListFn(rt, c), []T{eCall(callee, []T{t.expr(operands[0]), t.expr(operands[1])})}), true
	case "parse":
		if rt == nil || rt.Kind != check.TkContract || len(rt.Params) != 2 || len(rt.Cases) != 2 {
			t.unsupported(c, "parse with no resolved Result type")
			return bad, true
		}
		body := t.parseFn("typed_parse")
		if body == nil {
			t.unsupported(c, "parse: Parse's typed_parse is not loaded")
			return bad, true
		}
		callee, ok := t.callee(body)
		var src *check.TypeInfo
		if sym := t.crOf(body).Symbols[body]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
			src = sym.Type.Returns[0]
		}
		if !ok || src == nil {
			t.unsupported(c, "parse: Parse's typed_parse is not a function of this program")
			return bad, true
		}
		conv := t.pvResultFn(src, rt, c)
		return eCall(conv, []T{eCall(callee, []T{t.expr(operands[0]), t.expr(operands[1])})}), true
	case "map":
		if rt == nil {
			t.unsupported(c, "map with no resolved result type")
			return bad, true
		}
		ad, ok := t.pvAdapter(operands[1], c, true)
		if !ok {
			return bad, true
		}
		body := t.parseFn("typed_map")
		if body == nil {
			t.unsupported(c, "map: Parse's typed_map is not loaded")
			return bad, true
		}
		callee, ok := t.callee(body)
		if !ok {
			t.unsupported(c, "map: Parse's typed_map is not a function of this program")
			return bad, true
		}
		return eCall(callee, []T{t.expr(operands[0]), ad}), true
	case "combine":
		// combine(a, b, f) (R-17-PARSE-27): Parse's typed_combine over f
		// adapted to two ParsedValues
		if rt == nil {
			t.unsupported(c, "combine with no resolved result type")
			return bad, true
		}
		ad, ok := t.pvAdapter2(operands[2], c)
		if !ok {
			return bad, true
		}
		body := t.parseFn("typed_combine")
		if body == nil {
			t.unsupported(c, "combine: Parse's typed_combine is not loaded")
			return bad, true
		}
		callee, ok := t.callee(body)
		if !ok {
			t.unsupported(c, "combine: Parse's typed_combine is not a function of this program")
			return bad, true
		}
		return eCall(callee, []T{t.expr(operands[0]), t.expr(operands[1]), ad}), true
	case "replace_first", "replace_all":
		ft := t.typeOf(operands[2])
		if ft == nil || ft.Kind != check.TkFunc {
			return nil, false // the String form has a body
		}
		ad, ok := t.pvAdapter(operands[2], c, false)
		if !ok {
			return bad, true
		}
		body := t.parseFn("typed_" + name)
		if body == nil {
			t.unsupported(c, "%s: Parse's typed_%s is not loaded", name, name)
			return bad, true
		}
		callee, ok := t.callee(body)
		if !ok {
			t.unsupported(c, "%s: Parse's typed_%s is not a function of this program", name, name)
			return bad, true
		}
		return eCall(callee, []T{t.expr(operands[0]), t.expr(operands[1]), ad}), true
	}
	t.unsupported(c, "a call of %s of the Parse package (its typed form is not translated)", name)
	return bad, true
}

// pvAdapter is the closure that hands Parse a user function f over T as a function over
// ParsedValue (the lowerer's valueAdapterOf): the closure of a generated function whose environment
// is empty (a core closure's environment is a literal record, R-11-NEST-2, so f is a named
// function of the program, with no capture), converting the ParsedValue to f's parameter type and,
// for map, its result back (`toPV`); a replacement's String result is the String itself.
func (t *translator) pvAdapter(f parse.Expr, at parse.Node, toPV bool) (T, bool) {
	id, ok := f.(*parse.IdentExpr)
	if !ok {
		t.unsupported(at, "a function value that is not the name of a function (a closure's environment is a literal record, R-11-NEST-2) given to a typed Parse call")
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymFunction || declFn(sym) == nil {
		t.unsupported(at, "a function value that is not the name of a function of the program given to a typed Parse call")
		return nil, false
	}
	fd := declFn(sym)
	fty := t.typeOf(id)
	if fty == nil || fty.Kind != check.TkFunc {
		fty = sym.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != 1 || len(fty.Returns) != 1 {
		t.unsupported(at, "a function value of other than one parameter and one result given to a typed Parse call")
		return nil, false
	}
	core, ok := t.callee(fd)
	if !ok || t.genericRun(fd) || len(t.caps[fd]) > 0 {
		t.unsupported(at, "a generic or capturing function %s given to a typed Parse call", fd.Name.Name)
		return nil, false
	}
	name := "pv'ad'" + core
	if !toPV {
		name = "pv'ar'" + core
	}
	envTy := "Env'" + name
	if !t.pv().inDone[name] {
		t.pv().inDone[name] = true
		out := t.pvOutFn(fty.Params[0], at)
		var res T = eCall(core, []T{eCall(out, []T{eVar("v")})})
		var rty T = t.ty(fty.Returns[0], at)
		if toPV {
			res = eCall(t.pvIn(fty.Returns[0], at), []T{res})
			rty = t.pvTy()
		}
		t.gen = append(t.gen, fn(name, []T{param("env", tyRecord(envTy, nil, nil), false), param("v", t.pvTy(), false)}, rty, nil, nil, []T{sRet(res)}))
	}
	return eVal(ctor("closure", map[string]T{"fn": name,
		"env": ctor("record", map[string]T{"name": envTy, "fields": list(nil)})})), true
}

// pvAdapter2 is pvAdapter for combine's function of two parameters: a
// closure taking two ParsedValues and giving the ParsedValue of f's result.
func (t *translator) pvAdapter2(f parse.Expr, at parse.Node) (T, bool) {
	id, ok := f.(*parse.IdentExpr)
	if !ok {
		t.unsupported(at, "a function value that is not the name of a function given to combine")
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymFunction || declFn(sym) == nil {
		t.unsupported(at, "a function value that is not the name of a function of the program given to combine")
		return nil, false
	}
	fd := declFn(sym)
	fty := t.typeOf(id)
	if fty == nil || fty.Kind != check.TkFunc {
		fty = sym.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != 2 || len(fty.Returns) != 1 {
		t.unsupported(at, "a function value of other than two parameters and one result given to combine")
		return nil, false
	}
	core, ok := t.callee(fd)
	if !ok || t.genericRun(fd) || len(t.caps[fd]) > 0 {
		t.unsupported(at, "a generic or capturing function %s given to combine", fd.Name.Name)
		return nil, false
	}
	name := "pv'ad2'" + core
	envTy := "Env'" + name
	if !t.pv().inDone[name] {
		t.pv().inDone[name] = true
		left := eCall(t.pvOutFn(fty.Params[0], at), []T{eVar("v")})
		right := eCall(t.pvOutFn(fty.Params[1], at), []T{eVar("w")})
		res := eCall(t.pvIn(fty.Returns[0], at), []T{eCall(core, []T{left, right})})
		t.gen = append(t.gen, fn(name, []T{param("env", tyRecord(envTy, nil, nil), false),
			param("v", t.pvTy(), false), param("w", t.pvTy(), false)}, t.pvTy(), nil, nil, []T{sRet(res)}))
	}
	return eVal(ctor("closure", map[string]T{"fn": name,
		"env": ctor("record", map[string]T{"name": envTy, "fields": list(nil)})})), true
}

func bigOne() *big.Int { return big.NewInt(1) }

// pvFirstFn: `first'T(vs: List(ParsedValue)) return @T`: NONE for no value, else the first as a T.
func (t *translator) pvFirstFn(opt, el *check.TypeInfo, at parse.Node) string {
	name := t.pvFnName("first", opt, at)
	if t.pv().inDone[name] {
		return name
	}
	t.pv().inDone[name] = true
	out := t.pvOutFn(el, at)
	t.gen = append(t.gen, fn(name, []T{param("vs", tyList(t.pvTy()), false)}, t.ty(opt, at), nil, nil, []T{
		sCond(ePrim("eq", ePrim("count", eVar("vs")), eVal(valInt(big.NewInt(0)))), []T{sRet(eVal(valNone))}, nil),
		sRet(promoted(eCall(out, []T{ePrim("first", eVar("vs"))}))),
	}))
	return name
}

// pvListFn: `all'T(vs: List(ParsedValue)) return List(T)`.
func (t *translator) pvListFn(lst *check.TypeInfo, at parse.Node) string {
	name := t.pvFnName("all", lst, at)
	if t.pv().inDone[name] {
		return name
	}
	t.pv().inDone[name] = true
	el := typeArg(lst, lst.Elem, 0)
	out := t.pvOutFn(el, at)
	body := []T{sDecl("r", t.ty(lst, at), eVal(valList(nil)))}
	body = append(body, t.eachOf("vs", t.pvTy(), "e", []T{sAssign("r", ePrim("append", eVar("r"), eCall(out, []T{eVar("e")})))})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("vs", tyList(t.pvTy()), false)}, t.ty(lst, at), nil, nil, body))
	return name
}

// parseGlyphCall translates member_of(Glyphs), boundary_of(Glyphs) and the chained member_of(p, Glyphs)
// (R-17-PARSE-7, R-17-PARSE-17): a call of Parse's glyph_set / glyph_boundary over the intervals of
// the type argument, which the compiler knows (it has no run-time value).
func (t *translator) parseGlyphCall(c *parse.CallExpr, name string) (T, bool) {
	var operands []parse.Expr
	if m, ok := c.Func.(*parse.MemberExpr); ok {
		if obj, ok := m.Object.(*parse.IdentExpr); !ok || t.cr.Refs[obj] == nil || t.cr.Refs[obj].Kind != check.SymPackage {
			operands = append(operands, m.Object)
		}
	}
	for _, a := range c.Args {
		operands = append(operands, a.Value)
	}
	if len(operands) == 0 {
		return nil, false
	}
	ti := check.GlyphClassType(t.cr, operands[len(operands)-1])
	if ti == nil || ti.Kind != check.TkChar {
		return nil, false // not Parse's: the call is translated as any other
	}
	helper := "glyph_set"
	if name == "boundary_of" {
		helper = "glyph_boundary"
	}
	body := t.parseFn(helper)
	if body == nil {
		t.unsupported(c, "%s: Parse's %s is not loaded", name, helper)
		return bad, true
	}
	callee, ok := t.callee(body)
	if !ok {
		t.unsupported(c, "%s: Parse's %s is not a function of this program", name, helper)
		return bad, true
	}
	spans, neg := glyphSpans(ti)
	g := eCall(callee, []T{eVal(valStr(spans)), eVal(valBool(neg))})
	if len(operands) == 1 {
		return g, true
	}
	seq := t.parseFn("sequence_of")
	if seq == nil {
		t.unsupported(c, "%s: Parse's sequence_of is not loaded", name)
		return bad, true
	}
	sc, ok := t.callee(seq)
	if !ok {
		t.unsupported(c, "%s: Parse's sequence_of is not a function of this program", name)
		return bad, true
	}
	return eCall(sc, []T{t.expr(operands[0]), g}), true
}

// glyphSpans renders a CodePoint type as glyph_set's spans: the first and last character of each
// interval of members, ascending; CodePoint itself is every code point (empty spans, neg TRUE).
// Surrogates are not characters of a String and are left out, and so is code point 0 (the
// lowerer's glyphSpans, which this mirrors).
func glyphSpans(ti *check.TypeInfo) (string, bool) {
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

// parserSequence translates `a & b` over Parsers (a Parser's `&` is declared without a body: the
// compiler routes it to Parse's sequence_of, R-17-PARSE-2).
func (t *translator) parserSequence(x *parse.ConcatExpr) (T, bool) {
	if t.proof || !t.hasLibPkg("Parse") {
		return nil, false
	}
	lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
	if !(lt != nil && check.IsParserClass(lt)) && !(rt != nil && check.IsParserClass(rt)) {
		return nil, false
	}
	body := t.parseFn("sequence_of")
	if body == nil {
		t.unsupported(x, "`&` of Parsers: Parse's sequence_of is not loaded")
		return bad, true
	}
	callee, ok := t.callee(body)
	if !ok {
		t.unsupported(x, "`&` of Parsers: Parse's sequence_of is not a function of this program")
		return bad, true
	}
	return eCall(callee, []T{t.expr(x.Left), t.expr(x.Right)}), true
}

// pvResultFn: `result'T(r: Result(ParsedValue, E)) return Result(T, E)`: Ok carries its value as a T,
// Err its error unchanged.
func (t *translator) pvResultFn(src, dst *check.TypeInfo, at parse.Node) string {
	name := t.pvFnName("result", dst, at)
	if t.pv().inDone[name] {
		return name
	}
	t.pv().inDone[name] = true
	out := t.pvOutFn(dst.Params[0], at)
	pre := func(tag, field string, v T) T {
		return sRet(eInject(tag, eRecord(tag, []string{field}, []T{v})))
	}
	body := []T{sCase(eVar("r"), []T{patTag("Ok", "o"), patTag("Err", "e")}, [][]T{
		{pre("Ok", "value", eCall(out, []T{eField(eVar("o"), "value")}))},
		{pre("Err", "error", eField(eVar("e"), "error"))},
	})}
	t.gen = append(t.gen, fn(name, []T{param("r", t.ty(src, at), false)}, t.ty(dst, at), nil, nil, body))
	return name
}

// hostIntrinsics: the `is intrinsic` functions of the Math package that are the host's instructions
// (LLVM's float intrinsics, the bitcasts between a float and its bits). The core has no primitive
// for them; each call is one gateway step `Hardware.<intrinsic>` the oracle answers (finding #2032,
// `Hardware.lean`, rationale 27 section 8): the answer is adversarial input, the guard refuses one
// outside the declared result type, and every theorem holds for every answer.
var hostIntrinsics = map[string]bool{
	"brava.bitcast_f64_to_i64": true, "brava.bitcast_i64_to_f64": true,
	"brava.math_sqrt": true, "brava.math_fabs": true, "brava.math_floor": true, "brava.math_ceil": true,
	"brava.math_trunc": true, "brava.math_round": true, "brava.math_fma": true,
	"brava.math_minnum": true, "brava.math_maxnum": true,
}

// hostIntrinsicCall translates a call of a host intrinsic into the gateway call named after it.
func (t *translator) hostIntrinsicCall(c *parse.CallExpr, sym *check.Symbol) (T, bool) {
	if t.proof || sym == nil {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil || fd.Body != nil || !hostIntrinsics[fd.IntrinsicName] {
		return nil, false
	}
	var fty *check.TypeInfo
	if s := t.crOf(fd).Symbols[fd]; s != nil {
		fty = s.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Returns) != 1 || len(fty.Params) != len(c.Args) {
		t.unsupported(c, "a call of the host intrinsic %s with no resolved signature", fd.Name.Name)
		return bad, true
	}
	var ps []T
	var args []T
	for i, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			t.unsupported(c, "a named or `mutable` argument to %s", fd.Name.Name)
			return bad, true
		}
		ps = append(ps, t.ty(fty.Params[i], c))
		args = append(args, t.exprAs(a.Value, fty.Params[i]))
	}
	res := t.ty(fty.Returns[0], c)
	name := "Hardware." + strings.TrimPrefix(fd.IntrinsicName, "brava.")
	enc, _ := Encode(map[string]T{"p": ps, "r": res})
	if t.gwSig == nil {
		t.gwSig = map[string]string{}
	}
	if _, seen := t.gwSig[name]; !seen {
		t.gwSig[name] = string(enc)
		t.userGws = append(t.userGws, gateway(name, ps, res))
	}
	return eGateway(name, args...), true
}
