package lower

import (
	"fmt"
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Parse library support (§17.22, finding #425).
//
// The Parse package is ordinary Brava (standard_source/Parse/parse.brava): its
// combinators, matcher and search functions are bodied stdlib functions
// lowered like any other. The one piece of surface the lowerer must route
// is the sequence operator: `a & b` on two Parsers is a ConcatExpr, which
// otherwise lowers to String concatenation. It calls the package's
// `sequence_of(a, b)` body instead.

// lowerParserSequence lowers `a & b` over two Parsers to a call of the
// Parse package's sequence_of. ok is false for every other `&`.
func (l *lowerer) lowerParserSequence(x *parse.ConcatExpr) (value, bool) {
	if !l.isParserExpr(x.Left) && !l.isParserExpr(x.Right) {
		return value{}, false
	}
	e, ok := l.knownFuncs["Parser_sequence_of"]
	if !ok {
		e, ok = l.knownFuncs["sequence_of"]
	}
	if !ok || e.mangled == "" {
		panic("lowerParserSequence: Parse.sequence_of is not registered (finding #425)")
	}
	_ = e
	a := l.lowerExprV(x.Left)
	b := l.lowerExprV(x.Right)
	return l.parserSequenceV(a, b), true
}

// parserSequenceV is lowerParserSequence's value core: Parse's
// sequence_of on the two parsers.
func (l *lowerer) parserSequenceV(a, b value) value {
	e, ok := l.knownFuncs["Parser_sequence_of"]
	if !ok {
		e, ok = l.knownFuncs["sequence_of"]
	}
	if !ok || e.mangled == "" {
		panic("parserSequenceV: Parse.sequence_of is not registered (finding #425)")
	}
	ar, br := coerce(l.b, a, "ptr"), coerce(l.b, b, "ptr")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", r, e.mangled, ar, br)
	return value{reg: r, ty: "ptr"}
}

// externClassByFields names the imported class whose declared field list
// equals ti's. A call's result type can be an instantiated clone of a
// parameterised class (`Parser(Match)` built inside Parse) that neither
// the consumer's nor the declaring package's symbol table binds by
// identity; its field names still identify the class (finding #425).
func (l *lowerer) externClassByFields(ti *check.TypeInfo) string {
	if ti == nil || ti.Kind != check.TkClass || len(ti.Fields) == 0 {
		return ""
	}
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.CR == nil {
			continue
		}
		for _, e := range ext.Pkg.Public {
			cd, ok := e.Decl.(*parse.ClassDecl)
			if !ok {
				continue
			}
			sym := ext.CR.Symbols[cd]
			if sym == nil || sym.Type == nil || len(sym.Type.Fields) != len(ti.Fields) {
				continue
			}
			same := true
			for i, f := range sym.Type.Fields {
				if f.Name != ti.Fields[i].Name {
					same = false
					break
				}
			}
			if same {
				return cd.Name.Name
			}
		}
	}
	return ""
}

// uniqueExternClassMethod returns the `<Class>_<member>` knownFuncs key
// when exactly one imported class registers a method named member. It is
// the last resort of a method-form call whose receiver type names no class
// (a mistyped instantiated clone, finding #425).
func (l *lowerer) uniqueExternClassMethod(member string, nargs int) string {
	found := ""
	for _, ext := range l.externs {
		if ext.Pkg == nil {
			continue
		}
		for _, e := range ext.Pkg.Public {
			cd, ok := e.Decl.(*parse.ClassDecl)
			if !ok {
				continue
			}
			if cd.Name.Name == "PriorityQueue" && check.IsCompilerProvidedName(member) {
				// PriorityQueue's count / is_empty / peek … share the
				// collection primitives' names; a receiver that names no
				// class is not a queue (finding #580).
				continue
			}
			key := fmt.Sprintf("%s_%s#%d", cd.Name.Name, member, nargs)
			if _, ok := l.knownFuncs[key]; !ok {
				key = cd.Name.Name + "_" + member
			}
			if _, ok := l.knownFuncs[key]; !ok {
				continue
			}
			if found != "" && found != key {
				return ""
			}
			found = key
		}
	}
	return found
}

// isParserExpr reports whether e is a Parser-valued operand of `&`.
// `&` is defined on String, List and Parser only (§9, R-17-PARSE-13), so
// a class-typed operand is a Parser. A Parser-returning call's result can
// type as an instantiated clone that names no class, and a nested `a & b`
// may carry the String type the checker gives `&`, so the class kind (not
// the name) decides and a nested sequence is inspected through.
func (l *lowerer) isParserExpr(e parse.Expr) bool {
	if c, ok := e.(*parse.ConcatExpr); ok {
		return l.isParserExpr(c.Left) || l.isParserExpr(c.Right)
	}
	// A method-form combinator on a Parser (`p.capture("x")`): the
	// checker types it as unknown (finding #490).
	if call, ok := e.(*parse.CallExpr); ok {
		if m, ok := call.Func.(*parse.MemberExpr); ok && check.IsParserCombinator(m.Member.Name) {
			if obj, ok := m.Object.(*parse.IdentExpr); !ok || l.cr.Refs[obj] == nil || l.cr.Refs[obj].Kind != check.SymPackage {
				if l.isParserExpr(m.Object) {
					return true
				}
			}
		}
	}
	t := l.cr.TypeOf[e]
	if t == nil || t.Kind == check.TkBad {
		t = l.exprTypeInfo(e)
	}
	return t != nil && t.Kind == check.TkClass
}

// externClassFuncForArg returns the `<Class>_<name>` knownFuncs key when
// arg is a value of an imported class that registers a function name.
func (l *lowerer) externClassFuncForArg(name string, arg parse.Expr, nargs int) string {
	t := l.cr.TypeOf[arg]
	if t == nil || t.Kind == check.TkBad {
		t = l.exprTypeInfo(arg)
	}
	if t != nil && t.Kind == check.TkRef {
		t = t.Elem // a narrowed `@Match`
	}
	if t == nil || t.Kind != check.TkClass {
		return ""
	}
	cls := l.externClassByFields(t)
	if cls == "" {
		return ""
	}
	if key := fmt.Sprintf("%s_%s#%d", cls, name, nargs); l.knownFuncs[key].mangled != "" {
		return key
	}
	key := cls + "_" + name
	if _, ok := l.knownFuncs[key]; ok {
		return key
	}
	return ""
}

// classFuncWins reports that an imported class's own function (own, the one
// its `<Class>_<name>` key holds) must replace fd, the function the checker
// picked for the call (lowerCallOverload, finding #425): fd is another
// function than own and is not one of the same class's overloads. The key
// holds one entry per name and arity, so an overload of the class the
// checker resolved by the argument's type (`directory_name(OsName)` beside
// `directory_name(String)`) is the call's callee as it stands (#2721).
func (l *lowerer) classFuncWins(own, fd *parse.FunctionDecl) bool {
	if own == fd {
		return false
	}
	if own == nil || fd == nil {
		return true
	}
	cd := l.declaringClassOf(own)
	return cd == nil || cd != l.declaringClassOf(fd)
}

// declaringClassOf is the class of a consumed package that declares fd as one
// of its own functions, or nil.
func (l *lowerer) declaringClassOf(fd *parse.FunctionDecl) *parse.ClassDecl {
	for _, ext := range l.externs {
		if ext.Pkg == nil {
			continue
		}
		for _, e := range ext.Pkg.Public {
			cd, ok := e.Decl.(*parse.ClassDecl)
			if !ok {
				continue
			}
			for _, ms := range [][]parse.Node{cd.Public, cd.Private} {
				for _, m := range ms {
					if m == parse.Node(fd) {
						return cd
					}
				}
			}
		}
	}
	return nil
}

// parseHelper returns the knownFuncs entry of a Parse class function the
// lowerer calls on the program's behalf, or panics: the package is loaded
// whenever a Parse surface is used.
func (l *lowerer) parseHelper(class, name string) funcEntry {
	e, ok := l.knownFuncs[class+"_"+name]
	if !ok {
		e, ok = l.knownFuncs[name]
	}
	if !ok || e.mangled == "" {
		panic(fmt.Sprintf("Parse.%s is not registered (finding #490)", name))
	}
	return e
}

// prebuildParser converts a compile-time-evaluable Parser bound to a
// BuiltParser parameter (cr.ParserBuilds, R-17-PARSE-24): the checker has
// checked it, Parse's prebuilt wraps it.
// The call is prebuilt's instance over the parser's type argument and the
// slot's (instantiateTypes: no erased body, finding #977); src is the
// converted expression.
func (l *lowerer) prebuildParser(v value, src parse.Expr) value {
	e := l.parseHelper("BuiltParser", "prebuilt")
	mangled := e.mangled
	if fd := e.overloadDecl; fd != nil {
		name, _, ok := l.instantiateTypes(fd, e.mangled, []*check.TypeInfo{l.parserTypeOf(src)}, l.cr.ParserBuildTypes[src])
		if !ok {
			panic(fmt.Sprintf("Parse.prebuilt: no instance for the conversion of %T (finding #977)", src))
		}
		mangled = name
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s)", r, mangled, coerce(l.b, v, "ptr"))
	return value{reg: r, ty: "ptr"}
}

// parserTypeOf is the Parser(T) type of a parser expression: the
// checker's, or the declared result of the Parse function it calls
// (`member_of(Digit)`, whose type-witness parameter leaves the call
// untyped: Parse's glyph_set result).
func (l *lowerer) parserTypeOf(x parse.Expr) *check.TypeInfo {
	if t := l.cr.TypeOf[x]; t != nil && check.IsParserClass(t) {
		return t
	}
	call, ok := x.(*parse.CallExpr)
	if !ok || len(call.Args) == 0 {
		return nil
	}
	name := ""
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
	case *parse.MemberExpr:
		name = f.Member.Name
	}
	if name != "member_of" && name != "boundary_of" {
		return nil
	}
	if ti := check.GlyphClassType(l.cr, call.Args[len(call.Args)-1].Value); ti == nil || ti.Kind != check.TkChar {
		return nil
	}
	if fd := l.parseHelper("Parser", "glyph_set").overloadDecl; fd != nil {
		if sym := l.symOf(fd); sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
			return sym.Type.Returns[0]
		}
	}
	return nil
}

// lowerParseGlyphCall lowers member_of(Glyphs) and boundary_of(Glyphs)
// (R-17-PARSE-7, R-17-PARSE-17) — and the chained member_of(p, Glyphs) —
// to Parse's glyph_set / glyph_boundary over the type's intervals, which
// the compiler knows: the type argument has no run-time value.
func (l *lowerer) lowerParseGlyphCall(x *parse.CallExpr) (value, bool) {
	name := ""
	var operands []parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
		if sym := l.cr.Refs[f]; sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Body != nil {
				return value{}, false // the program's own function
			}
		}
	case *parse.MemberExpr:
		name = f.Member.Name
		if obj, ok := f.Object.(*parse.IdentExpr); !ok || l.cr.Refs[obj] == nil || l.cr.Refs[obj].Kind != check.SymPackage {
			operands = append(operands, f.Object)
		}
	default:
		return value{}, false
	}
	if name != "member_of" && name != "boundary_of" {
		return value{}, false
	}
	for _, a := range x.Args {
		operands = append(operands, a.Value)
	}
	if len(operands) == 0 {
		return value{}, false
	}
	ti := check.GlyphClassType(l.cr, operands[len(operands)-1])
	if ti == nil || ti.Kind != check.TkChar {
		return value{}, false
	}
	helper := "glyph_set"
	if name == "boundary_of" {
		helper = "glyph_boundary"
	}
	e := l.parseHelper("Parser", helper)
	spans, neg := glyphSpans(ti)
	str := l.staticString(spans).reg
	negBit := "false"
	if neg {
		negBit = "true"
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, i1 %s)", r, e.mangled, str, negBit)
	if len(operands) == 1 {
		return value{reg: r, ty: "ptr"}, true
	}
	seq := l.parseHelper("Parser", "sequence_of")
	p := coerce(l.b, l.lowerExprV(operands[0]), "ptr")
	out := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", out, seq.mangled, p, r)
	return value{reg: out, ty: "ptr"}, true
}

// glyphSpans renders a CodePoint type as glyph_set's spans: the first and
// last character of each interval of members, ascending. CodePoint itself
// is every code point (empty spans, neg TRUE). Surrogates are not
// characters of a String and are left out; so is code point 0.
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
