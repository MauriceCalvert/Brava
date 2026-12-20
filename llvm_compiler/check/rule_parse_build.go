package check

import (
	"strconv"
	"strings"

	"bravac/parse"
)

// Parse built parsers and glyph classes (finding #490).
//
// R-17-PARSE-24: the search, replace, split and parse
// operations take a BuiltParser(T). A Parser expression that is
// compile-time evaluable (§12.9) is accepted in that position: the
// compiler checks it here — a duplicate capture name is E_NAME_AMBIGUOUS
// (R-17-PARSE-18), a parser larger than the documented
// limit E_PARSER_TOO_LARGE — and records it in cr.ParserBuilds, where the
// lowerer converts it with Parse's prebuilt. Any other Parser there is
// E_TYPE: a parser built from run-time values goes through build(p).
//
// R-17-PARSE-7: member_of and boundary_of take CodePoint
// or a glyph subset of it; any other type is E_TYPE.

// MaxParserSize is Parse's documented size limit (MAX_PARSER_SIZE in
// standard_source/Parse/parse.brava): a parser's node count with every
// repetition expanded to its bound.
const MaxParserSize = 1_000_000

// parserCombinators names the Parse functions that return a Parser when
// called in method form on a Parser (`p.capture("x")`). The checker types
// such a call on an imported class value as unknown, so the shape (a
// Parser receiver and one of these names) identifies it.
var parserCombinators = map[string]bool{
	"char": true, "text": true, "any_char": true, "any_char_all": true,
	"member_of": true, "whitespace": true, "one_of": true, "none_of": true,
	"char_range": true, "optional": true, "zero_or_more": true,
	"one_or_more": true, "repeat": true, "between": true,
	"sequence_of": true, "either": true, "capture": true,
	"skip_left": true, "skip_right": true, "combine": true,
	"except": true,
}

// IsParserCombinator reports whether name is a Parse function that
// returns a Parser when called in method form on one.
func IsParserCombinator(name string) bool { return parserCombinators[name] }

// IsParserClass reports whether ti is Parse's Parser class (identified by
// its fields: an instantiated clone binds to no symbol).
func IsParserClass(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkClass {
		return false
	}
	kids, thunk := false, false
	for _, f := range ti.Fields {
		switch f.Name {
		case "kids":
			kids = true
		case "thunk":
			thunk = true
		}
	}
	return kids && thunk
}

// IsBuiltParserClass reports whether ti is Parse's BuiltParser class: a
// class whose fields are built_from, a Parser, and linked, its node
// table (R-17-GRAMMAR-3).
func IsBuiltParserClass(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkClass || len(ti.Fields) != 2 {
		return false
	}
	return ti.Fields[0].Name == "built_from" && IsParserClass(ti.Fields[0].Type) &&
		ti.Fields[1].Name == "linked"
}

// parserValued reports whether e denotes a Parser value.
func (c *checker) parserValued(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.ConcatExpr:
		return c.parserValued(x.Left) || c.parserValued(x.Right)
	case *parse.CallExpr:
		if m, ok := x.Func.(*parse.MemberExpr); ok && parserCombinators[m.Member.Name] &&
			!c.isPackageObject(m.Object) && c.parserValued(m.Object) {
			return true
		}
	}
	return IsParserClass(c.cr.TypeOf[e])
}

// recordParserBuild records e, a compile-time-evaluable Parser bound to
// the BuiltParser slot of type slot, in cr.ParserBuilds, and the
// BuiltParser(T) instance it is converted to in cr.ParserBuildTypes: the
// slot's type over the parser's own type argument (a generic parameter's
// `BuiltParser(T)` takes the argument's T).
func (c *checker) recordParserBuild(e parse.Expr, slot *TypeInfo) {
	if c.cr.ParserBuilds == nil {
		c.cr.ParserBuilds = make(map[parse.Expr]bool)
	}
	c.cr.ParserBuilds[e] = true
	if slot == nil || slot.Kind != TkClass {
		return
	}
	if mentionsTypeParam(slot) {
		pt := c.cr.TypeOf[e]
		if !IsParserClass(pt) || len(pt.Params) != 1 || len(slot.Params) != 1 || slot.Params[0].Kind != TkTypeParam {
			return
		}
		slot = c.substituteInstance(slot, map[string]*TypeInfo{slot.Params[0].ParamName: pt.Params[0]})
		if slot == nil || mentionsTypeParam(slot) {
			return
		}
	}
	if c.cr.ParserBuildTypes == nil {
		c.cr.ParserBuildTypes = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.ParserBuildTypes[e] = slot
}

// ruleParserBuildArg checks each Parser bound to a BuiltParser parameter.
func (c *checker) ruleParserBuildArg(call *parse.CallExpr) {
	fd := c.siteCallee(call)
	if fd == nil {
		return
	}
	for i := range fd.Params {
		if !isNamedParamType(fd.Params[i].Typ, "BuiltParser") {
			continue
		}
		arg := c.argForParam(call, fd, i)
		if arg == nil || !c.parserValued(arg) {
			continue
		}
		if !c.compileTimeEvaluable(arg, map[parse.Node]bool{}) {
			c.errorf(parse.NodeSpan(arg), "E_TYPE",
				"the parser given to %q is built from run-time values, not a BuiltParser; build it with build(p) (R-17-PARSE-24)",
				fd.Name.Name)
			continue
		}
		// the parameter's type, from the callee's symbol (a library
		// function's declaration has no Symbols entry in this unit)
		var slot *TypeInfo
		for _, sym := range []*Symbol{c.cr.Symbols[fd], c.cr.Overload[call], c.cr.MethodOverload[call], c.callTargetSym(call)} {
			if sym != nil && sym.Decl == parse.Node(fd) && sym.Type != nil && sym.Type.Kind == TkFunc && i < len(sym.Type.Params) {
				slot = sym.Type.Params[i]
				break
			}
		}
		c.recordParserBuild(arg, slot)
		if c.namesParserConstant(arg) {
			continue // checked at its declaration
		}
		c.checkParserDefects(arg)
	}
}

// ruleParserBuildBinding checks a Parser bound to a declared
// BuiltParser(T) slot — a constant, a variable, a returned value
// (R-17-PARSE-24, finding #542): a compile-time-evaluable parser is
// recorded in cr.ParserBuilds for the lowerer to prebuild, any other is
// E_TYPE. what names the slot for the diagnostic; slot is its declared
// type (a declaration's or a function result's: a type expression is not
// always typed in TypeOf, and the conversion needs the instance).
func (c *checker) ruleParserBuildBinding(typ parse.TypeExpr, init parse.Expr, what string, slot *TypeInfo) {
	if init == nil || !isNamedParamType(typ, "BuiltParser") || !c.parserValued(init) {
		return
	}
	if IsBuiltParserClass(c.cr.TypeOf[init]) {
		return // already a BuiltParser (build's Ok value, prebuilt)
	}
	if !c.compileTimeEvaluable(init, map[parse.Node]bool{}) {
		c.errorf(parse.NodeSpan(init), "E_TYPE",
			"the parser bound to %s is built from run-time values, not a BuiltParser; build it with build(p) (R-17-PARSE-24)",
			what)
		return
	}
	if slot == nil {
		slot = c.cr.TypeOf[typ]
	}
	c.recordParserBuild(init, slot)
	if c.namesParserConstant(init) {
		return // checked at its declaration
	}
	c.checkParserDefects(init)
}

// ruleParserLocalConst checks a local UPPERCASE Parser constant whose
// initialiser is compile-time evaluable, as a package constant is.
func (c *checker) ruleParserLocalConst(d *parse.TypedVarDecl) {
	if d == nil || d.Init == nil || !isNamedParamType(d.Typ, "Parser") || !isUpperName(d.Name.Name) {
		return
	}
	if c.compileTimeEvaluable(d.Init, map[parse.Node]bool{}) {
		c.checkParserDefects(d.Init)
	}
}

// namesParserConstant reports whether e is a bare reference to a Parser
// constant, whose defects were reported at its declaration.
func (c *checker) namesParserConstant(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	return c.constantInit(id) != nil
}

// constantInit returns the initialiser of the constant id names — a
// package constant or a local UPPERCASE single-assignment name — or nil.
func (c *checker) constantInit(id *parse.IdentExpr) parse.Expr {
	sym := c.cr.Refs[id]
	if sym == nil {
		return nil
	}
	switch d := sym.Decl.(type) {
	case *parse.ConstDecl:
		if sym.Kind == SymConstant {
			return d.Init
		}
	case *parse.TypedVarDecl:
		if sym.Kind == SymVariable && isUpperName(d.Name.Name) && !c.cr.ReassignedLocals[d] {
			return d.Init
		}
	}
	return nil
}

// isUpperName reports an UPPERCASE name (R-11-LOCAL-1): at least one
// letter, none lowercase.
func isUpperName(n string) bool {
	return strings.ToUpper(n) == n && strings.ToLower(n) != n
}

// compileTimeEvaluable reports whether e can be evaluated at compile time
// (§12.9): literals, constants, types and function names, and calls of
// pure functions and operators on such operands.
func (c *checker) compileTimeEvaluable(e parse.Expr, seen map[parse.Node]bool) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral, *parse.CharLiteral, *parse.BoolLit, *parse.NoneLit:
		return true
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr && !c.compileTimeEvaluable(p.Expr, seen) {
				return false
			}
		}
		return true
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil {
			return x.Name.Name == "TRUE" || x.Name.Name == "FALSE"
		}
		switch sym.Kind {
		case SymConstant, SymType, SymFunction:
			return true
		case SymVariable:
			init := c.constantInit(x)
			if init == nil || seen[init] {
				return false
			}
			seen[init] = true // a cycle guard: the names in evaluation
			defer delete(seen, init)
			return c.compileTimeEvaluable(init, seen)
		}
		return false
	case *parse.ConcatExpr:
		return c.compileTimeEvaluable(x.Left, seen) && c.compileTimeEvaluable(x.Right, seen)
	case *parse.BinaryExpr:
		return c.compileTimeEvaluable(x.Left, seen) && c.compileTimeEvaluable(x.Right, seen)
	case *parse.UnaryExpr:
		return c.compileTimeEvaluable(x.X, seen)
	case *parse.RangeExpr:
		return c.compileTimeEvaluable(x.Low, seen) && c.compileTimeEvaluable(x.High, seen)
	case *parse.AttrExpr:
		return c.compileTimeEvaluable(x.X, seen)
	case *parse.MemberExpr:
		// A package member (`Parse.DIGITS`) or a type's member.
		if c.isPackageObject(x.Object) {
			return true
		}
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType {
				return true
			}
		}
		return false
	case *parse.CallExpr:
		if c.isFunctionValueCall(x) {
			return false
		}
		if fd := c.siteCallee(x); fd != nil {
			if pure, ok := c.cr.PurityOf[fd]; ok && !pure {
				return false
			}
		}
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
		case *parse.MemberExpr:
			if !c.isPackageObject(f.Object) && !c.compileTimeEvaluable(f.Object, seen) {
				return false
			}
		default:
			return false
		}
		for _, a := range x.Args {
			if !c.compileTimeEvaluable(a.Value, seen) {
				return false
			}
		}
		return true
	}
	return false
}

// checkParserDefects reports the compile-time defects of a
// compile-time-evaluable parser expression: a duplicate capture name
// (E_NAME_AMBIGUOUS) and a size beyond MaxParserSize (E_PARSER_TOO_LARGE).
func (c *checker) checkParserDefects(e parse.Expr) {
	before := len(c.diags)
	defer func() {
		if len(c.diags) == before {
			c.checkGrammarClosure(e)
		}
	}()
	var names []capturedName
	c.parserCaptureNames(e, map[parse.Node]bool{}, &names)
	first := map[string]bool{}
	for _, n := range names {
		if first[n.name] {
			c.errorf(n.span, "E_NAME_AMBIGUOUS",
				"duplicate capture name %q in a compile-time parser (R-17-PARSE-18)", n.name)
			continue
		}
		first[n.name] = true
	}
	if size := c.parserSizeOf(e, map[parse.Node]bool{}); size > MaxParserSize {
		c.errorf(parse.NodeSpan(e), "E_PARSER_TOO_LARGE",
			"parser exceeds the size limit of %d nodes with its repetitions expanded (R-17-PARSE-24)",
			MaxParserSize)
	}
}

type capturedName struct {
	name string
	span parse.Span
}

// parserCaptureNames appends, left to right, the literal capture names of
// e. A referenced constant contributes each of its names once, at the
// reference: its own duplicates are reported at its declaration.
func (c *checker) parserCaptureNames(e parse.Expr, seen map[parse.Node]bool, out *[]capturedName) {
	switch x := e.(type) {
	case nil:
		return
	case *parse.IdentExpr:
		init := c.constantInit(x)
		if init == nil || seen[init] {
			return
		}
		seen[init] = true
		var inner []capturedName
		c.parserCaptureNames(init, seen, &inner)
		delete(seen, init)
		once := map[string]bool{}
		for _, n := range inner {
			if !once[n.name] {
				once[n.name] = true
				*out = append(*out, capturedName{n.name, x.Span})
			}
		}
	case *parse.CallExpr:
		// The receiver and arguments precede the capture they wrap.
		c.parserCaptureNames(x.Func, seen, out)
		for _, a := range x.Args {
			c.parserCaptureNames(a.Value, seen, out)
		}
		if name, span, ok := captureNameOf(x); ok {
			*out = append(*out, capturedName{name, span})
		} else if arg := captureNameExpr(x); arg != nil {
			// A name a pure function computes is evaluated here too: a
			// compile-time parser's defects are compile errors
			// (R-17-PARSE-24, finding #527).
			if v, ok := c.cteValueOf(arg); ok && v.kind == cvString {
				*out = append(*out, capturedName{v.s, parse.NodeSpan(arg)})
			}
		}
	case *parse.MemberExpr:
		c.parserCaptureNames(x.Object, seen, out)
	case *parse.ConcatExpr:
		c.parserCaptureNames(x.Left, seen, out)
		c.parserCaptureNames(x.Right, seen, out)
	case *parse.BinaryExpr:
		c.parserCaptureNames(x.Left, seen, out)
		c.parserCaptureNames(x.Right, seen, out)
	case *parse.UnaryExpr:
		c.parserCaptureNames(x.X, seen, out)
	}
}

// parserSizeOf estimates the size Parse's parser_size gives e, saturating
// just past MaxParserSize. Repetition bounds are read from integer
// literals and named numbers; another bound counts as 1.
func (c *checker) parserSizeOf(e parse.Expr, seen map[parse.Node]bool) int64 {
	sat := func(v int64) int64 {
		if v > MaxParserSize {
			return MaxParserSize + 1
		}
		return v
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		init := c.constantInit(x)
		if init == nil || seen[init] {
			return 1
		}
		seen[init] = true
		defer delete(seen, init)
		return c.parserSizeOf(init, seen)
	case *parse.ConcatExpr:
		return sat(1 + c.parserSizeOf(x.Left, seen) + c.parserSizeOf(x.Right, seen))
	case *parse.CallExpr:
		name := ""
		var operands []parse.Expr
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
			name = f.Name.Name
		case *parse.MemberExpr:
			name = f.Member.Name
			if !c.isPackageObject(f.Object) {
				operands = append(operands, f.Object)
			}
		}
		for _, a := range x.Args {
			operands = append(operands, a.Value)
		}
		total := int64(1)
		var first parse.Expr
		for _, o := range operands {
			if c.parserValued(o) {
				if first == nil {
					first = o
				}
				total = sat(total + c.parserSizeOf(o, seen))
			}
		}
		times := int64(0)
		switch name {
		case "repeat":
			if len(operands) >= 2 {
				times = c.intValueOf(operands[1])
			}
		case "between":
			if len(operands) >= 3 {
				times = c.intValueOf(operands[2])
			}
		}
		if first != nil && times > 1 {
			kid := total - 1
			if kid > 0 && times > (MaxParserSize+1)/kid {
				return MaxParserSize + 1
			}
			total = sat(1 + kid*times)
		}
		return total
	}
	return 1
}

// captureNameExpr returns the name argument of a capture call (bare
// `capture(p, name)` or method form `p.capture(name)`), or nil.
func captureNameExpr(call *parse.CallExpr) parse.Expr {
	pos := -1
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name == "capture" {
			pos = 1
		}
	case *parse.MemberExpr:
		if fn.Member.Name == "capture" {
			pos = 0
		}
	}
	if pos < 0 {
		return nil
	}
	for _, a := range call.Args {
		if a.Name.Name == "name" {
			return a.Value
		}
	}
	if pos < len(call.Args) && call.Args[pos].Name.Name == "" {
		return call.Args[pos].Value
	}
	return nil
}

// cteValueOf evaluates a compile-time-evaluable expression (§12.9) with
// the constant interpreter; ok is false when it is not one or the
// interpreter cannot evaluate it.
func (c *checker) cteValueOf(e parse.Expr) (cteValue, bool) {
	if !c.compileTimeEvaluable(e, map[parse.Node]bool{}) {
		return cteValue{}, false
	}
	limit := defaultCTEStepLimit
	if c.cr.CTEStepLimit > 0 {
		limit = c.cr.CTEStepLimit
	}
	v, err := cteInterpret(newCTEEnvWithLimit(c.cr, limit), e)
	if err != nil {
		return cteValue{}, false
	}
	return v, true
}

// intValueOf returns the value of an integer literal, a named number or
// another compile-time-evaluable integer expression, or 1 otherwise.
func (c *checker) intValueOf(e parse.Expr) int64 {
	switch x := e.(type) {
	case *parse.IntLiteral:
		t := strings.ReplaceAll(x.Text, "_", "")
		if v, err := strconv.ParseInt(t, 0, 64); err == nil {
			return v
		}
		return MaxParserSize + 1 // beyond int64: astronomically large
	case *parse.IdentExpr:
		if sym := c.cr.Refs[x]; isNamedNumberSym(sym) {
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok {
				return c.intValueOf(cd.Init)
			}
		}
	}
	// A bound a pure function computes (finding #527).
	if v, ok := c.cteValueOf(e); ok && v.kind == cvInt {
		return v.i
	}
	return 1
}

// ruleGlyphClassArg enforces R-17-PARSE-7: the type given
// to member_of or boundary_of is CodePoint or a glyph subset of it.
func (c *checker) ruleGlyphClassArg(call *parse.CallExpr) {
	fd := c.siteCallee(call)
	if fd == nil || (fd.Name.Name != "member_of" && fd.Name.Name != "boundary_of") {
		return
	}
	for i := range fd.Params {
		if fd.Params[i].TypeParam == nil {
			continue
		}
		arg := c.argForParam(call, fd, i)
		if arg == nil {
			continue
		}
		if ti := GlyphClassType(c.cr, arg); ti == nil || ti.Kind != TkChar {
			c.errorf(parse.NodeSpan(arg), "E_TYPE",
				"%s takes CodePoint or a glyph subset of it (R-17-PARSE-7)", fd.Name.Name)
		}
	}
}

// GlyphClassType returns the type a member_of / boundary_of argument
// names, or nil when it names none.
func GlyphClassType(cr *CheckResult, arg parse.Expr) *TypeInfo {
	switch x := arg.(type) {
	case *parse.IdentExpr:
		if sym := cr.Refs[x]; sym != nil && sym.Kind == SymType {
			return sym.Type
		}
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				if syms := pkg.Members.Symbols[x.Member.Name]; len(syms) > 0 && syms[0].Kind == SymType {
					return syms[0].Type
				}
			}
		}
	}
	return nil
}

// ruleGrammarRuleArg enforces R-17-GRAMMAR-2: the argument of Parse's
// rule is a top-level or package-level function with no parameters
// whose function type carries no effects. A nested function cannot be
// stored in a parser node (R-11-NEST-2); an effectful one would make a
// rule's identity depend on when it is called.
func (c *checker) ruleGrammarRuleArg(call *parse.CallExpr) {
	fd := c.siteCallee(call)
	if fd == nil || fd.Name.Name != "rule" || len(fd.Params) != 1 || !IsParserClass(c.cr.TypeOf[call]) {
		return
	}
	arg := c.argForParam(call, fd, 0)
	if arg == nil {
		return
	}
	var sym *Symbol
	switch x := arg.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				if syms := pkg.Members.Symbols[x.Member.Name]; len(syms) == 1 {
					sym = syms[0]
				}
			}
		}
	}
	target, _ := func() (*parse.FunctionDecl, bool) {
		if sym == nil || sym.Kind != SymFunction {
			return nil, false
		}
		d, ok := sym.Decl.(*parse.FunctionDecl)
		return d, ok
	}()
	if target == nil {
		c.errorf(parse.NodeSpan(arg), "E_TYPE",
			"the argument of rule is a named top-level function, not a function value (R-17-GRAMMAR-2)")
		return
	}
	if c.isNestedDecl(target) {
		c.errorf(parse.NodeSpan(arg), "E_TYPE",
			"rule %q is a nested function; a rule is a top-level or package-level function (R-17-GRAMMAR-2)",
			target.Name.Name)
		return
	}
	if len(target.Params) != 0 {
		c.errorf(parse.NodeSpan(arg), "E_TYPE",
			"rule %q has parameters; a rule function takes none (R-17-GRAMMAR-2)", target.Name.Name)
	}
}

// ruleGrammarRuleEffects enforces the effect half of R-17-GRAMMAR-2: a
// rule function's inferred effects are empty. It runs with
// checkFunctionEffects, once purity and panics are inferred.
func (c *checker) ruleGrammarRuleEffects(call *parse.CallExpr) {
	fd := c.siteCallee(call)
	if fd == nil || fd.Name.Name != "rule" || len(fd.Params) != 1 || !IsParserClass(c.cr.TypeOf[call]) {
		return
	}
	arg := c.argForParam(call, fd, 0)
	var sym *Symbol
	switch x := arg.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				if syms := pkg.Members.Symbols[x.Member.Name]; len(syms) == 1 {
					sym = syms[0]
				}
			}
		}
	}
	if sym == nil || sym.Kind != SymFunction {
		return
	}
	if eff := c.effectsOfFunction(sym); eff.impure || eff.open || len(eff.payloads) > 0 || len(eff.resources) > 0 {
		c.errorf(parse.NodeSpan(arg), "E_TYPE",
			"rule %q carries an effect; a rule function's type carries none (R-17-GRAMMAR-2)", sym.Name)
	}
}

// isNestedDecl reports whether fd is a nested function of the file
// being checked.
func (c *checker) isNestedDecl(fd *parse.FunctionDecl) bool {
	if c.nestedDecls == nil {
		c.nestedDecls = map[*parse.FunctionDecl]bool{}
		if c.file != nil {
			parse.Walk(c.file, func(n parse.Node) {
				if st, ok := n.(*parse.NestedFuncStmt); ok && st.Decl != nil {
					c.nestedDecls[st.Decl] = true
				}
			})
		}
	}
	return c.nestedDecls[fd]
}

// checkGrammarClosure reports the defects of a compile-time-evaluable
// grammar over its whole closure (R-17-GRAMMAR-3): it evaluates the
// parser and runs Parse's own closure_defect on it, which links every
// rule (calling each rule function once) and checks capture names,
// size, cyclic rules (E_PARSER_CYCLIC_RULE, R-17-GRAMMAR-4) and
// unproductive rules (E_PARSER_UNPRODUCTIVE_RULE, R-17-GRAMMAR-9). A
// rule-free parser is left to the syntactic checks.
func (c *checker) checkGrammarClosure(e parse.Expr) {
	if !c.compileTimeEvaluable(e, map[parse.Node]bool{}) {
		return
	}
	limit := defaultCTEStepLimit
	if c.cr.CTEStepLimit > 0 {
		limit = c.cr.CTEStepLimit
	}
	env := newCTEEnvWithLimit(c.cr, limit)
	v, err := cteInterpret(env, e)
	if err != nil || !cteIsParser(v) || !cteHasRule(v, map[*cteValue]bool{}) {
		return
	}
	defectFn := cteParseFunc(env, "closure_defect", 1)
	linkFn := cteParseFunc(env, "link_all", 1)
	if defectFn == nil || linkFn == nil {
		return
	}
	res, err := cteRunFunction(env, defectFn, []cteValue{v}, []bool{true})
	if err != nil || res.kind != cvTuple || len(res.items) != 3 {
		return
	}
	kind, name, index := res.items[0].s, res.items[1].s, res.items[2].i
	ruleName := func() string {
		lk, err := cteRunFunction(env, linkFn, []cteValue{v}, []bool{true})
		if err != nil || lk.kind != cvGroup {
			return "?"
		}
		fns := lk.fields["rule_fns"]
		if index < 1 || int(index) > len(fns.items) || fns.items[index-1].fn == nil {
			return "?"
		}
		return fns.items[index-1].fn.Name.Name
	}
	span := parse.NodeSpan(e)
	switch kind {
	case "DuplicateDefect":
		c.errorf(span, "E_NAME_AMBIGUOUS",
			"duplicate capture name %q in the closure of a compile-time grammar (R-17-PARSE-18, R-17-GRAMMAR-3)", name)
	case "SizeDefect":
		c.errorf(span, "E_PARSER_TOO_LARGE",
			"grammar closure exceeds the size limit of %d nodes with its repetitions expanded (R-17-PARSE-24, R-17-GRAMMAR-3)",
			MaxParserSize)
	case "ExceptDefect":
		c.errorf(span, "E_PARSER_RULE_IN_EXCEPT",
			"the excluded operand of except refers to a rule: it must be rule-free (R-17-PARSE-28)")
	case "CyclicDefect":
		c.errorf(span, "E_PARSER_CYCLIC_RULE",
			"rule %q is cyclic: it can derive exactly itself, with nothing else on the way but empty matches (R-17-GRAMMAR-4)",
			ruleName())
	case "UnproductiveDefect":
		c.errorf(span, "E_PARSER_UNPRODUCTIVE_RULE",
			"rule %q is unproductive: it matches no finite text (R-17-GRAMMAR-9)", ruleName())
	}
}

// cteHasRule reports whether the evaluated Parser v refers to a rule.
func cteHasRule(v cteValue, seen map[*cteValue]bool) bool {
	if !cteIsParser(v) {
		return false
	}
	if k, ok := v.fields["kind"]; ok && k.kind == cvEnum && k.s == "NodeRule" {
		return true
	}
	for _, kid := range v.fields["kids"].items {
		if cteHasRule(kid, seen) {
			return true
		}
	}
	return false
}
