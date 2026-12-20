package parse

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/scan"
)

// mustParse parses src and fails the test if any errors were reported.
func mustParse(t *testing.T, src string) *File {
	t.Helper()
	f, diags := Parse([]byte(src), "t.brava")
	if diag.HasErrors(diags) {
		t.Fatalf("unexpected diags:\n%s", diag.Report(diags, []byte(src)))
	}
	return f
}

// mustParseAllowRemovedKW is mustParse for tests that exercise the parser's
// recovery branches for F.b-removed keywords (subtype, range, spawn,
// do, ...). The scanner is expected to emit E_LEX_REMOVED_KEYWORD on
// every removed-word hit; this helper filters those out and reports
// any OTHER diagnostic as an unexpected failure.
func mustParseAllowRemovedKW(t *testing.T, src string) *File {
	t.Helper()
	f, diags := Parse([]byte(src), "t.brava")
	var unexpected []diag.Diagnostic
	for _, d := range diags {
		if d.Severity == diag.Error && d.Code != "E_LEX_REMOVED_KEYWORD" {
			unexpected = append(unexpected, d)
		}
	}
	if len(unexpected) > 0 {
		t.Fatalf("unexpected diags:\n%s", diag.Report(unexpected, []byte(src)))
	}
	return f
}

// parseWithError parses src and asserts at least one diagnostic with the
// given code is present. Returns the file and the matched diagnostic.
func parseWithError(t *testing.T, src, code string) (*File, diag.Diagnostic) {
	t.Helper()
	f, diags := Parse([]byte(src), "t.brava")
	for _, d := range diags {
		if d.Code == code {
			return f, d
		}
	}
	t.Fatalf("expected code %s, got:\n%s", code, diag.Report(diags, []byte(src)))
	return nil, diag.Diagnostic{}
}

func TestParseEmpty(t *testing.T) {
	f := mustParse(t, "")
	if f == nil || len(f.Decls) != 0 {
		t.Fatalf("expected empty file, got %v", f)
	}
}

func TestParseUseSimple(t *testing.T) {
	f := mustParse(t, "use Math\n")
	if len(f.Decls) != 1 {
		t.Fatalf("decls = %d", len(f.Decls))
	}
	u, ok := f.Decls[0].(*UseDecl)
	if !ok {
		t.Fatalf("decl type %T", f.Decls[0])
	}
	if len(u.Path) != 1 || u.Path[0].Name != "Math" {
		t.Errorf("path %v", u.Path)
	}
}

func TestParseUseQualified(t *testing.T) {
	f := mustParse(t, "use Math.Trig\n")
	u := f.Decls[0].(*UseDecl)
	if len(u.Path) != 2 || u.Path[0].Name != "Math" || u.Path[1].Name != "Trig" {
		t.Errorf("path %v", u.Path)
	}
}

func TestParseTypeRange(t *testing.T) {
	// `range` is F.b-removed; the parser branch is kept as recovery
	// so a stale spelling produces a useful AST plus a targeted diag.
	f := mustParseAllowRemovedKW(t, "type Cost is range 0..999\n")
	td := f.Decls[0].(*TypeDecl)
	if td.Name.Name != "Cost" {
		t.Errorf("name %s", td.Name.Name)
	}
	r, ok := td.Body.(*RangeType)
	if !ok {
		t.Fatalf("body type %T", td.Body)
	}
	if _, ok := r.Low.(*IntLiteral); !ok {
		t.Errorf("low %T", r.Low)
	}
	if _, ok := r.High.(*IntLiteral); !ok {
		t.Errorf("high %T", r.High)
	}
}

func TestParseTypeRangeWithUnderscores(t *testing.T) {
	f := mustParseAllowRemovedKW(t, "type Big is range 0..1_000_000\n")
	td := f.Decls[0].(*TypeDecl)
	r := td.Body.(*RangeType)
	if r.High.(*IntLiteral).Text != "1_000_000" {
		t.Errorf("text %s", r.High.(*IntLiteral).Text)
	}
}

func TestParseTypeEnum(t *testing.T) {
	f := mustParse(t, "type Color is (Red, Green, Blue)\n")
	td := f.Decls[0].(*TypeDecl)
	e, ok := td.Body.(*EnumType)
	if !ok {
		t.Fatalf("body %T", td.Body)
	}
	if len(e.Variants) != 3 {
		t.Fatalf("variants %d", len(e.Variants))
	}
	want := []string{"Red", "Green", "Blue"}
	for i, v := range e.Variants {
		if v.Name != want[i] {
			t.Errorf("variant %d = %s, want %s", i, v.Name, want[i])
		}
	}
}

func TestParseTypeEnumEmpty(t *testing.T) {
	// () is the empty parenthesised list — degenerate but parses.
	f := mustParse(t, "type Nothing is ()\n")
	td := f.Decls[0].(*TypeDecl)
	if e, ok := td.Body.(*EnumType); !ok || len(e.Variants) != 0 {
		t.Errorf("got %T %v", td.Body, td.Body)
	}
}

func TestParseTypeDelta(t *testing.T) {
	// Post-2026-05 decimal/i128 surface: `delta D a..b` is the
	// fixed-point form. D=0.01 ⇒ digits-of-precision K=2.
	f := mustParse(t, "type Money is delta 0.01 0.0..1000.0\n")
	td := f.Decls[0].(*TypeDecl)
	e, ok := td.Body.(*ExactType)
	if !ok {
		t.Fatalf("body %T", td.Body)
	}
	if e.Digits.(*IntLiteral).Text != "2" {
		t.Errorf("digits %s; want 2", e.Digits.(*IntLiteral).Text)
	}
	if e.Low == nil || e.High == nil {
		t.Errorf("expected range")
	}
}

func TestParseTypeDeltaScientific(t *testing.T) {
	// Scientific notation form: D = 1.0e-7 ⇒ K=7.
	f := mustParse(t, "type Coord is delta 1.0e-7 -1.0..1.0\n")
	td := f.Decls[0].(*TypeDecl)
	e := td.Body.(*ExactType)
	if e.Digits.(*IntLiteral).Text != "7" {
		t.Errorf("digits %s; want 7", e.Digits.(*IntLiteral).Text)
	}
}

func TestParseTypeDeltaNotPowerOf10(t *testing.T) {
	// D=0.05 is not 10^-K — reject at parse with E_DELTA_NOT_POWER_OF_10.
	src := []byte("type Bad is delta 0.05 0.0..1.0\n")
	_, diags := Parse(src, "t.brava")
	found := false
	for _, d := range diags {
		if d.Code == "E_DELTA_NOT_POWER_OF_10" {
			found = true
		}
	}
	if !found {
		t.Errorf("expected E_DELTA_NOT_POWER_OF_10; got %+v", diags)
	}
}

func TestParseSelect(t *testing.T) {
	// Finding #438: `select` parses into receive branches (annotated or
	// not — the checker rejects a missing annotation, R-13-SELECT-6) and
	// an optional timeout branch.
	src := `function main() require none ensure none is
    select
        when v: Voltage = receive(c)
            handle(v)
        when w = receive(d)
            handle(w)
        when timeout(milliseconds(10))
            handle(0)
    end select
end main
`
	f := mustParse(t, src)
	fd := f.Decls[0].(*FunctionDecl)
	st, ok := fd.Body.Stmts[0].(*SelectStmt)
	if !ok {
		t.Fatalf("stmt %T, want *SelectStmt", fd.Body.Stmts[0])
	}
	if len(st.Branches) != 3 {
		t.Fatalf("branches = %d, want 3", len(st.Branches))
	}
	if st.Branches[0].Typ == nil || st.Branches[0].Channel == nil {
		t.Errorf("branch 1 should carry its type and channel")
	}
	if st.Branches[1].Typ != nil {
		t.Errorf("branch 2 has no annotation")
	}
	if st.Branches[2].Timeout == nil {
		t.Errorf("branch 3 is the timeout branch")
	}
}

func TestParseTypeFloat(t *testing.T) {
	// Post-2026-05: `digits N a..b` is the IEEE-float form.
	f := mustParse(t, "type Real is digits 15 -1.0e10..1.0e10\n")
	td := f.Decls[0].(*TypeDecl)
	a, ok := td.Body.(*ApproxType)
	if !ok {
		t.Fatalf("body %T", td.Body)
	}
	if a.Digits == nil {
		t.Errorf("nil digits")
	}
	if a.Low == nil || a.High == nil {
		t.Errorf("expected range (mandatory per R-02-FLOAT-RANGE)")
	}
}

func TestParseTypeFloatWithRangeKw(t *testing.T) {
	// Legacy `range` keyword between N and LOW is still tolerated by
	// parseOptionalRange (it surfaces E_LEX_REMOVED_KEYWORD on the
	// removed `range` standalone-keyword path but the parse continues).
	f := mustParseAllowRemovedKW(t, "type Real is digits 15 range -1.0e10..1.0e10\n")
	td := f.Decls[0].(*TypeDecl)
	a := td.Body.(*ApproxType)
	if a.Low == nil || a.High == nil {
		t.Errorf("expected range")
	}
}

func TestParseTypeUnion(t *testing.T) {
	src := "type Result is\n    (Ok(value: Integer),\n     Err(message: String))\n"
	f := mustParse(t, src)
	td := f.Decls[0].(*TypeDecl)
	u, ok := td.Body.(*UnionTypeBody)
	if !ok {
		t.Fatalf("body %T", td.Body)
	}
	if !u.VariantList {
		t.Errorf("a parenthesised list with data is a variant list")
	}
	if len(u.Members) != 2 {
		t.Fatalf("members %d", len(u.Members))
	}
	if u.Members[0].Name.Name != "Ok" || len(u.Members[0].Fields) != 1 {
		t.Errorf("Ok member %v", u.Members[0])
	}
	if u.Members[1].Name.Name != "Err" || len(u.Members[1].Fields) != 1 {
		t.Errorf("Err member %v", u.Members[1])
	}
}

func TestParseTypeUnionUnitVariants(t *testing.T) {
	src := "type Signal is\n| Quit\n| Continue\n"
	f := mustParse(t, src)
	td := f.Decls[0].(*TypeDecl)
	u := td.Body.(*UnionTypeBody)
	if len(u.Members) != 2 {
		t.Fatalf("members %d", len(u.Members))
	}
	// `|` combines existing types (R-05-SYNTAX-1): each member is a type.
	if u.VariantList || u.Members[0].Type == nil || u.Members[1].Type == nil {
		t.Errorf("`|` members should be type references")
	}
}

func TestParseUnionBlockFormRejected(t *testing.T) {
	// R-05-INLINE-1: there is no `type X is ... end X` block form.
	_, diags := Parse([]byte("type Sig is A | B end Sig\n"), "t.brava")
	found := false
	for _, d := range diags {
		if d.Code == "E_TYPE" {
			found = true
		}
	}
	if !found {
		t.Errorf("expected E_TYPE for the block form, got %v", diags)
	}
}

func TestParseUnionMixedRejected(t *testing.T) {
	// R-05-INLINE-6: a new variant around `|` mixes the two forms.
	_, diags := Parse([]byte("type Sig is A | B(x: Integer)\n"), "t.brava")
	if len(diags) == 0 || diags[0].Code != "E_TYPE" {
		t.Errorf("expected E_TYPE for a mixed declaration, got %v", diags)
	}
}

func TestParseVariantListDataless(t *testing.T) {
	// A variant list without data is an enumeration (R-02-ENUM-1).
	f := mustParse(t, "type Sig is (Quit, Continue)\n")
	if _, ok := f.Decls[0].(*TypeDecl).Body.(*EnumType); !ok {
		t.Errorf("body %T", f.Decls[0].(*TypeDecl).Body)
	}
}

func TestParseTypeAliasRejected(t *testing.T) {
	// R-05-SYNTAX-1 / R-02-SUBTYPE-3: `type X is A` naming one existing
	// type is E_TYPE_ALIAS; a parameterised body is still accepted.
	for _, src := range []string{"type Index is Integer\n", "type Q is Pkg.T\n"} {
		_, diags := Parse([]byte(src), "t.brava")
		found := false
		for _, d := range diags {
			if d.Code == "E_TYPE_ALIAS" {
				found = true
			}
		}
		if !found {
			t.Errorf("%q: want E_TYPE_ALIAS, got %v", src, diags)
		}
	}
	f := mustParse(t, "type Bytes is List(Byte)\n")
	if _, ok := f.Decls[0].(*TypeDecl).Body.(*ParamType); !ok {
		t.Errorf("body %T", f.Decls[0].(*TypeDecl).Body)
	}
}

func TestParseSubtype(t *testing.T) {
	f := mustParseAllowRemovedKW(t, "subtype Even is Integer\n")
	st := f.Decls[0].(*SubtypeDecl)
	if st.Name.Name != "Even" {
		t.Errorf("name %s", st.Name.Name)
	}
	if _, ok := st.Parent.(*NamedType); !ok {
		t.Errorf("parent %T", st.Parent)
	}
	if st.Low != nil || st.High != nil {
		t.Errorf("expected no range")
	}
}

func TestParseSubtypeWithRange(t *testing.T) {
	f := mustParseAllowRemovedKW(t, "subtype Small is Integer range 0..100\n")
	st := f.Decls[0].(*SubtypeDecl)
	if st.Low == nil || st.High == nil {
		t.Errorf("expected range")
	}
}

func TestParseConstDecl(t *testing.T) {
	f := mustParse(t, "MAX: Integer = 1024\n")
	c := f.Decls[0].(*ConstDecl)
	if c.Name.Name != "MAX" {
		t.Errorf("name %s", c.Name.Name)
	}
	if c.Init.(*IntLiteral).Text != "1024" {
		t.Errorf("init %v", c.Init)
	}
}

func TestParseConstDeclQualifiedType(t *testing.T) {
	f := mustParse(t, "PI: Math.Real = 3.14\n")
	c := f.Decls[0].(*ConstDecl)
	if _, ok := c.Init.(*RealLiteral); !ok {
		t.Errorf("init %T", c.Init)
	}
	if nt, ok := c.Typ.(*NamedType); !ok || len(nt.Name) != 2 {
		t.Errorf("typ %v", c.Typ)
	}
}

func TestParseRefType(t *testing.T) {
	f := mustParse(t, "P: @Node = none\n")
	c := f.Decls[0].(*ConstDecl)
	if _, ok := c.Typ.(*RefType); !ok {
		t.Errorf("typ %T", c.Typ)
	}
}

func TestParseParamType(t *testing.T) {
	f := mustParse(t, "S: List(Integer) = none\n")
	c := f.Decls[0].(*ConstDecl)
	pt, ok := c.Typ.(*ParamType)
	if !ok {
		t.Fatalf("typ %T", c.Typ)
	}
	if len(pt.Args) != 1 {
		t.Errorf("args %d", len(pt.Args))
	}
}

// Expression tests via ConstDecl Init.

func parseExprAsConst(t *testing.T, exprSrc string) Expr {
	t.Helper()
	src := "X: Integer = " + exprSrc + "\n"
	f := mustParse(t, src)
	return f.Decls[0].(*ConstDecl).Init
}

func TestExprIntLit(t *testing.T) {
	e := parseExprAsConst(t, "42")
	if l, ok := e.(*IntLiteral); !ok || l.Text != "42" {
		t.Errorf("got %v", e)
	}
}

func TestExprPrecedence(t *testing.T) {
	// 1 + 2 * 3 → 1 + (2 * 3)
	e := parseExprAsConst(t, "1 + 2 * 3")
	b, ok := e.(*BinaryExpr)
	if !ok || b.Op != scan.PLUS {
		t.Fatalf("got %v", e)
	}
	right, ok := b.Right.(*BinaryExpr)
	if !ok || right.Op != scan.STAR {
		t.Fatalf("right %v", b.Right)
	}
}

func TestExprPower(t *testing.T) {
	// 2 ** 3 ** 4 → ** is right-associative? Spec doesn't explicitly say,
	// but Pratt with strict less-than is left-associative. We just test
	// that the operator is recognised.
	e := parseExprAsConst(t, "2 ** 3")
	b := e.(*BinaryExpr)
	if b.Op != scan.STARSTAR {
		t.Errorf("op %v", b.Op)
	}
}

func TestExprUnaryMinus(t *testing.T) {
	e := parseExprAsConst(t, "-5")
	u, ok := e.(*UnaryExpr)
	if !ok || u.Op != scan.MINUS {
		t.Errorf("got %v", e)
	}
}

func TestExprUnaryNot(t *testing.T) {
	e := parseExprAsConst(t, "not true")
	u, ok := e.(*UnaryExpr)
	if !ok || u.Op != scan.KW_NOT {
		t.Errorf("got %v", e)
	}
	if _, ok := u.X.(*BoolLit); !ok {
		t.Errorf("inner %T", u.X)
	}
}

func TestExprBoolLit(t *testing.T) {
	if e := parseExprAsConst(t, "true"); !e.(*BoolLit).Val {
		t.Errorf("true")
	}
	if e := parseExprAsConst(t, "false"); e.(*BoolLit).Val {
		t.Errorf("false")
	}
}

// `none` is not reserved (R-01-RESERVED-1): in an expression it is an
// identifier. Only a whole `require none` / `ensure none` clause is the
// empty contract (contractNone).
func TestExprNoneIsIdent(t *testing.T) {
	if _, ok := parseExprAsConst(t, "none").(*IdentExpr); !ok {
		t.Errorf("none")
	}
	if _, ok := contractNone(parseExprAsConst(t, "none")).(*NoneLit); !ok {
		t.Errorf("contract none")
	}
}

func TestExprStringLit(t *testing.T) {
	e := parseExprAsConst(t, `"hi"`)
	s := e.(*StringLiteral)
	if s.Text != `"hi"` || s.IsTriple || s.IsFmt {
		t.Errorf("got %+v", s)
	}
}

func TestExprFmtStringLit(t *testing.T) {
	e := parseExprAsConst(t, `f"x={x}"`)
	s := e.(*StringLiteral)
	if !s.IsFmt {
		t.Errorf("not marked fmt")
	}
}

// TestExprCharLit: a character literal is rejected by the scanner
// (finding #441, R-01-CHAR_STR-5, E_LEX_CHAR_LITERAL); the parser still
// recovers it as one CharLiteral so the surrounding declaration parses.
func TestExprCharLit(t *testing.T) {
	f, diags := Parse([]byte("X: Integer = 'A'\n"), "t.brava")
	if len(diags) != 1 || diags[0].Code != "E_LEX_CHAR_LITERAL" {
		t.Fatalf("want one E_LEX_CHAR_LITERAL, got %v", diags)
	}
	cd, ok := f.Decls[0].(*ConstDecl)
	if !ok {
		t.Fatalf("got %T", f.Decls[0])
	}
	if _, ok := cd.Init.(*CharLiteral); !ok {
		t.Errorf("got %T", cd.Init)
	}
}

func TestExprParen(t *testing.T) {
	// (1 + 2) * 3 → top is *
	e := parseExprAsConst(t, "(1 + 2) * 3")
	b := e.(*BinaryExpr)
	if b.Op != scan.STAR {
		t.Errorf("op %v", b.Op)
	}
}

func TestExprConcat(t *testing.T) {
	e := parseExprAsConst(t, `"a" & "b"`)
	if _, ok := e.(*ConcatExpr); !ok {
		t.Errorf("got %T", e)
	}
}

func TestExprRange(t *testing.T) {
	e := parseExprAsConst(t, "1..10")
	if _, ok := e.(*RangeExpr); !ok {
		t.Errorf("got %T", e)
	}
}

func TestExprMember(t *testing.T) {
	e := parseExprAsConst(t, "foo.bar")
	if m, ok := e.(*MemberExpr); !ok || m.Member.Name != "bar" {
		t.Errorf("got %v", e)
	}
}

func TestExprIndex(t *testing.T) {
	e := parseExprAsConst(t, "arr[0]")
	if _, ok := e.(*IndexExpr); !ok {
		t.Errorf("got %T", e)
	}
}

func TestExprCall(t *testing.T) {
	e := parseExprAsConst(t, "f(1, 2)")
	c, ok := e.(*CallExpr)
	if !ok || len(c.Args) != 2 {
		t.Errorf("got %v", e)
	}
}

func TestExprCallNoArgs(t *testing.T) {
	e := parseExprAsConst(t, "f()")
	if c, ok := e.(*CallExpr); !ok || len(c.Args) != 0 {
		t.Errorf("got %v", e)
	}
}

func TestExprCallNamedArgs(t *testing.T) {
	e := parseExprAsConst(t, "f(x = 1, y = 2)")
	c := e.(*CallExpr)
	if c.Args[0].Name.Name != "x" || c.Args[1].Name.Name != "y" {
		t.Errorf("args %v", c.Args)
	}
}

// TestExprSafeNav: the `?.` operator is removed (R-08-ONE-1); the lexer
// reports E_LEX_REMOVED_KEYWORD and no SafeNavExpr is produced.
func TestExprSafeNav(t *testing.T) {
	_, diags := Parse([]byte("X: Integer = node?.value\n"), "t.brava")
	found := false
	for _, d := range diags {
		if d.Code == "E_LEX_REMOVED_KEYWORD" {
			found = true
		}
	}
	if !found {
		t.Errorf("want E_LEX_REMOVED_KEYWORD, got %v", diags)
	}
}

func TestExprExistence(t *testing.T) {
	e := parseExprAsConst(t, "node?")
	if _, ok := e.(*ExistenceExpr); !ok {
		t.Errorf("got %T", e)
	}
}

func TestExprAttr(t *testing.T) {
	e := parseExprAsConst(t, "x'first")
	if a, ok := e.(*AttrExpr); !ok || a.Attr.Name != "first" {
		t.Errorf("got %v", e)
	}
}

func TestExprComparison(t *testing.T) {
	for _, src := range []string{"a == b", "a <> b", "a < b", "a > b", "a <= b", "a >= b"} {
		e := parseExprAsConst(t, src)
		if _, ok := e.(*BinaryExpr); !ok {
			t.Errorf("%q: got %T", src, e)
		}
	}
}

func TestExprSlashEqRejectedAsComparison(t *testing.T) {
	// `/=` is the compound divide-assign operator, not inequality.
	// Using it in comparison position must be rejected (use `<>`).
	src := `function f(a: Count, b: Count) return Boolean is
    return a /= b
end f
`
	parseWithError(t, src, "E_NEQ_OPERATOR")
}

func TestExprAndOr(t *testing.T) {
	e := parseExprAsConst(t, "a or b and c")
	b := e.(*BinaryExpr)
	// or is lower precedence than and: a or (b and c)
	if b.Op != scan.KW_OR {
		t.Errorf("op %v", b.Op)
	}
}

func TestExprIn(t *testing.T) {
	e := parseExprAsConst(t, "x in coll")
	if b, ok := e.(*BinaryExpr); !ok || b.Op != scan.KW_IN {
		t.Errorf("got %v", e)
	}
}

func TestExprAtRefForm(t *testing.T) {
	e := parseExprAsConst(t, "@x")
	if u, ok := e.(*UnaryExpr); !ok || u.Op != scan.AT {
		t.Errorf("got %v", e)
	}
}

// ----- Error path tests -----

func TestParseUnknownTopLevel(t *testing.T) {
	_, d := parseWithError(t, "+ foo\n", "E_TYPE")
	if d.Severity != diag.Error {
		t.Errorf("severity %v", d.Severity)
	}
}

func TestParseExpectError(t *testing.T) {
	// Missing TERM after use decl: scanner inserts TERM at end of file
	// (it ends with IDENT). So we need a different shape — drop the "is".
	_, d := parseWithError(t, "type Cost\n", "E1000")
	if d.Code != "E1000" {
		t.Errorf("code %s", d.Code)
	}
}

func TestParseBadExpr(t *testing.T) {
	_, d := parseWithError(t, "X: Integer = )\n", "E_TYPE")
	_ = d
}

func TestParseBadType(t *testing.T) {
	_, d := parseWithError(t, "X: 99 = 1\n", "E_TYPE")
	_ = d
}

func TestParseApproxRetiredKeyword(t *testing.T) {
	// Post-2026-05: `approximate` is a removed keyword. The scanner
	// emits E_LEX_REMOVED_KEYWORD pointing at the new `digits N a..b`
	// (float) / `delta D a..b` (fixed-point) forms.
	_, d := parseWithError(t, "type R is approximate digits 10 -1.0..1.0\n", "E_LEX_REMOVED_KEYWORD")
	_ = d
}

func TestParseRecoveryContinues(t *testing.T) {
	// Bad token then a valid use decl. Should produce one diagnostic
	// and one valid decl.
	src := "+ broken\nuse Math\n"
	f, diags := Parse([]byte(src), "")
	if !diag.HasErrors(diags) {
		t.Errorf("expected errors")
	}
	gotUse := false
	for _, d := range f.Decls {
		if _, ok := d.(*UseDecl); ok {
			gotUse = true
		}
	}
	if !gotUse {
		t.Errorf("recovery did not produce a UseDecl; got %v", f.Decls)
	}
}

func TestParserSpansFromSource(t *testing.T) {
	src := "use Math\n"
	f := mustParse(t, src)
	u := f.Decls[0].(*UseDecl)
	// Span should cover "use Math"
	if u.Span.Start != 0 || u.Span.End != 8 {
		t.Errorf("span %v want {0,8}", u.Span)
	}
	// File span aggregates child spans.
	fs := f.nodeSpan()
	if fs.Start != 0 || fs.End != 8 {
		t.Errorf("file span %v", fs)
	}
}

func TestPeek2BeyondEOF(t *testing.T) {
	// An empty input has [EOF]; peek2 must not panic.
	_, _ = Parse([]byte(""), "")
	// And one-token input.
	_, _ = Parse([]byte("x"), "")
}

func TestParseExpressionMultilineUnion(t *testing.T) {
	// Union with TERMs between members.
	src := strings.Join([]string{
		"type Sig is",
		"| One",
		"| Two",
		"| Three",
		"",
	}, "\n")
	f := mustParse(t, src)
	u := f.Decls[0].(*TypeDecl).Body.(*UnionTypeBody)
	if len(u.Members) != 3 {
		t.Errorf("members %d", len(u.Members))
	}
}

func TestParseTermAfterEOFTolerant(t *testing.T) {
	// File ending without trailing newline (no TERM after IDENT) should
	// still parse: scanner emits a final TERM only if the line ends in a
	// terminator. "use Math" without a newline → IDENT terminates, so the
	// scanner emits TERM at end-of-line, which is end-of-file.
	f := mustParse(t, "use Math")
	if len(f.Decls) != 1 {
		t.Errorf("decls %d", len(f.Decls))
	}
}

func TestParseRangeBodyWithoutDots(t *testing.T) {
	// `range 5` (no `..`) — exercises the E1202 fallback in parseRangeBody.
	_, d := parseWithError(t, "type Bad is range 5\n", "E1202")
	_ = d
}

func TestParseExactBodyWithBadRange(t *testing.T) {
	_, d := parseWithError(t, "type Bad is digits 10 range 5\n", "E1202")
	_ = d
}

func TestParseSubtypeBadRange(t *testing.T) {
	_, d := parseWithError(t, "subtype Bad is Integer range 5\n", "E1202")
	_ = d
}

func TestParseFromIdent(t *testing.T) {
	// IDENT at top level without colon → unknown decl.
	_, d := parseWithError(t, "foo\n", "E_TYPE")
	_ = d
}

func TestSyncToNextDeclAfterError(t *testing.T) {
	// Garbage line then a use decl. Verify the parser made it through to
	// produce the use decl.
	src := "* * * \nuse Math\n"
	f, _ := Parse([]byte(src), "")
	gotUse := false
	for _, d := range f.Decls {
		if _, ok := d.(*UseDecl); ok {
			gotUse = true
		}
	}
	if !gotUse {
		t.Errorf("recovery did not yield UseDecl: %v", f.Decls)
	}
}

func TestSkipTermsConsecutive(t *testing.T) {
	// Multiple TERMs between decls (each line ending in IDENT inserts a
	// TERM; consecutive ones — e.g. via blank lines that follow an
	// IDENT-ending line — are exercised here through skipTerms).
	src := "use A\n\n\nuse B\n"
	f := mustParse(t, src)
	if len(f.Decls) != 2 {
		t.Errorf("decls %d", len(f.Decls))
	}
}

func TestPeek2AtEnd(t *testing.T) {
	// A single-token file: peek2 must not panic and must return EOF.
	f, _ := Parse([]byte("x"), "")
	_ = f
}

func TestPeek2AtEOFFallback(t *testing.T) {
	// Construct a parser whose cursor is at the last token (EOF) and call
	// peek2 directly. This exercises the defensive fallback branch.
	p := &Parser{tokens: []scan.Token{{Kind: scan.EOF}}}
	if got := p.peek2(); got.Kind != scan.EOF {
		t.Errorf("got %v, want EOF", got.Kind)
	}
}

func TestParseTripleString(t *testing.T) {
	src := "X: String = \"\"\"\nhello\n\"\"\"\n"
	f := mustParse(t, src)
	c := f.Decls[0].(*ConstDecl)
	s := c.Init.(*StringLiteral)
	if !s.IsTriple {
		t.Errorf("not marked as triple")
	}
}

func TestSyncSkipsLeadingTerm(t *testing.T) {
	// A garbage token followed by a TERM exercises the leading-TERM skip
	// in syncToNextDecl. The recovery still produces the trailing use.
	src := "+\nuse Math\n"
	f, _ := Parse([]byte(src), "")
	gotUse := false
	for _, d := range f.Decls {
		if _, ok := d.(*UseDecl); ok {
			gotUse = true
		}
	}
	if !gotUse {
		t.Errorf("recovery: %v", f.Decls)
	}
}

func TestSkipTermsMultiple(t *testing.T) {
	// Synthetic token stream with multiple TERMs in a row exercises the
	// loop body of skipTerms more than once.
	p := &Parser{tokens: []scan.Token{
		{Kind: scan.TERM},
		{Kind: scan.TERM},
		{Kind: scan.TERM},
		{Kind: scan.EOF},
	}}
	p.skipTerms()
	if p.peek().Kind != scan.EOF {
		t.Errorf("after skipTerms: %v", p.peek().Kind)
	}
}

func TestParseInfixUnreachable(t *testing.T) {
	// Defensive E1101 path in parseInfix. We can only hit it by calling
	// parseInfix directly with an op that infixBP would not return — a
	// kind such as COMMA. The lhs is irrelevant.
	p := &Parser{tokens: []scan.Token{
		{Kind: scan.COMMA, Span: Span{Start: 0, End: 1}},
		{Kind: scan.EOF},
	}}
	lhs := &IntLiteral{Span: Span{Start: 0, End: 1}, Text: "0"}
	got := p.parseInfix(lhs, scan.Token{Kind: scan.COMMA, Span: Span{Start: 0, End: 1}}, bpAdd)
	if got != lhs {
		t.Errorf("expected lhs returned, got %T", got)
	}
	if !diag.HasErrors(p.diags) {
		t.Errorf("expected E1101 diagnostic")
	}
}

func TestSpanJoinZero(t *testing.T) {
	if got := spanJoin(Span{}, Span{Start: 1, End: 2}); got != (Span{Start: 1, End: 2}) {
		t.Errorf("zero LHS: %v", got)
	}
	if got := spanJoin(Span{Start: 1, End: 2}, Span{}); got != (Span{Start: 1, End: 2}) {
		t.Errorf("zero RHS: %v", got)
	}
	if got := spanJoin(Span{Start: 1, End: 5}, Span{Start: 3, End: 7}); got != (Span{Start: 1, End: 7}) {
		t.Errorf("merge: %v", got)
	}
	if got := spanJoin(Span{Start: 5, End: 9}, Span{Start: 1, End: 7}); got != (Span{Start: 1, End: 9}) {
		t.Errorf("merge2: %v", got)
	}
}
