package check

// Unit tests for the M1 CTE interpreter skeleton (finding #57).
// Each test constructs a *parse.Expr AST node directly (no
// parser invocation) to keep the test surface focused on the
// interpreter's behaviour. Where a real Brava parse would be
// cleaner, prefer that; for M1 the operator-arithmetic cases
// outnumber the parse-shape cases, so direct AST construction
// wins on clarity.

import (
	"testing"

	"bravac/parse"
	"bravac/scan"
)

func intLit(s string) *parse.IntLiteral   { return &parse.IntLiteral{Text: s} }
func realLit(s string) *parse.RealLiteral { return &parse.RealLiteral{Text: s} }
func boolLit(b bool) *parse.BoolLit       { return &parse.BoolLit{Val: b} }
func strLit(s string) *parse.StringLiteral {
	return &parse.StringLiteral{Text: `"` + s + `"`}
}
func ident(name string) *parse.IdentExpr {
	return &parse.IdentExpr{Name: parse.Ident{Name: name}}
}
func binOp(op scan.TokenKind, l, r parse.Expr) *parse.BinaryExpr {
	return &parse.BinaryExpr{Op: op, Left: l, Right: r}
}
func unOp(op scan.TokenKind, x parse.Expr) *parse.UnaryExpr {
	return &parse.UnaryExpr{Op: op, X: x}
}
func rng(lo, hi parse.Expr) *parse.RangeExpr {
	return &parse.RangeExpr{Low: lo, High: hi}
}

func mustInterpret(t *testing.T, e parse.Expr, env *cteEnv) cteValue {
	t.Helper()
	v, err := cteInterpret(env, e)
	if err != nil {
		t.Fatalf("interpret %T: %v", e, err)
	}
	return v
}

// --- Literals ---------------------------------------------------

func TestCTELiterals(t *testing.T) {
	env := newCTEEnv(nil)

	if v := mustInterpret(t, intLit("42"), env); v.kind != cvInt || v.i != 42 {
		t.Errorf("IntLiteral 42: kind=%v i=%d", v.kind, v.i)
	}
	if v := mustInterpret(t, intLit("1_000_000"), env); v.kind != cvInt || v.i != 1_000_000 {
		t.Errorf("IntLiteral 1_000_000: kind=%v i=%d", v.kind, v.i)
	}
	if v := mustInterpret(t, intLit("0xFF"), env); v.kind != cvInt || v.i != 255 {
		t.Errorf("IntLiteral 0xFF: kind=%v i=%d", v.kind, v.i)
	}
	if v := mustInterpret(t, realLit("3.14"), env); v.kind != cvReal || v.f != 3.14 {
		t.Errorf("RealLiteral 3.14: kind=%v f=%g", v.kind, v.f)
	}
	if v := mustInterpret(t, boolLit(true), env); v.kind != cvBool || !v.b {
		t.Errorf("BoolLit true: kind=%v b=%v", v.kind, v.b)
	}
	if v := mustInterpret(t, strLit("hello"), env); v.kind != cvString || v.s != "hello" {
		t.Errorf("StringLiteral hello: kind=%v s=%q", v.kind, v.s)
	}
}

// --- Identifier resolution --------------------------------------

func TestCTEIdentBindAndLookup(t *testing.T) {
	env := newCTEEnv(nil)
	env.bind("x", cteInt(7))
	env.bind("y", cteString("hi"))

	if v := mustInterpret(t, ident("x"), env); v.kind != cvInt || v.i != 7 {
		t.Errorf("ident x: got kind=%v i=%d", v.kind, v.i)
	}
	if v := mustInterpret(t, ident("y"), env); v.kind != cvString || v.s != "hi" {
		t.Errorf("ident y: got kind=%v s=%q", v.kind, v.s)
	}

	// TRUE / FALSE universe constants resolve without an env entry.
	if v := mustInterpret(t, ident("TRUE"), env); v.kind != cvBool || !v.b {
		t.Errorf("ident TRUE: got kind=%v b=%v", v.kind, v.b)
	}
	if v := mustInterpret(t, ident("FALSE"), env); v.kind != cvBool || v.b {
		t.Errorf("ident FALSE: got kind=%v b=%v", v.kind, v.b)
	}

	_, err := cteInterpret(env, ident("z"))
	if err == nil || err.kind != cteUnboundIdent {
		t.Errorf("ident z: expected cteUnboundIdent, got %v", err)
	}
}

// --- Nested scope (parent lookup) -------------------------------

func TestCTEEnvParentLookup(t *testing.T) {
	parent := newCTEEnv(nil)
	parent.bind("base", cteInt(100))
	child := newCTEEnv(parent)
	child.bind("local", cteInt(5))

	if v := mustInterpret(t, ident("base"), child); v.i != 100 {
		t.Errorf("inherited base: %d", v.i)
	}
	if v := mustInterpret(t, ident("local"), child); v.i != 5 {
		t.Errorf("local: %d", v.i)
	}
}

// --- Arithmetic --------------------------------------------------

func TestCTEIntArithmetic(t *testing.T) {
	env := newCTEEnv(nil)
	cases := []struct {
		op   scan.TokenKind
		a, b int64
		want int64
	}{
		{scan.PLUS, 2, 3, 5},
		{scan.MINUS, 10, 4, 6},
		{scan.STAR, 6, 7, 42},
		{scan.STARSTAR, 2, 8, 256},
	}
	for _, tc := range cases {
		v := mustInterpret(t, binOp(tc.op, intLit(itoa(tc.a)), intLit(itoa(tc.b))), env)
		if v.kind != cvInt || v.i != tc.want {
			t.Errorf("op=%v %d %d: got %d, want %d", tc.op, tc.a, tc.b, v.i, tc.want)
		}
	}
}

func TestCTERealArithmetic(t *testing.T) {
	env := newCTEEnv(nil)
	cases := []struct {
		op       scan.TokenKind
		lhs, rhs string
		want     float64
	}{
		{scan.PLUS, "1.5", "2.5", 4.0},
		{scan.MINUS, "10.0", "0.25", 9.75},
		{scan.STAR, "3.0", "4.0", 12.0},
		{scan.SLASH, "10.0", "4.0", 2.5},
	}
	for _, tc := range cases {
		v := mustInterpret(t, binOp(tc.op, realLit(tc.lhs), realLit(tc.rhs)), env)
		if v.kind != cvReal || v.f != tc.want {
			t.Errorf("real op=%v %s %s: got %g, want %g", tc.op, tc.lhs, tc.rhs, v.f, tc.want)
		}
	}
}

func TestCTEIntSlashIsRejected(t *testing.T) {
	env := newCTEEnv(nil)
	_, err := cteInterpret(env, binOp(scan.SLASH, intLit("10"), intLit("3")))
	if err == nil || err.kind != cteTypeMismatch {
		t.Errorf("int / : expected cteTypeMismatch, got %v", err)
	}
}

func TestCTERealDivByZero(t *testing.T) {
	env := newCTEEnv(nil)
	_, err := cteInterpret(env, binOp(scan.SLASH, realLit("1.0"), realLit("0.0")))
	if err == nil || err.kind != cteDivByZero {
		t.Errorf("real / 0 : expected cteDivByZero, got %v", err)
	}
}

// --- Unary -------------------------------------------------------

func TestCTEUnary(t *testing.T) {
	env := newCTEEnv(nil)
	if v := mustInterpret(t, unOp(scan.MINUS, intLit("5")), env); v.i != -5 {
		t.Errorf("-5: %d", v.i)
	}
	if v := mustInterpret(t, unOp(scan.MINUS, realLit("3.5")), env); v.f != -3.5 {
		t.Errorf("-3.5: %g", v.f)
	}
	if v := mustInterpret(t, unOp(scan.KW_NOT, boolLit(true)), env); v.b {
		t.Errorf("not true: %v", v.b)
	}
}

// --- Boolean -----------------------------------------------------

func TestCTEBoolean(t *testing.T) {
	env := newCTEEnv(nil)
	cases := []struct {
		op   scan.TokenKind
		a, b bool
		want bool
	}{
		{scan.KW_AND, true, true, true},
		{scan.KW_AND, true, false, false},
		{scan.KW_OR, false, true, true},
		{scan.KW_OR, false, false, false},
		{scan.KW_XOR, true, true, false},
		{scan.KW_XOR, true, false, true},
	}
	for _, tc := range cases {
		v := mustInterpret(t, binOp(tc.op, boolLit(tc.a), boolLit(tc.b)), env)
		if v.kind != cvBool || v.b != tc.want {
			t.Errorf("%v %v %v: got %v, want %v", tc.a, tc.op, tc.b, v.b, tc.want)
		}
	}
}

// Short-circuit `and`: right-hand side never evaluated when left is
// false. Verified by binding an unbound name on the RHS — would
// raise cteUnboundIdent if eagerly evaluated.
func TestCTEAndShortCircuit(t *testing.T) {
	env := newCTEEnv(nil)
	v := mustInterpret(t, binOp(scan.KW_AND, boolLit(false), ident("unbound")), env)
	if v.kind != cvBool || v.b {
		t.Errorf("short-circuit and: got %v", v)
	}
}

func TestCTEOrShortCircuit(t *testing.T) {
	env := newCTEEnv(nil)
	v := mustInterpret(t, binOp(scan.KW_OR, boolLit(true), ident("unbound")), env)
	if v.kind != cvBool || !v.b {
		t.Errorf("short-circuit or: got %v", v)
	}
}

// --- Comparison --------------------------------------------------

func TestCTECompare(t *testing.T) {
	env := newCTEEnv(nil)
	cases := []struct {
		op   scan.TokenKind
		a, b int64
		want bool
	}{
		{scan.EQEQ, 5, 5, true},
		{scan.EQEQ, 5, 6, false},
		{scan.SLASHEQ, 5, 6, true},
		{scan.SLASHEQ, 5, 5, false},
		{scan.LT, 3, 4, true},
		{scan.LT, 4, 4, false},
		{scan.GT, 5, 4, true},
		{scan.LTEQ, 4, 4, true},
		{scan.GTEQ, 5, 4, true},
	}
	for _, tc := range cases {
		v := mustInterpret(t, binOp(tc.op, intLit(itoa(tc.a)), intLit(itoa(tc.b))), env)
		if v.kind != cvBool || v.b != tc.want {
			t.Errorf("op=%v %d %d: got %v, want %v", tc.op, tc.a, tc.b, v.b, tc.want)
		}
	}
}

func TestCTECompareIntReal(t *testing.T) {
	env := newCTEEnv(nil)
	v := mustInterpret(t, binOp(scan.LT, intLit("3"), realLit("3.5")), env)
	if !v.b {
		t.Errorf("3 < 3.5: got false")
	}
	v = mustInterpret(t, binOp(scan.EQEQ, intLit("4"), realLit("4.0")), env)
	if !v.b {
		t.Errorf("4 == 4.0: got false")
	}
}

// --- Range -------------------------------------------------------

func TestCTERange(t *testing.T) {
	env := newCTEEnv(nil)
	v := mustInterpret(t, rng(intLit("0"), intLit("9")), env)
	if v.kind != cvRange || v.lo != 0 || v.hi != 9 {
		t.Errorf("0..9: got kind=%v lo=%d hi=%d", v.kind, v.lo, v.hi)
	}
}

// --- Concat ------------------------------------------------------

func TestCTEStringConcat(t *testing.T) {
	env := newCTEEnv(nil)
	e := &parse.ConcatExpr{Left: strLit("a"), Right: strLit("b")}
	v := mustInterpret(t, e, env)
	if v.kind != cvString || v.s != "ab" {
		t.Errorf("a & b: got %q", v.s)
	}
}

// --- M2: control flow on directly-built ASTs --------------------

func TestCTEIfStmt(t *testing.T) {
	env := newCTEEnv(nil)
	env.bind("x", cteInt(5))
	// if x > 3 return 1 else return 2 end if
	stmt := &parse.IfStmt{
		Cond: binOp(scan.GT, ident("x"), intLit("3")),
		Then: &parse.Block{Stmts: []parse.Stmt{&parse.ReturnStmt{Values: []parse.Expr{intLit("1")}}}},
		Else: &parse.Block{Stmts: []parse.Stmt{&parse.ReturnStmt{Values: []parse.Expr{intLit("2")}}}},
	}
	v, ctl, err := cteInterpretStmt(env, stmt)
	if err != nil {
		t.Fatalf("if stmt: %v", err)
	}
	if ctl != cteReturn || v.i != 1 {
		t.Errorf("expected return 1, got ctl=%v v=%+v", ctl, v)
	}

	env.rebind("x", cteInt(0))
	v, ctl, err = cteInterpretStmt(env, stmt)
	if err != nil {
		t.Fatalf("if stmt (else): %v", err)
	}
	if ctl != cteReturn || v.i != 2 {
		t.Errorf("expected return 2 (else branch), got ctl=%v v=%+v", ctl, v)
	}
}

func TestCTEWhileLoopAndMutation(t *testing.T) {
	env := newCTEEnv(nil)
	env.bind("n", cteInt(0))
	env.bind("sum", cteInt(0))
	// while n < 5 sum += n; n += 1 end while
	body := &parse.Block{Stmts: []parse.Stmt{
		&parse.CompoundAssignStmt{LHS: ident("sum"), Op: scan.PLUS_EQ, RHS: ident("n")},
		&parse.CompoundAssignStmt{LHS: ident("n"), Op: scan.PLUS_EQ, RHS: intLit("1")},
	}}
	stmt := &parse.WhileStmt{Cond: binOp(scan.LT, ident("n"), intLit("5")), Body: body}
	_, ctl, err := cteInterpretStmt(env, stmt)
	if err != nil {
		t.Fatalf("while: %v", err)
	}
	if ctl != cteNext {
		t.Errorf("expected normal fall-through, got ctl=%v", ctl)
	}
	if v, _ := env.lookup("sum"); v.i != 0+1+2+3+4 {
		t.Errorf("sum after loop: %d, want 10", v.i)
	}
}

func TestCTEForRangeStep(t *testing.T) {
	env := newCTEEnv(nil)
	env.bind("count", cteInt(0))
	// for i in 0..4 count += 1 end for
	body := &parse.Block{Stmts: []parse.Stmt{
		&parse.CompoundAssignStmt{LHS: ident("count"), Op: scan.PLUS_EQ, RHS: intLit("1")},
	}}
	stmt := &parse.ForStmt{
		Var:  parse.Ident{Name: "i"},
		Iter: rng(intLit("0"), intLit("4")),
		Body: body,
	}
	_, _, err := cteInterpretStmt(env, stmt)
	if err != nil {
		t.Fatalf("for: %v", err)
	}
	if v, _ := env.lookup("count"); v.i != 5 {
		t.Errorf("count after loop: %d, want 5", v.i)
	}
}

func TestCTEForExitWhen(t *testing.T) {
	env := newCTEEnv(nil)
	env.bind("count", cteInt(0))
	body := &parse.Block{Stmts: []parse.Stmt{
		&parse.ExitWhenStmt{Cond: binOp(scan.EQEQ, ident("i"), intLit("3"))},
		&parse.CompoundAssignStmt{LHS: ident("count"), Op: scan.PLUS_EQ, RHS: intLit("1")},
	}}
	stmt := &parse.ForStmt{
		Var:  parse.Ident{Name: "i"},
		Iter: rng(intLit("0"), intLit("9")),
		Body: body,
	}
	_, _, err := cteInterpretStmt(env, stmt)
	if err != nil {
		t.Fatalf("for-exit: %v", err)
	}
	// Counts i=0,1,2 before exit at i=3.
	if v, _ := env.lookup("count"); v.i != 3 {
		t.Errorf("count: %d, want 3", v.i)
	}
}

func TestCTECase(t *testing.T) {
	env := newCTEEnv(nil)
	env.bind("x", cteInt(3))
	stmt := &parse.CaseStmt{
		Subject: ident("x"),
		Whens: []parse.WhenClause{
			{
				Pattern: parse.WhenPattern{Values: []parse.Expr{intLit("1"), intLit("2")}},
				Body:    &parse.Block{Stmts: []parse.Stmt{&parse.ReturnStmt{Values: []parse.Expr{intLit("100")}}}},
			},
			{
				Pattern: parse.WhenPattern{Values: []parse.Expr{rng(intLit("3"), intLit("5"))}},
				Body:    &parse.Block{Stmts: []parse.Stmt{&parse.ReturnStmt{Values: []parse.Expr{intLit("200")}}}},
			},
			{
				Pattern: parse.WhenPattern{Others: true},
				Body:    &parse.Block{Stmts: []parse.Stmt{&parse.ReturnStmt{Values: []parse.Expr{intLit("300")}}}},
			},
		},
	}
	v, ctl, err := cteInterpretStmt(env, stmt)
	if err != nil {
		t.Fatalf("case: %v", err)
	}
	if ctl != cteReturn || v.i != 200 {
		t.Errorf("case 3 (range 3..5): ctl=%v v=%+v", ctl, v)
	}
}

// --- M2: parsed-source function call tests ----------------------

// ctePrepare parses a small Brava source, runs Resolve + Check,
// and returns the resulting CheckResult plus the parsed file. Test
// helper used by the function-call tests below.
func ctePrepare(t *testing.T, src string) *CheckResult {
	t.Helper()
	cr := ctePrepareInternal(t, src)
	return cr
}

func ctePrepareInternal(t *testing.T, src string) *CheckResult {
	t.Helper()
	cr := assertChecks(t, src)
	return cr
}

// findFunctionByName walks every Symbol in cr and returns the one
// matching the given name with Kind=SymFunction. Returns nil on
// miss. Used by the function-call tests to locate the parsed
// FunctionDecl.
func findFunctionByName(cr *CheckResult, name string) *parse.FunctionDecl {
	for decl, sym := range cr.Symbols {
		if sym == nil || sym.Kind != SymFunction || sym.Name != name {
			continue
		}
		if fd, ok := decl.(*parse.FunctionDecl); ok {
			return fd
		}
	}
	return nil
}

// callCTE evaluates `<name>(args...)` against the function decl
// resolved from cr. Constructs a synthetic CallExpr so the
// existing cteInterpretCall path handles it.
func callCTE(t *testing.T, cr *CheckResult, name string, args ...cteValue) cteValue {
	t.Helper()
	fd := findFunctionByName(cr, name)
	if fd == nil {
		t.Fatalf("function %q not found in cr.Symbols", name)
	}
	// Build a CallExpr whose Func is an IdentExpr pointing at fd.
	// We bypass cr.Refs/Overload by short-circuiting through a
	// pre-bound env carrying the argument values for the params;
	// avoids the need to forge a parse-AST Refs entry.
	frame := newCTEEnvWithCR(cr)
	for i, p := range fd.Params {
		if i >= len(args) {
			t.Fatalf("missing arg for parameter %q", p.Name.Name)
		}
		frame.bind(p.Name.Name, args[i])
	}
	for _, loc := range fd.Locals {
		if err := cteBindLocal(frame, loc); err != nil {
			t.Fatalf("local bind in %q: %v", name, err)
		}
	}
	v, ctl, err := cteInterpretBlock(frame, fd.Body)
	if err != nil {
		t.Fatalf("interpret %q body: %v", name, err)
	}
	if ctl != cteReturn {
		t.Fatalf("function %q fell off without return (ctl=%v)", name, ctl)
	}
	return v
}

func TestCTEFactorialViaCallExpr(t *testing.T) {
	cr := ctePrepare(t, `function fact(n: Integer) return Integer require none ensure none is
    if n <= 1
        return 1
    end if
    return n * fact(n - 1)
end fact

function main() require none ensure none is

end main
`)
	v := callCTE(t, cr, "fact", cteInt(5))
	if v.kind != cvInt || v.i != 120 {
		t.Errorf("fact(5): got %+v, want 120", v)
	}
	v = callCTE(t, cr, "fact", cteInt(0))
	if v.i != 1 {
		t.Errorf("fact(0): got %d, want 1", v.i)
	}
}

func TestCTEFibonacciViaCallExpr(t *testing.T) {
	cr := ctePrepare(t, `function fib(n: Integer) return Integer require none ensure none is
    if n < 2
        return n
    end if
    return fib(n - 1) + fib(n - 2)
end fib

function main() require none ensure none is

end main
`)
	// fib(0..10) = 0,1,1,2,3,5,8,13,21,34,55
	expected := []int64{0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55}
	for i, want := range expected {
		v := callCTE(t, cr, "fib", cteInt(int64(i)))
		if v.i != want {
			t.Errorf("fib(%d): got %d, want %d", i, v.i, want)
		}
	}
}

func TestCTEMutualRecursionViaCallExpr(t *testing.T) {
	cr := ctePrepare(t, `function is_even(n: Integer) return Boolean require none ensure none is
    if n == 0
        return TRUE
    end if
    return is_odd(n - 1)
end is_even

function is_odd(n: Integer) return Boolean require none ensure none is
    if n == 0
        return FALSE
    end if
    return is_even(n - 1)
end is_odd

function main() require none ensure none is

end main
`)
	for _, n := range []int64{0, 1, 2, 5, 8} {
		v := callCTE(t, cr, "is_even", cteInt(n))
		if v.kind != cvBool || v.b != (n%2 == 0) {
			t.Errorf("is_even(%d): got %+v, want %v", n, v, n%2 == 0)
		}
	}
}

// --- M3: composite values + attributes --------------------------

func TestCTEGroupConstructorAndFieldRead(t *testing.T) {
	cr := ctePrepare(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
type Point is group
    field_x: Num
    field_y: Num
end Point

function main() require none ensure none is

end main
`)
	// Build Point(x=3, y=4) via the parsed-source CallExpr path
	// — synthesise a call against the parsed PointDecl. We
	// piggyback on ctePrepare's symbols to bind the type, then
	// evaluate a constructed CallExpr.
	env := newCTEEnvWithCR(cr)
	// Find the type's IdentExpr via Refs — we need an IdentExpr
	// whose Refs entry is the SymType for Point. Easier: parse a
	// fresh source fragment that uses Point.
	// Simpler approach: bypass the parser by calling
	// cteInterpretTypeCall directly with a manually-found sym.
	var pointSym *Symbol
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == SymType && sym.Name == "Point" {
			pointSym = sym
			break
		}
	}
	if pointSym == nil {
		t.Fatal("Point sym not found")
	}
	args := []parse.Argument{
		{Name: parse.Ident{Name: "x"}, Value: intLit("3")},
		{Name: parse.Ident{Name: "y"}, Value: intLit("4")},
	}
	v, err, handled := cteInterpretTypeCall(env, &parse.CallExpr{Args: args}, pointSym)
	if !handled || err != nil {
		t.Fatalf("Point ctor: handled=%v err=%v", handled, err)
	}
	if v.kind != cvGroup || v.typeName != "Point" {
		t.Fatalf("Point: got kind=%v name=%q", v.kind, v.typeName)
	}
	if v.fields["x"].i != 3 || v.fields["y"].i != 4 {
		t.Errorf("Point fields: x=%v y=%v", v.fields["x"], v.fields["y"])
	}
	// Field read via MemberExpr — bind the group into env, then
	// interpret `p.x`.
	env.bind("p", v)
	x := mustInterpret(t, &parse.MemberExpr{Object: ident("p"), Member: parse.Ident{Name: "x"}}, env)
	if x.i != 3 {
		t.Errorf("p.x: %d", x.i)
	}
}

func TestCTEListLiteralAndSubscript(t *testing.T) {
	env := newCTEEnv(nil)
	// Build a List literally and bind it; subscripts are 1-BASED per
	// §7 (finding #403 — this test pinned the old 0-based arm).
	xs := cteList([]cteValue{cteInt(10), cteInt(20), cteInt(30)})
	env.bind("xs", xs)
	v := mustInterpret(t, &parse.IndexExpr{Array: ident("xs"), Index: intLit("1")}, env)
	if v.i != 10 {
		t.Errorf("xs[1]: %d", v.i)
	}
	v = mustInterpret(t, &parse.IndexExpr{Array: ident("xs"), Index: intLit("3")}, env)
	if v.i != 30 {
		t.Errorf("xs[3]: %d", v.i)
	}
	if _, err := cteInterpret(env, &parse.IndexExpr{Array: ident("xs"), Index: intLit("0")}); err == nil {
		t.Errorf("xs[0]: expected out-of-range error (1-based)")
	}
	if _, err := cteInterpret(env, &parse.IndexExpr{Array: ident("xs"), Index: intLit("9")}); err == nil {
		t.Errorf("xs[9]: expected out-of-range error")
	}
}

func TestCTERangeMembership(t *testing.T) {
	env := newCTEEnv(nil)
	// 5 in 0..9 = true
	in := mustInterpret(t, binOp(scan.KW_IN, intLit("5"), rng(intLit("0"), intLit("9"))), env)
	if !in.b {
		t.Errorf("5 in 0..9: false")
	}
	// 10 in 0..9 = false
	in = mustInterpret(t, binOp(scan.KW_IN, intLit("10"), rng(intLit("0"), intLit("9"))), env)
	if in.b {
		t.Errorf("10 in 0..9: true")
	}
	// 0 in 0..9 = true (inclusive)
	in = mustInterpret(t, binOp(scan.KW_IN, intLit("0"), rng(intLit("0"), intLit("9"))), env)
	if !in.b {
		t.Errorf("0 in 0..9: false")
	}
}

func TestCTEEnumAttribute(t *testing.T) {
	cr := ctePrepare(t, `type Day is (Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday)

function main() require none ensure none is

end main
`)
	env := newCTEEnvWithCR(cr)
	// Construct AttrExpr `Day'first` against the parsed source's
	// SymType for Day. We need an IdentExpr that Refs[id] →
	// SymType{Name="Day"}. The parser provides one inside main;
	// finding it is fiddly, so synthesise one with a manual
	// Refs entry.
	var daySym *Symbol
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == SymType && sym.Name == "Day" {
			daySym = sym
			break
		}
	}
	if daySym == nil {
		t.Fatal("Day sym not found")
	}
	dayId := ident("Day")
	cr.Refs[dayId] = daySym
	// Day'first
	first := mustInterpret(t, &parse.AttrExpr{X: dayId, Attr: parse.Ident{Name: "first"}}, env)
	if first.kind != cvEnum || first.s != "Monday" || first.i != 0 {
		t.Errorf("Day'first: got %+v", first)
	}
	// Day'last
	last := mustInterpret(t, &parse.AttrExpr{X: dayId, Attr: parse.Ident{Name: "last"}}, env)
	if last.s != "Sunday" || last.i != 6 {
		t.Errorf("Day'last: got %+v", last)
	}
	// Day'count
	cnt := mustInterpret(t, &parse.AttrExpr{X: dayId, Attr: parse.Ident{Name: "count"}}, env)
	if cnt.i != 7 {
		t.Errorf("Day'count: got %d", cnt.i)
	}
	// First'name and 'ordinal
	name := mustInterpret(t, &parse.AttrExpr{X: &parse.AttrExpr{X: dayId, Attr: parse.Ident{Name: "first"}}, Attr: parse.Ident{Name: "name"}}, env)
	if name.s != "Monday" {
		t.Errorf("Day'first'name: %q", name.s)
	}
	ord := mustInterpret(t, &parse.AttrExpr{X: &parse.AttrExpr{X: dayId, Attr: parse.Ident{Name: "first"}}, Attr: parse.Ident{Name: "ordinal"}}, env)
	if ord.i != 1 {
		t.Errorf("Day'first'ordinal (1-based): %d", ord.i)
	}
}

func TestCTERangeTypeAttribute(t *testing.T) {
	cr := ctePrepare(t, `type Index is 0..99

function main() require none ensure none is

end main
`)
	env := newCTEEnvWithCR(cr)
	var idxSym *Symbol
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == SymType && sym.Name == "Index" {
			idxSym = sym
			break
		}
	}
	if idxSym == nil {
		t.Fatal("Index sym not found")
	}
	idxId := ident("Index")
	cr.Refs[idxId] = idxSym
	first := mustInterpret(t, &parse.AttrExpr{X: idxId, Attr: parse.Ident{Name: "first"}}, env)
	if first.i != 0 {
		t.Errorf("Index'first: %d", first.i)
	}
	last := mustInterpret(t, &parse.AttrExpr{X: idxId, Attr: parse.Ident{Name: "last"}}, env)
	if last.i != 99 {
		t.Errorf("Index'last: %d", last.i)
	}
	cnt := mustInterpret(t, &parse.AttrExpr{X: idxId, Attr: parse.Ident{Name: "count"}}, env)
	if cnt.i != 100 {
		t.Errorf("Index'count: %d", cnt.i)
	}
}

// --- M4: step counter + limit + abort ----------------------------

// TestCTEStepCounterIncrementsOnInterpret exercises the M4 counter:
// each cteInterpret entry should tick the per-state counter by one.
// Verified by running an arithmetic expression that visits a known
// number of AST nodes and reading state.steps.
func TestCTEStepCounterIncrementsOnInterpret(t *testing.T) {
	cr := ctePrepare(t, `function main() require none ensure none is

end main
`)
	env := newCTEEnvWithLimit(cr, 0) // unbounded
	// (1+2) * (3+4): root BinaryExpr + 2 BinaryExpr operands + 4 IntLiterals = 7 visits.
	expr := binOp(scan.STAR,
		binOp(scan.PLUS, intLit("1"), intLit("2")),
		binOp(scan.PLUS, intLit("3"), intLit("4")),
	)
	if _, err := cteInterpret(env, expr); err != nil {
		t.Fatalf("interpret: %v", err)
	}
	if env.state.steps != 7 {
		t.Errorf("steps after (1+2)*(3+4): got %d, want 7", env.state.steps)
	}
}

// TestCTEStepLimitAbortsArithmetic confirms a tight limit aborts a
// large arithmetic tree with cteStepLimit.
func TestCTEStepLimitAbortsArithmetic(t *testing.T) {
	cr := ctePrepare(t, `function main() require none ensure none is

end main
`)
	env := newCTEEnvWithLimit(cr, 3) // permit 3 visits, then abort
	// 1+2+3+4: 4 leaves + 3 binops = 7 visits, abort on the fourth.
	expr := binOp(scan.PLUS,
		binOp(scan.PLUS,
			binOp(scan.PLUS, intLit("1"), intLit("2")),
			intLit("3"),
		),
		intLit("4"),
	)
	_, err := cteInterpret(env, expr)
	if err == nil {
		t.Fatal("expected cteStepLimit error, got nil")
	}
	if err.kind != cteStepLimit {
		t.Errorf("expected cteStepLimit, got kind=%v msg=%q", err.kind, err.msg)
	}
}

// TestCTEStepLimitAbortsInfiniteRecursion is the M4
// case the step limit depends on: a pure recursive function that never terminates must hit
// the step limit and surface cteStepLimit (rather than spinning or
// exhausting the Go stack). This is the abort R-12-CONST-5 will
// rely on once M5 wires the neg fixture.
func TestCTEStepLimitAbortsInfiniteRecursion(t *testing.T) {
	cr := ctePrepare(t, `function spin(n: Integer) return Integer require none ensure none is
    return spin(n + 1)
end spin

function main() require none ensure none is

end main
`)
	fd := findFunctionByName(cr, "spin")
	if fd == nil {
		t.Fatal("spin fn not found")
	}
	frame := newCTEEnvWithLimit(cr, 1000)
	frame.bind(fd.Params[0].Name.Name, cteInt(0))
	_, _, err := cteInterpretBlock(frame, fd.Body)
	if err == nil {
		t.Fatal("expected cteStepLimit on infinite recursion, got nil")
	}
	if err.kind != cteStepLimit {
		t.Errorf("expected cteStepLimit, got kind=%v msg=%q", err.kind, err.msg)
	}
}

// TestCTEFoldConstInitNoCTEDiag confirms the wire-in does not regress
// the common literal-init shape: `K: Integer = 42`. The fold
// succeeds silently; no diagnostic should fire from foldConstInits
// because the only escalating failure mode is cteStepLimit, and a
// literal init can never reach the limit. assertChecks itself
// fails the test if foldConstInits emits E_CTE_STEP_LIMIT on a
// trivial initialiser.
func TestCTEFoldConstInitNoCTEDiag(t *testing.T) {
	cr := ctePrepareInternal(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
CONST_K: Num = 42

function main() require none ensure none is

end main
`)
	if cr == nil {
		t.Fatal("ctePrepare returned nil")
	}
}

// TestCTEStepLimitHonoursUnbounded confirms stepLimit <= 0 disables
// the abort path — a long but bounded interpretation runs to
// completion. Used by M1-style unit tests (env via newCTEEnv(nil))
// that pre-date the counter.
func TestCTEStepLimitHonoursUnbounded(t *testing.T) {
	env := newCTEEnv(nil) // state == nil → unbounded
	// 100-deep ((((1+1)+1)+1)+...). With state==nil, no ticking.
	var expr parse.Expr = intLit("1")
	for i := 0; i < 100; i++ {
		expr = binOp(scan.PLUS, expr, intLit("1"))
	}
	v, err := cteInterpret(env, expr)
	if err != nil {
		t.Fatalf("unbounded interpret: %v", err)
	}
	if v.kind != cvInt || v.i != 101 {
		t.Errorf("100-deep +1: got %+v, want 101", v)
	}
}

// --- Helpers -----------------------------------------------------

func itoa(n int64) string {
	if n == 0 {
		return "0"
	}
	neg := n < 0
	if neg {
		n = -n
	}
	buf := make([]byte, 0, 20)
	for n > 0 {
		buf = append([]byte{byte('0' + n%10)}, buf...)
		n /= 10
	}
	if neg {
		buf = append([]byte{'-'}, buf...)
	}
	return string(buf)
}
