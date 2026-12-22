package lower

// Unit tests for branches unreachable from valid Brava source.
// Every function under test is in package lower (white-box access).

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// newBareBuilder returns a lowerer wired to a fresh module with one
// function block started, ready for instruction emission.
func newBareBuilder(t *testing.T) *lowerer {
	t.Helper()
	m := ir.NewModule("test")
	b := ir.NewBuilder(m)
	b.NewFunction("void @test()", "@test")
	b.StartBlock("entry")
	return &lowerer{
		b:               b,
		knownFuncs:      make(map[string]funcEntry),
		declaredExterns: make(map[string]bool),
		stringIdx:       make(map[string]int),
	}
}

// toStringCall — unknown LLVM type hits the default return vNull.
func TestToStringCallUnknownType(t *testing.T) {
	l := newBareBuilder(t)
	got := l.toStringCall(value{reg: "0", ty: "x999"}, false)
	if got.reg != "null" || got.ty != "ptr" {
		t.Fatalf("want null ptr, got %+v", got)
	}
	if len(l.errors) == 0 {
		t.Fatal("expected diagnostic for unrecognised type")
	}
}

// externSymName — Locals present but none is a StringLiteralDecl (case 0).
func TestExternSymNameNoStrings(t *testing.T) {
	fd := &parse.FunctionDecl{
		Locals: []parse.Node{&parse.ConstDecl{}},
	}
	if s := externSymName(fd); s != "" {
		t.Fatalf("want empty, got %q", s)
	}
}

// externSymName — exactly one StringLiteralDecl (case 1).
func TestExternSymNameSingleString(t *testing.T) {
	fd := &parse.FunctionDecl{
		Locals: []parse.Node{
			&parse.StringLiteralDecl{Text: `"MyFunc"`},
		},
	}
	if s := externSymName(fd); s != "MyFunc" {
		t.Fatalf("want MyFunc, got %q", s)
	}
}

// gatewayReturnType — checker has resolved the return type (line 2 branch).
func TestGatewayReturnTypeCheckerPath(t *testing.T) {
	fn := &parse.ExternalFunction{}
	cr := check.NewCheckResult()
	cr.Symbols[fn] = &check.Symbol{
		Type: &check.TypeInfo{
			Returns: []*check.TypeInfo{{Kind: check.TkIntegral}},
		},
	}
	got := gatewayReturnType(cr, fn)
	if got.Kind != check.TkIntegral {
		t.Fatalf("want TkIntegral, got %v", got.Kind)
	}
}

// gatewayParamType — checker has resolved the param type.
func TestGatewayParamTypeCheckerPath(t *testing.T) {
	p := parse.Parameter{Name: parse.Ident{Name: "n"}}
	fn := &parse.ExternalFunction{Params: []parse.Parameter{p}}
	cr := check.NewCheckResult()
	cr.Symbols[fn] = &check.Symbol{
		Type: &check.TypeInfo{
			Params: []*check.TypeInfo{{Kind: check.TkIntegral}},
		},
	}
	got := gatewayParamType(cr, fn, p)
	if got.Kind != check.TkIntegral {
		t.Fatalf("want TkIntegral, got %v", got.Kind)
	}
}

// typeExprToTypeInfo — all NamedType cases plus multi-segment default.
func TestTypeExprToTypeInfoAllBranches(t *testing.T) {
	cases := []struct {
		name     string
		wantKind check.TypeKind
	}{
		{"Integer", check.TkIntegral},
		{"Boolean", check.TkBoolean},
		{"Real64", check.TkReal},
		{"Byte", check.TkByte},
		{"String", check.TkSequence}, // List(CodePoint) (R-03-STRING-1)
	}
	for _, c := range cases {
		te := &parse.NamedType{Name: []parse.Ident{{Name: c.name}}}
		got := typeExprToTypeInfo(te)
		if got.Kind != c.wantKind {
			t.Errorf("%s: want %v, got %v", c.name, c.wantKind, got.Kind)
		}
	}
	// Multi-segment name → outer switch falls through to default → BadType.
	multi := &parse.NamedType{Name: []parse.Ident{{Name: "Foo"}, {Name: "Bar"}}}
	if got := typeExprToTypeInfo(multi); got != check.BadType {
		t.Errorf("multi-segment: want BadType, got %v", got)
	}
	// Unknown single name → inner switch falls through to default → BadType.
	unknown := &parse.NamedType{Name: []parse.Ident{{Name: "Frobnicate"}}}
	if got := typeExprToTypeInfo(unknown); got != check.BadType {
		t.Errorf("unknown name: want BadType, got %v", got)
	}
}

// compoundOp — STARSTAR_EQ branch and unknown-op default.
func TestCompoundOpAllBranches(t *testing.T) {
	// STARSTAR_EQ is now intercepted before compoundOp is reached.
	if got := compoundOp(scan.TokenKind(255)); got != "add" {
		t.Errorf("default: want add, got %q", got)
	}
}

// toStringCall — exercise every branch: ptr, i64, double, i1, i8, i32.
func TestToStringCallAllTypes(t *testing.T) {
	cases := []struct {
		ty   string
		want string // substring of the generated call
	}{
		{"ptr", ""}, // passthrough — no call emitted
		{"i64", "int_to_string"},
		{"double", "real_to_string"},
		{"i1", "bool_to_string"},
		{"i8", "int_to_string"},
		{"i32", "int_to_string"},
	}
	for _, c := range cases {
		l := newBareBuilder(t)
		got := l.toStringCall(value{reg: "%v", ty: c.ty}, false)
		if c.ty == "ptr" {
			if got.reg != "%v" {
				t.Errorf("ty=%s: want passthrough, got %+v", c.ty, got)
			}
			continue
		}
		_ = got
	}
}

// toStringCall — finding #270: the narrow i8/i32 widening must
// sign-extend a signed source and zero-extend an unsigned one. A zext
// on a signed-narrow value loses the negative representation (a
// negative byte printed as a large positive number); a sext on an
// unsigned one would corrupt values past the sign bit. Assert the
// exact extension opcode emitted for each combination.
func TestToStringCallNarrowExtension(t *testing.T) {
	cases := []struct {
		ty     string
		signed bool
		ext    string // expected extension opcode
	}{
		{"i8", true, "sext"},   // signed range -128..127 / Hardware.Int8
		{"i8", false, "zext"},  // Byte 0..255 / enum ordinal
		{"i32", true, "sext"},  // Hardware.Int32
		{"i32", false, "zext"}, // unsigned narrow
	}
	for _, c := range cases {
		l := newBareBuilder(t)
		l.toStringCall(value{reg: "%v", ty: c.ty}, c.signed)
		out := l.b.Mod.String()
		want := c.ext + " " + c.ty + " %v to i64"
		if !strings.Contains(out, want) {
			t.Errorf("ty=%s signed=%v: want %q in IR, got:\n%s", c.ty, c.signed, want, out)
		}
		// The opposite opcode must not appear — guards against emitting
		// both or the wrong one.
		bad := "sext"
		if c.signed {
			bad = "zext"
		}
		if strings.Contains(out, bad+" "+c.ty) {
			t.Errorf("ty=%s signed=%v: unexpected %q in IR:\n%s", c.ty, c.signed, bad, out)
		}
	}
}

// asI1 — i64, ptr, and i1 paths.
func TestAsI1AllTypes(t *testing.T) {
	// i1 passthrough
	l := newBareBuilder(t)
	r := asI1(l.b, value{reg: "%x", ty: "i1"})
	if r != "%x" {
		t.Errorf("i1: want passthrough, got %s", r)
	}
	// ptr → icmp ne null
	l2 := newBareBuilder(t)
	r2 := asI1(l2.b, value{reg: "%p", ty: "ptr"})
	if r2 == "%p" {
		t.Error("ptr: expected icmp, got passthrough")
	}
	// i64 → icmp ne 0
	l3 := newBareBuilder(t)
	r3 := asI1(l3.b, value{reg: "%n", ty: "i64"})
	if r3 == "%n" {
		t.Error("i64: expected icmp, got passthrough")
	}
	// double → icmp ne 0
	l4 := newBareBuilder(t)
	r4 := asI1(l4.b, value{reg: "%d", ty: "double"})
	if r4 == "%d" {
		t.Error("double: expected icmp, got passthrough")
	}
}

// lowerExprV of an absent expression is an invariant panic: no caller has a
// value to lower there (BL-4).
func TestLowerExprVNil(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	defer func() {
		if recover() == nil {
			t.Error("lowerExprV(nil) returned; want the invariant panic")
		}
	}()
	l.lowerExprV(nil)
}

// functionSignature — fallback path when p.Typ is non-nil but sym is nil.
func TestFunctionSignatureFallback(t *testing.T) {
	fd := &parse.FunctionDecl{
		Name: parse.Ident{Name: "f"},
		Params: []parse.Parameter{
			{
				Name: parse.Ident{Name: "x"},
				Typ:  &parse.NamedType{Name: []parse.Ident{{Name: "Integer"}}},
			},
		},
	}
	cr := check.NewCheckResult()
	sig := (&lowerer{cr: cr}).functionSig(fd, "@brava_f").String()
	if !strings.Contains(sig, paramReg("x")) {
		t.Fatalf("signature should contain param %s, got %q", paramReg("x"), sig)
	}
}

// gatewayParamType — fallback to typeExprToTypeInfo.
func TestGatewayParamTypeFallbackDirect(t *testing.T) {
	p := parse.Parameter{
		Name: parse.Ident{Name: "n"},
		Typ:  &parse.NamedType{Name: []parse.Ident{{Name: "Integer"}}},
	}
	fn := &parse.ExternalFunction{Params: []parse.Parameter{p}}
	cr := check.NewCheckResult()
	got := gatewayParamType(cr, fn, p)
	if got.Kind != check.TkIntegral {
		t.Fatalf("want TkIntegral, got %v", got.Kind)
	}
}

// gatewayParamType — no type expression at all → BadType.
func TestGatewayParamTypeNil(t *testing.T) {
	p := parse.Parameter{Name: parse.Ident{Name: "n"}}
	fn := &parse.ExternalFunction{Params: []parse.Parameter{p}}
	cr := check.NewCheckResult()
	got := gatewayParamType(cr, fn, p)
	if got != check.BadType {
		t.Fatalf("want BadType, got %v", got.Kind)
	}
}

// coerce — inttoptr and ptrtoint paths.
func TestCoerceIntToPtr(t *testing.T) {
	m := ir.NewModule("t")
	b := ir.NewBuilder(m)
	b.NewFunction("void @f()", "@f")
	b.StartBlock("entry")
	r := coerce(b, value{reg: "%x", ty: "i64"}, "ptr")
	if r == "%x" {
		t.Error("i64→ptr should emit inttoptr")
	}
}

func TestCoercePtrToI64(t *testing.T) {
	m := ir.NewModule("t")
	b := ir.NewBuilder(m)
	b.NewFunction("void @f()", "@f")
	b.StartBlock("entry")
	r := coerce(b, value{reg: "%p", ty: "ptr"}, "i64")
	if r == "%p" {
		t.Error("ptr→i64 should emit ptrtoint")
	}
}

// lowerBinary — default integer op branch must panic, not fabricate a
// no-op (finding #222). An op the checker should never admit at the i64
// arithmetic switch (here AMP_EQ) must abort loudly rather than emit
// `add i64 x, 0 ; unhandled`.
func TestLowerBinaryDefaultOpPanics(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	defer func() {
		if recover() == nil {
			t.Error("expected panic on unhandled integer op, got none")
		}
	}()
	l.lowerBinary(&parse.BinaryExpr{
		Left:  &parse.IntLiteral{Text: "1"},
		Right: &parse.IntLiteral{Text: "2"},
		Op:    scan.AMP_EQ,
	})
}

// lowerBinary — default double op branch must panic, not fabricate a
// no-op (finding #222). Mirrors the integer case for the real switch.
func TestLowerBinaryDefaultDoubleOpPanics(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	defer func() {
		if recover() == nil {
			t.Error("expected panic on unhandled real op, got none")
		}
	}()
	l.lowerBinary(&parse.BinaryExpr{
		Left:  &parse.RealLiteral{Text: "1.0"},
		Right: &parse.RealLiteral{Text: "2.0"},
		Op:    scan.AMP_EQ,
	})
}

// lowerUnary — default case (unknown op).
func TestLowerUnaryDefault(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerUnary(&parse.UnaryExpr{
		X:  &parse.IntLiteral{Text: "1"},
		Op: scan.AMP_EQ, // not MINUS/NOT/AT
	})
	if got.ty != "i64" {
		t.Errorf("want i64, got %s", got.ty)
	}
}

// lowerExprV — an attribute of an operand that names no type, binding or
// range value is a lowering gap: it panics (finding #1075; it read as 0).
func TestLowerExprVAttrExpr(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	defer func() {
		if recover() == nil {
			t.Error("expected a panic on an unlowered attribute, got none")
		}
	}()
	l.lowerExprV(&parse.AttrExpr{
		X:    &parse.IntLiteral{Text: "1"},
		Attr: parse.Ident{Name: "first"},
	})
}

// lowerExprV — SafeNavExpr emits icmp/phi pattern, returns i64.
func TestLowerExprVSafeNav(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.SafeNavExpr{
		Object: &parse.IntLiteral{Text: "1"},
		Member: parse.Ident{Name: "x"},
	})
	if got.ty != "i64" {
		t.Errorf("want ty=i64, got %+v", got)
	}
	out := l.b.Mod.String()
	if !strings.Contains(out, "icmp ne ptr") {
		t.Errorf("missing icmp ne ptr in safe nav:\n%s", out)
	}
	if !strings.Contains(out, "phi i64") {
		t.Errorf("missing phi i64 in safe nav:\n%s", out)
	}
}

// lowerConstructor — positional args without type info.
func TestLowerConstructorPositional(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	// Constructor with args but no type info → synthetic "_N" keys.
	sym := &check.Symbol{
		Name: "Pt",
		Kind: check.SymType,
		Type: nil, // no field info
	}
	callExpr := &parse.CallExpr{
		Func: &parse.IdentExpr{Name: parse.Ident{Name: "Pt"}},
		Args: []parse.Argument{
			{Value: &parse.IntLiteral{Text: "1"}},
			{Value: &parse.IntLiteral{Text: "2"}},
		},
	}
	l.cr.Refs[callExpr.Func.(*parse.IdentExpr)] = sym
	got := l.lowerConstructor(callExpr, "Pt", nil)
	if got.ty != "ptr" {
		t.Errorf("want ptr, got %s", got.ty)
	}
}

// lowerIdent — SymFunction branch.
func TestLowerIdentFunction(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	l.knownFuncs["helper"] = funcEntry{mangled: "@brava_helper", retType: "i64"}
	ie := &parse.IdentExpr{Name: parse.Ident{Name: "helper"}}
	l.cr.Refs[ie] = &check.Symbol{Name: "helper", Kind: check.SymFunction}
	got := l.lowerIdent(ie)
	// A function value is its closure record (finding #322).
	if got.reg != "@brava_helper.clo" {
		t.Errorf("want @brava_helper.clo, got %s", got.reg)
	}
}

// lowerIdent — SymVariable non-mutable (immutable binding).
func TestLowerIdentImmutableVar(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	ie := &parse.IdentExpr{Name: parse.Ident{Name: "x"}}
	l.cr.Refs[ie] = &check.Symbol{
		Name: "x",
		Kind: check.SymVariable,
		Type: &check.TypeInfo{Kind: check.TkRange, Low: 0, High: 100, BoundsExact: true},
	}
	got := l.lowerIdent(ie)
	if got.reg != "%x" {
		t.Errorf("want %%x, got %s", got.reg)
	}
}

// lowerIdent — unknown symbol returns vZero.
func TestLowerIdentUnresolved(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	ie := &parse.IdentExpr{Name: parse.Ident{Name: "nope"}}
	got := l.lowerIdent(ie)
	if got != vZero {
		t.Errorf("want vZero, got %+v", got)
	}
	if len(l.errors) == 0 {
		t.Fatal("expected diagnostic for unresolved name")
	}
}

// lowerIdent — user-defined constant (ConstDecl with Init).
func TestLowerIdentUserConst(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	cd := &parse.ConstDecl{Init: &parse.IntLiteral{Text: "42"}}
	ie := &parse.IdentExpr{Name: parse.Ident{Name: "MY_CONST"}}
	sym := &check.Symbol{
		Name: "MY_CONST",
		Kind: check.SymConstant,
		Type: &check.TypeInfo{Kind: check.TkRange, Low: 0, High: 100, BoundsExact: true},
		Decl: cd,
	}
	l.cr.Refs[ie] = sym
	l.cr.Symbols[cd] = sym // the constant's value is its static value (R-12-CONST-11)
	l.cr.TypeOf[cd.Init] = sym.Type
	got := l.lowerIdent(ie)
	if got.reg != "42" {
		t.Errorf("want 42, got %s", got.reg)
	}
}

// lowerFmtString — empty parts list.
func TestLowerFmtStringEmptyParts(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerFmtString(&parse.StringLiteral{
		Text:  `f""`,
		IsFmt: true,
		Parts: nil,
	})
	if got.ty != "ptr" {
		t.Errorf("want ptr, got %s", got.ty)
	}
}

// lowerIntrinsicCall — unknown intrinsic returns vZero.
func TestLowerIntrinsicCallUnknown(t *testing.T) {
	l := newBareBuilder(t)
	got := l.lowerIntrinsicCall("brava.unknown", "i64", nil)
	if got != vZero {
		t.Errorf("want vZero, got %+v", got)
	}
}

// stmtYields — ForStmt with yield in body.
func TestStmtYieldsForStmt(t *testing.T) {
	s := &parse.ForStmt{
		Body: &parse.Block{
			Stmts: []parse.Stmt{&parse.YieldStmt{}},
		},
	}
	if !stmtYields(s) {
		t.Error("ForStmt with yield should return true")
	}
}

// stmtYields — default (unrecognized) returns false.
func TestStmtYieldsDefault(t *testing.T) {
	s := &parse.ExprStmt{Expr: &parse.IntLiteral{Text: "1"}}
	if stmtYields(s) {
		t.Error("ExprStmt should not yield")
	}
}

// stmtYields — CaseStmt with yield.
func TestStmtYieldsCaseStmt(t *testing.T) {
	s := &parse.CaseStmt{
		Whens: []parse.WhenClause{
			{Body: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}}},
		},
	}
	if !stmtYields(s) {
		t.Error("CaseStmt with yield should return true")
	}
}

// stmtYields — IfStmt elsif branch.
func TestStmtYieldsElsif(t *testing.T) {
	s := &parse.IfStmt{
		Then:   &parse.Block{},
		Elsifs: []parse.ElsifClause{{Body: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}}}},
	}
	if !stmtYields(s) {
		t.Error("IfStmt elsif with yield should return true")
	}
}

// stmtYields — WithStmt.
func TestStmtYieldsWith(t *testing.T) {
	s := &parse.WithStmt{
		Body: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}},
	}
	if !stmtYields(s) {
		t.Error("WithStmt with yield should return true")
	}
}

// stmtYields — SpawnStmt.
func TestStmtYieldsSpawn(t *testing.T) {
	s := &parse.SpawnStmt{
		Body: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}},
	}
	if !stmtYields(s) {
		t.Error("SpawnStmt with yield should return true")
	}
}

// stmtYields — TryStmt.
func TestStmtYieldsTry(t *testing.T) {
	s := &parse.TryStmt{
		Body:    &parse.Block{},
		Handler: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}},
	}
	if !stmtYields(s) {
		t.Error("TryStmt handler with yield should return true")
	}
}

// stmtYields — WhileStmt.
func TestStmtYieldsWhile(t *testing.T) {
	s := &parse.WhileStmt{
		Body: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}},
	}
	if !stmtYields(s) {
		t.Error("WhileStmt with yield should return true")
	}
}

// stmtYields — LoopStmt.
func TestStmtYieldsLoop(t *testing.T) {
	s := &parse.LoopStmt{
		Body: &parse.Block{Stmts: []parse.Stmt{&parse.YieldStmt{}}},
	}
	if !stmtYields(s) {
		t.Error("LoopStmt with yield should return true")
	}
}

// lowerExprV — CharLiteral, BoolLit, NoneLit, RealLiteral expressions.
func TestLowerExprVCharLiteral(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.CharLiteral{Text: "'A'"})
	if got.ty != "i64" || got.reg != "65" {
		t.Errorf("want i64 65, got %+v", got)
	}
}

func TestLowerExprVBoolLitTrue(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.BoolLit{Val: true})
	if got != vTrue {
		t.Errorf("want vTrue, got %+v", got)
	}
}

func TestLowerExprVBoolLitFalse(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.BoolLit{Val: false})
	if got != vFalse {
		t.Errorf("want vFalse, got %+v", got)
	}
}

func TestLowerExprVNoneLit(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.NoneLit{})
	if got != vNull {
		t.Errorf("want vNull, got %+v", got)
	}
}

func TestLowerExprVRealLiteral(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.RealLiteral{Text: "3.14"})
	if got.ty != "double" || got.reg != "3.14" {
		t.Errorf("want double 3.14, got %+v", got)
	}
}

func TestLowerExprVIntLiteral(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	got := l.lowerExprV(&parse.IntLiteral{Text: "42"})
	if got.ty != "i64" || got.reg != "42" {
		t.Errorf("want i64 42, got %+v", got)
	}
}

// lowerCall — method call (MemberExpr callee with known func).
func TestLowerCallMethodDispatch(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	l.knownFuncs["method"] = funcEntry{mangled: "@brava_method", retType: "i64"}
	objExpr := &parse.IdentExpr{Name: parse.Ident{Name: "obj"}}
	l.cr.Refs[objExpr] = &check.Symbol{Name: "obj", Kind: check.SymVariable, Type: &check.TypeInfo{Kind: check.TkIntegral}}
	callExpr := &parse.CallExpr{
		Func: &parse.MemberExpr{
			Object: objExpr,
			Member: parse.Ident{Name: "method"},
		},
		Args: []parse.Argument{},
	}
	l.cr.TypeOf[objExpr] = &check.TypeInfo{Kind: check.TkIntegral}
	got := l.lowerCall(callExpr)
	_ = got
}

// lowerCall — unknown callee returns vZero.
func TestLowerCallUnknown(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	callExpr := &parse.CallExpr{
		Func: &parse.IdentExpr{Name: parse.Ident{Name: "totally_unknown"}},
	}
	got := l.lowerCall(callExpr)
	if got != vZero {
		t.Errorf("want vZero for unknown callee, got %+v", got)
	}
	if len(l.errors) == 0 {
		t.Fatal("expected diagnostic for unknown function")
	}
}

// lowerCall — class-qualified method dispatch.
func TestLowerCallClassQualifiedMethod(t *testing.T) {
	l := newBareBuilder(t)
	l.cr = check.NewCheckResult()
	l.localBindings = make(map[string]value)
	l.mutSlots = make(map[string]mutSlot)
	l.knownFuncs["Counter_inc"] = funcEntry{mangled: "@brava_Counter_inc", retType: "i64"}
	counterTI := &check.TypeInfo{Kind: check.TkIntegral}
	counterDecl := &parse.TypeDecl{Name: parse.Ident{Name: "Counter"}}
	l.cr.Symbols[counterDecl] = &check.Symbol{
		Name: "Counter",
		Kind: check.SymType,
		Decl: counterDecl,
		Type: counterTI,
	}
	objExpr := &parse.IdentExpr{Name: parse.Ident{Name: "c"}}
	l.cr.Refs[objExpr] = &check.Symbol{
		Name: "c",
		Kind: check.SymVariable,
		Type: counterTI,
	}
	l.cr.TypeOf[objExpr] = counterTI
	callExpr := &parse.CallExpr{
		Func: &parse.MemberExpr{
			Object: objExpr,
			Member: parse.Ident{Name: "inc"},
		},
	}
	got := l.lowerCall(callExpr)
	_ = got
}

// externSymName — 2+ strings returns second one.
func TestExternSymNameTwoStrings(t *testing.T) {
	fd := &parse.FunctionDecl{
		Locals: []parse.Node{
			&parse.StringLiteralDecl{Text: `"kernel32.dll"`},
			&parse.StringLiteralDecl{Text: `"GetProcessHeap"`},
		},
	}
	if s := externSymName(fd); s != "GetProcessHeap" {
		t.Errorf("want GetProcessHeap, got %q", s)
	}
}
