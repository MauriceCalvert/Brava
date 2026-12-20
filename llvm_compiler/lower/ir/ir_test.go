package ir

import (
	"strings"
	"testing"

	"bravac/check"
)

func TestModuleSerialise(t *testing.T) {
	m := NewModule("demo.brava")
	m.AddTypeDecl("%Point = type { i64, i64 }")
	m.AddExtern(`ptr @brava_rt_alloc(i64) nounwind`)
	m.AddGlobal(`@k = constant i64 42`)
	b := NewBuilder(m)
	b.NewFunction("i64 @brava_add(i64 %x, i64 %y)", "@brava_add")
	b.StartBlock("entry")
	r := b.FreshReg()
	b.Emit("%s = add i64 %%x, %%y", r)
	b.Emit("ret i64 %s", r)
	out := m.String()
	for _, want := range []string{
		"target triple",
		"%Point = type",
		"declare ptr @brava_rt_alloc",
		"@k = constant i64 42",
		"define i64 @brava_add",
		"add i64",
		"ret i64",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("module missing %q:\n%s", want, out)
		}
	}
}

func TestFreshLabel(t *testing.T) {
	m := NewModule("x")
	b := NewBuilder(m)
	b.NewFunction("void @f()", "@f")
	b.StartBlock("entry")
	a := b.FreshLabel("L")
	bb := b.FreshLabel("L")
	if a == bb {
		t.Errorf("FreshLabel returned duplicates %q", a)
	}
	// Start a new block with the generated label.
	b.StartBlock("")
}

func TestEmitWithoutBlockPanics(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Errorf("expected panic")
		}
	}()
	m := NewModule("x")
	b := NewBuilder(m)
	b.NewFunction("void @f()", "@f")
	b.Emit("ret void")
}

func TestLLVMType(t *testing.T) {
	cases := []struct {
		kind check.TypeKind
		want string
	}{
		{check.TkBoolean, "i1"},
		{check.TkByte, "i8"},
		{check.TkChar, "i64"},
		{check.TkIntegral, "i64"},
		{check.TkCountable, "i64"},
		{check.TkRange, "i64"},
		{check.TkReal, "double"},
		{check.TkUnit, "void"},
		{check.TkString, "ptr"},
		{check.TkRef, "ptr"},
		{check.TkGroup, "ptr"},
		{check.TkClass, "ptr"},
		{check.TkUnion, "ptr"},
		{check.TkSequence, "ptr"},
		{check.TkSet, "ptr"},
		{check.TkCollection, "ptr"},
		{check.TkChannel, "ptr"},
		{check.TkFunc, "ptr"},
		{check.TkContract, "ptr"},
	}
	for _, c := range cases {
		got := LLVMType(&check.TypeInfo{Kind: c.kind})
		if got != c.want {
			t.Errorf("%v: %q want %q", c.kind, got, c.want)
		}
	}
	if LLVMType(nil) != "ptr" {
		t.Errorf("nil should map to ptr")
	}
	if LLVMType(&check.TypeInfo{Kind: check.TkBad}) != "ptr" {
		t.Errorf("bad should map to ptr")
	}
}

func TestMangle(t *testing.T) {
	cases := []struct {
		pkg, name, want string
	}{
		{"", "foo", "@brava_foo"},
		{"Math", "sqrt", "@brava_Math_sqrt"},
		{"Math", "+", "@brava_Math_op_plus"},
		{"", "<>", "@brava_op_ne"},
		{"", "**", "@brava_op_pow"},
	}
	for _, c := range cases {
		got := Mangle(c.pkg, c.name)
		if got != c.want {
			t.Errorf("Mangle(%q,%q) = %q want %q", c.pkg, c.name, got, c.want)
		}
	}
	// Non-recognised operator falls through to the hex-escape branch.
	if got := Mangle("", "!!"); got == "" || !strings.HasPrefix(got, "@brava_op_") {
		t.Errorf("unrecognised op: %q", got)
	}
}

func TestMangleType(t *testing.T) {
	if MangleType("", "Point") != "%Point" {
		t.Errorf("bare type")
	}
	if MangleType("Math", "Vec") != "%Math_Vec" {
		t.Errorf("qualified type")
	}
}
