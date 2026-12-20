package check

import (
	"fmt"
	"testing"

	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// TestTypeInfoSingletonsImmutable confirms the canonical-mutation
// invariant: resolving a corpus that aliases every built-in must
// leave each built-in TypeInfo bit-for-bit identical to its
// universe-time state. Pointer identity is preserved; the alias's
// Symbol carries the alias name on the Symbol, never on the TypeInfo.
func TestTypeInfoSingletonsImmutable(t *testing.T) {
	snap := snapshotBuiltins()
	// Single-name aliases are rejected (R-05-SYNTAX-2, E_TYPE_ALIAS);
	// subtypes and plain uses of the singletons must not mutate them.
	corpus := `type Measure is digits 15 -1.0e300..1.0e300

type SubInteger is Integer 0..100
type SubByte    is Byte 0..9
function main() is
    value_b: Boolean = true
    value_r: Measure = 1.0
    value_s: String = "x"
    value_c: CodePoint = "a"
    value_i: SubInteger = 1
    value_y: SubByte = 2
end main
`
	assertChecks(t, corpus)
	if diff := diffBuiltinsAgainst(snap); diff != "" {
		t.Fatalf("singleton TypeInfo mutated:\n%s", diff)
	}
}

// snapshotBuiltins captures the field values of every shared built-in
// TypeInfo at call time. The values are stored by copy; comparing the
// snapshot after a resolve pass detects any in-place mutation.
func snapshotBuiltins() map[string]TypeInfo {
	out := map[string]TypeInfo{}
	for name, ti := range BuiltinTypes() {
		if ti != nil {
			out[name] = *ti
		}
	}
	return out
}

// diffBuiltinsAgainst returns a non-empty string when any singleton's
// scalar identity fields differ from snap. Comparing only the scalar
// fields avoids the noise of slice equality on Fields/Cases/Params,
// which are all nil for the built-in singletons.
func diffBuiltinsAgainst(snap map[string]TypeInfo) string {
	for name, ti := range BuiltinTypes() {
		if ti == nil {
			continue
		}
		want, ok := snap[name]
		if !ok {
			continue
		}
		if want.Kind != ti.Kind || want.Low != ti.Low || want.High != ti.High ||
			want.ParamName != ti.ParamName {
			return fmt.Sprintf("%s: was %+v, now %+v", name, want, *ti)
		}
	}
	return ""
}

// assertChecks runs the full pipeline on src and fails the test if
// any diagnostics are reported.
func assertChecks(t *testing.T, src string) *CheckResult {
	t.Helper()
	return assertChecksFiltered(t, src, nil)
}

// assertChecksFiltered is assertChecks that drops diagnostics matching any
// code in `allow` before the error gate. Used by tests that exercise
// pipeline branches whose Brava trigger is an F.b-removed keyword
// (subtype, range, spawn, do, ...).
func assertChecksFiltered(t *testing.T, src string, allow []string) *CheckResult {
	t.Helper()
	filter := func(in []diag.Diagnostic) []diag.Diagnostic {
		if len(allow) == 0 {
			return in
		}
		out := in[:0]
		for _, d := range in {
			drop := false
			for _, code := range allow {
				if d.Code == code {
					drop = true
					break
				}
			}
			if !drop {
				out = append(out, d)
			}
		}
		return out
	}
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	pdiags = filter(pdiags)
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, newIoLoader(t))
	rdiags = filter(rdiags)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	cdiags := filter(Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr))
	if diag.HasErrors(cdiags) {
		t.Fatalf("check: %v", cdiags)
	}
	return cr
}

func TestCheckLiteralTypes(t *testing.T) {
	cr := assertChecks(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
function func_f() is
    value_x: Num = 1 + 2
    value_y: Num = -3
    value_z: Boolean = not TRUE

end func_f
`)
	// Walk TypeOf and verify at least one IntLiteral typed as Integer.
	found := false
	for node, ti := range cr.TypeOf {
		if _, ok := node.(*parse.IntLiteral); ok && ti != nil && ti.Kind == TkIntegral {
			found = true
		}
	}
	if !found {
		t.Errorf("no IntLiteral typed as Integer")
	}
}

func TestCheckBinaryComparison(t *testing.T) {
	assertChecks(t, `function func_f(x: Integer) return Boolean is

    return x == 0
end func_f
`)
}

func TestCheckControlFlow(t *testing.T) {
	// Drive every checkStmt branch: if, case, while, for, loop,
	// return, yield, panic, assert, exit, next, try, with, spawn,
	// select, expression. `spawn` is F.b-removed; the parser branch
	// remains as recovery so the check pass still sees a SpawnStmt.
	assertChecksFiltered(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
function func_f() is
    value_i: Num = 0
    value_j: Num = 0

    if value_i > 0
        value_i = value_i + 1
    elsif value_j == 0
        value_i = 1
    else
        value_i = -1
    end if
    case value_i is
        when 0
            value_i = 10
        when others
            value_i = 20
    end case
    while value_i < 100
        value_i = value_i + 1
        exit when value_i == 50
        next when value_i == 25
    end while
    while TRUE
        exit
    end while
    for k in 0..9
        value_i = k
    end for
    try
        value_i = 1
    when panic(e)
        value_i = 2
    end try
    with x: Integer = 1
        value_i = x
    end with
    spawn
        value_i = 1
    end spawn
    assert value_i > 0
    yield from 1..value_i
    return
end func_f
`, []string{"E_LEX_REMOVED_KEYWORD"})
}

func TestCheckExpressionForms(t *testing.T) {
	assertChecks(t, `use Memory
type Num is -(2 ** 63) .. 2 ** 63 - 1
type Measure is digits 15 -1.0e300..1.0e300

function func_f() is
    value_s: String = "hi" & "there"
    value_r: Measure = 3.14
    value_b: Boolean = TRUE
    value_e: Num = func_f()
    value_m: Num = -5
    ok: Boolean = value_s?
    len: Num = 1..5

end func_f
`)
}

func TestCheckDuplicate(t *testing.T) {
	src := `type Foo is Integer
type Foo is Integer
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	_, diags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	hit := false
	for _, d := range diags {
		if d.Code == "E2000" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E2000")
	}
}

func TestScopeDefineDuplicateNonFunction(t *testing.T) {
	s := NewScope(ScopeBlock, nil, nil)
	s.Define(&Symbol{Name: "x", Kind: SymVariable})
	if prev := s.Define(&Symbol{Name: "x", Kind: SymVariable}); prev == nil {
		t.Errorf("expected duplicate")
	}
}

func TestScopeLookupAll(t *testing.T) {
	parent := NewScope(ScopePackage, nil, nil)
	parent.Define(&Symbol{Name: "f", Kind: SymFunction})
	parent.Define(&Symbol{Name: "f", Kind: SymFunction})
	child := NewScope(ScopeFunction, parent, nil)
	if got := child.LookupAll("f"); len(got) != 2 {
		t.Errorf("lookup all: %d", len(got))
	}
	if got := child.LookupAll("nope"); len(got) != 0 {
		t.Errorf("missing: %d", len(got))
	}
}

func TestPurityImpureDetection(t *testing.T) {
	cr := assertChecks(t, `use Io
function speaks() is

    Io.print_line("hello")
end speaks
`)
	for fd, pure := range cr.PurityOf {
		if fd.Name.Name == "speaks" && pure {
			t.Errorf("speaks should be impure")
		}
	}
}

func TestPanicDetection(t *testing.T) {
	cr := assertChecks(t, `function ouch() is

    panic "boom"
end ouch
`)
	hit := false
	for fd, p := range cr.PanicOf {
		if fd.Name.Name == "ouch" && len(p) > 0 {
			hit = true
		}
	}
	if !hit {
		t.Errorf("panic not detected")
	}
}

func TestPanicTransitive(t *testing.T) {
	// `outer` does not panic directly, but calls `inner` which does.
	// The call-graph fixed point must mark `outer` as panicking.
	cr := assertChecks(t, `function inner() is

    panic "deep"
end inner

function outer() is

    inner()
end outer
`)
	var innerHit, outerHit bool
	for fd, p := range cr.PanicOf {
		switch fd.Name.Name {
		case "inner":
			innerHit = len(p) > 0
		case "outer":
			outerHit = len(p) > 0
		}
	}
	if !innerHit {
		t.Errorf("inner should panic")
	}
	if !outerHit {
		t.Errorf("outer should transitively panic")
	}
}

func TestPanicCaughtByTry(t *testing.T) {
	// A panic inside a `try` body is caught; the enclosing function
	// is not marked as panicking unless it panics some other way.
	cr := assertChecks(t, `function safe() is

    try
        panic "ignored"
    when panic(e)
        -- swallowed
    end try
end safe
`)
	for fd, p := range cr.PanicOf {
		if fd.Name.Name == "safe" && len(p) > 0 {
			t.Errorf("safe should not panic (caught by try)")
		}
	}
}

func TestResolveGatewayAndContract(t *testing.T) {
	assertChecks(t, `gateway GW is
    function func_r() return Integer is external "kernel32.dll" "GetTickCount"
end GW

contract Foo is
    function func_m()
end Foo
`)
}

func TestResolveYieldFunction(t *testing.T) {
	assertChecks(t, `function items() yield Integer is

    yield 1
end items
`)
}

func TestResolveSubtype(t *testing.T) {
	// `subtype` and `range` are F.b-removed; the parser still recovers
	// into a SubtypeDecl with a RangeType so the resolver still has a
	// branch to exercise.
	assertChecksFiltered(t, "subtype Small is Integer range 0..100\n",
		[]string{"E_LEX_REMOVED_KEYWORD"})
}

func TestResolveCallback(t *testing.T) {
	// A callback is gateway-only (R-16-DISC-1, finding #438).
	assertChecks(t, "gateway Ev is\n    callback on_event(e: Integer) return Boolean\nend Ev\n")
}

func TestResolveConstWithoutInit(t *testing.T) {
	assertChecks(t, "type Num is 0..9\nPI: Num\n")
}

// TestTypeBinaryDefault exercises the fall-through in typeBinary
// (operator not in the known set).
func TestTypeBinaryDefault(t *testing.T) {
	got := typeBinary(scan.DOT, typeIntegral, typeIntegral)
	if got != BadType {
		t.Errorf("want BadType, got %+v", got)
	}
}

func TestCheckCallArityTooFew(t *testing.T) {
	src := `function add(x: Integer, y: Integer) return Integer is

    return x + y
end add

function bad() return Integer is

    return add(1)
end bad
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	hit := false
	for _, d := range diags {
		if d.Code == "E3001" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E3001, got %v", diags)
	}
}

func TestCheckCallArityTooMany(t *testing.T) {
	src := `function id(x: Integer) return Integer is

    return x
end id

function bad() return Integer is

    return id(1, 2, 3)
end bad
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	hit := false
	for _, d := range diags {
		if d.Code == "E3001" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E3001")
	}
}

func TestCheckCallDefaultArgument(t *testing.T) {
	// Functions with defaulted parameters accept a range of arities.
	src := `function greet(name: String, loud: Boolean = FALSE) is

end greet

function ok() is

    greet("alice")
    greet("bob", TRUE)
end ok
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	for _, d := range diags {
		if d.Code == "E3001" {
			t.Errorf("unexpected E3001: %v", d)
		}
	}
}

func TestCheckReturnNoneWhenRequired(t *testing.T) {
	src := `function needs_result() return Integer is

    return
end needs_result
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	hit := false
	for _, d := range diags {
		if d.Code == "E3003" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E3003, got %v", diags)
	}
}

func TestCheckReturnExtraValues(t *testing.T) {
	src := `function no_return() is

    return 1
end no_return
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	hit := false
	for _, d := range diags {
		if d.Code == "E3002" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E3002")
	}
}

func TestCheckReturnArityMismatch(t *testing.T) {
	src := `function two() return Integer, Integer is

    return 1
end two
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	hit := false
	for _, d := range diags {
		if d.Code == "E3004" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E3004")
	}
}

func TestCheckReturnProxyCall(t *testing.T) {
	// `return f()` where f returns the right number of values is OK.
	src := `function pair() return Integer, Integer is

    return 1, 2
end pair

function wrap() return Integer, Integer is

    return pair()
end wrap
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	for _, d := range diags {
		if d.Code == "E3004" {
			t.Errorf("unexpected E3004: %v", d)
		}
	}
}

func TestAssignablePredicate(t *testing.T) {
	// Unit tests for the assignable helper.
	int64Ti := &TypeInfo{Kind: TkIntegral}
	strTi := &TypeInfo{Kind: TkString}
	realTi := &TypeInfo{Kind: TkReal}
	if !assignable(int64Ti, realTi) {
		t.Errorf("Integer → Real should be assignable")
	}
	if assignable(int64Ti, strTi) {
		t.Errorf("Integer → String should not be assignable")
	}
	if !assignable(nil, int64Ti) {
		t.Errorf("nil from should be assignable")
	}
	if !assignable(BadType, int64Ti) {
		t.Errorf("BadType from should be assignable")
	}
	if !assignable(int64Ti, int64Ti) {
		t.Errorf("same type should be assignable")
	}
}

func TestTypeNameCoverage(t *testing.T) {
	cases := []TypeKind{
		TkBoolean, TkIntegral, TkCountable, TkReal, TkChar, TkString,
		TkByte, TkUnit, TkSequence, TkSet, TkCollection, TkChannel,
		TkFunc, TkBad, TkRef,
	}
	for _, k := range cases {
		ti := &TypeInfo{Kind: k}
		if k == TkRef {
			ti.Elem = &TypeInfo{Kind: TkIntegral}
		}
		_ = kindDisplayName(ti)
	}
	_ = kindDisplayName(nil)
	_ = kindDisplayName(&TypeInfo{Kind: TkEnum})
	_ = DisplayName(nil, &TypeInfo{Kind: TkIntegral})
}

func TestCheckCallOverloadArity(t *testing.T) {
	// Two overloads with different arity; a call must match one.
	src := `function area(w: Integer) return Integer is

    return w * w
end area

function area(w: Integer, h: Integer) return Integer is

    return w * h
end area

function demo() return Integer is

    return area(3, 4)
end demo
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg, _ := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	diags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	for _, d := range diags {
		if d.Code == "E3001" {
			t.Errorf("unexpected E3001: %v", d)
		}
	}
}

// A class field whose type is a group nested in the class, declared after
// the field, resolves in the class's own scope (finding #500 follow-up:
// examples/binary_tree's `root: @Node` was E_UNRESOLVED_IDENTIFIER).
func TestClassFieldNestedForwardType(t *testing.T) {
	assertChecks(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
class Box is
public
    constructor Box() require none is
        field_n = Inner(field_v = 1)
    end Box
    function get(b: Box) return Integer is
        return b.field_n.field_v
    end get
private
    field_n: Inner
    group Inner is
        field_v: Num
    end Inner
end Box
function main() is
    value_b: Box = Box()
end main
`)
}
