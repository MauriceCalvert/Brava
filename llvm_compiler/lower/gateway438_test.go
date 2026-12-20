package lower

import (
	"regexp"
	"strings"
	"testing"

	"bravac/lower/ir"
)

// Finding #438: an `is exported "sym"` gateway function is a C symbol of
// that exact name at the Hardware widths (R-16-CEXP-2), calling the
// function's mangled Brava body.
func TestLowerExportedThunk(t *testing.T) {
	out := compileSource(t, `
gateway ExpGw is
    use Hardware

    function twice(x: Hardware.Int32) return Hardware.Int32
        require none
        ensure  none
    is exported "brava_twice"
        return Hardware.wrap_add(x, x)
    end twice
end ExpGw

function func_f() is
end func_f
`)
	if !strings.Contains(out, "define i32 @brava_twice(i32 %p0)") {
		t.Errorf("missing C-export symbol at i32 width:\n%s", out)
	}
	if !strings.Contains(out, "sext i32 %p0 to i64") || !strings.Contains(out, "trunc i64 %r to i32") {
		t.Errorf("export thunk does not adapt the Hardware widths:\n%s", out)
	}
	assertSEHBoundary(t, out, "brava_twice", "i32 %p0")
}

// assertSEHBoundary: a foreign entry calls its body inside an SEH scope
// whose filter is the runtime's fault filter, so no foreign handler older
// than the entry unwinds through Brava frames (R-16-TRAP-6, finding #2147).
func assertSEHBoundary(t *testing.T, out, sym, args string) {
	t.Helper()
	for _, want := range []string{
		"personality ptr @__C_specific_handler {",
		"%body = load volatile ptr, ptr @" + sym + ".entry, align 8",
		"invoke ", "%body(" + args + ")\n          to label %ok unwind label %dispatch",
		"@" + sym + ".entry = private constant ptr @" + sym + ".body",
		"%cs = catchswitch within none [label %filter] unwind to caller",
		"%cp = catchpad within %cs [ptr @brava_rt_fault_filter.nr]",
		"declare i32 @__C_specific_handler(...)",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("foreign entry %s: missing %q:\n%s", sym, want, out)
		}
	}
}

// Finding #438 / #600: a push callback's trampoline is a C-callable
// function that takes the callback object as its `nest` parameter and
// hands its arguments to the runtime's thread-safe bridge (R-16-CB-13);
// a construction builds the value's object and thunk; a foreign binding
// is marked for the driver's import library.
func TestLowerCallbackTrampoline(t *testing.T) {
	out := compileSource(t, `
gateway FlsGw is
    use Hardware

    callback on_free(data: Hardware.Pointer) overflow drop

    function fls_alloc(cb: on_free) return Hardware.Uint32
        is external "kernel32.dll" "FlsAlloc"

    function slot() return Boolean require none ensure none is
        frees: on_free = on_free()
        return fls_alloc(frees) <> 0
    end slot
end FlsGw

function func_f() is
end func_f
`)
	for _, want := range []string{
		"define void @brava_cb_FlsGw_on_free(ptr nest %ctx, i64 %p0)",
		"call void @brava_rt_cb_put.nr(ptr %ctx, ptr %args)", // (C4 by the runtime record)
		"i64 0, i64 1, i64 0, i64 1, ptr @brava_cb_FlsGw_on_free)",
		"; brava-import kernel32.dll FlsAlloc",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q:\n%s", want, out)
		}
	}
	assertSEHBoundary(t, out, "brava_cb_FlsGw_on_free", "ptr nest %ctx, i64 %p0")
}

// R-16-CB-18 (#2700): a callback value is an entry of the image's table of
// callback entry points, not a thunk built in a page of the heap: the
// lowering reads a value's object from the table by the runtime
// (brava_rt_cb_obj), and no code reads a word of the value's own address.
func TestLowerCallbackObjectFromTable(t *testing.T) {
	l := &lowerer{b: ir.NewBuilder(ir.NewModule("t")), declaredExterns: map[string]bool{}, rtFacts: testRuntimeFacts}
	l.b.NewFunction("void @f(ptr %cb)", "@f")
	l.b.StartBlock("entry")
	r := l.callbackObjOf(value{reg: "%cb", ty: "ptr"})
	if r == "" {
		t.Fatal("callbackObjOf returned no register")
	}
	out := l.b.Mod.String()
	if !regexp.MustCompile(`call ptr @brava_rt_cb_obj(\.nr)?\(ptr %cb\)`).MatchString(out) {
		t.Errorf("the object is not read through brava_rt_cb_obj:\n%s", out)
	}
	if regexp.MustCompile(`getelementptr[^\n]* i8, ptr %\w+, i64 24\n`).MatchString(out) {
		t.Errorf("a callback value's address is still read at the thunk's object offset:\n%s", out)
	}
}
