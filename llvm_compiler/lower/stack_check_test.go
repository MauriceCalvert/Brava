package lower

import (
	"strings"
	"testing"

	"bravac/lower/ir"
)

// stripStackCheck drops the R-15-CAT-8 overflow block (its panic call)
// from a function body, for tests that assert a body makes no call.
func stripStackCheck(body string) string {
	if i := strings.Index(body, ".stk.ovf:"); i >= 0 {
		return body[:i]
	}
	return body
}

// TestStackCheckPrologue: every Brava function opens with the stack
// check (R-15-CAT-8): its static allocas ahead of one compare against
// the stack base (read plain, fact S1) plus the reserve, the overflow
// branch raising StackExhausted, and numbered registers still in
// definition order.
func TestStackCheckPrologue(t *testing.T) {
	out := compileStdlibSource(t, `
type Num is -(2 ** 63) .. 2 ** 63 - 1
function func_f(x: Integer) return Integer is
    mutable value_y: Num = x
    value_y = value_y + 1
    return value_y
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	for _, want := range []string{
		".stk.entry:",
		"%.stk.base = load i64, ptr addrspace(256) inttoptr (i64 5240", // (plain: S1)
		"icmp ult i64 %.stk.spi, %.stk.lim",
		"br i1 %.stk.low, label %.stk.ovf, label %entry",
		"call i1 @brava_rt_panic(ptr getelementptr inbounds (i8, ptr @.strh.",
	} {
		if !strings.Contains(body, want) {
			t.Errorf("missing %q:\n%s", want, body)
		}
	}
	lines := strings.Split(body, "\n")
	if len(lines) < 2 || lines[1] != ".stk.entry:" {
		t.Errorf("stack check is not the first block:\n%s", body)
	}
	if i := strings.Index(body, "\nentry:"); i < 0 || strings.Contains(stripStackCheck(body[i:]), "alloca") {
		t.Errorf("an entry alloca was left after the check:\n%s", body)
	}
}

func TestLlvmSize(t *testing.T) {
	types := map[string]string{"%P": "{ i64, [4 x i8], ptr }"}
	for ty, want := range map[string]int64{
		"i64": 8, "[256 x i8]": 256, "[3 x i64]": 24, "%P": 24, "{ i1, i128 }": 24,
	} {
		if got := llvmSize(ty, types, 0); got != want {
			t.Errorf("llvmSize(%q) = %d, want %d", ty, got, want)
		}
	}
}

// defineBody is the text of the function whose definition names sym
// (`@name(`), or "".
func defineBody(ir, sym string) string {
	for _, chunk := range strings.Split(ir, "\n}\n") {
		i := strings.Index(chunk, "\ndefine ")
		if i < 0 {
			if !strings.HasPrefix(chunk, "define ") {
				continue
			}
			i = -1
		}
		def := chunk[i+1:]
		head, _, _ := strings.Cut(def, "\n")
		if strings.Contains(head, " "+sym+"(") {
			return def
		}
	}
	return ""
}

// TestStackCheckLeafTwin: a leaf that may raise (finding #2335) gets a twin
// with no prologue check, `.leaf`, under the status ABI; its caller calls
// the twin and its own check reserves the twin's frame; the module names
// the twin's frame limit for the link (checkFrames), and the function table
// lists the twin under the function's name, so a chain through its frame
// names it (R-15-INFO-1). A recursive function
// checks its own stack still.
func TestStackCheckLeafTwin(t *testing.T) {
	out := compileStdlibSource(t, `
type Small is 0..255
function add(a: Small, b: Small) return Small require none ensure none is
    return a + b
end add
function dive(n: Small) return Small require none ensure none is
    if n == 0
        return 0
    end if
    return dive(n - 1)
end dive
function func_f(x: Small) return Small require none ensure none is
    total: Small = 0
    for i in 1..200
        total = add(x, 50)
    end for
    return dive(total)
end func_f
`)
	twin := defineBody(out, "@brava_add.leaf")
	if twin == "" {
		t.Fatalf("no twin @brava_add.leaf:\n%s", out)
	}
	if !strings.HasPrefix(twin, "define internal ") || !strings.Contains(twin, "%p6.st") {
		t.Errorf("the twin is not an internal status function:\n%s", twin)
	}
	if strings.Contains(twin, "%.stk.") || strings.Contains(twin, "@brava_rt_panic(ptr getelementptr inbounds (i8, ptr @.strh.") {
		t.Errorf("the twin keeps a stack check:\n%s", twin)
	}
	caller := defineBody(out, "@brava_func_f")
	if !strings.Contains(caller, "@brava_add.leaf(") {
		t.Errorf("the caller does not call the twin:\n%s", caller)
	}
	if strings.Contains(caller, "@brava_add(") {
		t.Errorf("the caller still calls the checked body:\n%s", caller)
	}
	reserve := ""
	for _, ln := range strings.Split(caller, "\n") {
		if r, ok := strings.CutPrefix(strings.TrimSpace(ln), "%.stk.lim = add i64 %.stk.base, "); ok {
			reserve = r
		}
	}
	if reserve == "" || reserve == "65536" {
		t.Errorf("the caller's check reserves %q, not the twin's need beyond 65536:\n%s", reserve, caller)
	}
	if !strings.Contains(out, FrameLimitPrefix+"brava_add.leaf ") {
		t.Errorf("no frame limit mark for the twin")
	}
	if strings.Contains(out, "@brava_ft.0 = ") && !strings.Contains(out, "{ ptr @brava_add.leaf, ptr ") {
		t.Errorf("the twin that may raise is not in the function table (R-15-INFO-1)")
	}
	if defineBody(out, "@brava_dive.leaf") != "" || defineBody(out, "@brava_dive.nr") != "" {
		t.Errorf("a recursive function got a twin")
	}
	if !strings.Contains(defineBody(out, "@brava_dive"), "%.stk.lim") {
		t.Errorf("the recursive function lost its own check")
	}
}

// TestRetargetRaiseHead: a listed twin's raise sites that pass the copied
// function as the raiser name the twin instead (its table entry carries the
// function's name, so the chain names it once); any other use of the
// symbol, a function value, keeps the checked function.
func TestRetargetRaiseHead(t *testing.T) {
	tw := &ir.Function{Sig: ir.Signature{Name: "@brava_f.leaf"}, Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{
		"  call void @brava_rt_panic_site(ptr @.str.1, i64 7, ptr @brava_f)",
		"  call void @brava_rt_panic_head(ptr @brava_f)",
		"  call void @brava_rt_panic_head(ptr @brava_fx)",
		"  store ptr @brava_f, ptr %slot",
	}}}}
	p6RetargetRaiseHead(tw, "@brava_f")
	want := []string{
		"  call void @brava_rt_panic_site(ptr @.str.1, i64 7, ptr @brava_f.leaf)",
		"  call void @brava_rt_panic_head(ptr @brava_f.leaf)",
		"  call void @brava_rt_panic_head(ptr @brava_fx)",
		"  store ptr @brava_f, ptr %slot",
	}
	for i, w := range want {
		if got := tw.Blocks[0].Lines[i]; got != w {
			t.Errorf("line %d: %q, want %q", i, got, w)
		}
	}
}
