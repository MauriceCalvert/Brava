package lower

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

func compileSource(t *testing.T, src string) string {
	return compileSourceOpts(t, src, false)
}

// compileStdlibSource checks src as a standard-library unit (isStdlib),
// which may bind the compiler-provided brava.* primitives (R-16-INTR-PURE-2,
// finding #752).
func compileStdlibSource(t *testing.T, src string) string {
	return compileSourceOpts(t, src, true)
}

func compileSourceOpts(t *testing.T, src string, isStdlib bool) string {
	t.Helper()
	return compileSourceChecked(t, src, nil, isStdlib)
}

// compileSourceFiltered is compileSource for tests that exercise lowering
// branches whose Brava trigger is an F.b-removed keyword (spawn, ...).
// Diagnostics matching any code in `allow` are dropped before the error
// gate so the parser's recovery path can still feed the lower pass.
func compileSourceFiltered(t *testing.T, src string, allow []string) string {
	t.Helper()
	return compileSourceChecked(t, src, allow, false)
}

// compileRuntimeSource checks src as a compiler-private unit
// (CheckResult.RuntimeUnit, the language runtime): its `@Byte` is the raw
// address the brava.* memory intrinsics take (finding #1005).
func compileRuntimeSource(t *testing.T, src string) string {
	t.Helper()
	return compileSourceCheckedIn(t, src, runtimeOnlyIntrinsic, false, true)
}

func compileSourceChecked(t *testing.T, src string, allow []string, isStdlib bool) string {
	t.Helper()
	return compileSourceCheckedIn(t, src, allow, isStdlib, false)
}

func compileSourceCheckedIn(t *testing.T, src string, allow []string, isStdlib, runtimeUnit bool) string {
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
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	cr.RuntimeUnit = runtimeUnit
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	rdiags = filter(rdiags)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	cdiags := filter(check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, isStdlib))
	if diag.HasErrors(cdiags) {
		t.Fatalf("check errors:\n%s", diag.Report(cdiags, []byte(src)))
	}
	// a refusal (every function goes through the OIR) is a test failure,
	// not a crash of the test binary
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("lowering panicked: %v", r)
		}
	}()
	return Lower(parse.ProgramUnitPackage(f, "", "t"), cr)
}

// compileSourceOIR is compileSource (every function goes through the OIR).
func compileSourceOIR(t *testing.T, src string) string {
	t.Helper()
	return compileSource(t, src)
}

func TestLowerArithmetic(t *testing.T) {
	out := compileSource(t, `function add(x: Integer, y: Integer) return Integer require x >= -1000 and x <= 1000 and y >= -1000 and y <= 1000 is

    return x + y
end add
`)
	// Integer maps to Integral — arithmetic uses overflow intrinsics.
	if !strings.Contains(out, "@llvm.sadd.with.overflow.i64") {
		t.Errorf("missing overflow-checked add in:\n%s", out)
	}
	if !strings.Contains(out, "extractvalue") {
		t.Errorf("missing extractvalue in:\n%s", out)
	}
	if !strings.Contains(out, "ret i128") {
		t.Errorf("missing ret i128 (a 128-bit Integral result, #660) in:\n%s", out)
	}
}

// TestLowerHardwareWrapOps verifies brief-23 stage-7's wrap_add /
// wrap_sub / wrap_mul lowering: plain LLVM add / sub / mul without
// nsw/nuw flags and without the overflow-intrinsic + extractvalue +
// panic prologue that Integer arithmetic uses. The runtime should
// silently wrap on overflow.
func TestLowerHardwareWrapOps(t *testing.T) {
	// Hardware is gateway-only (R-12-PRELUDE-5, finding #497): the wrap
	// ops run in a gateway's bodied function.
	out := compileSource(t, `gateway Wrap is
    use Hardware

    function func_w(a: Uint64, b: Uint64) return Uint64
        require none ensure none
    is
        value_s: Uint64 = Hardware.wrap_add(a, b)
        value_d: Uint64 = Hardware.wrap_sub(value_s, b)
        value_p: Uint64 = Hardware.wrap_mul(value_d, b)
        return value_p
    end func_w
end Wrap
`)
	for _, op := range []string{"add i64", "sub i64", "mul i64"} {
		if !strings.Contains(out, op) {
			t.Errorf("missing %q in:\n%s", op, out)
		}
	}
	// Wrap ops must NOT emit the overflow-intrinsic prologue.
	for _, bad := range []string{
		"@llvm.sadd.with.overflow",
		"@llvm.ssub.with.overflow",
		"@llvm.smul.with.overflow",
	} {
		if strings.Contains(out, bad) {
			t.Errorf("wrap op should not emit %q:\n%s", bad, out)
		}
	}
}

func TestLowerIfStatement(t *testing.T) {
	out := compileSource(t, `function func_f(x: Integer) return Integer is

    if x > 0
        return 1
    end if
    return 0
end func_f
`)
	if !strings.Contains(out, "icmp") {
		t.Errorf("missing compare:\n%s", out)
	}
	if !strings.Contains(out, "br i1") {
		t.Errorf("missing conditional branch:\n%s", out)
	}
}

func TestLowerWhileLoop(t *testing.T) {
	out := compileSource(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
function func_f() is
    value_i: Num = 0

    while value_i < 10
        value_i = value_i + 1
    end while
end func_f
`)
	if !strings.Contains(out, "br label") {
		t.Errorf("missing unconditional branch:\n%s", out)
	}
}

func TestLowerStringLiteral(t *testing.T) {
	out := compileSource(t, `use Io
function greet() is

    Io.print_line("hello")
end greet
`)
	if !strings.Contains(out, `@.str.0 = private constant`) {
		t.Errorf("missing string global:\n%s", out)
	}
	// A literal is a static String (finding #592): a header global,
	// never a run-time string_new.
	if !strings.Contains(out, "@.strh.0 = private constant <{ i64") ||
		strings.Contains(out, "call ptr @brava_rt_string_new") {
		t.Errorf("literal is not a static String:\n%s", out)
	}
	if !strings.Contains(out, "call i1 @brava_rt_print_line") {
		t.Errorf("missing print_line call:\n%s", out)
	}
}

func TestLowerStringEscape(t *testing.T) {
	out := compileSource(t, `use Io
function func_f() is

    Io.print_line("say ""hi""")
end func_f
`)
	// Doubled-quote escape must collapse to a single quote in the
	// bytes we emit (the `""` escape becomes `\22` since `"` is
	// outside the printable-safe set).
	if !strings.Contains(out, `\22`) {
		t.Errorf("doubled quote not escaped properly:\n%s", out)
	}
}

func TestLowerConcat(t *testing.T) {
	out := compileSource(t, `function join() return String is

    return "a" & "b"
end join
`)
	if !strings.Contains(out, "call ptr @brava_rt_seq_concat") {
		t.Errorf("missing concat call:\n%s", out)
	}
}

func TestLowerFloatArithmetic(t *testing.T) {
	out := compileSource(t, `type Measure is digits 15 -1.0e300..1.0e300

function func_f(a: Measure, b: Measure) return Measure is

    return a * b + 1.0
end func_f
`)
	if !strings.Contains(out, "fmul double") {
		t.Errorf("missing fmul:\n%s", out)
	}
	if !strings.Contains(out, "fadd double") {
		t.Errorf("missing fadd:\n%s", out)
	}
}

func TestLowerBooleanAndCompare(t *testing.T) {
	out := compileSource(t, `function check(x: Integer, y: Integer) return Boolean require x >= -1000 and x <= 1000 and y >= -1000 and y <= 1000 is

    return x == y and x > 0
end check
`)
	if !strings.Contains(out, "icmp eq i64") {
		t.Errorf("missing icmp eq:\n%s", out)
	}
	if !strings.Contains(out, "icmp sgt i64") {
		t.Errorf("missing icmp sgt:\n%s", out)
	}
	if !strings.Contains(out, "phi i1") {
		t.Errorf("missing phi i1:\n%s", out)
	}
}

func TestLowerModuleHeader(t *testing.T) {
	out := compileSource(t, `function func_x() is

end func_x
`)
	if !strings.Contains(out, "target triple") {
		t.Errorf("missing target triple")
	}
}

func TestLowerOnDemandExtern(t *testing.T) {
	out := compileSource(t, `use Io
function func_x() is

    Io.print_line("hi")
end func_x
`)
	if !strings.Contains(out, "declare i1 @brava_rt_print_line") {
		t.Errorf("missing on-demand extern for print_line:\n%s", out)
	}
}

func TestLowerCorpus(t *testing.T) {
	// 05r §5.3: parked. Same as TestParseCorpus — looks for `lib/`
	// next to `examples/`; standard library now at `standard_source/`.
	t.Skip("05r: corpus walker looks for lib/ which was renamed to standard_source/ post-05o")
	// Every corpus file must lower to syntactically plausible IR
	// without panicking. We do not (yet) invoke opt/llc; the test
	// just verifies the lowering pass produces a non-empty module.
	root := corpusRoot(t)
	for _, sub := range []string{"examples", "lib"} {
		dir := filepath.Join(root, sub)
		ents, err := os.ReadDir(dir)
		if err != nil {
			t.Fatalf("read %s: %v", dir, err)
		}
		for _, e := range ents {
			if e.IsDir() || filepath.Ext(e.Name()) != ".brava" {
				continue
			}
			path := filepath.Join(dir, e.Name())
			t.Run(filepath.Join(sub, e.Name()), func(t *testing.T) {
				src, err := os.ReadFile(path)
				if err != nil {
					t.Fatalf("read: %v", err)
				}
				if bytes.Contains(src, []byte("-- NOCHECK")) {
					t.Skip("NOCHECK directive")
				}
				f, pdiags := parse.Parse(src, path)
				if diag.HasErrors(pdiags) {
					t.Fatalf("parse errors")
				}
				cr := check.NewCheckResult()
				pkg, rdiags := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
				if diag.HasErrors(rdiags) {
					t.Fatalf("resolve errors")
				}
				if cdiags := check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr); diag.HasErrors(cdiags) {
					t.Fatalf("check errors")
				}
				stem := strings.TrimSuffix(e.Name(), filepath.Ext(e.Name()))
				out := Lower(parse.ProgramUnitPackage(f, dir, stem), cr)
				if !strings.Contains(out, "target triple") {
					t.Errorf("lowered output missing header")
				}
			})
		}
	}
}

func corpusRoot(t *testing.T) string {
	t.Helper()
	dir, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	for i := 0; i < 6; i++ {
		ex := filepath.Join(dir, "examples")
		lb := filepath.Join(dir, "lib")
		if isDir(ex) && isDir(lb) {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			break
		}
		dir = parent
	}
	t.Fatalf("could not locate examples/ and lib/ from %s", dir)
	return ""
}

func isDir(p string) bool {
	st, err := os.Stat(p)
	return err == nil && st.IsDir()
}

func TestLowerMutableAccumulator(t *testing.T) {
	out := compileSource(t, `type Num is -(2 ** 63) .. 2 ** 63 - 1
function sum_to(n: Integer) return Integer is
    acc: Num = 0

    for i in 0..n
        acc = acc + i
    end for
    return acc
end sum_to
`)
	if !strings.Contains(out, "alloca i64") {
		t.Errorf("missing alloca:\n%s", out)
	}
	if !strings.Contains(out, "store i64") {
		t.Errorf("missing store:\n%s", out)
	}
	if !strings.Contains(out, "load i64") {
		t.Errorf("missing load:\n%s", out)
	}
}

func TestIntrinsicPtrAdd(t *testing.T) {
	out := compileRuntimeSource(t, `use Memory

function ptr_add(base: @Byte, n: Integer) return @Byte is intrinsic "brava.ptr_add"

function func_f(p: @Byte) return @Byte is

    return ptr_add(p, 8)
end func_f
`)
	// lowered without the runtime option (Options.Runtime): no R1, so a
	// plain address (docs/spec/design/llvm_facts_design.md 3.4); the runtime build's own
	// raw addresses are inbounds
	if !strings.Contains(out, "getelementptr i8, ptr") || strings.Contains(out, "getelementptr inbounds i8, ptr %") {
		t.Errorf("missing plain gep:\n%s", out)
	}
}

func TestIntrinsicLoadPtr(t *testing.T) {
	out := compileRuntimeSource(t, `use Memory

function load_ptr(p: @Byte) return @Byte is intrinsic "brava.load_ptr"

function func_f(p: @Byte) return @Byte is

    return load_ptr(p)
end func_f
`)
	if !strings.Contains(out, "load ptr, ptr") {
		t.Errorf("missing load ptr:\n%s", out)
	}
}

// Brief 47: Bits package intrinsics. Each test declares one of the
// six Bits operations as an intrinsic and verifies the call lowers
// to a single LLVM opcode (no `call` to a stub). Mirrors what the
// real standard_source/Bits/bits.brava produces after the brief-47
// promotion; declaring locally keeps the test independent of the
// stdlib loader.

func TestLowerBitAnd(t *testing.T) {
	out := compileStdlibSource(t, `
function bit_and(a: Byte, b: Byte) return Byte
    require none ensure none is intrinsic "brava.bit_and"

function func_f(a: Byte, b: Byte) return Byte is

    return bit_and(a, b)
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	if !strings.Contains(body, "and i8") {
		t.Errorf("missing `and i8`:\n%s", body)
	}
	if strings.Contains(stripStackCheck(body), "call") {
		t.Errorf("intrinsic emitted a call in function body:\n%s", body)
	}
}

func TestLowerBitOr(t *testing.T) {
	out := compileStdlibSource(t, `
function bit_or(a: Byte, b: Byte) return Byte
    require none ensure none is intrinsic "brava.bit_or"

function func_f(a: Byte, b: Byte) return Byte is

    return bit_or(a, b)
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	if !strings.Contains(body, "or i8") {
		t.Errorf("missing `or i8`:\n%s", body)
	}
	if strings.Contains(stripStackCheck(body), "call") {
		t.Errorf("intrinsic emitted a call in function body:\n%s", body)
	}
}

func TestLowerBitXor(t *testing.T) {
	out := compileStdlibSource(t, `
function bit_xor(a: Byte, b: Byte) return Byte
    require none ensure none is intrinsic "brava.bit_xor"

function func_f(a: Byte, b: Byte) return Byte is

    return bit_xor(a, b)
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	if !strings.Contains(body, "xor i8") {
		t.Errorf("missing `xor i8`:\n%s", body)
	}
	if strings.Contains(stripStackCheck(body), "call") {
		t.Errorf("intrinsic emitted a call in function body:\n%s", body)
	}
}

func TestLowerBitNot(t *testing.T) {
	out := compileStdlibSource(t, `
function bit_not(a: Byte) return Byte
    require none ensure none is intrinsic "brava.bit_not"

function func_f(a: Byte) return Byte is

    return bit_not(a)
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	if !strings.Contains(body, "xor i8") || !strings.Contains(body, ", -1") {
		t.Errorf("missing `xor i8 %%a, -1` shape:\n%s", body)
	}
	if strings.Contains(stripStackCheck(body), "call") {
		t.Errorf("intrinsic emitted a call in function body:\n%s", body)
	}
}

func TestLowerShiftLeft(t *testing.T) {
	out := compileStdlibSource(t, `
function shift_left(a: Byte, n: Byte) return Byte
    require none ensure none is intrinsic "brava.shift_left"

function func_f(a: Byte, n: Byte) return Byte is

    return shift_left(a, n)
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	if !strings.Contains(body, "shl i8") {
		t.Errorf("missing `shl i8`:\n%s", body)
	}
	// #227: finding #222 (panic-harden) now guards the shift with a
	// bounds-check — an over-wide shift amount (>= bit width) panics per
	// §9 / §15.6 (StepZero-class "shift amount must be < bit-width").
	// The shift itself still lowers to a native `shl i8`; the only `call`s
	// in the body are the guard's panic machinery, so this golden expects
	// the guard rather than asserting no call is emitted.
	if !strings.Contains(body, "icmp uge") || !strings.Contains(body, "call i1 @brava_rt_panic") {
		t.Errorf("missing over-wide-shift bounds-check panic guard:\n%s", body)
	}
}

func TestLowerShiftRight(t *testing.T) {
	out := compileStdlibSource(t, `
function shift_right(a: Byte, n: Byte) return Byte
    require none ensure none is intrinsic "brava.shift_right"

function func_f(a: Byte, n: Byte) return Byte is

    return shift_right(a, n)
end func_f
`)
	body := extractFunctionBody(out, "@brava_f")
	if !strings.Contains(body, "lshr i8") {
		t.Errorf("missing `lshr i8`:\n%s", body)
	}
	// #227: as in TestLowerShiftLeft, the #222 panic-harden guards the
	// shift with an over-wide-amount bounds-check that panics. The shift
	// stays a native `lshr i8`; the body's only `call`s are the guard's
	// panic machinery. Expect the guard rather than assert no call.
	if !strings.Contains(body, "icmp uge") || !strings.Contains(body, "call i1 @brava_rt_panic") {
		t.Errorf("missing over-wide-shift bounds-check panic guard:\n%s", body)
	}
}

func TestGatewayExtern(t *testing.T) {
	out := compileSource(t, `gateway Kernel32 is
    use Hardware
    function get_current_process() return Hardware.Pointer
        is external "kernel32.dll" "GetCurrentProcess"

    function func_f() return Hardware.Pointer is

        return get_current_process()
    end func_f
end Kernel32
`)
	if !strings.Contains(out, " @GetCurrentProcess()") {
		t.Errorf("missing GetCurrentProcess extern:\n%s", out)
	}
	if !strings.Contains(out, "= call i64 @GetCurrentProcess()") {
		t.Errorf("missing GetCurrentProcess call:\n%s", out)
	}
}

// ioTestLoader serves the standard Io package (standard_source/Io/io.brava)
// to test programs, which reach console output through `use Io` and
// `Io.print_line` exactly as user code does.
func ioTestLoader(t *testing.T) check.PackageLoader {
	t.Helper()
	src, err := os.ReadFile(filepath.Join("..", "..", "standard_source", "Io", "io.brava"))
	if err != nil {
		t.Fatalf("read io.brava: %v", err)
	}
	f, pdiags := parse.Parse(src, "io.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse io.brava: %s", diag.Report(pdiags, src))
	}
	cr := check.NewCheckResult()
	pkg := parse.ProgramUnitPackage(f, "", "Io")
	scope, rdiags := check.Resolve(pkg, check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve io.brava: %s", diag.Report(rdiags, src))
	}
	gateway := scope.Lookup("Io")
	return &stdlibLoaderStub{syms: cr.Scopes[gateway.Decl].Symbols}
}

// stdlibLoaderStub is a minimal PackageLoader for tests: every
// LoadPackage call returns the same pre-built symbol map. Brief 45
// extern-pack tests inject the published symbols of a synthesised
// stdlib package this way.
type stdlibLoaderStub struct {
	syms map[string][]*check.Symbol
}

func (l *stdlibLoaderStub) LoadPackage(path []string) (map[string][]*check.Symbol, error) {
	return l.syms, nil
}

// buildExternFixture parses, merges, resolves, and checks a synthetic
// stdlib package source. Returns the *parse.Package + CheckResult
// (the inputs ExternPkg threads to LowerWithExterns) plus the
// package's published top-level symbols (what a PackageLoader would
// return to the user-side resolver).
func buildExternFixture(t *testing.T, name, src string) (*parse.Package, *check.CheckResult, map[string][]*check.Symbol) {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), name+".brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("stdlib %s parse: %s", name, diag.Report(pdiags, []byte(src)))
	}
	pkg, err := parse.MergePackage([]*parse.File{f}, name, name)
	if err != nil {
		t.Fatalf("stdlib %s merge: %v", name, err)
	}
	cr := check.NewCheckResult()
	pkgScope, rdiags := check.Resolve(pkg, check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("stdlib %s resolve: %v", name, rdiags)
	}
	if cdiags := check.CheckWithOptions(pkg, pkgScope, cr, true); diag.HasErrors(cdiags) {
		t.Fatalf("stdlib %s check: %v", name, cdiags)
	}
	return pkg, cr, externPublicSymbols(pkgScope, cr)
}

// externPublicSymbols mirrors cmd/bravac/main.go's extractPublicSymbols
// helper so lower's tests can build a loader stub without crossing the
// cmd/main / pkg-lower boundary. The user-side resolver consumes the
// returned map exactly like the production driverLoader does.
func externPublicSymbols(pkgScope *check.Scope, cr *check.CheckResult) map[string][]*check.Symbol {
	out := make(map[string][]*check.Symbol)
	if pkgScope == nil {
		return out
	}
	var pkgSym *check.Symbol
	for _, syms := range pkgScope.Symbols {
		for _, s := range syms {
			if s == nil {
				continue
			}
			if s.Kind == check.SymPackage {
				if pkgSym != nil {
					pkgSym = nil
					break
				}
				pkgSym = s
			}
		}
	}
	if pkgSym != nil && pkgSym.Decl != nil && cr != nil {
		if inner := cr.Scopes[pkgSym.Decl]; inner != nil {
			for name, syms := range inner.Symbols {
				for _, s := range syms {
					if s != nil {
						out[name] = append(out[name], s)
					}
				}
			}
			return out
		}
	}
	for name, syms := range pkgScope.Symbols {
		for _, s := range syms {
			if s != nil {
				out[name] = append(out[name], s)
			}
		}
	}
	return out
}

// compileUserWithExterns parses, resolves (with the supplied loader),
// checks, and lowers a user source against a set of extern packages.
// Returns the produced IR text.
func compileUserWithExterns(t *testing.T, userSrc string, loader check.PackageLoader, externs []ExternPkg) string {
	t.Helper()
	f, pdiags := parse.Parse([]byte(userSrc), "user.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("user parse: %s", diag.Report(pdiags, []byte(userSrc)))
	}
	userPkg := parse.ProgramUnitPackage(f, "", "user")
	cr := check.NewCheckResult()
	pkgScope, rdiags := check.ResolveWithLoader(userPkg, check.BuildUniverse(), cr, loader)
	if diag.HasErrors(rdiags) {
		t.Fatalf("user resolve: %v", rdiags)
	}
	if cdiags := check.Check(userPkg, pkgScope, cr); diag.HasErrors(cdiags) {
		t.Fatalf("user check: %v", cdiags)
	}
	return LowerWithExterns(userPkg, cr, externs)
}

// TestLowerWithExterns_SkipsPrivate verifies that Private and Internal
// stdlib functions are NOT exposed as user-side externs. The stdlib's
// own obj contains the private body for in-stdlib use, but importers
// must not see it: a `declare @brava_Foo_helper(...)` in the user
// module would surface the symbol at link time and break the
// visibility guarantee.
func TestLowerWithExterns_SkipsPrivate(t *testing.T) {
	fooSrc := `package Foo is
public
function pub_func(x: Real64) return Real64 require none ensure none is
    return x
end pub_func
private
function priv_func(x: Real64) return Real64 require none ensure none is
    return x
end priv_func
end Foo
`
	fooPkg, fooCR, fooSyms := buildExternFixture(t, "Foo", fooSrc)
	userSrc := `use Foo

type Measure is digits 15 -1.0e300..1.0e300

function main() require none ensure none is
    value_x: Measure = 1.0
    _ = value_x
end main
`
	out := compileUserWithExterns(t, userSrc, &stdlibLoaderStub{syms: fooSyms},
		[]ExternPkg{{Pkg: fooPkg, CR: fooCR}})
	if !strings.Contains(out, "@brava_Foo_pub_func") {
		t.Errorf("public extern declare missing:\n%s", out)
	}
	if strings.Contains(out, "@brava_Foo_priv_func") {
		t.Errorf("private extern leaked into user IR:\n%s", out)
	}
}

// TestLowerWithExterns_SkipsIntrinsics verifies that `is intrinsic`
// stdlib functions are NOT declared in the user module. The stdlib's
// own lower.Lower never emits a body for an intrinsic; declaring it
// in the user module would produce an unresolved external at link
// time, since no obj defines it.
func TestLowerWithExterns_SkipsIntrinsics(t *testing.T) {
	fooSrc := `package Foo is
public
function fast_sqrt(x: Real64) return Real64
    require none ensure none is intrinsic "brava.math_sqrt"
function plain(x: Real64) return Real64 require none ensure none is
    return x
end plain
end Foo
`
	fooPkg, fooCR, fooSyms := buildExternFixture(t, "Foo", fooSrc)
	userSrc := `use Foo

type Measure is digits 15 -1.0e300..1.0e300

function main() require none ensure none is
    value_x: Measure = 1.0
    _ = value_x
end main
`
	out := compileUserWithExterns(t, userSrc, &stdlibLoaderStub{syms: fooSyms},
		[]ExternPkg{{Pkg: fooPkg, CR: fooCR}})
	if !strings.Contains(out, "@brava_Foo_plain") {
		t.Errorf("non-intrinsic public extern missing:\n%s", out)
	}
	if strings.Contains(out, "declare double @brava_Foo_fast_sqrt") {
		t.Errorf("intrinsic extern leaked into user IR:\n%s", out)
	}
}

// TestLowerWithExterns_NilExternsByteEquivalent verifies the gate
// invariant from brief 45 stage 2: LowerWithExterns(pkg, cr, nil)
// must produce the same IR as Lower(pkg, cr). Any divergence means
// the extern-pack path leaked state into the no-extern flow.
func TestLowerWithExterns_NilExternsByteEquivalent(t *testing.T) {
	src := `type Num is -(2 ** 63) .. 2 ** 63 - 1
function add(x: Integer, y: Integer) return Integer require none ensure none is
    return x + y
end add

function main() require none ensure none is
    value_z: Num = add(2, 3)
    _ = value_z
end main
`
	f, pdiags := parse.Parse([]byte(src), "byteeq.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %s", diag.Report(pdiags, []byte(src)))
	}
	pkg := parse.ProgramUnitPackage(f, "", "byteeq")
	cr := check.NewCheckResult()
	pkgScope, rdiags := check.Resolve(pkg, check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	if cdiags := check.Check(pkg, pkgScope, cr); diag.HasErrors(cdiags) {
		t.Fatalf("check: %v", cdiags)
	}
	via := Lower(pkg, cr)
	direct := LowerWithExterns(pkg, cr, nil)
	if via != direct {
		t.Errorf("Lower vs LowerWithExterns(_, nil) diverged:\nLower:\n%s\nLowerWithExterns:\n%s",
			via, direct)
	}
}

// TestLowerStringOpsLengthLinkage verifies brief 56 / finding #48 §a
// sub-fix A: a stdlib FunctionDecl marked `is external "" "<sym>"` lands
// in the user-program IR as `declare <ret> @<sym>(...)` plus a direct
// call to `@<sym>` at the user-side call site. The brief's pre-state
// silently collapsed StringOps.length(s) to vZero because the brief 45
// body-less-non-external filter dropped the decl. Promoting length /
// byte_length to `is external "" "brava_rt_utf8_byte_length"` plus
// refining registerExternDecl to honour is-external decls routes the
// call through to the existing runtime symbol without modifying
// expr.go.
func TestLowerStringOpsLengthLinkage(t *testing.T) {
	fooSrc := `package Foo is
public
type Index is 0..2 ** 32
function len(s: String) return Index require none ensure none
    is external "" "brava_rt_utf8_byte_length"
end Foo
`
	fooPkg, fooCR, fooSyms := buildExternFixture(t, "Foo", fooSrc)
	userSrc := `use Foo

function main() require none ensure none is
    value_s: String = "hello"
    value_n: Foo.Index = Foo.len(value_s)
    _ = value_n
end main
`
	out := compileUserWithExterns(t, userSrc, &stdlibLoaderStub{syms: fooSyms},
		[]ExternPkg{{Pkg: fooPkg, CR: fooCR}})
	if !strings.Contains(out, "declare i64 @brava_rt_utf8_byte_length.nr(ptr)") {
		t.Errorf("missing extern declare against runtime symbol in user IR:\n%s", out)
	}
	if !strings.Contains(out, "call i64 @brava_rt_utf8_byte_length.nr(ptr") {
		t.Errorf("missing direct call to runtime symbol in user IR:\n%s", out)
	}
	// Negative: no panic-stub fallback path (the old failure mode that
	// emitted vZero or a field_get on null).
	if strings.Contains(out, "brava_rt_field_get(ptr null") {
		t.Errorf("user IR fell back to field_get on null:\n%s", out)
	}
}

// TestLowerStringOpsLengthLinkage_PreservesQualifiedMember verifies the
// MemberExpr-arm path: `Foo.len(s)` resolves through SymPackage receiver
// detection (expr.go:1148-1156) to the qualified key `Foo_len`, which
// registerExternDecl populated with the external-symbol funcEntry. The
// call site must NOT prepend a null receiver or fall through to the
// runtime-call map's bare `length` entry.
func TestLowerStringOpsLengthLinkage_PreservesQualifiedMember(t *testing.T) {
	fooSrc := `package Foo is
public
type Index is 0..2 ** 32
function len(s: String) return Index require none ensure none
    is external "" "brava_rt_utf8_byte_length"
end Foo
`
	fooPkg, fooCR, fooSyms := buildExternFixture(t, "Foo", fooSrc)
	userSrc := `use Foo

function main() require none ensure none is
    value_s: String = "ab"
    value_n: Foo.Index = Foo.len(value_s)
    _ = value_n
end main
`
	out := compileUserWithExterns(t, userSrc, &stdlibLoaderStub{syms: fooSyms},
		[]ExternPkg{{Pkg: fooPkg, CR: fooCR}})
	// The call must take ONE argument (the String ptr), not two
	// (Foo-as-package-ptr + the String). Match the open paren and the
	// single ptr argument to verify no receiver was prepended.
	if !strings.Contains(out, "call i64 @brava_rt_utf8_byte_length.nr(ptr %") {
		t.Errorf("expected single-arg call to runtime symbol:\n%s", out)
	}
	if strings.Contains(out, "call i64 @brava_rt_utf8_byte_length.nr(ptr null, ptr") {
		t.Errorf("call prepended a null receiver (package-as-value bug):\n%s", out)
	}
}

// TestLowerQualifiedNullaryVariant verifies that `Cmd.Quit` lowers to
// a tag-only allocation (variant index stored at offset 0) rather than
// the broken `brava_rt_field_get(ptr null, "Quit")` fallback that
// segfaulted at runtime. Brief 49 / finding #40 stage 4.
func TestLowerQualifiedNullaryVariant(t *testing.T) {
	out := compileSource(t, `type Cmd is (Run(n: Integer), Quit)
function main() require none ensure none is
    value_c: Cmd = Cmd.Quit
    _ = value_c
end main
`)
	body := extractFunctionBody(out, "@brava_main")
	// Quit is at source-order index 1 (Run is index 0).
	if !strings.Contains(body, "call ptr @brava_rt_acquire") {
		t.Errorf("missing brava_rt_acquire call for Cmd.Quit:\n%s", body)
	}
	if !strings.Contains(body, "store i8 1, ptr") {
		t.Errorf("missing tag store (i8 1) for Cmd.Quit:\n%s", body)
	}
	// Sanity: should NOT hit the broken field_get-on-null path.
	if strings.Contains(body, "field_get(ptr null") {
		t.Errorf("Cmd.Quit still lowers as field_get(ptr null, ...):\n%s", body)
	}
}

// TestLowerCaseUnionTag verifies that case dispatch on a union subject
// emits brava_rt_variant_tag + per-arm tag-compare instead of the
// value-compare fall-through that produced `icmp eq i64 42, 0` for
// every arm. Brief 49 / finding #40 stage 3.
func TestLowerCaseUnionTag(t *testing.T) {
	out := compileSource(t, `use Io
type Index is 0..999
type Score is 0..100
type Number is Index | Score
function main() require none ensure none is
    value_n: Number = Index(42)
    case value_n is
        when Index Io.print_line("idx")
        when Score Io.print_line("scr")
    end case
end main
`)
	body := extractFunctionBody(out, "@brava_main")
	// the tag is the value's byte 0, read inline (union_tag.go)
	if strings.Contains(body, "brava_rt_variant_tag") || !unionTagLoad.MatchString(body) {
		t.Errorf("missing the inline variant-tag load in case dispatch:\n%s", body)
	}
	if !strings.Contains(body, "icmp eq i64") {
		t.Errorf("missing tag compare in case dispatch:\n%s", body)
	}
	// Both arms must be tag-compares, not value-compares against zero
	// (the broken shape). Look for an `icmp eq i64 %<tagReg>, 0` for
	// the Index arm and `..., 1` for the Score arm.
	if !strings.Contains(body, ", 0\n") || !strings.Contains(body, ", 1\n") {
		t.Errorf("missing per-arm tag literals 0 and 1:\n%s", body)
	}
}

// unionTagLoad matches the inline read of a union's variant tag, its
// narrow tag at offset 0 (union_tag.go), compared against an arm's tag.
var unionTagLoad = regexp.MustCompile(`%\d+ = load i8, ptr %\d+(, align 1)?\s+%\d+ = zext i8 %\d+ to i64\s+%\d+ = icmp eq i64 %\d+, \d`)

// TestLowerCaseFloatPayload verifies that case dispatch on a union with
// float-payload variants compiles without emitting `icmp double` on the
// payload (which opt rejects in some shapes). Brief 49 / finding #40
// stage 3 (Gap C corollary fix).
func TestLowerCaseFloatPayload(t *testing.T) {
	out := compileSource(t, `use Io
type Money is delta 0.01 0.0..1e6
type Dist  is digits 6 0.0..1e6
type Amount is Money | Dist
function main() require none ensure none is
    value_a: Amount = Money(10.0)
    case value_a is
        when Money Io.print_line("money")
        when Dist  Io.print_line("dist")
    end case
end main
`)
	body := extractFunctionBody(out, "@brava_main")
	if strings.Contains(body, "icmp eq double") {
		t.Errorf("float-payload union case should not emit icmp eq double:\n%s", body)
	}
	if strings.Contains(body, "brava_rt_variant_tag") || !unionTagLoad.MatchString(body) {
		t.Errorf("missing the inline variant-tag load in float-payload case:\n%s", body)
	}
}

// TestLowerVariantConstructorTag verifies that a union-variant
// constructor call lowers to a tagged allocation: i8 store at offset 0
// holding the variant's source-order index, payload fields shifted to
// indices 1..N. Brief 49 / finding #40 stage 2.
func TestLowerVariantConstructorTag(t *testing.T) {
	out := compileSource(t, `type Pixel is 0..1024
type Command is
    (Move(x: Pixel, y: Pixel),
     Resize(width: Pixel, height: Pixel),
     Quit)

function main() require none ensure none is
    value_c: Command = Move(x = Pixel(1), y = Pixel(2))
    _ = value_c
end main
`)
	// Move is at source-order index 0, so we expect a
	// Command_Move_var allocation followed by `store i8 0, ptr ...`
	// for the tag and stores at GEP indices 1 and 2 for the two
	// payload fields. The type name is qualified with the parent
	// union so two unions can share a bare variant name without
	// LLVM-level redefinition (see R-05-BARE-2-pos_run regression).
	if !strings.Contains(out, "%Command_Move_var = type { i8, i16, i16 }") {
		t.Errorf("missing Command_Move_var type decl in IR:\n%s", out)
	}
	body := extractFunctionBody(out, "@brava_main")
	if !strings.Contains(body, "store i8 0, ptr") {
		t.Errorf("missing tag store (i8 0) in main:\n%s", body)
	}
	// GEP at index 1 (first payload field after the tag).
	if !strings.Contains(body, "getelementptr inbounds %Command_Move_var, ptr") {
		t.Errorf("missing Command_Move_var GEP in main:\n%s", body)
	}
	// Sanity: should NOT call brava_rt_obj_new (the old fallback path).
	if strings.Contains(body, "brava_rt_obj_new") {
		t.Errorf("Move constructor still falling through to brava_rt_obj_new:\n%s", body)
	}
}

// extractFunctionBody returns the IR between `define ... @name(` and
// the closing `}`, to allow checking only the function body without
// matching declare lines or other functions.
func extractFunctionBody(ir, name string) string {
	start := strings.Index(ir, "define ")
	for start >= 0 {
		end := strings.Index(ir[start:], "\n}\n")
		if end < 0 {
			end = len(ir) - start
		} else {
			end += 3
		}
		chunk := ir[start : start+end]
		if strings.Contains(chunk, name) {
			return chunk
		}
		next := strings.Index(ir[start+1:], "define ")
		if next < 0 {
			break
		}
		start = start + 1 + next
	}
	return ""
}
