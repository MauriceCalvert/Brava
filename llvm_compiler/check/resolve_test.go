package check

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

func parseAndResolve(t *testing.T, src string) (*parse.File, *CheckResult, []diag.Diagnostic) {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := NewCheckResult()
	_, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	return f, cr, rdiags
}

func TestBuildUniverse(t *testing.T) {
	u := BuildUniverse()
	for _, name := range []string{"Boolean", "Integer", "String", "TRUE", "FALSE", "count", "Equatable"} {
		if sym := u.Lookup(name); sym == nil {
			t.Errorf("universe missing %q", name)
		}
	}
}

func TestResolveTypeDecl(t *testing.T) {
	// Named bounded subtype form: `type X is L..H` (F.b post-removal of
	// the explicit `range` keyword).
	f, cr, diags := parseAndResolve(t, "type Cost is 0..999\n")
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	td := f.Decls[0].(*parse.TypeDecl)
	sym := cr.Symbols[td]
	if sym == nil || sym.Kind != SymType || sym.Name != "Cost" {
		t.Errorf("symbol: %+v", sym)
	}
}

func TestResolveDuplicate(t *testing.T) {
	src := `type X is 0..9
type X is 0..9
`
	_, _, diags := parseAndResolve(t, src)
	hit := false
	for _, d := range diags {
		if d.Code == "E2000" {
			hit = true
		}
	}
	if !hit {
		t.Errorf("want E2000, got %v", diags)
	}
}

func TestResolveFunction(t *testing.T) {
	src := `function add(x: Integer, y: Integer) return Integer is

    return x + y
end add
`
	f, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	fd := f.Decls[0].(*parse.FunctionDecl)
	if sym := cr.Symbols[fd]; sym == nil || sym.Kind != SymFunction {
		t.Errorf("symbol: %+v", sym)
	}
	fnScope := cr.Scopes[fd]
	if fnScope == nil || fnScope.Lookup("x") == nil || fnScope.Lookup("y") == nil {
		t.Errorf("params not in scope")
	}
}

func TestResolveGroupFields(t *testing.T) {
	src := `group Point is
    field_x: Integer
    field_y: Integer
end Point
`
	f, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	sym := cr.Symbols[f.Decls[0]]
	if sym == nil || sym.Type == nil || sym.Type.Kind != TkGroup {
		t.Errorf("group type: %+v", sym)
	}
	if len(sym.Type.Fields) != 2 {
		t.Errorf("fields: %d", len(sym.Type.Fields))
	}
}

func TestResolveReference(t *testing.T) {
	src := `function func_f(x: Integer) return Integer is

    return x
end func_f
`
	_, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	// The `x` in `return x` must have been resolved.
	found := false
	for _, sym := range cr.Refs {
		if sym.Name == "x" && sym.Kind == SymParameter {
			found = true
		}
	}
	if !found {
		t.Errorf("x reference not resolved")
	}
}

func TestResolveForLoopVar(t *testing.T) {
	src := `function func_f() is
    for i in 0..9
        value_x: Integer = i
    end for
end func_f
`
	_, _, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Errorf("%v", diags)
	}
}

// 08 stage 2 — `use SomePkg` triggers the PackageLoader and binds the
// returned public symbols into the user's package scope.
type recordingLoader struct {
	called []string
	syms   map[string][]*Symbol
	err    error
}

func (l *recordingLoader) LoadPackage(path []string) (map[string][]*Symbol, error) {
	l.called = append(l.called, joinPath(path))
	return l.syms, l.err
}

func TestResolveUseTriggersCompile(t *testing.T) {
	src := `use FakePkg
function main() is
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	loader := &recordingLoader{
		syms: map[string][]*Symbol{
			"fake_func": {{Name: "fake_func", Kind: SymFunction, Visibility: Public}},
		},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	// (Collections first: List's operations, which a String has
	// wherever String is, R-03-STRING-1)
	if len(loader.called) != 2 || loader.called[0] != "Collections" || loader.called[1] != "FakePkg" {
		t.Fatalf("loader called with %v, want [Collections FakePkg]", loader.called)
	}
}

func TestResolveUseCycleDetected(t *testing.T) {
	src := `use Foo.Bar
function main() is
end main
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	loader := &recordingLoader{
		err: &LoadError{Code: "E_USE_CYCLE", Message: "cycle through foo_bar.brava"},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	hit := false
	for _, d := range rdiags {
		if d.Code == "E_USE_CYCLE" {
			hit = true
		}
	}
	if !hit {
		t.Fatalf("want E_USE_CYCLE diag, got %v", rdiags)
	}
}

func TestResolveUseNotFound(t *testing.T) {
	src := `use MissingPkg
function main() is
end main
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	loader := &recordingLoader{
		err: &LoadError{Code: "E_USE_NOT_FOUND", Message: "no such stdlib file"},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	hit := false
	for _, d := range rdiags {
		if d.Code == "E_USE_NOT_FOUND" {
			hit = true
		}
	}
	if !hit {
		t.Fatalf("want E_USE_NOT_FOUND diag, got %v", rdiags)
	}
}

func TestResolveVisibilityInternal(t *testing.T) {
	// `use Pkg` brings Pkg's symbols into scope; calling an Internal
	// symbol of Pkg from the importer must raise E_VISIBILITY_INTERNAL
	// (BRIEF 11.B.1).
	src := `use Pkg
function main() is
    pkg_internal()
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	loader := &recordingLoader{
		syms: map[string][]*Symbol{
			"pkg_internal": {{Name: "pkg_internal", Kind: SymFunction, Visibility: Internal}},
		},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	hit := false
	for _, d := range rdiags {
		if d.Code == "E_VISIBILITY_INTERNAL" {
			hit = true
		}
	}
	if !hit {
		t.Fatalf("want E_VISIBILITY_INTERNAL diag, got %v", rdiags)
	}
}

func TestResolveVisibilityPrivate(t *testing.T) {
	// Same as above for Private-zone access (BRIEF 11.B.1).
	src := `use Pkg
function main() is
    pkg_private()
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	loader := &recordingLoader{
		syms: map[string][]*Symbol{
			"pkg_private": {{Name: "pkg_private", Kind: SymFunction, Visibility: Private}},
		},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	hit := false
	for _, d := range rdiags {
		if d.Code == "E_VISIBILITY_PRIVATE" {
			hit = true
		}
	}
	if !hit {
		t.Fatalf("want E_VISIBILITY_PRIVATE diag, got %v", rdiags)
	}
}

func TestResolveVisibilityPublicAllowed(t *testing.T) {
	// Sanity: a Public symbol on Pkg must still resolve clean — no
	// false-positive visibility diagnostic (BRIEF 11.B.1).
	src := `use Pkg
function main() is
    pkg_public()
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	loader := &recordingLoader{
		syms: map[string][]*Symbol{
			"pkg_public": {{Name: "pkg_public", Kind: SymFunction, Visibility: Public}},
		},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	for _, d := range rdiags {
		if d.Code == "E_VISIBILITY_INTERNAL" || d.Code == "E_VISIBILITY_PRIVATE" {
			t.Fatalf("false-positive visibility diag for Public symbol: %v", d)
		}
	}
}

// TestResolveSymbolFileProgramUnit verifies brief-17 stage 3: every
// top-level Symbol produced by the collect pass on a program-unit
// input carries a non-nil File pointing at the input *parse.File.
func TestResolveSymbolFileProgramUnit(t *testing.T) {
	src := `type Cost is range 0..999

function func_f() is

end func_f

CONST_C: Cost = 42
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	pkg := parse.ProgramUnitPackage(f, "", "")
	_, rdiags := Resolve(pkg, BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors: %v", rdiags)
	}
	for _, d := range f.Decls {
		sym := cr.Symbols[d]
		if sym == nil {
			continue
		}
		if sym.File == nil {
			t.Errorf("symbol %q has nil File", sym.Name)
		} else if sym.File != f {
			t.Errorf("symbol %q File=%p want %p", sym.Name, sym.File, f)
		}
	}
}

// TestResolveSymbolFileMultiFilePackage verifies brief-17 stage 3:
// in a multi-file package, each Symbol's File matches the source file
// that originally declared it.
func TestResolveSymbolFileMultiFilePackage(t *testing.T) {
	srcA := `package Math is
public
function func_f() is

end func_f
end Math
`
	srcB := `package Math is
public
function func_g() is

end func_g
end Math
`
	fa, _ := parse.Parse([]byte(srcA), "a.brava")
	fb, _ := parse.Parse([]byte(srcB), "b.brava")
	pkg, err := parse.MergePackage([]*parse.File{fa, fb}, "/tmp/math", "Math")
	if err != nil {
		t.Fatalf("merge: %v", err)
	}
	cr := NewCheckResult()
	_, rdiags := Resolve(pkg, BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors: %v", rdiags)
	}
	wantFile := map[string]*parse.File{"func_f": fa, "func_g": fb}
	for name, want := range wantFile {
		found := false
		for _, sym := range cr.Symbols {
			if sym != nil && sym.Name == name {
				found = true
				if sym.File != want {
					t.Errorf("symbol %q File=%v want %v", name, fileName(sym.File), fileName(want))
				}
			}
		}
		if !found {
			t.Errorf("symbol %q not found", name)
		}
	}
}

func fileName(f *parse.File) string {
	if f == nil {
		return "<nil>"
	}
	return f.Name
}

func TestResolveCorpus(t *testing.T) {
	// 05r §5.3: parked. Same as TestParseCorpus — looks for `lib/`
	// next to `examples/`; standard library now at `standard_source/`.
	t.Skip("05r: corpus walker looks for lib/ which was renamed to standard_source/ post-05o")
	// Every example must name-resolve and type-check without errors.
	// The test tolerates warnings. This is the check analogue of
	// TestParseCorpus in the parse package.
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
				// Skip files with -- NOCHECK directive (aspirational examples).
				if bytes.Contains(src, []byte("-- NOCHECK")) {
					t.Skip("NOCHECK directive")
				}
				f, pdiags := parse.Parse(src, path)
				if diag.HasErrors(pdiags) {
					t.Fatalf("parse errors:\n%s",
						diag.Report(pdiags, src))
				}
				cr := NewCheckResult()
				pkg, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
				report := func(diags []diag.Diagnostic) {
					n := 0
					for _, d := range diags {
						if d.Severity == diag.Error {
							t.Errorf("%s", d.Error(src))
							n++
							if n >= 3 {
								break
							}
						}
					}
				}
				if diag.HasErrors(rdiags) {
					report(rdiags)
					return
				}
				cdiags := Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
				if diag.HasErrors(cdiags) {
					report(cdiags)
				}
			})
		}
	}
}

// TestResolveSymPackageMembers exercises brief 18 stage 2: a `use Pkg`
// binds a SymPackage entry in the user's scope whose Members field
// holds the loaded package's symbols, and qualified access
// (`Pkg.member` — both as a NamedType segment and as a MemberExpr)
// walks through Members structurally.
func TestResolveSymPackageMembers(t *testing.T) {
	src := `use Demo
function main() is
    Demo.demo_func()
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	loader := &recordingLoader{
		syms: map[string][]*Symbol{
			"demo_func":   {{Name: "demo_func", Kind: SymFunction, Visibility: Public}},
			"DemoType":    {{Name: "DemoType", Kind: SymType, Visibility: Public, Type: &TypeInfo{Kind: TkIntegral}}},
			"hidden_func": {{Name: "hidden_func", Kind: SymFunction, Visibility: Internal}},
		},
	}
	cr := NewCheckResult()
	pkgScope, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	demo := pkgScope.Lookup("Demo")
	if demo == nil {
		t.Fatalf("expected SymPackage Demo in user scope after `use Demo`")
	}
	if demo.Kind != SymPackage {
		t.Fatalf("Demo: kind=%v, want SymPackage", demo.Kind)
	}
	if demo.Members == nil {
		t.Fatalf("Demo.Members nil; want populated Scope")
	}
	if got := demo.Members.Symbols["demo_func"]; len(got) == 0 || got[0] == nil {
		t.Errorf("Demo.Members missing demo_func")
	}
	if got := demo.Members.Symbols["DemoType"]; len(got) == 0 || got[0] == nil || got[0].Type == nil {
		t.Errorf("Demo.Members missing DemoType with TypeInfo")
	}
}

// TestResolveSymPackageHiddenMember verifies brief 18 stage 2 routes
// hidden-visibility members through E_VISIBILITY_INTERNAL /
// E_VISIBILITY_PRIVATE when accessed via a qualified MemberExpr.
func TestResolveSymPackageHiddenMember(t *testing.T) {
	src := `use Demo
function main() is
    Demo.hidden_func()
end main
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	loader := &recordingLoader{
		syms: map[string][]*Symbol{
			"hidden_func": {{Name: "hidden_func", Kind: SymFunction, Visibility: Internal}},
		},
	}
	cr := NewCheckResult()
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	hit := false
	for _, d := range rdiags {
		if d.Code == "E_VISIBILITY_INTERNAL" {
			hit = true
		}
	}
	if !hit {
		t.Fatalf("want E_VISIBILITY_INTERNAL on Demo.hidden_func, got %v", rdiags)
	}
}

// resolveSrc resolves a single-file program against a fresh universe.
func resolveSrc(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	_, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), NewCheckResult())
	return rdiags
}

func diagCodes(ds []diag.Diagnostic) []string {
	var out []string
	for _, d := range ds {
		if d.Severity == diag.Error {
			out = append(out, d.Code)
		}
	}
	return out
}

// TestResolveUseCompilerBuiltPackages pins the prelude rules: `use Core`
// is redundant (R-12-USE-5), `use Memory` / `use Panic` bind their
// package (R-12-PRELUDE-3), `use Hardware` outside a gateway is
// rejected (R-12-PRELUDE-5) and `String` is a Core type, not a package.
func TestResolveUseCompilerBuiltPackages(t *testing.T) {
	cases := []struct {
		pkg  string
		want string // "" = no error
	}{
		{"Core", "E_USE_REDUNDANT"},
		{"Memory", ""},
		{"Panic", ""},
		{"Hardware", "E_USE_HARDWARE_OUTSIDE_GATEWAY"},
		{"String", "E_USE_NOT_FOUND"},
	}
	for _, tc := range cases {
		got := diagCodes(resolveSrc(t, "use "+tc.pkg+`
function main() is
end main
`))
		if tc.want == "" && len(got) != 0 {
			t.Errorf("use %s: want no error, got %v", tc.pkg, got)
		}
		if tc.want != "" && (len(got) != 1 || got[0] != tc.want) {
			t.Errorf("use %s: want [%s], got %v", tc.pkg, tc.want, got)
		}
	}
	// `use Hardware` inside a gateway binds Hardware for its signatures.
	gw := `gateway Clock is
    use Hardware
    function tick() return Hardware.Uint32
        is external "kernel32.dll" "GetTickCount"
end Clock
`
	if got := diagCodes(resolveSrc(t, gw)); len(got) != 0 {
		t.Errorf("use Hardware in a gateway: want no error, got %v", got)
	}
}

// TestResolvePreludeNamesNeedUse: Memory and Panic names resolve only
// after their `use`; without it the diagnostic names the package.
func TestResolvePreludeNamesNeedUse(t *testing.T) {
	without := `function main() is
    value_x: Boolean = ref_equals(NONE, NONE)
end main
`
	// ref_equals and both NONEs are Memory's (R-08-NONE-4, finding #497).
	ds := resolveSrc(t, without)
	if len(ds) != 3 {
		t.Errorf("ref_equals(NONE, NONE) without use Memory: want 3 diagnostics, got %v", ds)
	}
	for _, d := range ds {
		if d.Code != "E_UNRESOLVED_IDENTIFIER" || !strings.Contains(d.Message, "use Memory") {
			t.Errorf("without use Memory: got %v", d)
		}
	}
	if got := diagCodes(resolveSrc(t, "use Memory\n"+without)); len(got) != 0 {
		t.Errorf("ref_equals with use Memory: got %v", got)
	}
	panicSrc := `function main() is
    panic Panic.EmptyCollection(operation = "x", container = "List")
end main
`
	ds = resolveSrc(t, panicSrc)
	if got := diagCodes(ds); len(got) != 1 || !strings.Contains(ds[0].Message, "use Panic") {
		t.Errorf("Panic.X without use Panic: got %v", ds)
	}
	if got := diagCodes(resolveSrc(t, "use Panic\n"+panicSrc)); len(got) != 0 {
		t.Errorf("Panic.X with use Panic: got %v", got)
	}
}

// TestUniversePackagesBound: Core is bound in the universe; Memory,
// Hardware and Panic are compiler-built packages held in u.Packages,
// Memory, Hardware and Panic not visible by Lookup until imported
// (Hardware only by a gateway, R-12-PRELUDE-5, finding #497).
func TestUniversePackagesBound(t *testing.T) {
	u := BuildUniverse()
	if sym := u.Lookup("Core"); sym == nil || sym.Kind != SymPackage || sym.Members == nil {
		t.Errorf("Core: want a SymPackage with Members, got %v", sym)
	}
	for _, name := range []string{"Memory", "Hardware", "Panic"} {
		if sym := u.Lookup(name); sym != nil {
			t.Errorf("%s: bound in the universe; only Core is implicit", name)
		}
		pkg := u.Packages[name]
		if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
			t.Errorf("%s: missing from u.Packages", name)
		}
	}
	if got := u.Packages["Panic"].Members.Symbols["RangeOverflow"]; len(got) == 0 {
		t.Errorf("Panic.Members missing RangeOverflow")
	}
	if got := u.Packages["Hardware"].Members.Symbols["Int8"]; len(got) == 0 || got[0].Type == nil {
		t.Errorf("Hardware.Members missing Int8 with TypeInfo")
	}
	for _, n := range []string{"Uint8", "Uint64", "wrap_add", "rotate_left"} {
		if u.Lookup(n) != nil {
			t.Errorf("Hardware member %s: bound flat in the universe", n)
		}
	}
	// String stays a SymType (the class), with Members attached so
	// qualified access through String.X still works.
	if s := u.Lookup("String"); s == nil || s.Kind != SymType || s.Members == nil {
		t.Errorf("String: want SymType with Members, got %v", s)
	}
	// SinkOutcome variants are Panic members typed TkUnion; none is flat.
	for _, v := range []string{"Continue", "Stop", "StopSuppressPropagation", "PanicRecord", "PanicInfo", "register"} {
		if u.Lookup(v) != nil {
			t.Errorf("%s: bound flat in the universe", v)
		}
	}
	for _, v := range []string{"Continue", "Stop", "StopSuppressPropagation"} {
		ss := u.Packages["Panic"].Members.Symbols[v]
		if len(ss) == 0 || ss[0].Kind != SymConstant || ss[0].Type == nil || ss[0].Type.Kind != TkUnion {
			t.Errorf("Panic.%s: want SymConstant of TkUnion", v)
		}
	}
}

// TestResolveSamePackageMembersWired confirms that same-file packages
// (collected via the PackageDecl branch) also wire their SymPackage's
// Members back to the package's inner scope, so qualified access into
// a sibling package within the same file resolves structurally.
func TestResolveSamePackageMembersWired(t *testing.T) {
	src := `package Sibling is
    public
    function ping() return Count is
    end ping
end Sibling
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkgScope, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	sib := pkgScope.Lookup("Sibling")
	if sib == nil || sib.Kind != SymPackage {
		t.Fatalf("expected SymPackage Sibling, got %v", sib)
	}
	if sib.Members == nil {
		t.Fatalf("Sibling.Members nil; same-file packages must wire Members")
	}
	if got := sib.Members.Symbols["ping"]; len(got) == 0 || got[0] == nil {
		t.Errorf("Sibling.Members missing ping; got %v", sib.Members.Symbols)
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

// R-12-PRELUDE-5 (carried over from the #436 branch).
func TestResolveUseHardwareOutsideGateway(t *testing.T) {
	src := "use Hardware\nfunction main() is\nend main\n"
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := NewCheckResult()
	_, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	for _, d := range rdiags {
		if d.Code == "E_USE_HARDWARE_OUTSIDE_GATEWAY" {
			return
		}
	}
	t.Fatalf("want E_USE_HARDWARE_OUTSIDE_GATEWAY, got %v", rdiags)
}
