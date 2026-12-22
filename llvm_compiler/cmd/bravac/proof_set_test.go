package main

import (
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"bravac/check"
)

const proofSinSrc = `use Math
use Io

type Sample is 0..100_000
type Coord is digits 6 -1.0e6 .. 1.0e6

function main() require none ensure none is
    value_x: Coord = Coord(Sample(1_000)) / Coord(1_000.0)
    value_s: Coord = Math.sin(value_x)
    Io.print_line("sin")
end main
`

// proofProbe builds src and returns the proof set the link wrote, the report
// it wrote and every name the units declare.
type proofProbe struct {
	set, declared map[string]bool
	report        string
	file          string
}

func probeProof(t *testing.T, src string) *proofProbe {
	t.Helper()
	p := &proofProbe{}
	proofSetHook = func(set, declared map[string]bool) { p.set, p.declared = set, declared }
	defer func() { proofSetHook = nil }()
	if !filepath.IsAbs(src) && !strings.HasPrefix(src, "examples") && !strings.HasPrefix(src, "verification") {
		path := filepath.Join(t.TempDir(), "probe.brava")
		if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		src = path
	}
	dir, err := reachBuild(t, src, nil)
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	p.report, _ = reachImage(t, dir)
	b, err := os.ReadFile(proofSetPath(filepath.Join(dir, "out.exe")))
	if err != nil {
		t.Fatal(err)
	}
	p.file = string(b)
	return p
}

func (p *proofProbe) names() []string {
	var out []string
	for n := range p.set {
		out = append(out, n)
	}
	sort.Strings(out)
	return out
}

// TestProofWalkAstar: the set a program proves holds what it reaches and
// none of a library it does not call: astar proves its own functions and the
// two of Collections it uses, and no function of Math; a program that calls
// Math.sin proves it.
func TestProofWalkAstar(t *testing.T) {
	p := probeProof(t, filepath.Join("examples", "astar", "astar.brava"))
	names := strings.Join(p.names(), "\n")
	for _, want := range []string{"main()\n", "Astar.find_path(", "GridMap.neighbours(", "Collections.priority_queue()", "GridTypes.navigable("} {
		if !strings.Contains(names+"\n", want) {
			t.Errorf("astar proves %q and the set lacks it:\n%s", want, names)
		}
	}
	if strings.Contains(names, "Math.") {
		t.Errorf("astar calls no Math function and the set holds one:\n%s", names)
	}
	if !strings.HasPrefix(p.file, "brava-proof-set 1\nroots main()\nnames ") {
		t.Errorf("the proof-set file begins %q", p.file[:min(len(p.file), 60)])
	}
	sin := probeProof(t, proofSinSrc)
	if !strings.Contains(strings.Join(sin.names(), "\n"), "Math.sin(") {
		t.Errorf("a program that calls Math.sin proves it, and the set lacks it")
	}
}

// splitRefName is the package and function of a reference-list name
// (`Pkg.name(T)`; a program file's functions have no package).
func splitRefName(n string) (pkg, fn string) {
	head := n
	if i := strings.Index(head, "("); i >= 0 {
		head = head[:i]
	}
	if i := strings.LastIndex(head, "."); i >= 0 {
		return head[:i], head[i+1:]
	}
	return "", head
}

// symbolBase strips what the lowerer and the optimiser add to a function's
// symbol: the ownership twin, the thunk and closure parts, a generic
// instance's type, and the variants reachBase names.
func symbolBase(sym string) string {
	sym = reachBase(sym)
	for _, cut := range []string{"$", "__T_", ".thunk", ".clo"} {
		if i := strings.Index(sym, cut); i > 0 {
			sym = sym[:i]
		}
	}
	return sym
}

// emittedOutsideProof lists the functions the image holds that a unit
// declares and the proof set lacks. A symbol no unit declares (a function
// the compiler derives, a runtime's) is no function of the program's source,
// and the typed collections the lowerer instantiates (RuntimeCollections) are
// the runtime's, proven when it is built (R-00-TIER-4).
func (p *proofProbe) emittedOutsideProof() []string {
	declared, proven := map[string]bool{}, map[string]bool{}
	for n := range p.declared {
		pkg, fn := splitRefName(n)
		declared["brava_"+mangleKey(pkg, fn)] = true
	}
	for n := range p.set {
		pkg, fn := splitRefName(n)
		proven["brava_"+mangleKey(pkg, fn)] = true
	}
	var out []string
	for sym := range parseReachReport(p.report).entries {
		if !strings.HasPrefix(sym, "brava_") || strings.HasPrefix(sym, "brava_rt_") || strings.HasPrefix(sym, "brava_RuntimeCollections_") {
			continue
		}
		base := symbolBase(sym)
		if declared[base] && !proven[base] {
			out = append(out, sym)
		}
	}
	sort.Strings(out)
	return out
}

// mangleKey is the symbol suffix of a function: its package's last component
// and its name.
func mangleKey(pkg, fn string) string {
	if i := strings.LastIndex(pkg, "."); i >= 0 {
		pkg = pkg[i+1:]
	}
	if pkg == "" {
		return fn
	}
	return pkg + "_" + fn
}

// proofFixtures are the programs the emitted code is compared with the proof
// set over: a print, a program with a package of its own and a generic
// library, a Math call, a call chain, and a function the scheduler calls
// (reached only as a function value).
func proofFixtures() map[string]string {
	return map[string]string{
		"hello":       reachHelloSrc,
		"astar":       filepath.Join("examples", "astar", "astar.brava"),
		"sqrt":        filepath.Join("verification", "tests", "core", "14_program", "R-14-REACH-1", "run_sqrt_only", "run_sqrt_only.brava"),
		"calls":       reachFrameSrc,
		"fn-as-value": reachTaskSrc,
	}
}

// TestEmitSubsetOfProof is the gate of step 3: everything an image holds of
// the program's source is in the set the program proves, for each fixture.
func TestEmitSubsetOfProof(t *testing.T) {
	for name, src := range proofFixtures() {
		t.Run(name, func(t *testing.T) {
			p := probeProof(t, src)
			if out := p.emittedOutsideProof(); len(out) != 0 {
				t.Errorf("the image holds %d functions the program does not prove: %v", len(out), out)
			}
		})
	}
}

// TestEmitSubsetOfProofMutation is the gate's mutation: a checker that drops
// the references that name a function as a value leaves the function the
// scheduler calls out of the set, and the gate sees it.
func TestEmitSubsetOfProofMutation(t *testing.T) {
	check.ReferenceMutation = func(k check.RefKind) bool { return k == check.RefValue }
	defer func() { check.ReferenceMutation = nil }()
	p := probeProof(t, reachTaskSrc)
	out := p.emittedOutsideProof()
	if len(out) == 0 {
		t.Fatalf("the gate saw no function outside the proof set with function values dropped")
	}
	if !strings.Contains(strings.Join(out, " "), "brava_worker") {
		t.Errorf("the function outside the set is %v, want brava_worker", out)
	}
}
