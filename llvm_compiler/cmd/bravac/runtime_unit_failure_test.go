package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// Finding #2770: a front-end error in one unit of a runtime tree must end
// the build with the diagnostic and exit 1 within seconds. A unit that
// failed to compile was compiled again by every package that used it, so in
// a layered tree the retries multiplied along each path to the failing unit
// and the build spun, silent, for as long as the tree was deep.

// failureTreeLayers is the depth of the layered tree: two packages per
// layer, each using both packages of the layer below, so the failing unit at
// the bottom is reached by 2^failureTreeLayers paths. Linear with the
// failure remembered, effectively endless without.
const failureTreeLayers = 24

// rtTree is a runtime tree on disk: the entry and the units under it.
type rtTree struct {
	root string
}

func newRtTree(t *testing.T, entryUses ...string) *rtTree {
	t.Helper()
	tr := &rtTree{root: filepath.Join(t.TempDir(), "Runtime")}
	var b strings.Builder
	b.WriteString("package Runtime is\n")
	for _, u := range entryUses {
		fmt.Fprintf(&b, "    use Runtime.%s\n", u)
	}
	b.WriteString("\nend Runtime\n")
	tr.write(t, "runtime.brava", b.String())
	return tr
}

func (tr *rtTree) write(t *testing.T, rel, text string) {
	t.Helper()
	p := filepath.Join(tr.root, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, p, text)
}

// unit writes the package Runtime.<name> with the given uses and body.
func (tr *rtTree) unit(t *testing.T, name string, uses []string, body string) {
	t.Helper()
	var b strings.Builder
	fmt.Fprintf(&b, "package Runtime.%s is\n", name)
	for _, u := range uses {
		fmt.Fprintf(&b, "    use Runtime.%s\n", u)
	}
	b.WriteString("\npublic\n\n")
	b.WriteString(body)
	fmt.Fprintf(&b, "\nend Runtime.%s\n", name)
	tr.write(t, name+"/"+strings.ToLower(name)+".brava", b.String())
}

const identityBody = "    function twice(x: Count) return Count is\n        return x\n    end twice\n"

// layered writes the layers above the bottom pair: layer i's two packages
// use both packages of layer i-1. The entry uses the top layer.
func (tr *rtTree) layered(t *testing.T, bottomA, bottomB string) {
	t.Helper()
	below := []string{bottomA, bottomB}
	for i := 1; i <= failureTreeLayers; i++ {
		cur := []string{fmt.Sprintf("RtL%dA", i), fmt.Sprintf("RtL%dB", i)}
		for _, n := range cur {
			tr.unit(t, n, below, "    function f"+n+"(x: Count) return Count is\n        return x\n    end f"+n+"\n")
		}
		below = cur
	}
}

// runFront runs the front end on the tree the way the runtime builder does
// (--runtime-unit, the runtime directory as the entry), in a child that is
// killed when it exceeds the bound: a regression fails the test at once
// instead of hanging the suite.
func runFront(t *testing.T, tr *rtTree, bound time.Duration) (out string, exit int, elapsed time.Duration) {
	t.Helper()
	cmd := helperCmd("bravac", "--runtime-unit", "--check-only", "--prove=false", tr.root)
	var buf strings.Builder
	cmd.Stdout = &buf
	cmd.Stderr = &buf
	start := time.Now()
	timedOut, err := runGuarded(cmd, bound)
	elapsed = time.Since(start)
	if timedOut {
		t.Fatalf("the front end did not end within %v on a tree with one erroneous unit (finding #2770); output so far:\n%s", bound, buf.String())
	}
	exit = 0
	if ee, ok := err.(*exec.ExitError); ok {
		exit = ee.ExitCode()
	} else if err != nil {
		t.Fatalf("running the front end: %v", err)
	}
	return buf.String(), exit, elapsed
}

// Each kind of front-end error in the bottom unit of the deep tree ends the
// build with its diagnostic and exit 1.
func TestRuntimeUnitFrontEndErrorEnds(t *testing.T) {
	cases := []struct {
		name string
		bad  string // the body of RtL0A, or "" for the use case
		uses []string
		want string
	}{
		{name: "type error", bad: "    function twice(x: Count) return Count is\n        return no_such_name(x)\n    end twice\n", want: "no_such_name"},
		{name: "missing import", uses: []string{"RtNowhere"}, bad: identityBody, want: "RtNowhere"},
		{name: "syntax error", bad: "    function twice(x: Count) return Count is\n        return x +\n    end twice\n", want: "error"},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			tr := newRtTree(t, fmt.Sprintf("RtL%dA", failureTreeLayers), fmt.Sprintf("RtL%dB", failureTreeLayers))
			tr.unit(t, "RtL0A", c.uses, c.bad)
			tr.unit(t, "RtL0B", nil, identityBody)
			tr.layered(t, "RtL0A", "RtL0B")
			out, exit, d := runFront(t, tr, 60*time.Second)
			if exit != 1 {
				t.Errorf("exit code %d, want 1; output:\n%s", exit, out)
			}
			if len(out) > 1<<20 {
				t.Errorf("the diagnostics are %d bytes: a failed unit's diagnostics are repeated by each path to it", len(out))
			}
			if !strings.Contains(out, c.want) {
				t.Errorf("the diagnostic does not mention %q:\n%s", c.want, out)
			}
			t.Logf("ended in %v, %d bytes", d, len(out))
		})
	}
}

// The same name exported by two units that a third uses (the trigger in the
// finding): E_NAME_AMBIGUOUS, once, not once per path.
func TestRuntimeUnitAmbiguousNameEnds(t *testing.T) {
	tr := newRtTree(t, fmt.Sprintf("RtL%dA", failureTreeLayers), fmt.Sprintf("RtL%dB", failureTreeLayers))
	tr.unit(t, "RtL0A", nil, identityBody)
	tr.unit(t, "RtL0B", nil, identityBody)
	// the first layer's package calls the name both bottom units export
	tr.unit(t, "RtL1A", []string{"RtL0A", "RtL0B"}, "    function fRtL1A(x: Count) return Count is\n        return twice(x)\n    end fRtL1A\n")
	tr.unit(t, "RtL1B", []string{"RtL0A", "RtL0B"}, "    function fRtL1B(x: Count) return Count is\n        return x\n    end fRtL1B\n")
	below := []string{"RtL1A", "RtL1B"}
	for i := 2; i <= failureTreeLayers; i++ {
		cur := []string{fmt.Sprintf("RtL%dA", i), fmt.Sprintf("RtL%dB", i)}
		for _, n := range cur {
			tr.unit(t, n, below, "    function f"+n+"(x: Count) return Count is\n        return x\n    end f"+n+"\n")
		}
		below = cur
	}
	out, exit, d := runFront(t, tr, 60*time.Second)
	if exit != 1 {
		t.Errorf("exit code %d, want 1; output:\n%s", exit, out)
	}
	if !strings.Contains(out, "E_NAME_AMBIGUOUS") {
		t.Errorf("the diagnostic is not E_NAME_AMBIGUOUS:\n%s", out)
	}
	t.Logf("ended in %v, %d bytes", d, len(out))
}

// The small case of the finding's acceptance: two units, one erroneous.
func TestRuntimeUnitTwoUnitsOneErroneous(t *testing.T) {
	tr := newRtTree(t, "RtGood", "RtBad")
	tr.unit(t, "RtGood", nil, identityBody)
	tr.unit(t, "RtBad", []string{"RtGood"}, "    function bad(x: Count) return Count is\n        return no_such_name(x)\n    end bad\n")
	out, exit, _ := runFront(t, tr, 60*time.Second)
	if exit != 1 || !strings.Contains(out, "no_such_name") || !strings.Contains(out, "RtBad") {
		t.Errorf("exit %d, output:\n%s", exit, out)
	}
}

// A failed unit is compiled once, whoever uses it: every later `use` of it
// gets the error recorded.
func TestLoadFailureIsRemembered(t *testing.T) {
	tr := newRtTree(t, "RtBad")
	tr.unit(t, "RtBad", nil, "    function bad(x: Count) return Count is\n        return no_such_name(x)\n    end bad\n")
	ctx := &compileContext{
		flags:         flags{runtimeUnit: true, checkOnly: true},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}
	ctx.runtimeDir = tr.root
	ctx.stdlibRoots = []string{filepath.Dir(tr.root)}
	l := &driverLoader{ctx: ctx}
	dir := filepath.Join(tr.root, "RtBad")
	_, err1 := l.loadPackageDir(dir, []string{"Runtime", "RtBad"}, false)
	if err1 == nil {
		t.Fatalf("the erroneous unit loaded")
	}
	if !strings.Contains(err1.Error(), "no_such_name") {
		t.Errorf("the first load does not carry the diagnostic: %v", err1)
	}
	// the source is gone: a second compile would report a different error
	if err := os.RemoveAll(dir); err != nil {
		t.Fatal(err)
	}
	_, err2 := l.loadPackageDir(dir, []string{"Runtime", "RtBad"}, false)
	if err2 == nil || !strings.Contains(err2.Error(), "E_USE_FAILED") || !strings.Contains(err2.Error(), "RtBad") {
		t.Errorf("the second load of the failed unit: %v, want E_USE_FAILED naming it", err2)
	}
	if err2 != nil && len(err2.Error()) > 1000 {
		t.Errorf("the second load repeats the diagnostics (%d bytes)", len(err2.Error()))
	}
}
