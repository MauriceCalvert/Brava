package pkg

import (
	"bytes"
	"reflect"
	"strings"
	"testing"
)

func sampleRefs() []RefDef {
	return []RefDef{
		{Name: "Math.sqrt(Real64)", Refs: []RefEdge{
			{Kind: "call", Target: "Math.newton_step(Real64, Real64)"},
			{Kind: "call", Target: "Math.is_finite(Real64)", Contract: true},
			{Kind: "const", Target: "Math.EPSILON"},
			{Kind: "value", Target: "Math.halve(Real64)"},
		}},
		{Name: "Math.helper()"},
		{Name: "Math.TABLE", Const: true, Refs: []RefEdge{{Kind: "call", Target: "Math.make_table()"}}},
	}
}

// TestReferenceListRoundTrip: the reference list an interface writes is the
// one it reads, each edge with its kind and its contract flag, a function or
// constant with no edge among them.
func TestReferenceListRoundTrip(t *testing.T) {
	var buf bytes.Buffer
	in := &Interface{Version: FormatVersion, Package: "Math", Refs: sampleRefs()}
	if err := Write(&buf, in); err != nil {
		t.Fatal(err)
	}
	text := buf.String()
	for _, want := range []string{
		"\nrefs function Math.sqrt(Real64)\n    call Math.newton_step(Real64, Real64)\n    contract call Math.is_finite(Real64)\n",
		"\nrefs function Math.helper()\n",
		"\nrefs constant Math.TABLE\n    call Math.make_table()\n",
	} {
		if !strings.Contains(text, want) {
			t.Errorf("the interface lacks %q:\n%s", want, text)
		}
	}
	out, err := Read(strings.NewReader(text))
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(out.Refs, in.Refs) {
		t.Errorf("read back\n%+v\nwant\n%+v", out.Refs, in.Refs)
	}
}

// TestReadRefsRefusesBadLines: a reference list the reader cannot account
// for is an error, never a partial reading.
func TestReadRefsRefusesBadLines(t *testing.T) {
	for _, bad := range []string{
		"refs function\n",
		"refs thing Math.f()\n",
		"refs function Math.f()\n    jump Math.g()\n",
		"refs function Math.f()\n    call\n",
	} {
		if _, err := Read(strings.NewReader("bravai 5\npackage P\n\n" + bad)); err == nil {
			t.Errorf("Read accepted %q", bad)
		}
	}
}

// TestReachableWalk: the walk follows every kind of edge, contract edges
// included, stops at a name no list defines, and leaves out what no root
// reaches.
func TestReachableWalk(t *testing.T) {
	a := []RefDef{
		{Name: "main()", Refs: []RefEdge{{Kind: "call", Target: "A.f()"}}},
		{Name: "A.f()", Refs: []RefEdge{
			{Kind: "value", Target: "A.cb()"},
			{Kind: "call", Target: "B.g()", Contract: true},
			{Kind: "const", Target: "A.K"},
			{Kind: "call", Target: "Gateway.out(String)"},
		}},
		{Name: "A.cb()"}, {Name: "A.unused()", Refs: []RefEdge{{Kind: "call", Target: "A.never()"}}},
		{Name: "A.K", Const: true, Refs: []RefEdge{{Kind: "call", Target: "A.k_init()"}}},
	}
	b := []RefDef{{Name: "B.g()"}, {Name: "A.k_init()"}}
	got := Reachable([]string{"main()"}, a, b)
	for _, want := range []string{"main()", "A.f()", "A.cb()", "B.g()", "A.K", "A.k_init()", "Gateway.out(String)"} {
		if !got[want] {
			t.Errorf("%s is reached and missing", want)
		}
	}
	for _, not := range []string{"A.unused()", "A.never()"} {
		if got[not] {
			t.Errorf("%s is not reached and is in the set", not)
		}
	}
}
