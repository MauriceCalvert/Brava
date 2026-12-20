package pkg

import (
	"bytes"
	"reflect"
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// TestWriteReadVersion2RoundTrip: every record format version 2 adds —
// `use`, `mutable`, `proof_pure`, `require` / `ensure` texts, `is`, a
// generic's `body` and the `private` declarations — reads back as written
// (R-12-MULTIFILE-9).
func TestWriteReadVersion2RoundTrip(t *testing.T) {
	in := &Interface{
		Version: FormatVersion,
		Package: "Steps",
		Proved:  "v2.9",
		Uses:    []string{"Collections", "Math.Trig"},
		Funcs: []FuncDef{
			{Name: "bump", Params: []FieldDef{{Name: "xs", Type: "List(Byte)", Mutable: true}},
				Pure: true, ProofPure: true,
				Requires: []string{"count(xs) >= 1", "(count(xs) + 1) * 2 <= 10"},
				Ensures:  []string{"none"}},
			{Name: "below", Params: []FieldDef{{Name: "x", Type: "Byte"}, {Name: "y", Type: "Byte"}},
				Return: "Boolean", Pure: true, Expr: "x < y"},
			{Name: "bumped", Params: []FieldDef{{Name: "x", Type: "N: Numeric"}}, Return: "N",
				PanicTypes: []string{"ParseError", "Json.JsonError"},
				Requires:   []string{"x < N'last"}, Ensures: []string{"none"},
				Origin: `D:\src\Steps\steps.brava:5`,
				Body: []string{
					"    function bumped(x: N: Numeric) return N require x < N'last ensure none is",
					"",
					"        return N(x + STEP) # | not a block marker",
					"    end bumped",
				}},
		},
		Private: []SourceDecl{
			{Origin: `D:\src\Steps\steps.brava:12`, Lines: []string{"    STEP = 1"}},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	out, err := Read(strings.NewReader(buf.String()))
	if err != nil {
		t.Fatalf("Read: %v\n%s", err, buf.String())
	}
	if !reflect.DeepEqual(in, out) {
		t.Errorf("round trip differs:\n in: %+v\nout: %+v\n%s", in, out, buf.String())
	}
}

const sourceUnit = `package Steps is
    use Collections
public
    function bumped(x: N: Numeric) return N
        require x < N'last
        ensure none
    is
        return N(x + STEP)
    end bumped

    function below(x: Byte, y: Byte) return Boolean
        require none
        ensure none
    is
        return (x + 1) < (y # a comment
            - LIMIT)
    end below

    function scaled(x: Byte) return Byte
        require (x + 1) * 2 <= 255
        ensure none
    is
        y: Byte = x
        return y
    end scaled
private
    STEP = 1
    LIMIT = 2
    UNUSED = 3
end Steps
`

func unitOf(src string) *Unit {
	return &Unit{Source: func(parse.Node) (string, []byte, bool) {
		return "steps.brava", []byte(src), true
	}}
}

// TestFromUnitTexts: the writer records each contract clause's text with the
// parentheses the parser's span leaves out, the `return e` expression of a
// one-statement body on one line, a generic's declaration verbatim, and only
// the non-public declarations those texts name; the interface's Source()
// parses back as a package.
func TestFromUnitTexts(t *testing.T) {
	f, ds := parse.Parse([]byte(sourceUnit), "steps.brava")
	if diag.HasErrors(ds) {
		t.Fatalf("parse: %v", ds)
	}
	iface := FromUnit("Steps", f, nil, unitOf(sourceUnit))
	byName := map[string]FuncDef{}
	for _, fd := range iface.Funcs {
		byName[fd.Name] = fd
		if fd.Linkage != "" {
			t.Errorf("%s: linkage %q", fd.Name, fd.Linkage)
		}
	}
	if got := byName["scaled"].Requires; len(got) != 1 || got[0] != "(x + 1) * 2 <= 255" {
		t.Errorf("scaled require = %q", got)
	}
	if got := byName["below"].Expr; got != "(x + 1) < (y - LIMIT)" {
		t.Errorf("below is = %q", got)
	}
	if got := byName["scaled"].Expr; got != "" {
		t.Errorf("scaled has two statements but records is %q", got)
	}
	b := byName["bumped"]
	if b.Origin != "steps.brava:4" || len(b.Body) != 6 || b.Body[0] != "    function bumped(x: N: Numeric) return N" || b.Body[5] != "    end bumped" {
		t.Errorf("bumped body = %q at %q", b.Body, b.Origin)
	}
	var priv []string
	for _, p := range iface.Private {
		priv = append(priv, strings.TrimSpace(strings.Join(p.Lines, " ")))
	}
	if !reflect.DeepEqual(priv, []string{"LIMIT = 2", "STEP = 1"}) && !reflect.DeepEqual(priv, []string{"STEP = 1", "LIMIT = 2"}) {
		t.Errorf("private = %q, want STEP and LIMIT only", priv)
	}
	if !reflect.DeepEqual(iface.Uses, []string{"Collections"}) {
		t.Errorf("uses = %q", iface.Uses)
	}
	text, origins := iface.Source()
	if _, ds := parse.Parse([]byte(text), "x.bravai"); diag.HasErrors(ds) {
		t.Fatalf("Source() does not parse: %v\n%s", ds, text)
	}
	// the generic's first line maps back to its line in the unit's source
	lines := strings.Split(text, "\n")
	found := false
	for _, o := range origins {
		if o.File == "steps.brava" && o.FileLine == 4 && strings.Contains(lines[o.Line-1], "function bumped") {
			found = true
		}
	}
	if !found {
		t.Errorf("no origin maps the body of bumped to steps.brava:4: %+v\n%s", origins, text)
	}
}

// TestFromUnitWithoutSource: with no source text, an entry that needs one is
// marked to compile from source, and a plain one is not.
func TestFromUnitWithoutSource(t *testing.T) {
	f, ds := parse.Parse([]byte(sourceUnit), "steps.brava")
	if diag.HasErrors(ds) {
		t.Fatalf("parse: %v", ds)
	}
	iface := FromCheckResult("Steps", f, nil)
	for _, fd := range iface.Funcs {
		if fd.Linkage != LinkageSource {
			t.Errorf("%s: linkage %q, want %q (its texts were not recorded)", fd.Name, fd.Linkage, LinkageSource)
		}
	}
}
