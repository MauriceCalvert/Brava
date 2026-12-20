package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// TestAttributeToMemberFiles (finding #905): a diagnostic of a package
// unit names the member file that declares its node, also when the
// declarations of two files cover the same offsets; a span both files
// hold exactly (the same node shape at the same offsets) stays at the
// directory.
func TestAttributeToMemberFiles(t *testing.T) {
	a := "package Foo is\npublic\n    function first() require none ensure none is\n    end first\nend Foo\n"
	b := "package Foo is\npublic\n    function second_one() require none ensure none is\n    end second_one\nend Foo\n"
	fa, da := parse.Parse([]byte(a), "/pkg/Foo/a.brava")
	fb, db := parse.Parse([]byte(b), "/pkg/Foo/b.brava")
	if diag.HasErrors(da) || diag.HasErrors(db) {
		t.Fatal(diag.Report(append(da, db...), nil))
	}
	pkg, err := parse.MergePackage([]*parse.File{fa, fb}, "/pkg/Foo", "Foo")
	if err != nil {
		t.Fatal(err)
	}
	dir := pkg.Synthesize().Name
	var second *parse.FunctionDecl
	for _, e := range pkg.Public {
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok && fd.Name.Name == "second_one" {
			second = fd
		}
	}
	if second == nil {
		t.Fatal("no function second_one")
	}
	ds := attributeToMemberFiles(pkg, []diag.Diagnostic{
		{File: dir, Span: second.Name.Span, Code: "E_X"},
		{File: dir, Span: diag.NoSpan, Code: "E_Y"},
		{File: dir, Span: second.Span, Code: "E_Z"},
		{File: dir, Span: diag.Span{Start: 22, End: 30}, Code: "E_W"}, // `function` in both
	})
	if ds[0].File != "/pkg/Foo/b.brava" {
		t.Errorf("diagnostic at `second_one` attributed to %q, want b.brava", ds[0].File)
	}
	if ds[1].File != dir {
		t.Errorf("a diagnostic with no span moved to %q", ds[1].File)
	}
	if ds[2].File != "/pkg/Foo/b.brava" {
		t.Errorf("diagnostic at the declaration attributed to %q, want b.brava", ds[2].File)
	}
	if ds[3].File != dir {
		t.Errorf("an ambiguous span attributed to %q, want the directory", ds[3].File)
	}
}
