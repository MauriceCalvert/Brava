package pkg

import (
	"bytes"
	"reflect"
	"strings"
	"testing"
)

// TestWriteReadPublicDeclsAndStaticLiteral: the public type and group texts
// and a static constant's digest and literal (finding #1090, item B) read
// back as written, and Source() states them.
func TestWriteReadPublicDeclsAndStaticLiteral(t *testing.T) {
	in := &Interface{
		Version: FormatVersion,
		Package: "CfgK",
		Public: []SourceDecl{
			{Origin: `D:\src\cfg.brava:5`, Lines: []string{"type Small is 0..255"}},
			{Origin: `D:\src\cfg.brava:6`, Lines: []string{"group Box is", "    n: Small", "end Box"}},
		},
		Types:  []TypeDef{{Name: "Small", Body: "range 0..255"}},
		Groups: []GroupDef{{Name: "Box", Fields: []FieldDef{{Name: "n", Type: "Small"}}}},
		Constants: []ConstDef{
			{Name: "TABLE", Type: "List(Small)", Value: "?", Static: true, Digest: "ab12", Literal: `List(4, 5, 6)`},
			{Name: "ONE", Type: "Box", Value: "?", Static: true, Digest: "cd34", Literal: `Box(n = 1)`},
			{Name: "OLD", Type: "Small", Value: "?", Static: true},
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
	if !reflect.DeepEqual(in.Public, out.Public) || !reflect.DeepEqual(in.Constants, out.Constants) {
		t.Errorf("round trip differs:\n in: %+v\nout: %+v\n%s", in, out, buf.String())
	}
	text, _ := out.Source()
	for _, want := range []string{"type Small is 0..255", "group Box is", "TABLE: List(Small) = List(4, 5, 6)", "ONE: Box = Box(n = 1)"} {
		if !strings.Contains(text, want) {
			t.Errorf("Source lacks %q:\n%s", want, text)
		}
	}
	if strings.Contains(text, "OLD:") {
		t.Errorf("Source states a constant that has no literal:\n%s", text)
	}
}
