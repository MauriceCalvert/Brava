package check

import (
	"strings"
	"testing"
)

// R-17-JSON-7 / R-17-JSON-12 (finding #2320): the schema text the Json
// codec walks, and the types that have no JSON mapping.
func TestJsonSchemaAndUnmapped(t *testing.T) {
	b := &TypeInfo{Kind: TkBoolean}
	ch := &TypeInfo{Kind: TkChar, CharSubset: true, Low: 97, High: 122, CharHoles: []int64{113}}
	flags := &TypeInfo{Kind: TkSequence, Elem: b, BoundedCap: 3}
	opt := &TypeInfo{Kind: TkRef, Elem: b}
	group := &TypeInfo{Kind: TkGroup, Fields: []Field{
		{Name: "on", Type: b}, {Name: "letter", Type: ch}, {Name: "flags", Type: flags}, {Name: "maybe", Type: opt}}}
	if got, want := JsonSchema(group), "G 4 2:on B 6:letter C 97 122 1 113 5:flags L 3 B 5:maybe O B"; got != want {
		t.Errorf("schema:\n got %q\nwant %q", got, want)
	}
	if what := JsonUnmapped(group); what != "" {
		t.Errorf("a group of mapped types is mapped, got %q", what)
	}
	cases := map[string]*TypeInfo{
		"an unbounded List":          {Kind: TkSequence, Elem: b},
		"a Map":                      {Kind: TkCollection, Key: b, Value: b},
		"a Set":                      {Kind: TkSet, Elem: b},
		"a class":                    {Kind: TkClass},
		"a function value":           {Kind: TkFunc},
		"an optional of an optional": {Kind: TkRef, Elem: opt},
	}
	for want, ti := range cases {
		holder := &TypeInfo{Kind: TkGroup, Fields: []Field{{Name: "x", Type: ti}}}
		if what := JsonUnmapped(holder); !strings.Contains(what, want) {
			t.Errorf("a group holding %s: got %q", want, what)
		}
	}
	loop := &TypeInfo{Kind: TkGroup}
	loop.Fields = []Field{{Name: "next", Type: &TypeInfo{Kind: TkRef, Elem: loop}}}
	if what := JsonUnmapped(loop); what != "a recursive type" {
		t.Errorf("a recursive group: got %q", what)
	}
}
