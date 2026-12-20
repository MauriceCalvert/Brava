package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestProveDebugBindingObligations(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	for _, fixture := range []string{"preserved_binding.brava", "preserved_yield.brava"} {
		t.Run(fixture, func(t *testing.T) {
			source, err := os.ReadFile(filepath.Join(root, "verification", "scenarios", "debugging", fixture))
			if err != nil {
				t.Fatal(err)
			}
			src := filepath.Join(t.TempDir(), fixture)
			flags := flags{checkOnly: true, prove: true, stdlibPath: filepath.Join(root, "standard_source")}
			writeFile(t, src, string(source))
			err = compile(src, flags)
			if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "RangeOverflow") {
				t.Fatalf("%v, want E_UNPROVEN for RangeOverflow", err)
			}
			writeFile(t, src, strings.ReplaceAll(string(source), "value + 5", "value"))
			if err := compile(src, flags); err != nil {
				t.Fatalf("same-type binding: %v", err)
			}
		})
	}
}

func TestProveForwardedCollectionYieldBindings(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	const source = `use Collections

type Small is 1..10
type Wide is 1..20

function generate(values: SOURCE) yield TARGET is
    yield from values
end generate

function main() is
end main
`
	for _, tc := range []struct{ name, sourceType, targetType string }{
		{"List element", "List(Wide)", "Small"},
		{"Set element", "Set(Wide)", "Small"},
		{"Iterable element", "Iterable(Wide)", "Small"},
		{"Map key", "Map(Wide, Small)", "Small, Small"},
		{"Map value", "Map(Small, Wide)", "Small, Small"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := filepath.Join(t.TempDir(), "forwarded_yield.brava")
			opts := flags{checkOnly: true, prove: true, stdlibPath: filepath.Join(root, "standard_source")}
			writeFile(t, src, strings.NewReplacer("SOURCE", tc.sourceType, "TARGET", tc.targetType).Replace(source))
			err := compile(src, opts)
			if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "RangeOverflow") {
				t.Fatalf("%v, want E_UNPROVEN for RangeOverflow", err)
			}
			sameType := strings.ReplaceAll(tc.sourceType, "Wide", "Small")
			writeFile(t, src, strings.NewReplacer("SOURCE", sameType, "TARGET", tc.targetType).Replace(source))
			if err := compile(src, opts); err != nil {
				t.Fatalf("same-type forwarding: %v", err)
			}
		})
	}
}

func TestProveForwardedRangeYieldBinding(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	for _, tc := range []struct {
		name, bounds string
		bad          bool
	}{
		{"outside", "8..12", true},
		{"inside", "8..10", false},
		{"empty", "12..8", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := filepath.Join(t.TempDir(), "forwarded_range.brava")
			writeFile(t, src, "type Small is 1..10\n\nfunction generate() yield Small is\n"+
				"    yield from "+tc.bounds+"\nend generate\n\nfunction main() is\nend main\n")
			err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join(root, "standard_source")})
			if tc.bad {
				if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "RangeOverflow") {
					t.Fatalf("%v, want E_UNPROVEN for RangeOverflow", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestProveDelegatedYieldBinding(t *testing.T) {
	src := filepath.Join(t.TempDir(), "delegated_yield.brava")
	const source = `type Small is 1..10
type Wide is 1..20

function source(value: Wide) yield Wide is
    yield value
end source

function generate(value: Wide) yield Small is
    yield from source(value)
end generate

function main() is
end main
`
	opts := flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")}
	writeFile(t, src, source)
	err := compile(src, opts)
	if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "RangeOverflow") {
		t.Fatalf("%v, want E_UNPROVEN for RangeOverflow", err)
	}
	writeFile(t, src, strings.ReplaceAll(source, "yield Small", "yield Wide"))
	if err := compile(src, opts); err != nil {
		t.Fatalf("same-type delegation: %v", err)
	}
}
