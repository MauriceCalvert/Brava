package lower

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestSymbolTail(t *testing.T) {
	cases := []struct {
		sym             string
		ok, unknown     bool
		base            string
		baseSymbolWants string
	}{
		{"brava_steady", true, false, "brava_steady", "brava_steady"},
		{"brava_steady$own", true, false, "brava_steady", "brava_steady"},
		{"brava_steady.leaf", true, false, "brava_steady", "brava_steady"},
		{"brava_steady.nr.625", true, false, "brava_steady", "brava_steady"},
		{"brava_steady.vp.sret", true, false, "brava_steady", "brava_steady"},
		{"brava_steady.frame", true, false, "brava_steady", "brava_steady"},
		{"brava_steady$reuse.nr", true, false, "brava_steady", "brava_steady"},
		{"brava_steady$sole.0.2.leaf", true, false, "brava_steady", "brava_steady"},
		{"brava_steady.llvm.12345", true, false, "brava_steady", "brava_steady"},
		{"brava_steady.cold", true, false, "brava_steady", "brava_steady"},
		{"brava_steady$coro.resume", true, false, "brava_steady", "brava_steady$coro"},
		{"brava_steady.wat", false, true, "brava_steady", "brava_steady.wat"},
		{"brava_steady.nr.wat", false, true, "brava_steady", "brava_steady.nr.wat"},
		{"brava_steady2", false, false, "brava_steady", "brava_steady2"},
		{"brava_steadyx.nr", false, false, "brava_steady", "brava_steadyx"},
		{"brava_other", false, false, "brava_steady", "brava_other"},
	}
	for _, c := range cases {
		ok, unknown := SymbolTail(c.sym, c.base)
		if ok != c.ok || unknown != c.unknown {
			t.Errorf("SymbolTail(%q, %q) = %v, %v; want %v, %v", c.sym, c.base, ok, unknown, c.ok, c.unknown)
		}
		if got := BaseSymbol(c.sym); got != c.baseSymbolWants {
			t.Errorf("BaseSymbol(%q) = %q, want %q", c.sym, got, c.baseSymbolWants)
		}
	}
}

// TestVariantSuffixesAreTheTable: every variant the lowerer derives from a
// symbol is named by a Suffix constant of variants.go, so a reader of image
// symbols (the stack bound, the reachability report) that takes its list from
// there cannot miss one. No other file spells a variant suffix as a literal,
// and p6SymSuffix is called with a constant or a computed suffix only.
func TestVariantSuffixesAreTheTable(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	call := regexp.MustCompile(`p6SymSuffix\([^,()]*(?:\([^()]*\))?[^,()]*,\s*([^)]*)\)`)
	for _, f := range files {
		if strings.HasSuffix(f, "_test.go") || f == "variants.go" {
			continue
		}
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		text := string(src)
		for _, suffix := range variantSuffixes {
			if strings.Contains(text, `"`+suffix+`"`) || strings.Contains(text, `"`+suffix+`\"`) {
				t.Errorf("%s spells the variant suffix %q as a literal: use its Suffix constant", f, suffix)
			}
		}
		text = strings.ReplaceAll(text, "func p6SymSuffix(sym, suffix string)", "")
		for _, m := range call.FindAllStringSubmatch(text, -1) {
			arg := strings.TrimSpace(m[1])
			if !strings.HasPrefix(arg, "Suffix") && arg != "suffix" && !strings.HasPrefix(arg, "soleSuffix(") {
				t.Errorf("%s: p6SymSuffix is called with %s, not a Suffix constant of variants.go", f, arg)
			}
		}
	}
}
