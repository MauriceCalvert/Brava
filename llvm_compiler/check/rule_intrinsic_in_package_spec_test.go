package check

import (
	"os"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// The runtime-only intrinsics are listed three times: the checker's table
// (runtimeOnlyIntrinsics), the lowerer's cases, and the spec's R-16-INTR-16
// table and its count in words. The spec is normative: the checker's table
// names exactly the spec's rows, and the prose count is their number
// (R12: the count read "fourteen" for fifteen rows after R10 and R11a
// each added one).
func TestRuntimeOnlyIntrinsicsMatchSpec(t *testing.T) {
	b, err := os.ReadFile("../../docs/spec/16_gateways.md")
	if err != nil {
		t.Fatalf("spec not found: %v", err)
	}
	s := string(b)
	i := strings.Index(s, "<!-- R-16-INTR-16")
	if i < 0 {
		t.Fatal("R-16-INTR-16 not found in 16_gateways.md")
	}
	s = s[i:]
	if j := strings.Index(s, "\n<!-- R-"); j > 0 {
		s = s[:j]
	}
	row := regexp.MustCompile("(?m)^[|] [`](brava[.][a-z_]+)[`]")
	var spec []string
	for _, m := range row.FindAllStringSubmatch(s, -1) {
		spec = append(spec, m[1])
	}
	var table []string
	for k := range runtimeOnlyIntrinsics {
		table = append(table, k)
	}
	sort.Strings(spec)
	sort.Strings(table)
	if strings.Join(spec, " ") != strings.Join(table, " ") {
		t.Errorf("spec rows %v, checker table %v", spec, table)
	}
	words := []string{"zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
		"eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen", "nineteen", "twenty",
		"twenty-one", "twenty-two", "twenty-three", "twenty-four", "twenty-five", "twenty-six", "twenty-seven", "twenty-eight", "twenty-nine", "thirty"}
	if len(spec) >= len(words) || !strings.Contains(s, "has "+words[len(spec)]+" further Brava-defined intrinsics") {
		t.Errorf("the R-16-INTR-16 prose does not say %d (%q)", len(spec), words[min(len(spec), len(words)-1)])
	}
}
