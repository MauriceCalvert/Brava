package core

import (
	"strings"
	"testing"

	"bravac/diag"
)

// TestTranslateIntPowAndBases (finding #1366): integer `**` (a literal
// exponent is `pow n`, a run-time one `ipow`), `**=` and the 0x / 0b / 0o
// integer literals translate in the run mode; none is E_CORE_UNSUPPORTED.
func TestTranslateIntPowAndBases(t *testing.T) {
	out, ds := translateSrc(t, `
type Big is 0..1_000_000
type Expo is 0..10

function main() require none ensure none is
    expo: Expo = 10
    three_pow: Big = 3 ** expo
    two_pow: Big = 2 ** 10
    hex_val: Big = 0xA5
    bin_val: Big = 0b1111_1111_1111 + 1
    oct_val: Big = 0o12
    oct_val **= 2
    assert three_pow == 59049 and two_pow == 1024
    assert hex_val == 165 and bin_val == 4096 and oct_val == 100
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"ipow"`, `"pow"`} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	runLean(t, out, "returned")
}
