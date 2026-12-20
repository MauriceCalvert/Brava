package core

import (
	"strings"
	"testing"
)

// TestProveQualifiedConversion: a package-qualified type conversion
// (`Hardware.Uint32(x)`, finding #826) is the checked range binding of
// R-02-CONV-2: accepted when x is proven in the target range, rejected
// with RangeOverflow otherwise.
func TestProveQualifiedConversion(t *testing.T) {
	const tmpl = `gateway G is
use Hardware
type Big is 0..10_000_000_000

function func_f(a: Big) return Hardware.Uint32 require a <= LIMIT ensure none is
    return Hardware.Uint32(a)
end func_f
end G
`
	if got := proveSrc(t, strings.Replace(tmpl, "LIMIT", "4_294_967_295", 1)); len(got) != 0 {
		t.Errorf("in range: got %q, want no failure", got)
	}
	got := strings.Join(proveSrc(t, strings.Replace(tmpl, "LIMIT", "4_294_967_296", 1)), " | ")
	if !strings.Contains(got, "RangeOverflow") {
		t.Errorf("out of range: got %q, want a RangeOverflow", got)
	}
}
