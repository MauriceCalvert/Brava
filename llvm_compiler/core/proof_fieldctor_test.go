package core

import (
	"strings"
	"testing"
)

// TestProveFieldCtor: a call of a class constructor that only assigns each
// field a parameter of its type, on a variable of that type, reads in proof
// mode as the record of its arguments (fieldCtor, finding #843), so an
// ensure over the field is proven from what is known of the argument; an
// argument not known to satisfy it still fails.
func TestProveFieldCtor(t *testing.T) {
	src := func(req string) string {
		return `type Count1k is 0..1000

class Box
public
    function low(b: Box) return Boolean require none ensure none is
        return b.count_field <= 500
    end low

    function make(x: Count1k) return Box
        require ` + req + ` ensure low(make'result) is
        return Box(x)
    end make
private
    constructor Box(value: Count1k)
        require none
    is
        count_field = value
    end Box

    count_field: Count1k
end Box

function main() require none ensure none is
end main
`
	}
	if got := strings.Join(proveSrc(t, src("x <= 500")), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
	got := strings.Join(proveSrc(t, src("x <= 501")), " | ")
	if !strings.Contains(got, "AssertError: ensure") {
		t.Errorf("reject: got %q", got)
	}
}
