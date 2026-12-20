package lower

import (
	"math/big"
	"testing"

	"bravac/lower/facts"
)

// TestBoundsKind: a bound check against a storage word is the
// representation's limit (always kept); a declared range's is a range
// binding (finding #2380).
func TestBoundsKind(t *testing.T) {
	w := func(s string) *big.Int { v, _ := new(big.Int).SetString(s, 10); return v }
	cases := []struct {
		lo, hi string
		want   facts.CheckKind
	}{
		{"-9223372036854775808", "9223372036854775807", facts.CheckLimit},
		{"0", "18446744073709551615", facts.CheckLimit},
		{"-170141183460469231731687303715884105728", "170141183460469231731687303715884105727", facts.CheckLimit},
		{"0", "170141183460469231731687303715884105727", facts.CheckLimit},
		{"0", "100", facts.CheckRange},
		{"-128", "127", facts.CheckRange},
	}
	for _, c := range cases {
		if got := boundsKind(w(c.lo), w(c.hi)); got != c.want {
			t.Errorf("%s..%s: %s, want %s", c.lo, c.hi, got, c.want)
		}
	}
}
