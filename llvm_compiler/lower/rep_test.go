package lower

import (
	"testing"

	"bravac/check"
	"bravac/lower/facts"
)

// TestRepOf: the kinds whose representation needs no program state.
func TestRepOf(t *testing.T) {
	l := &lowerer{}
	i64 := &check.TypeInfo{Kind: check.TkRange}
	list := &check.TypeInfo{Kind: check.TkSequence, Elem: i64}
	cases := []struct {
		ti   *check.TypeInfo
		want facts.Rep
	}{
		{nil, facts.RepUnknown},
		{i64, facts.Scalar},
		{&check.TypeInfo{Kind: check.TkBoolean}, facts.Scalar},
		{list, facts.Box},
		{&check.TypeInfo{Kind: check.TkFunc}, facts.FnRecord},
		{&check.TypeInfo{Kind: check.TkTypeParam}, facts.Poly},
		{&check.TypeInfo{Kind: check.TkRef, Elem: i64}, facts.Opt},
		{&check.TypeInfo{Kind: check.TkRef, Elem: list}, facts.OptBox},
		{&check.TypeInfo{Kind: check.TkRef, Elem: &check.TypeInfo{Kind: check.TkRef, Elem: list}}, facts.OptBox},
		{&check.TypeInfo{Kind: check.TkRef, Elem: &check.TypeInfo{Kind: check.TkByte}, RawAddress: true}, facts.RepUnknown},
		{&check.TypeInfo{Kind: check.TkUnit}, facts.RepUnknown},
		{&check.TypeInfo{Kind: check.TkContract}, facts.RepUnknown},
	}
	for i, c := range cases {
		if got := l.repOf(c.ti); got != c.want {
			t.Errorf("case %d (%s): got %s, want %s", i, typeName(c.ti), got, c.want)
		}
	}
	l.cr = &check.CheckResult{RuntimeUnit: true}
	if got := l.repOf(&check.TypeInfo{Kind: check.TkRef, Elem: &check.TypeInfo{Kind: check.TkByte}, RawAddress: true}); got != facts.Raw {
		t.Errorf("runtime raw address: got %s, want Raw", got)
	}
}
