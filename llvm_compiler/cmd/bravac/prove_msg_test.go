package main

import "testing"

func TestDisplayMsgDropsExtInstances(t *testing.T) {
	in := "AssertError: require defines'ext2(m, name) of group'ext1 at this call"
	want := "AssertError: require defines(m, name) of group at this call"
	if got := displayMsg(in); got != want {
		t.Errorf("displayMsg = %q, want %q", got, want)
	}
}

func TestDisplayMsgNamesFunctionValueCallees(t *testing.T) {
	in := "RangeOverflow at argument p1 of sig'gv'bbd91a15: computed 6..15 against 1..10"
	want := "RangeOverflow at argument 1 of gv: computed 6..15 against 1..10"
	if got := displayMsg(in); got != want {
		t.Errorf("displayMsg = %q, want %q", got, want)
	}
}
