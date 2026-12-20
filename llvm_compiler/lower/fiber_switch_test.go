package lower

import "testing"

// brava.stack_switch lowers on x86-64 Linux and Windows (a task's fiber on
// each, R-13-FIBER-1) and on no other target.
func TestStackSwitchTargets(t *testing.T) {
	cases := []struct {
		triple string
		ok     bool
	}{
		{"", true},
		{"x86_64-pc-windows-msvc", true},
		{"x86_64-unknown-linux-gnu", true},
		{"aarch64-unknown-linux-gnu", false},
		{"x86_64-apple-darwin", false},
		{"i686-pc-windows-msvc", false},
	}
	for _, c := range cases {
		func() {
			defer func() {
				if r := recover(); (r == nil) != c.ok {
					t.Errorf("%q: ok=%v, recovered %v", c.triple, c.ok, r)
				}
			}()
			(&lowerer{targetTriple: c.triple}).requireX86("brava.stack_switch")
		}()
	}
}
