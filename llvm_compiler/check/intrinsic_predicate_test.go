package check

import "testing"

func TestIsIntrinsicallyResolvedQualified(t *testing.T) {
	cases := []struct {
		qualifier, member string
		want              bool
	}{
		// Math integer intrinsics — lowered without a Symbol.
		{"Math", "quotient", true},
		{"Math", "remainder", true},
		// Math members that are not intrinsic-handled: not whitelisted.
		{"Math", "sqrt", false},
		{"Math", "abs", false},
		// Other qualifiers with similarly named members must not leak.
		{"Hardware", "quotient", false},
		{"Core", "quotient", false},
		// Empty inputs must return false.
		{"", "quotient", false},
		{"Math", "", false},
	}
	for _, tc := range cases {
		got := isIntrinsicallyResolved(tc.qualifier, tc.member)
		if got != tc.want {
			t.Errorf("isIntrinsicallyResolved(%q, %q) = %v, want %v",
				tc.qualifier, tc.member, got, tc.want)
		}
	}
}

func TestIsIntrinsicallyResolvedIdent(t *testing.T) {
	cases := []struct {
		name string
		want bool
	}{
		// Privileged intrinsic with no package binding.
		{"method_address", true},
		// Panic members resolve only after `use Panic` (R-12-PRELUDE-3).
		{"register", false},
		{"set_exit_code", false},
		{"exit_code", false},
		// Arbitrary unknown names must not slip through.
		{"foo", false},
		{"unknown_function", false},
		{"_", false}, // §1 discard handled at NameBindStmt, not via predicate
		// Universe-bound bare-name builtins should not be on the predicate —
		// they resolve via universe lookup and the predicate is never
		// consulted. (Including them on the predicate would be harmless,
		// but the test pins the current contract.)
		{"reverse", false},
		// Empty input must return false.
		{"", false},
	}
	for _, tc := range cases {
		got := isIntrinsicallyResolvedIdent(tc.name)
		if got != tc.want {
			t.Errorf("isIntrinsicallyResolvedIdent(%q) = %v, want %v",
				tc.name, got, tc.want)
		}
	}
}
