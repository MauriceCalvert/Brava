package parse

import "testing"

// An ordinary literal that starts and ends with three quotes is not a
// triple-quoted string: its doubled quotes are escapes (R-01-CHAR_STR-2).
func TestStringLiteralBodyOrdinaryQuoteRuns(t *testing.T) {
	cases := map[string]string{
		`""""`:          `"`,
		`""""""`:        `""`,
		`""" """`:       `" "`,
		`"""a"""`:       `"a"`,
		`"] """`:        `] "`,
		`f""""""`:       `""`,
		"\"\"\"\n  x\n  \"\"\"": "x",
	}
	for in, want := range cases {
		if got := StringLiteralBody(in); got != want {
			t.Errorf("StringLiteralBody(%q) = %q, want %q", in, got, want)
		}
	}
}
