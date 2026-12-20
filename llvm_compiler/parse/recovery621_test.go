package parse

import (
	"testing"

	"bravac/diag"
)

// Finding #621: a statement-only construct in expression position, or a
// `when` with no enclosing `case`, yields exactly one diagnostic and
// parsing resumes in the same body.
func TestRecovery621OneDiagnostic(t *testing.T) {
	cases := []struct{ name, src, code string }{
		{"if expression", "function main() require none ensure none is\n    x: Index = if c Index(1) else Index(0) end if\n    y: Index = 2\nend main\n", "E_TYPE"},
		{"nested if expression", "function main() require none ensure none is\n    x: Index = if c if d 1 end if else 2 end if\n    y: Index = 2\nend main\n", "E_TYPE"},
		{"case expression", "function main() require none ensure none is\n    s: String = case d is\n        when A\n            \"a\"\n    end case\n    y: Index = 2\nend main\n", "E_TYPE"},
		{"stray when", "function main() require none ensure none is\n    when 1\n        y: Index = 2\n    z: Index = 3\nend main\n", "E1000"},
	}
	for _, tc := range cases {
		f, diags := Parse([]byte(tc.src), "t.brava")
		var errs []diag.Diagnostic
		for _, d := range diags {
			if d.Severity == diag.Error {
				errs = append(errs, d)
			}
		}
		if len(errs) != 1 || errs[0].Code != tc.code {
			t.Errorf("%s: want one %s, got:\n%s", tc.name, tc.code, diag.Report(errs, []byte(tc.src)))
			continue
		}
		if len(f.Decls) != 1 {
			t.Errorf("%s: want the one function declaration, got %d decls", tc.name, len(f.Decls))
		}
	}
}
