package lower

import (
	"strings"
	"testing"
)

func TestMutableLoanSignatureRequiresCheckedRules(t *testing.T) {
	const src = `type Counter is 0..255
function advance(mutable value: Counter) is
    value = 1
end advance

function main() is
    mutable count: Counter = 0
    advance(mutable count)
end main
`
	tests := []struct {
		name    string
		compile func(*testing.T, string) string
		argType string
	}{
		{"checked user unit", compileSource, "ptr noalias nonnull noundef dereferenceable(8) align 8"},
		{"imported or Core unit", compileStdlibSource, "ptr"},
		{"compiler-private runtime unit", compileRuntimeSource, "ptr"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			out := tt.compile(t, src)
			for _, line := range strings.Split(out, "\n") {
				if !strings.HasPrefix(line, "define ") || (!strings.Contains(line, "advance(") && !strings.Contains(line, "advance.nr(")) {
					continue
				}
				want := "(" + tt.argType + " " + paramReg("value") + ")"
				if !strings.Contains(line, want) {
					t.Fatalf("want %q in signature, got %q", want, line)
				}
				return
			}
			t.Fatal("advance definition missing")
		})
	}
}
