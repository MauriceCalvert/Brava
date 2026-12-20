package main

import "testing"

// TestHasUnhandledMarker exercises the finding-#222 guard both ways:
// clean IR passes, IR carrying the fabricated-no-op marker fails. The
// marker can no longer be produced by any real source (the lowerer
// defaults now panic), so the check is tested directly against synthetic
// IR strings rather than via a compiled fixture.
func TestHasUnhandledMarker(t *testing.T) {
	cases := []struct {
		name string
		ir   string
		want bool
	}{
		{
			name: "clean IR",
			ir: "define i64 @main() {\n" +
				"entry:\n" +
				"  %0 = add i64 1, 2\n" +
				"  ret i64 %0\n" +
				"}\n",
			want: false,
		},
		{
			name: "fabricated no-op (integer)",
			ir:   "  %0 = add i64 %x, 0 ; unhandled KW_XOR\n",
			want: true,
		},
		{
			name: "fabricated no-op (double)",
			ir:   "  %0 = fadd double %x, 0.0 ; unhandled\n",
			want: true,
		},
		{
			name: "fabricated no-op (i128 STARSTAR)",
			ir:   "  %0 = add i128 %x, 0 ; unhandled STARSTAR\n",
			want: true,
		},
		{
			name: "empty IR",
			ir:   "",
			want: false,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := hasUnhandledMarker(tc.ir); got != tc.want {
				t.Errorf("hasUnhandledMarker(%q) = %v, want %v", tc.ir, got, tc.want)
			}
		})
	}
}
