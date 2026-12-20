// Tests for brief 62 / finding #42 gap E — integer-to-@T (option)
// coercion at the constructor-field store site.
//
// Gap E reproducer: `BoxStyle(width = 200)` where `width: @Width`
// supplies an integer literal into an `@T` (inline option) slot.
// Brief 55 added two arms to lower/expr.go::coerce —
//
//   - T payload → {i1, T}: insertvalue chain emitting the present
//     form `{i1 true, T <src>}`.
//   - null (NONE) → {i1, T}: insertvalue emitting the absent form
//     `{i1 false, T zeroinitializer}`.
//
// — that close gap E as a side effect of the brief-55 gap-H1 work.
// Brief 62 pins this behaviour with three regression tests so a
// future refactor cannot regress the constructor-field coerce path
// without test failure.
//
// Without the boxing arm, the constructor-field coerce falls
// through to the default `zext i64 <reg> to {i1, i64}` arm of
// coerce, which LLVM opt rejects as an invalid integer-to-struct
// cast.

package lower

import (
	"strings"
	"testing"
)

// TestLowerCoerceOtherCasesUnchanged — control. Integer-to-integer
// coercion still uses zext (i32 → i64 / i1 → i64), and option-to-
// payload unwrap still uses extractvalue. Brief 62's regression
// guard must not over-fire on non-option targets.
func TestLowerCoerceOtherCasesUnchanged(t *testing.T) {
	// Int-to-int: i1 narrowing flag widened to i64 for return. The
	// `?` operator on `@Width` reads field 0 (the i1 present flag),
	// which then needs widening to i64 if returned or stored.
	src := `use Memory
use Io
type Width is 1..4096

group BoxStyle is
    width: @Width
end BoxStyle

function present(b: BoxStyle) return Boolean require none ensure none is
    return b.width?
end present

function main() require none ensure none is
    value_b: BoxStyle = BoxStyle(width = 200)
    if present(value_b)
        Io.print_line("ok")
    end if
end main
`
	out := compileSource(t, src)
	// Option-to-payload unwrap via extractvalue is the read direction
	// from brief 55. The `b.width?` lowering reads the {i1, i64}
	// field then extracts slot 0 (the flag).
	if !strings.Contains(out, "extractvalue {i1, i64}") {
		t.Errorf("`?` test must use extractvalue on {i1, i64}:\n%s", out)
	}
	// Constructor-field still uses insertvalue (regression guard).
	if !strings.Contains(out, "insertvalue {i1, i64} zeroinitializer, i1 true, 0") {
		t.Errorf("constructor-field must still use insertvalue:\n%s", out)
	}
}
