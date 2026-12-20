package lower

import (
	"strings"
	"testing"
)

// TestLowerNarrowedAtTParam — brief 55 (finding #44 gap H1).
// A function taking `@Index` and narrowing via `if ref?` must read
// the parameter's payload via `extractvalue ... 1`, not `zext` which
// LLVM rejects as an invalid cast from struct to scalar. The call
// site must also wrap the i64 arg in the `{i1, i64}` struct so the
// callee's i1 present-flag is well-defined.
func TestLowerNarrowedAtTParam(t *testing.T) {
	out := compileSource(t, `use Memory
use Io
type Index is 0..999

function read(ref: @Index) return Index require none ensure none is
    if ref?
        return ref
    end if
    return Index(0)
end read

function main() require none ensure none is
    value_a: @Index = Index(7)
    value_n: Index  = read(value_a)
    if value_n == Index(7)
        Io.print_line("ok")
    end if
end main
`)
	body := extractFunctionBody(out, "@brava_read")
	if body == "" {
		t.Fatalf("missing brava_read body:\n%s", out)
	}
	// Narrowed return: payload extract, not zext.
	if !strings.Contains(body, "extractvalue {i1, i64}") {
		t.Errorf("narrowed @T param read must extractvalue {i1, i64} payload:\n%s", body)
	}
	if strings.Contains(body, "zext {i1, i64}") {
		t.Errorf("narrowed @T param read must not emit zext on struct:\n%s", body)
	}
	// Call site must wrap the i64 arg in the {i1, i64} struct.
	mainBody := extractFunctionBody(out, "@brava_main")
	if mainBody == "" {
		t.Fatalf("missing brava_main body:\n%s", out)
	}
	if !strings.Contains(mainBody, "insertvalue {i1, i64} zeroinitializer, i1 true, 0") {
		t.Errorf("call site must wrap T arg as {i1, T} present-value:\n%s", mainBody)
	}
}

// TestLowerNarrowedAtTLocal — control case (brief 55).
// `@Index` local inside main, narrowed by `if ref?`, must still
// compile and use the narrowed payload. Local `@T` initialisers fold
// to raw scalars under current lowering, so the narrowed read returns
// the scalar directly with no extractvalue/zext on a struct.
func TestLowerNarrowedAtTLocal(t *testing.T) {
	out := compileSource(t, `use Memory
use Io
type Index is 0..999

function main() require none ensure none is
    current: @Index = Index(5)
    total: Index = Index(0)
    if current?
        total = current + Index(1)
    end if
    if total == Index(6)
        Io.print_line("ok")
    end if
end main
`)
	body := extractFunctionBody(out, "@brava_main")
	if body == "" {
		t.Fatalf("missing brava_main body:\n%s", out)
	}
	// No malformed struct-zext anywhere.
	if strings.Contains(body, "zext {i1, i64}") {
		t.Errorf("local narrowing must not emit zext on struct:\n%s", body)
	}
	// Narrowed read inside the guard feeds an add — confirm.
	// (Plain `add`, or the overflow-checked sadd when the operand's worst
	// case is unknown — finding #453.)
	if !strings.Contains(body, "add ") && !strings.Contains(body, "sadd.with.overflow") {
		t.Errorf("narrowed local should feed arithmetic in the guarded block:\n%s", body)
	}
}

// TestLowerEarlyExitNarrowedAtTParamArithmetic — brief 55: the
// early-exit narrowing form (`if not ref? return end if; ref + ...`)
// reads `ref` from a function parameter slot that the lowerer types
// as `{i1, T}`. Without operand-shape folding, the arithmetic emits
// `add {i1, i64} %ref, %x` which LLVM rejects. The fix unfolds the
// struct operand to its payload type at the binary-op type-selection
// site so the existing coerce machinery extracts field 1.
func TestLowerEarlyExitNarrowedAtTParamArithmetic(t *testing.T) {
	out := compileSource(t, `use Memory
use Io
type Index is 0..999

function get_or_zero(ref: @Index) return Index require none ensure none is
    if not ref?
        return Index(0)
    end if
    return ref + Index(1)
end get_or_zero

function main() require none ensure none is
    value_n: Index = get_or_zero(Index(4))
    if value_n == Index(5)
        Io.print_line("ok")
    end if
end main
`)
	body := extractFunctionBody(out, "@brava_get_or_zero")
	if body == "" {
		t.Fatalf("missing brava_get_or_zero body:\n%s", out)
	}
	if !strings.Contains(body, "extractvalue {i1, i64}") {
		t.Errorf("narrowed param arithmetic must extract payload:\n%s", body)
	}
	// Negative: no struct-operand arithmetic.
	for _, op := range []string{"add {i1, i64}", "sub {i1, i64}", "mul {i1, i64}"} {
		if strings.Contains(body, op) {
			t.Errorf("arithmetic on struct operand %q must not appear:\n%s", op, body)
		}
	}
}
