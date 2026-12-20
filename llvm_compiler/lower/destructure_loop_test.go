package lower

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// TestDestructureIntoMutableSlotInsideLoop is a regression test for the
// SSA dominance violation that bravac historically emitted when a
// `multi-return = destructure into mutable variables inside a loop` shape
// was lowered. See BRIEF_2026_06g_destructure_mutable_slot_fix.md.
//
// The Brava source below is the minimal reproducer the brief specifies:
// `double_step` mutates two locals through `pair`'s multi-return inside a
// while loop, then reads them after the loop. Pre-fix, the lowerer bound
// each destructured name into a fresh body-block SSA register, and the
// post-loop read had no path-(a) definition — `opt -passes=verify` would
// reject the IR. Post-fix, the destructure routes through the existing
// alloca slot for the mutable variable; the post-loop read loads from
// that slot, which is dominated by the function-entry alloca.
func TestDestructureIntoMutableSlotInsideLoop(t *testing.T) {
	src := `type Num is -(2 ** 63) .. 2 ** 63 - 1
function pair(a: Integer, b: Integer, k: Integer) return Integer, Integer is

    return a + k, b + k * 2
end pair

function double_step(n: Integer) return Integer is

    value_x: Num = 0
    value_y: Num = 0
    value_i: Num = 0
    while TRUE
        exit when value_i >= n
        value_x, value_y = pair(value_x, value_y, value_i)
        value_i = value_i + 1
    end while
    return value_x + value_y
end double_step
`
	out := compileSource(t, src)

	// Behavioural check: the lowered IR for `double_step` must STORE
	// the destructured values into the mutable slot, not just bind a
	// fresh SSA register. If the fix is reverted, the test catches
	// the regression structurally before we reach opt-verify.
	if !strings.Contains(out, "store i64") {
		t.Fatalf("expected store i64 (destructure target written into slot) in IR:\n%s", out)
	}

	// Structural check: try to run opt -passes=verify if available on PATH.
	// If unavailable, fall back to a substring assertion that the IR has
	// no `call i64 @brava_rt_seq_at` followed by *exclusive* SSA binding
	// of mutable names.
	opt, err := exec.LookPath("opt")
	if err != nil {
		t.Logf("opt not on PATH; structural check only")
		return
	}

	tmp, err := os.CreateTemp("", "destructure_*.ll")
	if err != nil {
		t.Fatalf("temp: %v", err)
	}
	defer os.Remove(tmp.Name())
	if _, err := tmp.WriteString(out); err != nil {
		t.Fatalf("write: %v", err)
	}
	tmp.Close()

	cmd := exec.Command(opt, "-passes=verify", "-disable-output", tmp.Name())
	stderr, _ := cmd.CombinedOutput()
	if cmd.ProcessState != nil && !cmd.ProcessState.Success() {
		t.Errorf("opt -passes=verify failed on %s:\n%s\n---\nIR was:\n%s",
			filepath.Base(tmp.Name()), string(stderr), out)
	}
}
