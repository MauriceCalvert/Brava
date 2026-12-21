package lower

import (
	"strings"
	"testing"
)

// storeThreadSource reads the thread's Store words twice, with a call in
// between (the runtime's fibers resume on another worker after a call that
// blocks).
const storeThreadSource = `use Memory

function store_thread() return @Byte is intrinsic "brava.store_thread"
function store_i64(p: @Byte, v: Integer) is intrinsic "brava.store_i64"

function pause_f(p: @Byte) is
    store_i64(p, 1)
end pause_f

function func_f(p: @Byte) is
    first: @Byte = store_thread()
    store_i64(first, 1)
    pause_f(p)
    second: @Byte = store_thread()
    store_i64(second, 2)
end func_f
`

// TestStoreThreadAddressIsFreshAndInline pins the two properties of the
// helper behind brava.store_thread (findings #2824 and #3011):
//
//   - fresh: every call looks the address up again. llvm.threadlocal.address
//     is a pure value LLVM merges, so its call carries an operand bundle
//     whose value is the result of an asm with side effects; without that,
//     the code after a call that blocks used the address of the thread the
//     fiber had left (an intermittent crash, 37 runs of 40 in the probe of
//     #3011);
//   - inline: the helper is alwaysinline, never a call of its own. A noinline
//     helper put a call on every acquire, free and release of the Store,
//     16 % of AWFY Storage.
func TestStoreThreadAddressIsFreshAndInline(t *testing.T) {
	out := compileRuntimeSource(t, storeThreadSource)
	helper := irFunction(t, out, "brava_store_thread_addr")
	if !strings.Contains(out, "@brava_store_thread_addr() alwaysinline") {
		t.Errorf("the helper is not alwaysinline:\n%s", helper)
	}
	if strings.Contains(out, "@brava_store_thread_addr() noinline") {
		t.Errorf("the helper is noinline: a call on every Store operation (#3011):\n%s", helper)
	}
	if !strings.Contains(helper, "asm sideeffect") || !strings.Contains(helper, `[ "brava.thread"(i64 %k) ]`) {
		t.Errorf("the thread-local address is not tied to a per-call asm value (#2824):\n%s", helper)
	}
	body := irFunction(t, out, "func_f.nr")
	if n := strings.Count(body, "call ptr @brava_store_thread_addr()"); n != 2 {
		t.Errorf("func_f calls the helper %d times, want 2:\n%s", n, body)
	}
}
