package lower

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"strings"
)

// W6 of docs/spec/design/rc_reliability.md section 3, no hand-written runtime (D-RC-19): the
// build fails if any hand-written `.ll` is linked. The runtime is Brava
// source compiled through the OIR like every other unit, so W3 and W4 cover
// all of it; the only code below Brava is the intrinsics, each one LLVM
// instruction on a closed list (R-16-INTR: the `brava.*` bindings and the
// `llvm.*` names), and the platform's own functions it calls (kernel32,
// ntdll's stack probe: an OS boundary, not code of the project).
//
// The check is a seal. bravac seals every module it writes (SealModule): its
// last line is `; brava-seal sha256:<hex>`, the hash of every byte before
// it. CheckSeal accepts exactly such a module, so a module bravac did not
// emit (a hand-written `.ll`), or one changed after emission (a fragment
// spliced in, a line edited), fails it. It runs where a module enters a
// link: rt.bat and rt_debug.bat check the runtime's module before opt
// (bravac --store-check, with W1 and W2), and the driver checks the module
// behind every object it links (cmd/bravac linkAll).

const sealPrefix = "; brava-seal sha256:"

// SealModule returns the module text with its seal appended.
func SealModule(ll string) string {
	if !strings.HasSuffix(ll, "\n") {
		ll += "\n"
	}
	sum := sha256.Sum256([]byte(ll))
	return ll + sealPrefix + hex.EncodeToString(sum[:]) + "\n"
}

// CheckSeal reports why the module text is not one bravac emitted, or nil.
func CheckSeal(ll string) error {
	body := strings.TrimSuffix(ll, "\n")
	i := strings.LastIndex(body, "\n")
	last := body[i+1:]
	if !strings.HasPrefix(last, sealPrefix) {
		return fmt.Errorf("W6: the module is not bravac's output (no seal): a hand-written .ll is never linked (D-RC-19)")
	}
	sum := sha256.Sum256([]byte(body[:i+1]))
	if strings.TrimSpace(strings.TrimPrefix(last, sealPrefix)) != hex.EncodeToString(sum[:]) {
		return fmt.Errorf("W6: the module was changed after bravac emitted it (its seal does not match): a hand-written .ll is never linked (D-RC-19)")
	}
	return nil
}
