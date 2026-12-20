package lower

// Finding #46: the six Bits intrinsics must lower at the call's storage
// width `retType`, not only i8. Brief 47 landed the i8 path; these tests
// guard the widening to i64 (Count / ranged Discrete subtypes such as
// Utf8's CodePoint) and a non-i8 bit_not mask.

import (
	"strings"
	"testing"

	"bravac/check"
)

// emitted returns the whole module IR for substring assertions. The
// shift arms split the current block (bounds-check panic vs ok), so a
// single-block view would miss the icmp/br emitted into the prior block.
func emitted(l *lowerer) string {
	return l.b.Mod.String()
}

// bitWidenCase exercises one binary Bits intrinsic at i64 width.
func bitWidenCase(t *testing.T, intrinsic, wantOp string) {
	t.Helper()
	l := newBareBuilder(t)
	got := l.lowerIntrinsicCall(
		intrinsic, "i64",
		[]value{{reg: "%a", ty: "i64"}, {reg: "%b", ty: "i64"}},
	)
	if got.ty != "i64" {
		t.Fatalf("%s: result ty = %q, want i64", intrinsic, got.ty)
	}
	if got == vZero {
		t.Fatalf("%s at i64 folded to vZero (the pre-#46 bug)", intrinsic)
	}
	ir := emitted(l)
	if !strings.Contains(ir, wantOp) {
		t.Errorf("%s: emitted IR missing %q\n%s", intrinsic, wantOp, ir)
	}
}

func TestBitsWidenAndI64(t *testing.T) {
	bitWidenCase(t, "brava.bit_and", "and i64 %a, %b")
}

func TestBitsWidenOrI64(t *testing.T) {
	bitWidenCase(t, "brava.bit_or", "or i64 %a, %b")
}

func TestBitsWidenXorI64(t *testing.T) {
	bitWidenCase(t, "brava.bit_xor", "xor i64 %a, %b")
}

func TestBitsWidenShlI64(t *testing.T) {
	bitWidenCase(t, "brava.shift_left", "shl i64 %a, %b")
}

func TestBitsWidenLshrI64(t *testing.T) {
	bitWidenCase(t, "brava.shift_right", "lshr i64 %a, %b")
}

// bit_not at a non-i8 width xors against the storage-width all-ones
// mask (-1), generalising the i8 0xFF.
func TestBitsWidenNotI64(t *testing.T) {
	l := newBareBuilder(t)
	got := l.lowerIntrinsicCall(
		"brava.bit_not", "i64", []value{{reg: "%a", ty: "i64"}},
	)
	if got.ty != "i64" {
		t.Fatalf("bit_not: result ty = %q, want i64", got.ty)
	}
	ir := emitted(l)
	if !strings.Contains(ir, "xor i64 %a, -1") {
		t.Errorf("bit_not i64: emitted IR missing mask\n%s", ir)
	}
}

// bit_not at i32 confirms the mask is width-generic (not hardcoded i8/i64).
func TestBitsWidenNotI32(t *testing.T) {
	l := newBareBuilder(t)
	got := l.lowerIntrinsicCall(
		"brava.bit_not", "i32", []value{{reg: "%a", ty: "i32"}},
	)
	if got.ty != "i32" {
		t.Fatalf("bit_not: result ty = %q, want i32", got.ty)
	}
	if !strings.Contains(emitted(l), "xor i32 %a, -1") {
		t.Errorf("bit_not i32: emitted IR missing mask\n%s", emitted(l))
	}
}

// bit_not over a bounded range narrower than its storage word masks to
// T'bits (= bit_length('last)), not the storage all-ones — so the
// complement stays in range. Flags = 0..255 stored i16 → mask 255.
func TestBitsNotSubWidthMask(t *testing.T) {
	l := newBareBuilder(t)
	ti := &check.TypeInfo{Kind: check.TkRange, Low: 0, High: 255}
	got := l.lowerIntrinsicCallTI(
		"brava.bit_not", "i16", ti, []value{{reg: "%a", ty: "i16"}},
	)
	if got.ty != "i16" {
		t.Fatalf("bit_not: result ty = %q, want i16", got.ty)
	}
	ir := emitted(l)
	if !strings.Contains(ir, "xor i16 %a, 255") {
		t.Errorf("bit_not 0..255/i16: want mask 255 (T'bits=8), got\n%s", ir)
	}
	if strings.Contains(ir, "xor i16 %a, -1") {
		t.Errorf("bit_not 0..255/i16 used storage all-ones (-1), would overflow\n%s", ir)
	}
}

// shift_left range-checks the shift amount against T'bits before the
// shl. Word16 = 0..65535 → T'bits 16, so the guard compares uge 16.
func TestBitsShiftBoundsCheck(t *testing.T) {
	l := newBareBuilder(t)
	ti := &check.TypeInfo{Kind: check.TkRange, Low: 0, High: 65535}
	l.lowerIntrinsicCallTI(
		"brava.shift_left", "i16", ti,
		[]value{{reg: "%a", ty: "i16"}, {reg: "%amt", ty: "i64"}},
	)
	ir := emitted(l)
	if !strings.Contains(ir, "icmp uge i64 %amt, 16") {
		t.Errorf("shift_left: want bound check against T'bits=16, got\n%s", ir)
	}
	if !strings.Contains(ir, "shl i16 %a,") {
		t.Errorf("shift_left: want shl i16 after the check, got\n%s", ir)
	}
}

func TestSignedBitsUsesRepresentationWidth(t *testing.T) {
	ti := &check.TypeInfo{Kind: check.TkRange, Low: -4, High: 3, BoundsExact: true}
	for _, op := range []string{"brava.shift_left", "brava.shift_right"} {
		t.Run(op, func(t *testing.T) {
			l := newBareBuilder(t)
			l.lowerIntrinsicCallTI(op, "i8", ti, []value{{reg: "%a", ty: "i8"}, {reg: "%amt", ty: "i64"}})
			if ir := emitted(l); !strings.Contains(ir, "icmp uge i64 %amt, 3") {
				t.Fatalf("want bound check against T'bits=3, got\n%s", ir)
			}
		})
	}
	wide := newBareBuilder(t)
	wide.lowerIntrinsicCallTI("brava.shift_right", "i8", ti, []value{{reg: "%a", ty: "i8"}, {reg: "%amt", ty: "i128"}})
	if ir := emitted(wide); !strings.Contains(ir, "icmp uge i128 %amt, 3") {
		t.Fatalf("shift amount must be checked before truncating, got\n%s", ir)
	}
	l := newBareBuilder(t)
	l.lowerIntrinsicCallTI("brava.bit_not", "i8", ti, []value{{reg: "%a", ty: "i8"}})
	if ir := emitted(l); !strings.Contains(ir, "xor i8 %a, -1") {
		t.Fatalf("signed complement must preserve sign extension, got\n%s", ir)
	}
}

// Regression guard: the i8 path remains byte-identical to brief 47's IR.
func TestBitsI8Unchanged(t *testing.T) {
	l := newBareBuilder(t)
	l.lowerIntrinsicCall(
		"brava.bit_and", "i8",
		[]value{{reg: "%a", ty: "i8"}, {reg: "%b", ty: "i8"}},
	)
	if !strings.Contains(emitted(l), "and i8 %a, %b") {
		t.Errorf("i8 bit_and IR drifted from brief 47\n%s", emitted(l))
	}
	l2 := newBareBuilder(t)
	l2.lowerIntrinsicCall("brava.bit_not", "i8", []value{{reg: "%a", ty: "i8"}})
	if !strings.Contains(emitted(l2), "xor i8 %a, -1") {
		t.Errorf("i8 bit_not IR drifted from brief 47\n%s", emitted(l2))
	}
}
