package main

import (
	"strings"
	"testing"
)

// Finding #265: the lowerer's diagnostics (l.errors) were structurally
// dropped — no driver path read them, so every l.errorf fold compiled
// silently and went wrong at runtime. The driver now reads them via
// lower.LowerWithTargetErrors and, under --warn-lowering, surfaces each as a
// W_LOWER warning. lowerWarningLines is the format boundary; these tests pin
// it without needing a folding compile (the ramp is driving those to zero,
// so a test that depended on one staying broken would itself rot).

func TestLowerWarningLinesEmpty(t *testing.T) {
	if got := lowerWarningLines("t.brava", nil); got != nil {
		t.Fatalf("no diagnostics should yield no lines, got %v", got)
	}
	if got := lowerWarningLines("t.brava", []string{}); got != nil {
		t.Fatalf("empty diagnostics should yield no lines, got %v", got)
	}
}

func TestLowerWarningLinesFormat(t *testing.T) {
	diags := []string{
		`lowerCall: unknown function "N"`,
		`lowerIdent: unresolved name "Score"`,
	}
	lines := lowerWarningLines("standard_source/Query/query.brava", diags)
	if len(lines) != len(diags) {
		t.Fatalf("want %d lines, got %d: %v", len(diags), len(lines), lines)
	}
	for i, line := range lines {
		if !strings.HasPrefix(line, "standard_source/Query/query.brava: warning [W_LOWER]: ") {
			t.Errorf("line %d missing path/code prefix: %q", i, line)
		}
		if !strings.HasSuffix(line, diags[i]) {
			t.Errorf("line %d should carry the raw message %q: %q", i, diags[i], line)
		}
	}
}

// Finding #289 flip: the default surfacing is the hard E_LOWER shape.
// lowerErrorLines is the format boundary, mirroring lowerWarningLines.
func TestLowerErrorLinesEmpty(t *testing.T) {
	if got := lowerErrorLines("t.brava", nil); got != nil {
		t.Fatalf("no diagnostics should yield no lines, got %v", got)
	}
}

func TestLowerErrorLinesFormat(t *testing.T) {
	diags := []string{
		`lowerCall: unknown function "digit"`,
		`lowerIdent: unresolved name "channel"`,
	}
	lines := lowerErrorLines("verification/tests/core/17_library/R-17-PARSE-3/pos_leftmost_longest.brava", diags)
	if len(lines) != len(diags) {
		t.Fatalf("want %d lines, got %d: %v", len(diags), len(lines), lines)
	}
	for i, line := range lines {
		if !strings.HasPrefix(line, "verification/tests/core/17_library/R-17-PARSE-3/pos_leftmost_longest.brava: error [E_LOWER]: ") {
			t.Errorf("line %d missing path/code prefix: %q", i, line)
		}
		if !strings.HasSuffix(line, diags[i]) {
			t.Errorf("line %d should carry the raw message %q: %q", i, diags[i], line)
		}
	}
}
