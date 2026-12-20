package check

import (
	"testing"

	"bravac/parse"
)

// SymbolForType must answer the declaring type symbol even when a
// variable declared with that type shares the TypeInfo pointer. The
// Symbols map is unordered, so a first-match walk returned the variable
// on some runs — the lowerer then looked up the layout of the variable's
// name and dropped a class field read to the runtime hashtable path
// (`mutable a: Countdown` broke `c.remaining` inside Countdown.next).
func TestSymbolForTypePrefersDeclaration(t *testing.T) {
	ti := &TypeInfo{Kind: TkClass}
	for i := 0; i < 50; i++ {
		cr := NewCheckResult()
		for j := 0; j < 8; j++ {
			cr.Symbols[&parse.IdentExpr{}] = &Symbol{Name: "a", Kind: SymVariable, Type: ti}
		}
		cr.Symbols[&parse.ClassDecl{}] = &Symbol{Name: "Countdown", Kind: SymType, Type: ti}
		if got := cr.SymbolForType(ti); got == nil || got.Name != "Countdown" {
			t.Fatalf("run %d: got %v, want the Countdown type symbol", i, got)
		}
	}
	// With no declaring symbol bound, any symbol of that type answers.
	cr := NewCheckResult()
	cr.Symbols[&parse.IdentExpr{}] = &Symbol{Name: "a", Kind: SymVariable, Type: ti}
	if got := cr.SymbolForType(ti); got == nil || got.Name != "a" {
		t.Fatalf("fallback: got %v", got)
	}
}
