package prove

import (
	"math/big"
	"testing"
)

func destrFact(name string) Lin {
	return Lin{C: big.NewInt(0), Ts: []term{{atom{X: name, Path: ".r1"}, big.NewInt(1)}, {atom{X: "x"}, big.NewInt(-1)}}}
}

func fieldDecl(x, tmp, field string) *Stmt {
	return &Stmt{K: SDecl, X: x, E: &Expr{K: EField, X: field, E: &Expr{K: EVar, X: tmp}}}
}

// TestDropDestrFacts: the facts over the hidden local of a destructuring are dropped after the
// last field declaration that reads it, not before (finding #1430).
func TestDropDestrFacts(t *testing.T) {
	fs := Facts{destrFact("destr__1"), destrFact("y")}
	first, second := fieldDecl("a", "destr__1", "r1"), fieldDecl("b", "destr__1", "r2")
	if got := dropDestrFacts(first, []*Stmt{second}, fs); len(got) != 2 {
		t.Errorf("facts dropped while the local is still read: %d left", len(got))
	}
	if got := dropDestrFacts(second, nil, fs); len(got) != 1 || got[0].Ts[0].A.X != "y" {
		t.Errorf("facts of the dead local kept: %d left", len(got))
	}
	other := &Stmt{K: SDecl, X: "c", E: &Expr{K: EVar, X: "y"}}
	if got := dropDestrFacts(other, nil, fs); len(got) != 2 {
		t.Errorf("a statement that reads no destructuring local dropped facts: %d left", len(got))
	}
}
