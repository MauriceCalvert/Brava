package facts

import "testing"

// TestCheckKeepUntilF8: the allow-list is empty, so every check keeps its
// panic (7.2); a check outside the proof's translation stays Keep even on
// the list; a check without a kind is the lowerer's error.
func TestCheckKeepUntilF8(t *testing.T) {
	for k := CheckRange; k <= CheckUnbacked; k++ {
		if got := Check(CheckSite{Kind: k}); got != Keep {
			t.Errorf("%s: form %d before F8, want Keep", k, got)
		}
		if k.String() == "unknown" {
			t.Errorf("kind %d has no name", int(k))
		}
	}
	restore := TestProofGuard(CheckIndex)
	if Check(CheckSite{Kind: CheckIndex}) != ProofGuarded {
		t.Error("an allowed kind is not ProofGuarded")
	}
	if Check(CheckSite{Kind: CheckIndex, Untranslated: true}) != Keep {
		t.Error("an untranslated site is ProofGuarded")
	}
	if Check(CheckSite{Kind: CheckRange}) != Keep {
		t.Error("a kind off the list is ProofGuarded")
	}
	restore()
	if Check(CheckSite{Kind: CheckIndex}) != Keep {
		t.Error("restore left the kind on the list")
	}
	defer func() {
		if recover() == nil {
			t.Error("a check without a kind did not panic")
		}
	}()
	Check(CheckSite{})
}

// TestNeverGuardedKinds: the kinds 7.2 keeps, an unbacked check among them
// (finding #2380), stay Keep even when put on the allow-list.
func TestNeverGuardedKinds(t *testing.T) {
	kinds := []CheckKind{CheckRequire, CheckShift, CheckFloat, CheckLimit,
		CheckExternalEnsure, CheckResource, CheckUnbacked}
	restore := TestProofGuard(kinds...)
	defer restore()
	for _, k := range kinds {
		if got := Check(CheckSite{Kind: k}); got != Keep {
			t.Errorf("%s: form %d on the list, want Keep", k, got)
		}
	}
}
