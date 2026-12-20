package core

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestProveNestedLoanEntrySnapshot(t *testing.T) {
	path := filepath.Join("..", "..", "verification", "scenarios", "debugging", "live_nested_contract_loan_edits.brava")
	source, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if got := proveSrc(t, string(source)); len(got) != 0 {
		t.Fatalf("return of an unchanged loan field: %v", got)
	}
	wrong := strings.Replace(string(source), "value'old.level.value == 7", "value'old.level.value == 8", 1)
	if got := strings.Join(proveSrc(t, wrong), " | "); !strings.Contains(got, "AssertError") {
		t.Fatalf("incorrect entry value: %s", got)
	}
}
