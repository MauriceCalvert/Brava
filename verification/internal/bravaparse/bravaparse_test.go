package bravaparse

import (
	"os"
	"path/filepath"
	"testing"
)

func TestParseFile(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "t.brava")
	body := `--@test_id: T-1
--@requirement: REQ-A-1
--@kind: Requirement
--@category: Normal
--@expect: compile-pass

package Thing
`
	if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
		t.Fatal(err)
	}
	h, err := ParseFile(p)
	if err != nil {
		t.Fatal(err)
	}
	if len(h.Directives) != 5 {
		t.Fatalf("want 5 directives, got %d", len(h.Directives))
	}
	if v, ok := h.First("test_id"); !ok || v != "T-1" {
		t.Fatalf("test_id: got %q ok=%v", v, ok)
	}
}

func TestParseMissingColon(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "t.brava")
	os.WriteFile(p, []byte("--@broken no colon here\n"), 0o644)
	if _, err := ParseFile(p); err == nil {
		t.Fatal("expected error on missing colon")
	}
}
