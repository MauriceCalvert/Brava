package specextract

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func mkrepo(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for rel, body := range files {
		full := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

func TestLoadSpecHappy(t *testing.T) {
	root := mkrepo(t, map[string]string{
		// Bracket and HTML-comment tag forms intentionally mixed —
		// specextract must accept both per practice in the live spec.
		"docs/spec/01_lexical.md": "# Lexical\n\n" +
			"[R-01-COMMENT-1, normal]\n" +
			"The compiler shall treat `#` as the start of a comment.\n\n" +
			"<!-- R-01-COMMENT-3, robust, E_LEX_REMOVED_COMMENT -->\n" +
			"`--` produces the named diagnostic at the position of the `--`.\n",
		"docs/spec/02_types.md": "# Types\n\n" +
			"<!-- R-02-RANGE-1, boundary -->\n" +
			"Integer range types accept literals up to T'last.\n",
	})
	tags, warns := LoadSpec(root)
	if len(warns) != 0 {
		t.Fatalf("unexpected warnings: %v", warns)
	}
	if len(tags) != 3 {
		t.Fatalf("want 3 tags, got %d: %+v", len(tags), tags)
	}
	byID := map[string]Tag{}
	for _, t := range tags {
		byID[t.ID] = t
	}
	if tg := byID["R-01-COMMENT-3"]; tg.Diagnostic != "E_LEX_REMOVED_COMMENT" ||
		tg.Category != "robust" || tg.Chapter != "01" || tg.Topic != "COMMENT" ||
		!strings.Contains(tg.Text, "named diagnostic") {
		t.Fatalf("bad R-01-COMMENT-3 tag: %+v", tg)
	}
	if tg := byID["R-02-RANGE-1"]; tg.Chapter != "02" || tg.Topic != "RANGE" ||
		tg.Category != "boundary" {
		t.Fatalf("bad R-02-RANGE-1 tag: %+v", tg)
	}
}

// A chapter split into files (docs/spec/library/*.md beside the index
// 17_library.md) is read, and its rules belong to the index's chapter;
// a directory with no index file is not part of the spec.
func TestLoadSpecChapterSubdirectory(t *testing.T) {
	root := mkrepo(t, map[string]string{
		"docs/spec/17_library.md": "# 17. Standard library\n\n" +
			"<!-- R-17-TIER-1, normal -->\nIndex rule.\n",
		"docs/spec/library/parse.md": "## 17.22 Parse\n\n" +
			"<!-- R-17-PARSE-1, normal -->\nParse rule.\n",
		"docs/spec/notes/scratch.md": "<!-- R-17-NOTE-1, normal -->\nNot spec.\n",
	})
	tags, warns := LoadSpec(root)
	if len(warns) != 0 {
		t.Fatalf("unexpected warnings: %v", warns)
	}
	byID := map[string]Tag{}
	for _, tg := range tags {
		byID[tg.ID] = tg
	}
	if len(tags) != 2 {
		t.Fatalf("want 2 tags, got %d: %+v", len(tags), tags)
	}
	if tg, ok := byID["R-17-PARSE-1"]; !ok || tg.Chapter != "17" {
		t.Fatalf("bad R-17-PARSE-1 tag: %+v", tg)
	}
}

func TestLoadClaimsHappy(t *testing.T) {
	root := mkrepo(t, map[string]string{
		"docs/safety/claims.md": "# Claims\n\n" +
			"[C-7-1, structural]\n" +
			"Every value transferred across a spawn capture must be sendable.\n\n" +
			"[C-7-2, structural, E_TYPE_NONSENDABLE_CHANNEL]\n" +
			"channel(T) with T Releasable is rejected.\n",
	})
	tags, warns := LoadClaims(root)
	if len(warns) != 0 {
		t.Fatalf("unexpected warnings: %v", warns)
	}
	if len(tags) != 2 {
		t.Fatalf("want 2 claims, got %d", len(tags))
	}
	if tags[0].ID != "C-7-1" || tags[0].Kind != KindClaim {
		t.Fatalf("bad first claim: %+v", tags[0])
	}
	if tags[1].Diagnostic != "E_TYPE_NONSENDABLE_CHANNEL" {
		t.Fatalf("bad second claim diagnostic: %+v", tags[1])
	}
}

func TestLoadSpecWarnsRobustWithoutDiagnostic(t *testing.T) {
	root := mkrepo(t, map[string]string{
		"docs/spec/01_lexical.md": "[R-01-X-1, robust]\nText.\n",
	})
	_, warns := LoadSpec(root)
	if len(warns) == 0 || !strings.Contains(warns[0].Error(), "robust but names no diagnostic") {
		t.Fatalf("want robust-without-diag warning, got %v", warns)
	}
}

func TestLoadSpecWarnsTagShapedTypo(t *testing.T) {
	root := mkrepo(t, map[string]string{
		"docs/spec/01_lexical.md": "[R-01-MALFORMED-1, normal, oops, extra]\nText.\n",
	})
	_, warns := LoadSpec(root)
	if len(warns) == 0 {
		t.Fatalf("want a warning for malformed tag-shaped line")
	}
}

func TestLoadAllSortsByID(t *testing.T) {
	root := mkrepo(t, map[string]string{
		"docs/spec/05_unions.md":  "[R-05-Z-1, normal]\nz\n",
		"docs/spec/01_lexical.md": "[R-01-A-1, normal]\na\n",
		"docs/safety/claims.md":   "[C-7-1, structural]\nclaim.\n",
	})
	tags, warns := LoadAll(root)
	if len(warns) != 0 {
		t.Fatalf("warns: %v", warns)
	}
	ids := []string{}
	for _, t := range tags {
		ids = append(ids, t.ID)
	}
	want := []string{"C-7-1", "R-01-A-1", "R-05-Z-1"}
	if strings.Join(ids, ",") != strings.Join(want, ",") {
		t.Fatalf("ordering = %v, want %v", ids, want)
	}
}

func TestWriteRulesJSON(t *testing.T) {
	root := mkrepo(t, map[string]string{
		"docs/spec/01_lexical.md": "[R-01-A-1, normal]\ntext\n",
	})
	tags, _ := LoadSpec(root)
	out := filepath.Join(root, "rules.json")
	if err := WriteRulesJSON(out, tags, "2026-05-11T00:00:00Z"); err != nil {
		t.Fatal(err)
	}
	body, _ := os.ReadFile(out)
	s := string(body)
	if !strings.Contains(s, `"version": 1`) || !strings.Contains(s, `"id": "R-01-A-1"`) {
		t.Fatalf("unexpected body: %s", s)
	}
}
