// Package specextract walks the normative spec (docs/spec/*.md) and
// the safety claims (docs/safety/claims.md) and lifts every
// `<!-- R-... -->` and `<!-- C-... -->` HTML-comment tag into a
// typed list (testing_strategy.md §3, §10).
//
// The extraction is read-only: hand-edits to the produced rules.json
// are a process violation per §10. specextract emits the union of
// rules + claims; the caller decides what JSON shape (and what path)
// to write.
package specextract

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
)

// Kind is "rule" (R-NN-TOPIC-N from docs/spec/) or "claim" (C-N-M from
// docs/safety/claims.md).
type Kind string

const (
	KindRule  Kind = "rule"
	KindClaim Kind = "claim"
)

// Tag is one <!-- R-... --> or <!-- C-... --> entry in spec or claims markdown.
type Tag struct {
	ID         string `json:"id"`
	Kind       Kind   `json:"kind"`
	Category   string `json:"category"`             // normal|robust|boundary|structural
	Diagnostic string `json:"diagnostic,omitempty"` // E_*, present iff category=robust|structural-with-diag
	SourcePath string `json:"source_path"`          // repo-relative, forward slashes
	SourceLine int    `json:"source_line"`
	Chapter    string `json:"chapter,omitempty"` // "01"..."21" for rules; "" for claims
	Topic      string `json:"topic,omitempty"`   // SHOUTY_SNAKE_CASE for rules; "" for claims
	Text       string `json:"text,omitempty"`    // best-effort: paragraph after the tag
}

// tagPattern matches a tag on a line of its own, in either the
// bracket form documented in testing_strategy.md §3 or the HTML-comment
// form used in practice across docs/spec/*.md and docs/safety/claims.md
// (which keeps the tags invisible when the markdown is rendered):
//
//	[R-01-COMMENT-1, normal]
//	[R-01-COMMENT-3, robust, E_LEX_REMOVED_COMMENT]
//	<!-- R-01-COMMENT-1, normal -->
//	<!-- R-01-COMMENT-3, robust, E_LEX_REMOVED_COMMENT -->
//	[C-7-1, structural]
//	<!-- C-7-2, structural, E_TYPE_NONSENDABLE_CHANNEL -->
//
// Either wrapper is acceptable. Mixed forms (`[...-->` / `<!--...]`)
// do not match.
var (
	tagBracketPattern = regexp.MustCompile(
		`^\s*\[((R|C)-[A-Z0-9_-]+),\s*(normal|robust|boundary|runtime|structural)(?:,\s*([A-Z][A-Za-z0-9_]*))?\]\s*$`,
	)
	tagCommentPattern = regexp.MustCompile(
		`^\s*<!--\s*((R|C)-[A-Z0-9_-]+),\s*(normal|robust|boundary|runtime|structural)(?:,\s*([A-Z][A-Za-z0-9_]*))?\s*-->\s*$`,
	)
)

// matchTag tries both wrapper forms and returns the regex submatch, or
// nil if neither pattern matches.
func matchTag(line string) []string {
	if m := tagBracketPattern.FindStringSubmatch(line); m != nil {
		return m
	}
	if m := tagCommentPattern.FindStringSubmatch(line); m != nil {
		return m
	}
	return nil
}

// LoadSpec reads docs/spec/*.md (and the chapter subdirectories such
// as docs/spec/library/*.md) under repoRoot and returns every [R-...]
// tag found. Non-fatal anomalies (chapter mismatch, malformed tag-like
// lines) are returned as a separate warning list rather than promoted
// to errors, so callers can decide whether to fail the build.
func LoadSpec(repoRoot string) ([]Tag, []error) {
	dir := filepath.Join(repoRoot, "docs", "spec")
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, []error{fmt.Errorf("specextract: read docs/spec: %w", err)}
	}
	var tags []Tag
	var warnings []error
	for _, e := range entries {
		if e.IsDir() {
			// A chapter split into files: docs/spec/<name>/*.md belongs to
			// the chapter of its index file docs/spec/NN_<name>.md (e.g.
			// library/ to 17_library.md).
			chapter := chapterOfSubdir(entries, e.Name())
			if chapter == "" {
				continue
			}
			sub := filepath.Join(dir, e.Name())
			files, err := os.ReadDir(sub)
			if err != nil {
				warnings = append(warnings, fmt.Errorf("specextract: read docs/spec/%s: %w", e.Name(), err))
				continue
			}
			for _, f := range files {
				if f.IsDir() || !strings.HasSuffix(f.Name(), ".md") {
					continue
				}
				rel := filepath.ToSlash(filepath.Join("docs", "spec", e.Name(), f.Name()))
				got, w := scanFile(filepath.Join(sub, f.Name()), rel, KindRule, chapter)
				tags = append(tags, got...)
				warnings = append(warnings, w...)
			}
			continue
		}
		if !strings.HasSuffix(e.Name(), ".md") {
			continue
		}
		// Chapter prefix: leading NN_ before the first underscore.
		chapter := chapterFromFilename(e.Name())
		full := filepath.Join(dir, e.Name())
		rel := filepath.ToSlash(filepath.Join("docs", "spec", e.Name()))
		got, w := scanFile(full, rel, KindRule, chapter)
		tags = append(tags, got...)
		warnings = append(warnings, w...)
	}
	return tags, warnings
}

// chapterOfSubdir returns the chapter of the index file NN_<name>.md
// among entries, or "" when there is none (the directory is not part
// of a chapter).
func chapterOfSubdir(entries []os.DirEntry, name string) string {
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		chapter := chapterFromFilename(e.Name())
		if chapter != "" && e.Name() == chapter+"_"+name+".md" {
			return chapter
		}
	}
	return ""
}

// LoadClaims reads docs/safety/claims.md under repoRoot and returns
// every [C-...] tag.
func LoadClaims(repoRoot string) ([]Tag, []error) {
	full := filepath.Join(repoRoot, "docs", "safety", "claims.md")
	if _, err := os.Stat(full); err != nil {
		return nil, []error{fmt.Errorf("specextract: read docs/safety/claims.md: %w", err)}
	}
	rel := filepath.ToSlash(filepath.Join("docs", "safety", "claims.md"))
	return scanFile(full, rel, KindClaim, "")
}

// LoadAll returns LoadSpec ∪ LoadClaims, sorted by ID for stable output.
func LoadAll(repoRoot string) ([]Tag, []error) {
	rules, warns := LoadSpec(repoRoot)
	claims, cw := LoadClaims(repoRoot)
	all := append(rules, claims...)
	warns = append(warns, cw...)
	sort.SliceStable(all, func(i, j int) bool { return all[i].ID < all[j].ID })
	return all, warns
}

// scanFile pulls every tag matching the kind out of a single markdown
// file. Non-matching lines are ignored; lines that LOOK like a tag but
// don't satisfy the pattern (`[R-...` prefix without a closing `]`, or
// a category outside the controlled set) produce a warning so typos in
// the spec surface without aborting the build.
func scanFile(path, relPath string, kind Kind, chapter string) ([]Tag, []error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, []error{fmt.Errorf("specextract: open %s: %w", relPath, err)}
	}
	defer f.Close()

	var (
		tags     []Tag
		warnings []error
		buffer   []string // for text capture
		pending  *Tag     // tag whose text is being captured
		lineNo   int
	)

	flushPending := func() {
		if pending == nil {
			return
		}
		pending.Text = strings.TrimSpace(strings.Join(buffer, " "))
		tags = append(tags, *pending)
		pending = nil
		buffer = buffer[:0]
	}

	// Allowed prefixes (bracket and HTML-comment form) for tag-shape
	// detection — used both to close the previous tag's text-capture
	// window and to flag tag-shaped typos.
	bracketPrefix := "[R-"
	commentPrefix := "<!-- R-"
	if kind == KindClaim {
		bracketPrefix = "[C-"
		commentPrefix = "<!-- C-"
	}
	looksLikeTag := func(s string) bool {
		return strings.HasPrefix(s, bracketPrefix) || strings.HasPrefix(s, commentPrefix)
	}

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		lineNo++
		line := sc.Text()
		trimmed := strings.TrimSpace(line)

		// A blank line, a markdown heading, or another tag closes the
		// text-capture window for the previous tag.
		if pending != nil {
			if trimmed == "" || strings.HasPrefix(trimmed, "#") || looksLikeTag(trimmed) {
				flushPending()
			}
		}

		// Is this line a tag?
		m := matchTag(trimmed)
		if m != nil {
			id := m[1]
			tagKind := m[2] // "R" or "C"
			category := m[3]
			diag := m[4]

			// File/kind mismatch: an [R-...] in claims.md or a [C-...]
			// in a spec chapter is suspicious. Warn but keep parsing.
			expected := "R"
			if kind == KindClaim {
				expected = "C"
			}
			if tagKind != expected {
				warnings = append(warnings,
					fmt.Errorf("%s:%d: %s tag in %s file (expected %s-)",
						relPath, lineNo, id, kind, expected))
			}

			// robust rules MUST name a diagnostic; runtime rules MUST
			// name a panic type. Non-robust/runtime rules MUST NOT
			// name either. Surface violations as warnings — the
			// pre-commit hook can promote them later (§3).
			switch category {
			case "robust":
				if diag == "" {
					warnings = append(warnings,
						fmt.Errorf("%s:%d: %s is robust but names no diagnostic", relPath, lineNo, id))
				}
			case "runtime":
				if diag == "" {
					warnings = append(warnings,
						fmt.Errorf("%s:%d: %s is runtime but names no panic type", relPath, lineNo, id))
				}
			default:
				if diag != "" && category != "structural" {
					warnings = append(warnings,
						fmt.Errorf("%s:%d: %s is %s but names a diagnostic %s", relPath, lineNo, id, category, diag))
				}
			}

			// Topic only meaningful for rules.
			var topic string
			if kind == KindRule {
				if parts := strings.Split(id[2:], "-"); len(parts) >= 3 {
					topic = strings.Join(parts[1:len(parts)-1], "_")
				}
			}

			pending = &Tag{
				ID:         id,
				Kind:       kind,
				Category:   category,
				Diagnostic: diag,
				SourcePath: relPath,
				SourceLine: lineNo,
				Chapter:    chapter,
				Topic:      topic,
			}
			continue
		}

		// Tag-shaped lines that didn't fully match: warn loudly so spec
		// typos like `[R-01-X-1, normal` (missing `]`) or
		// `<!-- R-01-X-1, normal` (missing `-->`) are caught.
		if (strings.HasPrefix(trimmed, bracketPrefix) && strings.HasSuffix(trimmed, "]")) ||
			(strings.HasPrefix(trimmed, commentPrefix) && strings.HasSuffix(trimmed, "-->")) {
			warnings = append(warnings,
				fmt.Errorf("%s:%d: tag-shaped line did not match expected form: %q", relPath, lineNo, trimmed))
			continue
		}

		// In text-capture window: append the trimmed line.
		if pending != nil && trimmed != "" {
			buffer = append(buffer, trimmed)
		}
	}
	flushPending()
	if err := sc.Err(); err != nil {
		warnings = append(warnings, fmt.Errorf("%s: scanner: %w", relPath, err))
	}
	return tags, warnings
}

// chapterFromFilename returns the two-digit chapter prefix of e.g.
// "01_lexical.md" → "01". Returns "" when the filename has no NN_ prefix.
func chapterFromFilename(name string) string {
	if len(name) < 3 || name[2] != '_' {
		return ""
	}
	a, b := name[0], name[1]
	if a < '0' || a > '9' || b < '0' || b > '9' {
		return ""
	}
	return name[:2]
}

// WriteRulesJSON marshals tags to a stable JSON document at out.
// Schema: { "version": 1, "generated_at_utc": ..., "tags": [...] }.
// Hand-edits are a process violation; the file is regenerated on every
// verify run.
func WriteRulesJSON(out string, tags []Tag, generatedUTC string) error {
	doc := struct {
		Version        int    `json:"version"`
		GeneratedAtUTC string `json:"generated_at_utc"`
		Count          int    `json:"count"`
		Tags           []Tag  `json:"tags"`
	}{
		Version:        1,
		GeneratedAtUTC: generatedUTC,
		Count:          len(tags),
		Tags:           tags,
	}
	b, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(out, append(b, '\n'), 0o644)
}
