// Package bravaparse provides a minimal parser for the `--@` directive
// header used by Brava test files (spec 05 §4). Only the header block
// is parsed — the test body is returned uninterpreted so tools that
// care only about directives (directive_lint, trace_check) don't pull
// in a full Brava front-end.
package bravaparse

import (
	"bufio"
	"fmt"
	"os"
	"strings"
)

// Directive is one `--@ key: value` line.
type Directive struct {
	Line  int
	Key   string
	Value string
}

// Header is the directive block at the top of a test file.
type Header struct {
	Path       string
	Directives []Directive
}

// ParseFile reads path and returns its directive header. Parsing stops
// at the first blank line, the first non-`--@` line, or end of file.
func ParseFile(path string) (*Header, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	h := &Header{Path: path}
	sc := bufio.NewScanner(f)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := sc.Text()
		trimmed := strings.TrimSpace(line)
		if trimmed == "" {
			continue
		}
		if !strings.HasPrefix(trimmed, "--@") {
			break
		}
		rest := strings.TrimSpace(strings.TrimPrefix(trimmed, "--@"))
		colon := strings.IndexByte(rest, ':')
		if colon <= 0 {
			return nil, fmt.Errorf("%s:%d: directive missing colon: %q", path, lineNo, line)
		}
		h.Directives = append(h.Directives, Directive{
			Line:  lineNo,
			Key:   strings.TrimSpace(rest[:colon]),
			Value: strings.TrimSpace(rest[colon+1:]),
		})
	}
	return h, sc.Err()
}

// All returns every value for key (directives can repeat, e.g. requirement).
func (h *Header) All(key string) []string {
	var out []string
	for _, d := range h.Directives {
		if d.Key == key {
			out = append(out, d.Value)
		}
	}
	return out
}

// First returns the first value for key and whether it was present.
func (h *Header) First(key string) (string, bool) {
	for _, d := range h.Directives {
		if d.Key == key {
			return d.Value, true
		}
	}
	return "", false
}

// KnownKeys is the set of directive keys accepted by v2.1 (spec 05).
var KnownKeys = map[string]bool{
	"test_id":           true,
	"requirement":       true,
	"kind":              true,
	"category":          true,
	"expect":            true,
	"ir-check":          true,
	"expect-diagnostic": true,
	"expect-only":       true,
	"expect-exit":       true,
	"expect-stdout":     true,
	"expect-stderr":     true,
	"wcmu-bound-bytes":  true,
	"wcmu-bound-allocs": true,
	"wcmu-rationale":    true,
	"couples":           true,
	"timeout":           true,
	"heap-live-max":     true,
	"sched-seeds": true, // R-13-DET-2: seeds for permuted-schedule builds (bravac --sched-seed)
	"build-twice": true, // finding #1352: build twice into one directory; the second build reads the .bravai interfaces
	"string-live-max":   true,
	"alloc-count":       true,
	"rationale":         true,
}

// ValidKinds are the accepted values of `--@kind:`.
var ValidKinds = map[string]bool{"Requirement": true, "Structural": true}

// ValidCategories are the accepted values of `--@category:`.
var ValidCategories = map[string]bool{
	"Normal": true, "Robust": true, "Interface": true, "Performance": true, "WCMU": true,
}

// ValidExpects are the accepted values of `--@expect:`.
var ValidExpects = map[string]bool{
	"compile-pass": true, "compile-fail": true, "run-pass": true, "run-fail": true,
}
