// Package diag defines the diagnostic types shared by every compiler pass.
//
// A pass collects errors and warnings into a []Diagnostic rather than
// aborting on the first one. The driver calls HasErrors after each pass and
// halts only if at least one diagnostic has Severity == Error. Warnings are
// reported but do not stop compilation.
package diag

import (
	"fmt"
	"os"
	"sort"
	"strings"
)

// Span is a half-open byte range [Start, End) into a source file.
// Offsets, not line/column pairs: offsets are compact, unambiguous, and need
// no state to compute. Line and column are derived on demand for messages.
type Span struct {
	Start, End int
}

// NoSpan is the zero value used for synthetic nodes that have no source
// location (e.g. universe-scope built-ins).
var NoSpan = Span{}

// Severity classifies a diagnostic.
type Severity uint8

const (
	Warning Severity = iota
	Error
)

// String returns the lowercase name of the severity.
func (s Severity) String() string {
	switch s {
	case Warning:
		return "warning"
	case Error:
		return "error"
	default:
		return fmt.Sprintf("severity(%d)", s)
	}
}

// Diagnostic is one error or warning emitted by any compiler pass.
//
// Code is a stable identifier (e.g. "E0102") that never changes meaning
// across compiler versions; retired codes are never reused. File is the
// absolute source path; an empty File means the diagnostic is not tied to
// a particular file (rare).
type Diagnostic struct {
	File     string
	Span     Span
	Severity Severity
	Code     string
	Message  string
	// AddUse, when set, names the package whose `use` clause fixes this
	// diagnostic: an editor offers to insert it.
	AddUse string
}

// Error reports the diagnostic in the canonical "file:line:col: severity Code: message"
// form. Line and column are 1-based, computed against src.
//
// If src is nil the line/column suffix is omitted; the bare span offsets are
// reported instead. This makes Error usable when the source bytes are not
// readily available (for example in cross-package error reporting).
func (d Diagnostic) Error(src []byte) string {
	loc := d.File
	if loc == "" {
		loc = "<input>"
	}
	if src != nil {
		line, col := LineCol(src, d.Span.Start)
		return fmt.Sprintf("%s:%d:%d: %s %s: %s",
			loc, line, col, d.Severity, d.Code, d.Message)
	}
	return fmt.Sprintf("%s@%d: %s %s: %s",
		loc, d.Span.Start, d.Severity, d.Code, d.Message)
}

// HasErrors reports whether any diagnostic in diags has Severity == Error.
func HasErrors(diags []Diagnostic) bool {
	for _, d := range diags {
		if d.Severity == Error {
			return true
		}
	}
	return false
}

// Sort orders diagnostics by file, then start offset, then code. The sort is
// stable so callers can rely on it for golden-file output.
func Sort(diags []Diagnostic) {
	sort.SliceStable(diags, func(i, j int) bool {
		a, b := diags[i], diags[j]
		if a.File != b.File {
			return a.File < b.File
		}
		if a.Span.Start != b.Span.Start {
			return a.Span.Start < b.Span.Start
		}
		return a.Code < b.Code
	})
}

// Report formats every diagnostic in diags, one per line, in sorted order.
// src is the bytes of the file referenced by every diagnostic; pass nil if
// the diagnostics span multiple files or no file is available. With nil
// src each diagnostic's File is read from disk so it still reports the
// canonical file:line:col form (finding #607: the resolver's and the
// checker's diagnostics used to print bare byte offsets); a File that
// cannot be read keeps the offset form.
func Report(diags []Diagnostic, src []byte) string {
	Sort(diags)
	files := map[string][]byte{}
	var b strings.Builder
	for i, d := range diags {
		if i > 0 {
			b.WriteByte('\n')
		}
		s := src
		if s == nil && d.File != "" {
			got, seen := files[d.File]
			if !seen {
				got, _ = os.ReadFile(d.File)
				files[d.File] = got
			}
			s = got
		}
		b.WriteString(d.Error(s))
	}
	return b.String()
}

// LineCol converts a byte offset into a 1-based (line, column) pair.
// Both values are 1-based; column is in bytes, not runes (the scanner
// operates on bytes and matching the scanner is more useful than counting
// runes for error messages on the byte that confused the scanner).
//
// If offset is past the end of src it is clamped to len(src). If offset is
// negative the function returns (1, 1).
func LineCol(src []byte, offset int) (line, col int) {
	if offset < 0 {
		return 1, 1
	}
	if offset > len(src) {
		offset = len(src)
	}
	line = 1
	lineStart := 0
	for i := 0; i < offset; i++ {
		if src[i] == '\n' {
			line++
			lineStart = i + 1
		}
	}
	col = offset - lineStart + 1
	return line, col
}
