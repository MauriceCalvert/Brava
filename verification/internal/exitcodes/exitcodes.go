// Package exitcodes centralises the exit-code convention used by every
// tool in the Brava toolchain (spec 09 §3, tooling.md §4.3).
package exitcodes

const (
	OK        = 0 // Clean run, no findings.
	Findings  = 1 // Tool ran to completion, reported findings.
	UserError = 2 // Bad flags, missing inputs, unsupported mode.
	Internal  = 3 // Tool crashed or hit an internal invariant.
)
