// brava-bravafmt — v0 whitespace normaliser for .brava source files
// (tooling.md §8.5). AST-driven formatting is deferred until the
// compiler exposes a stable AST. This implementation guarantees:
//   - LF line endings
//   - trailing whitespace stripped on every line
//   - exactly one trailing newline at end of file
//   - tabs on directive-header lines rewritten to a single space
//
// Idempotent: running it twice produces the same output.
package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"brava/verification/internal/exitcodes"
	"brava/verification/internal/toolversion"
)

func main() {
	toolversion.Preamble("brava-bravafmt")
	write := flag.Bool("w", false, "rewrite files in place")
	check := flag.Bool("check", false, "exit non-zero if any file would change")
	flag.Usage = func() {
		fmt.Fprintln(os.Stderr, "Usage: brava-bravafmt [-w] [--check] <file-or-dir>...")
	}
	flag.Parse()
	if flag.NArg() == 0 {
		flag.Usage()
		os.Exit(exitcodes.UserError)
	}
	changed := 0
	for _, p := range flag.Args() {
		changed += process(p, *write, *check)
	}
	if *check && changed > 0 {
		os.Exit(exitcodes.Findings)
	}
}

func process(p string, write, check bool) int {
	info, err := os.Stat(p)
	if err != nil {
		fmt.Fprintln(os.Stderr, "bravafmt:", err)
		return 0
	}
	n := 0
	if info.IsDir() {
		filepath.WalkDir(p, func(path string, d os.DirEntry, err error) error {
			if err != nil || d.IsDir() || !strings.HasSuffix(path, ".brava") {
				return nil
			}
			n += formatFile(path, write, check)
			return nil
		})
	} else {
		n += formatFile(p, write, check)
	}
	return n
}

func formatFile(path string, write, check bool) int {
	data, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintln(os.Stderr, "bravafmt:", err)
		return 0
	}
	out := Format(data)
	if string(out) == string(data) {
		return 0
	}
	if check {
		fmt.Printf("%s: would change\n", filepath.ToSlash(path))
		return 1
	}
	if write {
		os.WriteFile(path, out, 0o644)
		fmt.Printf("%s: formatted\n", filepath.ToSlash(path))
	} else {
		os.Stdout.Write(out)
	}
	return 1
}

// Format applies the v0 whitespace normalisation and returns the result.
func Format(data []byte) []byte {
	s := strings.ReplaceAll(string(data), "\r\n", "\n")
	s = strings.ReplaceAll(s, "\r", "\n")
	lines := strings.Split(s, "\n")
	for i, l := range lines {
		if strings.HasPrefix(strings.TrimSpace(l), "--@") {
			l = strings.Replace(l, "\t", " ", -1)
		}
		lines[i] = strings.TrimRight(l, " \t")
	}
	for len(lines) > 1 && lines[len(lines)-1] == "" {
		lines = lines[:len(lines)-1]
	}
	out := strings.Join(lines, "\n") + "\n"
	return []byte(out)
}
