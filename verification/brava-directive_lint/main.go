// brava-directive_lint — validates the `--@` directive headers of
// Brava test files (tooling.md §7.3). Also scans diff-added lines for
// AI-assistant footers per §18.5.
package main

import (
	"bufio"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"brava/verification/internal/bravaparse"
	"brava/verification/internal/exitcodes"
	"brava/verification/internal/toolversion"
)

var required = []string{"test_id", "requirement", "kind", "category", "expect"}

var aiFooters = []*regexp.Regexp{
	regexp.MustCompile(`(?i)^\s*generated with\s+\[?claude code\]?`),
	regexp.MustCompile(`(?i)^\s*co-authored-by:\s+claude`),
	regexp.MustCompile(`(?i)^\s*🤖\s*generated`),
	regexp.MustCompile(`(?i)^\s*co-authored-by:\s+chatgpt`),
}

type finding struct {
	Path    string
	Line    int
	Code    string
	Message string
}

func main() {
	toolversion.Preamble("brava-directive_lint")
	scanAI := flag.Bool("scan-ai-footers", false, "Scan stdin (a git diff) for AI footers")
	flag.Usage = func() {
		fmt.Fprintln(os.Stderr, "Usage: brava-directive_lint [--scan-ai-footers] <dir-or-file>...")
		fmt.Fprintln(os.Stderr, "Validates --@ directive headers of Brava test files.")
	}
	flag.Parse()
	if *scanAI {
		os.Exit(scanAIFromStdin())
	}
	if flag.NArg() == 0 {
		flag.Usage()
		os.Exit(exitcodes.UserError)
	}
	var findings []finding
	for _, p := range flag.Args() {
		findings = append(findings, checkPath(p)...)
	}
	sort.Slice(findings, func(i, j int) bool {
		if findings[i].Path != findings[j].Path {
			return findings[i].Path < findings[j].Path
		}
		return findings[i].Line < findings[j].Line
	})
	for _, f := range findings {
		fmt.Printf("%s:%d: %s %s\n", filepath.ToSlash(f.Path), f.Line, f.Code, f.Message)
	}
	if len(findings) > 0 {
		os.Exit(exitcodes.Findings)
	}
}

func checkPath(p string) []finding {
	info, err := os.Stat(p)
	if err != nil {
		return []finding{{Path: p, Code: "E_NOT_FOUND", Message: err.Error()}}
	}
	var out []finding
	if info.IsDir() {
		filepath.WalkDir(p, func(path string, d os.DirEntry, err error) error {
			if err != nil || d.IsDir() {
				return nil
			}
			if strings.HasSuffix(path, ".brava") {
				out = append(out, checkFile(path)...)
			}
			return nil
		})
	} else {
		out = append(out, checkFile(p)...)
	}
	return out
}

func checkFile(path string) []finding {
	h, err := bravaparse.ParseFile(path)
	if err != nil {
		return []finding{{Path: path, Code: "E_PARSE", Message: err.Error()}}
	}
	var out []finding
	seen := map[string]int{}
	for _, d := range h.Directives {
		if !bravaparse.KnownKeys[d.Key] {
			out = append(out, finding{path, d.Line, "E_UNKNOWN_KEY",
				fmt.Sprintf("unknown directive %q", d.Key)})
		}
		seen[d.Key]++
	}
	for _, k := range required {
		if seen[k] == 0 {
			out = append(out, finding{path, 1, "E_MISSING",
				fmt.Sprintf("required directive %q is missing", k)})
		}
	}
	if v, ok := h.First("kind"); ok && !bravaparse.ValidKinds[v] {
		out = append(out, finding{path, lineOf(h, "kind"), "E_ENUM",
			fmt.Sprintf("kind=%q not in {Requirement,Structural}", v)})
	}
	if v, ok := h.First("category"); ok && !bravaparse.ValidCategories[v] {
		out = append(out, finding{path, lineOf(h, "category"), "E_ENUM",
			fmt.Sprintf("category=%q is not a valid DO-178C category", v)})
	}
	if v, ok := h.First("expect"); ok && !bravaparse.ValidExpects[v] {
		out = append(out, finding{path, lineOf(h, "expect"), "E_ENUM",
			fmt.Sprintf("expect=%q not in {compile-pass,compile-fail,run-pass,run-fail}", v)})
	}
	if v, _ := h.First("expect"); v == "compile-fail" {
		if _, ok := h.First("expect-diagnostic"); !ok {
			out = append(out, finding{path, 1, "E_CONSISTENCY",
				"compile-fail tests require --@expect-diagnostic:"})
		}
	}
	if v, _ := h.First("category"); v == "WCMU" {
		if _, ok := h.First("wcmu-bound-bytes"); !ok {
			out = append(out, finding{path, 1, "E_CONSISTENCY",
				"WCMU tests require --@wcmu-bound-bytes:"})
		}
	}
	return out
}

func lineOf(h *bravaparse.Header, key string) int {
	for _, d := range h.Directives {
		if d.Key == key {
			return d.Line
		}
	}
	return 1
}

func scanAIFromStdin() int {
	sc := bufio.NewScanner(os.Stdin)
	found := false
	for sc.Scan() {
		line := sc.Text()
		if !strings.HasPrefix(line, "+") {
			continue
		}
		body := strings.TrimPrefix(line, "+")
		for _, re := range aiFooters {
			if re.MatchString(body) {
				fmt.Printf("stdin: E_AI_FOOTER %s\n", body)
				found = true
			}
		}
	}
	if found {
		return exitcodes.Findings
	}
	return exitcodes.OK
}
