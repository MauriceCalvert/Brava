package main

import (
	"bufio"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

const (
	optPath = `C:\Program Files\LLVM\bin\opt.exe`
	llcPath = `C:\Program Files\LLVM\bin\llc.exe`
	lldPath = `C:\Program Files\LLVM\bin\lld-link.exe`
)

// TestE2E compiles every .brava file in test/e2e/ through the full
// pipeline (bravac → opt → llc → lld-link → run), captures stdout,
// and compares it against the embedded EXPECT directives.
func TestE2E(t *testing.T) {
	// Verify LLVM tools are available.
	for _, tool := range []string{optPath, llcPath, lldPath} {
		if _, err := os.Stat(tool); err != nil {
			t.Skipf("LLVM tool not found: %s", tool)
		}
	}

	root := e2eModuleRoot(t)
	rtObj := filepath.Join(root, "runtime", "runtime.obj")
	if _, err := os.Stat(rtObj); err != nil {
		t.Skipf("runtime.obj not found at %s", rtObj)
	}

	dir := filepath.Join(root, "test", "e2e")
	files, err := filepath.Glob(filepath.Join(dir, "*.brava"))
	if err != nil || len(files) == 0 {
		// 05r §5.3: parked. The llvm_compiler/test/ tree was retired;
		// e2e coverage now flows through verification/tests/core/ via
		// the verifier. Reactivate when a successor brief restores
		// in-package e2e fixtures.
		t.Skipf("05r: no e2e fixtures at %s (test/e2e/ retired)", dir)
	}

	for _, f := range files {
		f := f
		name := strings.TrimSuffix(filepath.Base(f), ".brava")
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			expect, expectExit := parseExpect(t, f)
			runE2E(t, f, name, rtObj, expect, expectExit)
		})
	}
}

// parseExpect reads EXPECT, EXPECT-EXIT, and SKIP directives from a .brava file.
func parseExpect(t *testing.T, path string) (lines []string, exitCode int) {
	t.Helper()
	f, err := os.Open(path)
	if err != nil {
		t.Fatalf("open %s: %v", path, err)
	}
	defer f.Close()
	exitCode = 0
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		line := sc.Text()
		if strings.HasPrefix(line, "-- SKIP:") {
			reason := strings.TrimSpace(strings.TrimPrefix(line, "-- SKIP:"))
			t.Skip(reason)
		}
		if strings.HasPrefix(line, "-- EXPECT-EXIT:") {
			val := strings.TrimSpace(strings.TrimPrefix(line, "-- EXPECT-EXIT:"))
			n, err := strconv.Atoi(val)
			if err != nil {
				t.Fatalf("bad EXPECT-EXIT value: %q", val)
			}
			exitCode = n
		} else if strings.HasPrefix(line, "-- EXPECT:") {
			lines = append(lines, strings.TrimSpace(strings.TrimPrefix(line, "-- EXPECT:")))
		}
	}
	return
}

// runE2E compiles, links, and runs one test program.
func runE2E(t *testing.T, srcPath, name, rtObj string, expectLines []string, expectExit int) {
	t.Helper()
	tmpDir := t.TempDir()

	// Compile + link.
	err := compile(srcPath, flags{
		out:        tmpDir,
		stdlibPath: filepath.Join(filepath.Dir(filepath.Dir(rtObj)), "..", "standard_source"),
		optLevel:   "2",
		optPath:    optPath,
		llcPath:    llcPath,
		link:       true,
		linker:  lldPath,
		runtime: rtObj,
		exe:     name,
	})
	if err != nil {
		// Read the .ll for diagnostics.
		llPath := filepath.Join(tmpDir, name+".ll")
		ll, _ := os.ReadFile(llPath)
		t.Fatalf("compile failed: %v\n--- IR ---\n%s", err, string(ll))
	}

	exePath := filepath.Join(tmpDir, name+".exe")
	if _, err := os.Stat(exePath); err != nil {
		// Show what was produced.
		entries, _ := os.ReadDir(tmpDir)
		var names []string
		for _, e := range entries {
			names = append(names, e.Name())
		}
		llPath := filepath.Join(tmpDir, name+".ll")
		ll, _ := os.ReadFile(llPath)
		t.Fatalf("exe not found: %v\ndir contents: %v\n--- IR ---\n%s", err, names, string(ll))
	}

	// Run the executable with a timeout.
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, exePath)
	out, runErr := cmd.CombinedOutput()
	actualExit := 0
	if runErr != nil {
		if exitErr, ok := runErr.(*exec.ExitError); ok {
			actualExit = exitErr.ExitCode()
		} else {
			t.Fatalf("run failed: %v\noutput: %s", runErr, string(out))
		}
	}

	// Check exit code if EXPECT-EXIT is specified.
	if expectExit != 0 {
		if actualExit != expectExit {
			t.Errorf("exit code: want %d, got %d\noutput: %s", expectExit, actualExit, string(out))
		}
		return
	}

	// Normal case: check stdout.
	if actualExit != 0 {
		llPath := filepath.Join(tmpDir, name+".ll")
		ll, _ := os.ReadFile(llPath)
		t.Fatalf("non-zero exit %d\noutput: %s\n--- IR ---\n%s", actualExit, string(out), string(ll))
	}

	actual := strings.TrimRight(string(out), "\r\n")
	expected := strings.Join(expectLines, "\n")
	// Normalize CRLF.
	actual = strings.ReplaceAll(actual, "\r\n", "\n")
	if actual != expected {
		llPath := filepath.Join(tmpDir, name+".ll")
		ll, _ := os.ReadFile(llPath)
		t.Errorf("output mismatch\nwant:\n%s\ngot:\n%s\n--- IR ---\n%s", expected, actual, string(ll))
	}
}

// e2eModuleRoot walks up from the test working directory to find go.mod.
func e2eModuleRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	for dir := wd; ; dir = filepath.Dir(dir) {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir
		}
		if filepath.Dir(dir) == dir {
			t.Fatal("cannot locate module root")
		}
	}
}
