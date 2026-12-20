package main

import (
	"os"
	"path/filepath"
	"testing"

	"brava/verification/internal/headerparse"
)

// `#@heap-live-max:` (W7 of docs/spec/design/rc_reliability.md): the bound is checked
// against the debug runtime's exit report; a missing or unreadable report,
// a count above the bound, and a malformed bound all fail.
func TestHeapLiveWithin(t *testing.T) {
	hdr := func(v string) *headerparse.Header {
		return &headerparse.Header{Directives: []headerparse.Directive{{Key: "heap-live-max", Value: v}}}
	}
	if _, ok := heapLiveWithin(&headerparse.Header{}, ""); !ok {
		t.Error("no header: want ok")
	}
	for _, c := range []struct {
		bound, stderr string
		ok            bool
	}{
		{"10", "debug-heap live 1\n", true},
		{"10", "noise\r\ndebug-heap live 10\r\n", true},
		{"10", "debug-heap live 11\n", false},
		{"10", "debug-heap live 4001\n", false},
		{"10", "", false},
		{"10", "debug-heap live x\n", false},
		{"-1", "debug-heap live 0\n", false},
		{"ten", "debug-heap live 0\n", false},
	} {
		if _, ok := heapLiveWithin(hdr(c.bound), c.stderr); ok != c.ok {
			t.Errorf("bound %q stderr %q: ok=%v, want %v", c.bound, c.stderr, ok, c.ok)
		}
	}
}

// The per-kind lines the exit report writes first do not disturb the
// total the bound and the --debug-heap summary read.
func TestHeapLiveReport(t *testing.T) {
	for _, c := range []struct {
		stderr string
		want   int
	}{
		{"", -1},
		{"debug-heap kind String 4\ndebug-heap kind task 2\ndebug-heap live 7\n", 7},
		{"debug-heap live 0\r\n", 0},
		{"debug-heap live x\n", -1},
	} {
		if got := heapLiveReport(c.stderr); got != c.want {
			t.Errorf("%q: got %d, want %d", c.stderr, got, c.want)
		}
	}
}

// --subset keeps exactly the fixtures under the listed directories and
// refuses a directory with none, so the W7 subset cannot shrink silently.
func TestSubsetTests(t *testing.T) {
	repo := t.TempDir()
	base := filepath.Join(repo, "verification", "tests", "core")
	tests := []string{
		filepath.Join(base, "00_general", "R-00-PERF-6", "a.brava"),
		filepath.Join(base, "03_strings", "b.brava"),
		filepath.Join(base, "04_groups", "c.brava"),
	}
	list := filepath.Join(repo, "subset.txt")
	os.WriteFile(list, []byte("# comment\n00_general\n\n03_strings # strings\n"), 0o644)
	got, err := subsetTests(repo, "core", list, tests)
	if err != nil || len(got) != 2 || got[0] != tests[0] || got[1] != tests[1] {
		t.Fatalf("got %v, %v", got, err)
	}
	os.WriteFile(list, []byte("13_concurrency\n"), 0o644)
	if _, err := subsetTests(repo, "core", list, tests); err == nil {
		t.Fatal("an empty subset directory must be an error")
	}
	os.WriteFile(list, []byte("00_general\n03_strings\n!03_strings/b.brava # why\n"), 0o644)
	got, err = subsetTests(repo, "core", list, tests)
	if err != nil || len(got) != 1 || got[0] != tests[0] {
		t.Fatalf("exclusion: got %v, %v", got, err)
	}
	os.WriteFile(list, []byte("00_general\n!00_general/gone.brava\n"), 0o644)
	if _, err := subsetTests(repo, "core", list, tests); err == nil {
		t.Fatal("an exclusion that matches no fixture must be an error")
	}
}

// TestWideFreed: a debug-heap exit report with a live Wide box fails the
// fixture; one without a Wide line, or without a report, passes.
func TestWideFreed(t *testing.T) {
	cases := []struct {
		stderr string
		ok     bool
	}{
		{"", true},
		{"debug-heap kind String 2\r\ndebug-heap live 3\r\n", true},
		{"debug-heap kind Wide 0\ndebug-heap live 1\n", true},
		{"debug-heap kind Wide 3\r\ndebug-heap live 5\r\n", false},
		{"debug-heap kind Wide x\n", false},
	}
	for _, c := range cases {
		if _, ok := wideFreed(c.stderr); ok != c.ok {
			t.Errorf("wideFreed(%q) ok=%v, want %v", c.stderr, ok, c.ok)
		}
	}
}

// TestStringFreed: a debug-heap exit report with a live String (a
// List(CodePoint) the program built) fails the
// fixture; one without a String line, or without a report,
// passes.
func TestStringFreed(t *testing.T) {
	for _, c := range []struct {
		stderr string
		ok     bool
	}{
		{"", true},
		{"debug-heap live 0\n", true},
		{"debug-heap type List(CodePoint) 0\ndebug-heap live 1\n", true},
		{"debug-heap type List(CodePoint) 3\r\ndebug-heap live 5\r\n", false},
		{"debug-heap kind Wide 0\ndebug-heap type List(CodePoint) 2\n", false},
	} {
		if _, ok := stringFreed(c.stderr); ok != c.ok {
			t.Errorf("stringFreed(%q) ok=%v, want %v", c.stderr, ok, c.ok)
		}
	}
}

// TestAllocCountsMatch: `#@alloc-count: N Type` holds when the exit report's
// `debug-heap acquired Type n` line (absent: 0) has n == N, for every
// directive; no report fails.
func TestAllocCountsMatch(t *testing.T) {
	hdr := func(vs ...string) *headerparse.Header {
		h := &headerparse.Header{}
		for _, v := range vs {
			h.Directives = append(h.Directives, headerparse.Directive{Key: "alloc-count", Value: v})
		}
		return h
	}
	report := "debug-heap type List(Score) 1\r\ndebug-heap acquired List(Score) 1\r\ndebug-heap acquired Map(Key, Score) 3\r\ndebug-heap live 2\r\n"
	for _, c := range []struct {
		h      *headerparse.Header
		stderr string
		ok     bool
	}{
		{hdr(), "", true},
		{hdr("1 List(Score)"), report, true},
		{hdr("1 List(Score)", "3 Map(Key, Score)", "0 Holder"), report, true},
		{hdr("0 List(Score)"), report, false},
		{hdr("2 Map(Key, Score)"), report, false},
		{hdr("1 Holder"), report, false},
		{hdr("1 List(Score)"), "", false},
		{hdr("1 List(Score)"), "debug-heap acquired List(Score) x\ndebug-heap live 0\n", false},
	} {
		if msg, ok := allocCountsMatch(c.h, c.stderr); ok != c.ok {
			t.Errorf("%v / %q: ok=%v (%s), want %v", c.h.Directives, c.stderr, ok, msg, c.ok)
		}
	}
}
