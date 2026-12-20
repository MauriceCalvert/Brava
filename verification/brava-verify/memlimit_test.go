package main

import "testing"

// Finding #456: `#@memory-limit:` sizes.
func TestParseByteSize(t *testing.T) {
	for in, want := range map[string]uint64{
		"256MB": 256 << 20, "1GB": 1 << 30, "64kb": 64 << 10,
		"1_048_576": 1 << 20, " 2 GB ": 2 << 30,
	} {
		if got, err := parseByteSize(in); err != nil || got != want {
			t.Errorf("%q: got %d, %v; want %d", in, got, err, want)
		}
	}
	for _, bad := range []string{"", "0", "MB", "-1MB", "ten"} {
		if _, err := parseByteSize(bad); err == nil {
			t.Errorf("%q: want error", bad)
		}
	}
}
