package main

import (
	"path/filepath"
	"testing"
)

func TestLinuxLinker(t *testing.T) {
	dir := filepath.Join("C:", "LLVM", "bin")
	cases := []struct{ named, want string }{
		{"", "ld.lld"},
		{"lld-link", "ld.lld"},
		{filepath.Join(dir, "lld-link.exe"), filepath.Join(dir, "ld.lld.exe")},
		{filepath.Join(dir, "LLD-LINK.EXE"), filepath.Join(dir, "ld.lld.EXE")},
		{filepath.Join(dir, "lld-link"), filepath.Join(dir, "ld.lld")},
		{"ld.lld", "ld.lld"},
		{filepath.Join(dir, "ld.lld.exe"), filepath.Join(dir, "ld.lld.exe")},
	}
	for _, c := range cases {
		if got := linuxLinker(c.named); got != c.want {
			t.Errorf("linuxLinker(%q) = %q, want %q", c.named, got, c.want)
		}
	}
}
