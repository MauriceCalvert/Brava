package main

import (
	"path/filepath"
	"reflect"
	"testing"
)

// The runtime compiles the platform file of its target and no other
// (R-16-INTR-16): kernel32.brava for Windows, linux.brava for Linux.
func TestSelectPlatformSources(t *testing.T) {
	all := []string{"a/io.brava", "a/kernel32.brava", "a/linux.brava", "a/memory.brava"}
	win := selectPlatformSources(all, false)
	if want := []string{"a/io.brava", "a/kernel32.brava", "a/memory.brava"}; !reflect.DeepEqual(win, want) {
		t.Errorf("windows: got %v want %v", win, want)
	}
	lin := selectPlatformSources(all, true)
	if want := []string{"a/io.brava", "a/linux.brava", "a/memory.brava"}; !reflect.DeepEqual(lin, want) {
		t.Errorf("linux: got %v want %v", lin, want)
	}
	if len(all) != 4 {
		t.Errorf("the input was modified: %v", all)
	}
	_ = filepath.Base
}
