package main

import "testing"

// MixedCase package names map to lower_snake file stems (R-12-DISK-7).
func TestSnakeSegment(t *testing.T) {
	cases := map[string]string{
		"StringOps":     "string_ops",
		"BuildManifest": "build_manifest",
		"HTTPServer":    "http_server",
		"D435Camera":    "d435_camera",
		"Utf8":          "utf8",
		"Io":            "io",
		"Sha256Ops":     "sha256_ops",
		"string_ops":    "string_ops",
	}
	for in, want := range cases {
		if got := snakeSegment(in); got != want {
			t.Errorf("snakeSegment(%q) = %q, want %q", in, got, want)
		}
	}
	if got := underscoreFlatten([]string{"Collections", "PriorityQueue"}); got != "collections_priority_queue" {
		t.Errorf("underscoreFlatten = %q", got)
	}
	if !stemMatches("StringOps", "string_ops") || !stemMatches("Io", "io") || stemMatches("DifferentPkg", "wrong_stem") {
		t.Errorf("stemMatches misclassifies")
	}
}
