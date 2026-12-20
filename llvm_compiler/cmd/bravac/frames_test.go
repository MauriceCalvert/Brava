package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"bravac/lower"
)

// TestCheckFrames: a checked function's real frame after the whole-program
// link is held to its guard's reserve plus lower.FrameSlack
// (docs/spec/design/llvm_facts_design.md 6.3); an unchecked twin's (a leaf
// whose callers' checks reserved its frame, finding #2335) to that
// reservation exactly: a frame the optimisation grew past it is a build
// error, not a frame below what a check proved. A name the link made unique
// is matched without its suffix; unchecked functions (the runtime's) are
// not held.
func TestCheckFrames(t *testing.T) {
	dir := t.TempDir()
	unit := filepath.Join(dir, "unit.bc")
	mod := lower.FrameMarkPrefix + "brava_small 0\n" +
		lower.FrameMarkPrefix + "brava_big.frame 65536\n" +
		lower.FrameMarkPrefix + "brava_inner.nr 0\n" +
		lower.FrameLimitPrefix + "brava_get.leaf 8192\n" +
		lower.FrameLimitPrefix + "brava_pick.nr 4096\n"
	if err := os.WriteFile(filepath.Join(dir, "unit.ll"), []byte(mod), 0o644); err != nil {
		t.Fatal(err)
	}
	slack := int64(lower.FrameSlack)
	cases := []struct {
		name   string
		frames map[string]int64
		want   string // "" accepts
	}{
		{"within the slack", map[string]int64{"brava_small": slack, "brava_big.frame": 65536 + 100}, ""},
		{"a grown checked frame", map[string]int64{"brava_small": slack + 8}, "brava_small"},
		{"a guarded body past its reserve", map[string]int64{"brava_big.frame": 65536 + slack + 16}, "brava_big.frame"},
		{"a name made unique by the link", map[string]int64{"brava_inner.2.nr": slack * 2}, "brava_inner.2.nr"},
		{"an unchecked runtime function", map[string]int64{"brava_rt_panic_walk.nr": 1 << 20}, ""},
		{"no frames reported (fail closed)", map[string]int64{}, "no function frames"},
		{"a twin within its reservation", map[string]int64{"brava_get.leaf": 8192, "brava_pick.nr": 40}, ""},
		{"a twin grown past its reservation", map[string]int64{"brava_get.leaf": 8200}, "brava_get.leaf"},
		{"a no-raise twin grown past it", map[string]int64{"brava_pick.nr": 4097}, "brava_pick.nr"},
		{"a twin's name made unique by the link", map[string]int64{"brava_get.leaf.2": 9000}, "brava_get.leaf.2"},
	}
	for _, c := range cases {
		err := checkFrames(c.frames, []string{unit})
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: refused: %v", c.name, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), "E_FRAME") || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: %v, want an E_FRAME naming %s", c.name, err, c.want)
		}
	}
}
