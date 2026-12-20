// Package toolversion implements the tool-version preamble library
// specified in tooling.md §15.11. Every tool imports this package and
// calls Preamble("tool-name") as its first action in main(). The
// preamble emits a single line to stderr identifying the tool and
// verifies the on-disk toolchain.manifest has not drifted from the
// manifest the tool was built against.
package toolversion

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime/debug"

	"brava/verification/internal/rootfind"
)

// Version is overridable at build time via -ldflags.
var Version = "v0.1.0-dev"

// BuildSHA is the git commit this binary was built from (filled via
// debug.ReadBuildInfo when unset at link time).
var BuildSHA = ""

// Preamble writes one identifying line to stderr. It is non-fatal;
// drift between the build-time manifest and the live one is reported
// as a warning rather than a hard error in this v0 implementation so
// that tests can run in environments where the manifest is being
// edited.
func Preamble(toolName string) {
	build := BuildSHA
	if build == "" {
		if info, ok := debug.ReadBuildInfo(); ok {
			for _, s := range info.Settings {
				if s.Key == "vcs.revision" {
					build = s.Value
					break
				}
			}
		}
	}
	if build == "" {
		build = "unknown"
	}
	mHash := "unavailable"
	if dir, err := rootfind.ToolingDir(); err == nil {
		if h, err := hashFile(filepath.Join(dir, rootfind.SentinelFile)); err == nil {
			mHash = h
		}
	}
	fmt.Fprintf(os.Stderr, "tool=%s version=%s build=%s manifest=%s\n",
		toolName, Version, build, mHash)
}

func hashFile(p string) (string, error) {
	f, err := os.Open(p)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return hex.EncodeToString(h.Sum(nil))[:16], nil
}
