// Package rootfind locates the Brava verification and repository roots
// at runtime by walking for the repo's .git directory.
//
// RepoRoot lookup order:
//  1. `git rev-parse --show-toplevel` (only works when git is on PATH
//     and CWD is inside the repo).
//  2. Walk upward from the current executable's location looking for
//     a ".git" entry (covers brava-*.exe in verification/bin/).
//  3. Walk upward from the current working directory looking for
//     a ".git" entry.
//
// A ".git" entry is the directory of an ordinary checkout or, in a
// linked worktree (`git worktree add`) or a submodule, a file holding
// `gitdir: <path>`; both mark a repository root.
//
// VerificationDir returns <RepoRoot>/verification — the directory
// holding brava-verify, brava-bravafmt, brava-directive_lint,
// brava-lsp, and the tracking DB.
//
// The legacy ToolingDir / SentinelFile names are retained as aliases
// so consumers compile unchanged; both now resolve to VerificationDir
// and verification/go.mod respectively.
package rootfind

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

const (
	SentinelFile        = "go.mod"
	VerificationDirName = "verification"
)

// RepoRoot returns the git repository root.
func RepoRoot() (string, error) {
	if out, err := exec.Command("git", "rev-parse", "--show-toplevel").Output(); err == nil {
		s := strings.TrimSpace(string(out))
		if s != "" {
			return filepath.Abs(s)
		}
	}
	if p, err := walkUpForGitDir(executableDirOrEmpty()); err == nil {
		return p, nil
	}
	if cwd, err := os.Getwd(); err == nil {
		if p, err := walkUpForGitDir(cwd); err == nil {
			return p, nil
		}
	}
	return "", errors.New("repository root not found (.git not located walking up from executable or CWD)")
}

// VerificationDir returns <RepoRoot>/verification.
func VerificationDir() (string, error) {
	root, err := RepoRoot()
	if err != nil {
		return "", err
	}
	p := filepath.Join(root, VerificationDirName)
	if st, err := os.Stat(p); err != nil || !st.IsDir() {
		return "", fmt.Errorf("%s missing under repo root %s", VerificationDirName, root)
	}
	return p, nil
}

// ToolingDir is a legacy alias for VerificationDir retained for callers
// that have not yet been renamed.
func ToolingDir() (string, error) {
	return VerificationDir()
}

func executableDirOrEmpty() string {
	exe, err := os.Executable()
	if err != nil {
		return ""
	}
	if resolved, err := filepath.EvalSymlinks(exe); err == nil {
		exe = resolved
	}
	return filepath.Dir(exe)
}

func walkUpForGitDir(start string) (string, error) {
	if start == "" {
		return "", errors.New("empty start path")
	}
	dir := start
	for {
		if IsRepoRoot(dir) {
			return filepath.Abs(dir)
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			break
		}
		dir = parent
	}
	return "", errors.New(".git not found walking upward")
}

// IsRepoRoot reports whether dir holds a ".git" entry: the .git
// directory of an ordinary checkout, or the `gitdir: <path>` file of a
// linked worktree or submodule.
func IsRepoRoot(dir string) bool {
	p := filepath.Join(dir, ".git")
	st, err := os.Stat(p)
	if err != nil {
		return false
	}
	if st.IsDir() {
		return true
	}
	if !st.Mode().IsRegular() {
		return false
	}
	b, err := os.ReadFile(p)
	if err != nil {
		return false
	}
	return strings.HasPrefix(strings.TrimSpace(string(b)), "gitdir:")
}
