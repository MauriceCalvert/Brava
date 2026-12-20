package rootfind

import (
	"os"
	"path/filepath"
	"testing"
)

func TestVerificationDirInRepo(t *testing.T) {
	dir, err := VerificationDir()
	if err != nil {
		t.Fatalf("VerificationDir: %v", err)
	}
	if filepath.Base(dir) != VerificationDirName {
		t.Fatalf("base = %q, want %q", filepath.Base(dir), VerificationDirName)
	}
	if _, err := os.Stat(filepath.Join(dir, SentinelFile)); err != nil {
		t.Fatalf("sentinel %s missing under %s: %v", SentinelFile, dir, err)
	}
}

func TestRepoRootContainsGit(t *testing.T) {
	root, err := RepoRoot()
	if err != nil {
		t.Fatalf("RepoRoot: %v", err)
	}
	// A checkout has a .git directory; a linked worktree a .git file
	// (`gitdir: ...`). Both are repository roots.
	if !IsRepoRoot(root) {
		t.Fatalf(".git directory or gitdir file missing under %s", root)
	}
}

func TestWalkUpAcceptsWorktreeGitFile(t *testing.T) {
	root := t.TempDir()
	if err := os.WriteFile(filepath.Join(root, ".git"), []byte("gitdir: D:/elsewhere/.git/worktrees/wt\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	sub := filepath.Join(root, "verification", "bin")
	if err := os.MkdirAll(sub, 0o755); err != nil {
		t.Fatal(err)
	}
	got, err := walkUpForGitDir(sub)
	if err != nil {
		t.Fatalf("walkUpForGitDir: %v", err)
	}
	want, _ := filepath.Abs(root)
	if got != want {
		t.Fatalf("root = %q, want %q", got, want)
	}
}

func TestWalkUpAcceptsGitDirectory(t *testing.T) {
	root := t.TempDir()
	if err := os.Mkdir(filepath.Join(root, ".git"), 0o755); err != nil {
		t.Fatal(err)
	}
	sub := filepath.Join(root, "a")
	if err := os.Mkdir(sub, 0o755); err != nil {
		t.Fatal(err)
	}
	got, err := walkUpForGitDir(sub)
	if err != nil {
		t.Fatalf("walkUpForGitDir: %v", err)
	}
	if want, _ := filepath.Abs(root); got != want {
		t.Fatalf("root = %q, want %q", got, want)
	}
}

func TestIsRepoRootRejectsOtherGitFile(t *testing.T) {
	root := t.TempDir()
	if err := os.WriteFile(filepath.Join(root, ".git"), []byte("not a worktree pointer\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if IsRepoRoot(root) {
		t.Fatalf("a .git file without `gitdir:` is not a repository root")
	}
}
