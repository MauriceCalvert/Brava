package parse

import (
	"io/fs"
	"os"
	"path/filepath"
	"testing"

	"bravac/diag"
)

// TestParseCorpus parses every .brava file under examples/ and
// standard_source/ without errors. New programs and packages are picked up
// automatically.
func TestParseCorpus(t *testing.T) {
	root := corpusRoot(t)
	n := 0
	for _, sub := range []string{"examples", "standard_source"} {
		err := filepath.WalkDir(filepath.Join(root, sub), func(path string, d fs.DirEntry, err error) error {
			if err != nil || d.IsDir() || filepath.Ext(path) != ".brava" {
				return err
			}
			n++
			rel, _ := filepath.Rel(root, path)
			t.Run(filepath.ToSlash(rel), func(t *testing.T) {
				src, err := os.ReadFile(path)
				if err != nil {
					t.Fatalf("read %s: %v", path, err)
				}
				_, diags := Parse(src, path)
				// at most three errors, so the log stays readable
				shown := 0
				for _, d := range diags {
					if d.Severity == diag.Error && shown < 3 {
						t.Errorf("%s", d.Error(src))
						shown++
					}
				}
			})
			return nil
		})
		if err != nil {
			t.Fatalf("walk %s: %v", sub, err)
		}
	}
	if n == 0 {
		t.Fatalf("no .brava file under examples/ or standard_source/ in %s", root)
	}
}

// corpusRoot returns the absolute path of the project root (the directory
// containing examples/ and standard_source/). The function walks up from the
// current working directory until it finds a directory that has both.
func corpusRoot(t *testing.T) string {
	t.Helper()
	dir, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	for i := 0; i < 6; i++ {
		ex := filepath.Join(dir, "examples")
		lb := filepath.Join(dir, "standard_source")
		if isDir(ex) && isDir(lb) {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			break
		}
		dir = parent
	}
	t.Fatalf("could not locate examples/ and standard_source/ from %s", dir)
	return ""
}

func isDir(p string) bool {
	st, err := os.Stat(p)
	return err == nil && st.IsDir()
}
