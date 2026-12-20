package main

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// sayProgram exercises `say` in every position: a declaration, an
// enumeration, a Boolean, an f-string statement, an argument, a `require`
// and a return value. Each say returns its argument, so the program means
// what it would without them: it returns twice(7) = 14 and prints nothing
// to stdout.
const sayProgram = `type Small is 0..100
type Color is (Red, Green)

function twice(n: Small) return Small
    require say(n) < 50
is
    return say(n * 2)
end twice

function main() return Small is
    value_x: String = say("Hello")
    value_c: Color = say(Green)
    value_b: Boolean = say(TRUE)
    say(f"c={value_c}")
    value_y: Small = twice(say(7))
    if value_x == "Hello" and value_b and value_c == Green
        return value_y
    end if
    return 0
end main
`

func TestSay(t *testing.T) {
	for _, tool := range []string{optPath, llcPath, lldPath} {
		if _, err := os.Stat(tool); err != nil {
			t.Skipf("LLVM tool not found: %s", tool)
		}
	}
	rtObj := filepath.Join(e2eModuleRoot(t), "runtime", "runtime.obj")
	if _, err := os.Stat(rtObj); err != nil {
		t.Skipf("runtime.obj not found at %s", rtObj)
	}
	dir := t.TempDir()
	src := filepath.Join(dir, "say.brava")
	if err := os.WriteFile(src, []byte(sayProgram), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := compile(src, flags{
		out: dir, optLevel: "2", optPath: optPath, llcPath: llcPath,
		link: true, linker: lldPath, runtime: rtObj, exe: "say",
		stdlibPath: filepath.Join(e2eModuleRoot(t), "..", "standard_source"),
	}); err != nil {
		t.Fatalf("compile: %v", err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, filepath.Join(dir, "say.exe"))
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	code := 0
	if ee, ok := err.(*exec.ExitError); ok {
		code = ee.ExitCode()
	} else if err != nil {
		t.Fatal(err)
	}
	if code != 14 {
		t.Errorf("exit code %d, want 14 (say must return its argument)", code)
	}
	if stdout.Len() != 0 {
		t.Errorf("say wrote to stdout: %q", stdout.String())
	}
	got := strings.ReplaceAll(strings.TrimRight(stderr.String(), "\r\n"), "\r\n", "\n")
	want := strings.Join([]string{"Hello", "Green", sayBoolImage, "c=Green", "7", "7", "14"}, "\n")
	if got != want {
		t.Errorf("stderr:\n%s\nwant:\n%s", got, want)
	}
}

// sayBoolImage is a Boolean's image (runtime bool_to_string).
const sayBoolImage = "TRUE"
