package main

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	pkgiface "bravac/pkg"
)

// Finding #63 M4 tests — verify that resolveManifest produces a
// non-nil *pkgiface.Manifest under each of the three driver paths
// (explicit --manifest, auto-discovered ./manifest.brava, synthesised
// default) and that the result reflects the source's contents.

// TestResolveManifestExplicit verifies that an explicit --manifest
// flag points the loader at the right file and the returned manifest
// reflects the file's panic_sink choice.
func TestResolveManifestExplicit(t *testing.T) {
	dir := t.TempDir()
	mpath := filepath.Join(dir, "custom.brava")
	writeFile(t, mpath, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.User(class_name = "my.Sink"))
`)
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	m, err := resolveManifest(flags{manifest: mpath}, src)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.TargetTriple != "x86_64-unknown-linux-gnu" {
		t.Errorf("triple %q", m.TargetTriple)
	}
	if m.PanicSink.Kind != pkgiface.PanicSinkUser {
		t.Errorf("kind %v want User", m.PanicSink.Kind)
	}
	if m.PanicSink.UserClass != "my.Sink" {
		t.Errorf("user_class %q", m.PanicSink.UserClass)
	}
}

// TestResolveManifestExplicitMissing — the explicit-path branch
// surfaces E_MANIFEST_NOT_FOUND when the file is absent. Auto-
// discovery never runs on this code path.
func TestResolveManifestExplicitMissing(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	missing := filepath.Join(dir, "no-such-manifest.brava")
	_, err := resolveManifest(flags{manifest: missing}, src)
	if err == nil {
		t.Fatal("expected error for missing manifest")
	}
	if !strings.HasPrefix(err.Error(), "E_MANIFEST_NOT_FOUND") {
		t.Errorf("err = %v", err)
	}
}

// TestResolveManifestAutoDiscovery — when --manifest is not supplied
// and `manifest.brava` sits beside the user source, the auto-probe
// finds it and the synthesised default is bypassed.
func TestResolveManifestAutoDiscovery(t *testing.T) {
	dir := t.TempDir()
	mpath := filepath.Join(dir, "manifest.brava")
	writeFile(t, mpath, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink    = PanicSinkChoice.Silent)
`)
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	m, err := resolveManifest(flags{}, src)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.TargetTriple != "x86_64-pc-windows-msvc" {
		t.Errorf("triple %q", m.TargetTriple)
	}
	if m.PanicSink.Kind != pkgiface.PanicSinkSilent {
		t.Errorf("kind %v want Silent", m.PanicSink.Kind)
	}
}

// TestResolveManifestDefaultSynthesis — neither --manifest nor a
// sibling manifest.brava is present. The synthesised default carries
// panic_sink = Console and a host-derived target triple.
func TestResolveManifestDefaultSynthesis(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	m, err := resolveManifest(flags{}, src)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.PanicSink.Kind != pkgiface.PanicSinkConsole {
		t.Errorf("kind %v want Console", m.PanicSink.Kind)
	}
	if m.TargetTriple == "" {
		t.Errorf("expected host-derived target triple, got empty string")
	}
	// hostTargetTriple maps known GOOS/GOARCH pairs; confirm the
	// running platform's tuple appears in the rendered triple so a
	// platform-specific regression on the mapping surfaces here.
	switch runtime.GOOS {
	case "windows":
		if !strings.Contains(m.TargetTriple, "windows") {
			t.Errorf("host windows but triple %q", m.TargetTriple)
		}
	case "linux":
		if !strings.Contains(m.TargetTriple, "linux") {
			t.Errorf("host linux but triple %q", m.TargetTriple)
		}
	}
}

// TestResolveManifestTargetOverride — --target seeds the
// synthesised default's target_triple. A loaded manifest's
// target_triple field wins over the flag (the override is only the
// synthesis-path default).
func TestResolveManifestTargetOverride(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	m, err := resolveManifest(
		flags{target: "riscv64-unknown-linux-gnu"}, src)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.TargetTriple != "riscv64-unknown-linux-gnu" {
		t.Errorf("triple %q (expected --target value)", m.TargetTriple)
	}
}

// TestResolveManifestFileWinsOverTarget — when a manifest file is
// loaded, its target_triple takes precedence over the --target flag.
// Documents the precedence rule in flags.target.
func TestResolveManifestFileWinsOverTarget(t *testing.T) {
	dir := t.TempDir()
	mpath := filepath.Join(dir, "manifest.brava")
	writeFile(t, mpath, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-apple-darwin",
    panic_sink    = PanicSinkChoice.Console)
`)
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	m, err := resolveManifest(
		flags{manifest: mpath, target: "riscv64-unknown-linux-gnu"}, src)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.TargetTriple != "x86_64-apple-darwin" {
		t.Errorf("triple %q (file's target should win over --target)",
			m.TargetTriple)
	}
}

// TestCompileContextManifestPopulated — end-to-end: compile() seeds
// ctx.Manifest, and the value reflects the discovered source. Uses
// check-only mode so no external tools are needed.
func TestCompileContextManifestPopulated(t *testing.T) {
	dir := t.TempDir()
	writeFile(t, filepath.Join(dir, "manifest.brava"),
		`MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.EventLog)
`)
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	// compile() does not directly expose the *compileContext, so
	// exercise resolveManifest with the same input arrangement and
	// confirm the file is picked up. The compile() call is then a
	// smoke test: it must not error.
	m, err := resolveManifest(flags{}, src)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.PanicSink.Kind != pkgiface.PanicSinkEventLog {
		t.Errorf("kind %v want EventLog", m.PanicSink.Kind)
	}
	if err := compile(src, flags{checkOnly: true}); err != nil {
		t.Fatalf("compile(check-only): %v", err)
	}
}

// TestHostTargetTriple confirms the host-triple helper produces a
// well-formed value on every supported host. The exact string varies
// by GOOS/GOARCH, but it must always be non-empty.
func TestHostTargetTriple(t *testing.T) {
	tt := hostTargetTriple()
	if tt == "" {
		t.Fatal("hostTargetTriple returned empty string")
	}
	if !strings.Contains(tt, "-") {
		t.Errorf("triple %q does not contain a separator", tt)
	}
}

// TestAutoManifestProbePathDirectoryInput — auto-discovery probes
// the directory itself when the user input is a directory, not its
// parent. Documents the multi-file-package case.
func TestAutoManifestProbePathDirectoryInput(t *testing.T) {
	dir := t.TempDir()
	pkgDir := filepath.Join(dir, "Mypkg")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(pkgDir, "a.brava"),
		"function func_f() is\nend func_f\n")
	writeFile(t, filepath.Join(pkgDir, "manifest.brava"),
		`MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-apple-darwin",
    panic_sink    = PanicSinkChoice.CrashDump(dir = "/tmp/dumps"))
`)
	m, err := resolveManifest(flags{}, pkgDir)
	if err != nil {
		t.Fatalf("resolveManifest: %v", err)
	}
	if m.TargetTriple != "x86_64-apple-darwin" {
		t.Errorf("triple %q", m.TargetTriple)
	}
	if m.PanicSink.Kind != pkgiface.PanicSinkCrashDump {
		t.Errorf("kind %v want CrashDump", m.PanicSink.Kind)
	}
	if m.PanicSink.CrashDir != "/tmp/dumps" {
		t.Errorf("crash_dir %q", m.PanicSink.CrashDir)
	}
}

// R-13-SCHED-1: the emitted pool size is the manifest's `workers`,
// forced to 1 when Clock is bound to ClockMocked.
func TestSchedWorkers(t *testing.T) {
	if n := schedWorkers(nil); n != 0 {
		t.Errorf("nil manifest: %d", n)
	}
	m := &pkgiface.Manifest{Workers: 6}
	if n := schedWorkers(m); n != 6 {
		t.Errorf("workers 6: %d", n)
	}
	m.Providers = []pkgiface.ProviderBinding{{Consumer: "Clock", Provider: "ClockMocked"}}
	if n := schedWorkers(m); n != 1 {
		t.Errorf("ClockMocked: %d, want 1", n)
	}
	frag, err := emitFloorDeliverFragment(&compileContext{Manifest: &pkgiface.Manifest{Workers: 3}})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(frag, "@brava_sched_workers = global i64 3") {
		t.Errorf("fragment lacks @brava_sched_workers:\n%s", frag)
	}
}

func TestCompositeFloorDispatch(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "manifest.brava")
	writeFile(t, path, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink = PanicSinkChoice.Composite(parts = List(
        PanicSinkChoice.CrashDump(dir = "first"),
        PanicSinkChoice.Composite(parts = List(PanicSinkChoice.Silent, PanicSinkChoice.EventLog)),
        PanicSinkChoice.CrashDump(dir = "second"))))
`)
	m, err := pkgiface.LoadManifest(path)
	if err != nil {
		t.Fatal(err)
	}
	frag, err := emitFloorDeliverFragment(&compileContext{Manifest: m})
	if err != nil {
		t.Fatal(err)
	}
	_, calls, _ := strings.Cut(frag, "define void @brava_floor_deliver")
	first := strings.Index(calls, "crash_dump_floor_deliver")
	event := strings.Index(calls, "event_log_floor_deliver")
	second := strings.LastIndex(calls, "crash_dump_floor_deliver")
	if first < 0 || event <= first || second <= event || strings.Contains(calls, "silent_floor_deliver") {
		t.Fatalf("unexpected catalogue dispatch:\n%s", frag)
	}
	for _, prefix := range []string{"first/brava-panic-", "second/brava-panic-"} {
		var encoded strings.Builder
		for _, b := range []byte(prefix) {
			fmt.Fprintf(&encoded, "\\%02X", b)
		}
		if !strings.Contains(frag, encoded.String()) {
			t.Fatalf("missing configured directory %q in:\n%s", prefix, frag)
		}
	}
}

func TestManifestMailSinkConfig(t *testing.T) {
	path := filepath.Join(t.TempDir(), "manifest.brava")
	writeFile(t, path, `use Panic
MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink = PanicSinkChoice.Mail(config = Panic.MailSinkConfig(
        server = "relay.example.com", port = Panic.SmtpPort(587),
        sender = "build@example.com", recipient = "ops@example.com")))
`)
	m, err := pkgiface.LoadManifest(path)
	if err != nil {
		t.Fatal(err)
	}
	want := pkgiface.MailConfig{Server: "relay.example.com", Port: 587, From: "build@example.com", To: "ops@example.com"}
	if m.PanicSink.Mail == nil || *m.PanicSink.Mail != want {
		t.Fatalf("mail config = %+v, want %+v", m.PanicSink.Mail, want)
	}
}

func TestMailFloorDispatch(t *testing.T) {
	m := &pkgiface.Manifest{TargetTriple: "x86_64-unknown-linux-gnu", PanicSink: pkgiface.PanicSink{
		Kind: pkgiface.PanicSinkMail,
		Mail: &pkgiface.MailConfig{Server: "::1", Port: 25, From: "build@example.test", To: "ops@example.test"},
	}}
	fragment, err := emitFloorDeliverFragment(&compileContext{Manifest: m})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"@brava_rt_mail_floor_init", "@brava_rt_mail_floor_deliver",
		`[28 x i8] c"\0A\00\00\19`, "define void @brava_floor_init()"} {
		if !strings.Contains(fragment, want) {
			t.Fatalf("mail fragment missing %q:\n%s", want, fragment)
		}
	}
	for _, mailbox := range []string{"ops@example.test\r\nDATA", ".ops@example.test", "ops@example!", "☃@example.test"} {
		m.PanicSink.Mail.To = mailbox
		if _, err := emitFloorDeliverFragment(&compileContext{Manifest: m}); err == nil {
			t.Fatalf("accepted invalid recipient %q", mailbox)
		}
	}
}
