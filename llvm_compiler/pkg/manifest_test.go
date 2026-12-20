package pkg

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// writeManifest drops src into a fresh tempdir as `manifest.brava`
// and returns the absolute path. Each test gets its own tempdir so
// fixtures cannot collide.
func writeManifest(t *testing.T, src string) string {
	t.Helper()
	dir := t.TempDir()
	path := filepath.Join(dir, "manifest.brava")
	if err := os.WriteFile(path, []byte(src), 0o600); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
	return path
}

// The three positive fixtures listed in finding #63 M3's success
// criterion: default-console, mail-sink, user-sink.

func TestLoadManifestDefaultConsole(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink    = PanicSinkChoice.Console)
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.TargetTriple != "x86_64-pc-windows-msvc" {
		t.Errorf("target_triple %q", m.TargetTriple)
	}
	if m.PanicSink.Kind != PanicSinkConsole {
		t.Errorf("panic_sink kind %v, want Console", m.PanicSink.Kind)
	}
}

func TestLoadManifestMailSink(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.Mail(
        config = MailConfig(
            server = "smtp.example.com",
            port   = PortNumber(587),
            from   = "build@example.com",
            to     = "ops@example.com")))
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.TargetTriple != "x86_64-unknown-linux-gnu" {
		t.Errorf("target_triple %q", m.TargetTriple)
	}
	if m.PanicSink.Kind != PanicSinkMail {
		t.Fatalf("panic_sink kind %v, want Mail", m.PanicSink.Kind)
	}
	mc := m.PanicSink.Mail
	if mc == nil {
		t.Fatal("Mail variant missing config")
	}
	if mc.Server != "smtp.example.com" {
		t.Errorf("server %q", mc.Server)
	}
	if mc.Port != 587 {
		t.Errorf("port %d", mc.Port)
	}
	if mc.From != "build@example.com" {
		t.Errorf("from %q", mc.From)
	}
	if mc.To != "ops@example.com" {
		t.Errorf("to %q", mc.To)
	}
}

func TestLoadManifestUserSink(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.User(
        class_name = "my_package.MyFloorSink"))
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.PanicSink.Kind != PanicSinkUser {
		t.Fatalf("panic_sink kind %v, want User", m.PanicSink.Kind)
	}
	if m.PanicSink.UserClass != "my_package.MyFloorSink" {
		t.Errorf("class_name %q", m.PanicSink.UserClass)
	}
}

// Default-when-omitted: per §17.31 the BuildManifest group declares
// `panic_sink = PanicSinkChoice.Console` as the default, so a
// manifest that omits panic_sink resolves to Console.
func TestLoadManifestPanicSinkDefaultsToConsole(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc")
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.PanicSink.Kind != PanicSinkConsole {
		t.Errorf("panic_sink kind %v, want Console", m.PanicSink.Kind)
	}
}

// CrashDump and Silent variants — round-trip the remaining shapes
// the spec catalogue admits so future driver code can rely on them.
func TestLoadManifestCrashDumpSink(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.CrashDump(dir = "/var/crash"))
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.PanicSink.Kind != PanicSinkCrashDump {
		t.Fatalf("panic_sink kind %v, want CrashDump", m.PanicSink.Kind)
	}
	if m.PanicSink.CrashDir != "/var/crash" {
		t.Errorf("crash_dir %q", m.PanicSink.CrashDir)
	}
}

func TestLoadManifestSilentSink(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-unknown-linux-gnu",
    panic_sink    = PanicSinkChoice.Silent)
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.PanicSink.Kind != PanicSinkSilent {
		t.Errorf("panic_sink kind %v, want Silent", m.PanicSink.Kind)
	}
}

func TestLoadManifestCompositeSink(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink    = PanicSinkChoice.Composite(
        parts = List(
            PanicSinkChoice.Console,
            PanicSinkChoice.CrashDump(dir = "C:\\crash"))))
`
	m, err := LoadManifest(writeManifest(t, src))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.PanicSink.Kind != PanicSinkComposite {
		t.Fatalf("kind %v want Composite", m.PanicSink.Kind)
	}
	if len(m.PanicSink.Parts) != 2 {
		t.Fatalf("parts len %d", len(m.PanicSink.Parts))
	}
	if m.PanicSink.Parts[0].Kind != PanicSinkConsole {
		t.Errorf("parts[0] kind %v", m.PanicSink.Parts[0].Kind)
	}
	if m.PanicSink.Parts[1].Kind != PanicSinkCrashDump {
		t.Errorf("parts[1] kind %v", m.PanicSink.Parts[1].Kind)
	}
}

// One targeted negative fixture per diagnostic code in the M3 scope.

func TestLoadManifestNotFound(t *testing.T) {
	// Use a path inside an existing tempdir so the parent is real
	// but the file is not — isolates the missing-file branch.
	missing := filepath.Join(t.TempDir(), "no_such_manifest.brava")
	_, err := LoadManifest(missing)
	if err == nil {
		t.Fatal("LoadManifest: expected E_MANIFEST_NOT_FOUND, got nil")
	}
	if !strings.HasPrefix(err.Error(), "E_MANIFEST_NOT_FOUND") {
		t.Errorf("error code: %v", err)
	}
}

func TestLoadManifestParseError(t *testing.T) {
	// A `MANIFEST` constant whose initialiser does not even tokenise as
	// a valid expression. The parser reports the diagnostic; M3 wraps
	// it in E_MANIFEST_PARSE.
	src := `MANIFEST: BuildManifest = BuildManifest(`
	_, err := LoadManifest(writeManifest(t, src))
	if err == nil {
		t.Fatal("LoadManifest: expected E_MANIFEST_PARSE, got nil")
	}
	if !strings.HasPrefix(err.Error(), "E_MANIFEST_PARSE") {
		t.Errorf("error code: %v", err)
	}
}

func TestLoadManifestNoConstant(t *testing.T) {
	// File parses cleanly but contains nothing named MANIFEST.
	src := `OTHER: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    panic_sink    = PanicSinkChoice.Console)
`
	_, err := LoadManifest(writeManifest(t, src))
	if err == nil {
		t.Fatal("LoadManifest: expected E_MANIFEST_NO_CONSTANT, got nil")
	}
	if !strings.HasPrefix(err.Error(), "E_MANIFEST_NO_CONSTANT") {
		t.Errorf("error code: %v", err)
	}
}

func TestLoadManifestWrongType(t *testing.T) {
	// MANIFEST exists but is annotated with a different type. The
	// reader must reject before walking the initialiser so a typo on
	// the type annotation surfaces with the right diagnostic.
	src := `MANIFEST: SystemManifest = SystemManifest(
    target_triple = "x86_64-pc-windows-msvc")
`
	_, err := LoadManifest(writeManifest(t, src))
	if err == nil {
		t.Fatal("LoadManifest: expected E_MANIFEST_WRONG_TYPE, got nil")
	}
	if !strings.HasPrefix(err.Error(), "E_MANIFEST_WRONG_TYPE") {
		t.Errorf("error code: %v", err)
	}
}

// Misnamed payload field surfaces as E_MANIFEST_PARSE — the wrapped
// extract*-error path. Confirms the catch-all class behaves.
func TestLoadManifestUnknownField(t *testing.T) {
	src := `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    nonexistent   = "boom")
`
	_, err := LoadManifest(writeManifest(t, src))
	if err == nil {
		t.Fatal("expected error for unknown field")
	}
	if !strings.HasPrefix(err.Error(), "E_MANIFEST_PARSE") {
		t.Errorf("error code: %v", err)
	}
}

// SynthesizeDefaultManifest exercise — M4 will call this when no
// file or override is supplied.
func TestSynthesizeDefaultManifest(t *testing.T) {
	m := SynthesizeDefaultManifest("x86_64-pc-windows-msvc")
	if m == nil {
		t.Fatal("nil manifest")
	}
	if m.TargetTriple != "x86_64-pc-windows-msvc" {
		t.Errorf("target_triple %q", m.TargetTriple)
	}
	if m.PanicSink.Kind != PanicSinkConsole {
		t.Errorf("default panic_sink %v", m.PanicSink.Kind)
	}
	for _, triple := range []string{"x86_64-pc-windows-msvc", "x86_64-unknown-linux-gnu"} {
		bindings := SynthesizeDefaultManifest(triple).Providers
		if len(bindings) != 0 {
			t.Errorf("%s provider bindings = %v, want an empty map", triple, bindings)
		}
	}
}

// PanicSinkKind.String — minor coverage but the catalogue is short
// enough to spot-check each spelling.
func TestPanicSinkKindString(t *testing.T) {
	cases := map[PanicSinkKind]string{
		PanicSinkConsole:   "Console",
		PanicSinkEventLog:  "EventLog",
		PanicSinkMail:      "Mail",
		PanicSinkCrashDump: "CrashDump",
		PanicSinkComposite: "Composite",
		PanicSinkSilent:    "Silent",
		PanicSinkUser:      "User",
	}
	for k, want := range cases {
		if got := k.String(); got != want {
			t.Errorf("%d.String() = %q, want %q", int(k), got, want)
		}
	}
}

// R-14-MANIFEST-20: `workers` parses into Manifest.Workers; its default
// is 0 and a value outside WorkerCount 0..1024 is rejected.
func TestLoadManifestWorkers(t *testing.T) {
	m, err := LoadManifest(writeManifest(t, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    workers       = 4)
`))
	if err != nil {
		t.Fatalf("LoadManifest: %v", err)
	}
	if m.Workers != 4 {
		t.Errorf("workers %d, want 4", m.Workers)
	}
	d, err := LoadManifest(writeManifest(t, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc")
`))
	if err != nil {
		t.Fatalf("LoadManifest default: %v", err)
	}
	if d.Workers != 0 {
		t.Errorf("default workers %d, want 0", d.Workers)
	}
	for _, bad := range []string{"1025", "2000"} {
		_, err := LoadManifest(writeManifest(t, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc",
    workers       = `+bad+`)
`))
		if err == nil || !strings.Contains(err.Error(), "WorkerCount") {
			t.Errorf("workers = %s: err %v, want WorkerCount range error", bad, err)
		}
	}
}

// R-14-MANIFEST-24: `callback_values` parses into Manifest.CallbackValues;
// it is 0 (none declared) when the manifest omits it or states 0, and a
// value outside CallbackValues 0..1_000_000 or one that is no integer
// literal is rejected.
func TestLoadManifestCallbackValues(t *testing.T) {
	load := func(field string) (*Manifest, error) {
		return LoadManifest(writeManifest(t, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc"`+field+`)
`))
	}
	m, err := load(",\n    callback_values = 12")
	if err != nil || m.CallbackValues != 12 {
		t.Errorf("callback_values = 12: %+v, %v", m, err)
	}
	m, err = load(",\n    callback_values = 1_000_000")
	if err != nil || m.CallbackValues != 1000000 {
		t.Errorf("callback_values = 1_000_000: %+v, %v", m, err)
	}
	// missing: none declared
	m, err = load("")
	if err != nil || m.CallbackValues != 0 {
		t.Errorf("no callback_values: %+v, %v, want 0", m, err)
	}
	// zero: the same as missing
	m, err = load(",\n    callback_values = 0")
	if err != nil || m.CallbackValues != 0 {
		t.Errorf("callback_values = 0: %+v, %v, want 0", m, err)
	}
	for _, bad := range []string{"1_000_001", "-1"} {
		if _, err := load(",\n    callback_values = " + bad); err == nil || !strings.Contains(err.Error(), "CallbackValues") {
			t.Errorf("callback_values = %s: err %v, want CallbackValues range error", bad, err)
		}
	}
	for _, bad := range []string{`"many"`, "2.5", "TRUE"} {
		if _, err := load(",\n    callback_values = " + bad); err == nil || !strings.Contains(err.Error(), "callback_values") {
			t.Errorf("callback_values = %s: err %v, want a callback_values error", bad, err)
		}
	}
}

func TestLoadManifestMemoryRegion(t *testing.T) {
	load := func(field string) (*Manifest, error) {
		return LoadManifest(writeManifest(t, `MANIFEST: BuildManifest = BuildManifest(
    target_triple = "x86_64-pc-windows-msvc"`+field+`)
`))
	}
	m, err := load(",\n    memory_region = 536_870_912")
	if err != nil || m.MemoryRegion != 536870912 {
		t.Errorf("memory_region = 536_870_912: %+v, %v", m, err)
	}
	m, err = load(",\n    memory_region = 1_099_511_627_776")
	if err != nil || m.MemoryRegion != MaxMemoryRegion {
		t.Errorf("memory_region = 2**40: %+v, %v", m, err)
	}
	// missing and zero: none declared
	for _, field := range []string{"", ",\n    memory_region = 0"} {
		m, err = load(field)
		if err != nil || m.MemoryRegion != 0 {
			t.Errorf("%q: %+v, %v, want 0", field, m, err)
		}
	}
	for _, bad := range []string{"1_099_511_627_777", "-1"} {
		if _, err := load(",\n    memory_region = " + bad); err == nil || !strings.Contains(err.Error(), "MemoryRegion") {
			t.Errorf("memory_region = %s: err %v, want MemoryRegion range error", bad, err)
		}
	}
	for _, bad := range []string{`"big"`, "2.5", "TRUE"} {
		if _, err := load(",\n    memory_region = " + bad); err == nil || !strings.Contains(err.Error(), "memory_region") {
			t.Errorf("memory_region = %s: err %v, want a memory_region error", bad, err)
		}
	}
}
