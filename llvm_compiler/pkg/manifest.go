// Manifest loader for finding #63 M3.
//
// A Brava build manifest is one source file (conventionally
// `manifest.brava`) that declares a single package-level constant
//
//	MANIFEST: BuildManifest = BuildManifest(
//	    target_triple = "x86_64-pc-windows-msvc",
//	    panic_sink    = PanicSinkChoice.Console)
//
// The shape mirrors §21 SystemManifest and is specified by
// docs/spec/14_program.md §14.3 plus the `BuildManifest` package in
// docs/spec/library/buildmanifest.md §17.31. The package itself ships in
// standard_source/BuildManifest/build_manifest.brava (finding #63 M2).
//
// LoadManifest parses one such file and returns a Go `Manifest`
// struct holding the typed field values. The reader runs entirely at
// the AST level: the four §14.3.1 example shapes all reduce to a
// single constructor call whose arguments are string literals, range-
// subtype calls, qualified union variants, and nested constructors.
// Driver-level threading (cwd / --manifest path resolution, in-memory
// default synthesis) lives in cmd/bravac/main.go — M4 of finding #63.
//
// Diagnostics (one error per call; the first detected condition wins):
//
//	E_MANIFEST_NOT_FOUND — the explicit path does not exist.
//	E_MANIFEST_PARSE    — the parser rejected the file.
//	E_MANIFEST_NO_CONSTANT — no MANIFEST constant in the file.
//	E_MANIFEST_WRONG_TYPE — MANIFEST exists but is not BuildManifest.
//
// Malformed Init expressions (unknown field names, wrong variant
// shapes, non-literal values) surface as E_MANIFEST_PARSE so the
// caller sees one consistent code class for "manifest file is not
// usable". This matches the M3 success criterion in finding #63's
// body_md: three positive fixtures (default / mail / user) plus one
// negative fixture per diagnostic.
package pkg

import (
	"fmt"
	"os"
	"strconv"
	"strings"

	"bravac/diag"
	"bravac/parse"
)

// PanicSinkKind enumerates the BuildManifest.PanicSinkChoice
// variants. The numeric ordering matches the spec's variant order so
// downstream tools can persist the value as an integer ordinal if
// they need to.
type PanicSinkKind int

const (
	PanicSinkConsole PanicSinkKind = iota
	PanicSinkEventLog
	PanicSinkMail
	PanicSinkCrashDump
	PanicSinkComposite
	PanicSinkSilent
	PanicSinkUser
)

// String returns the spec variant name (without the `PanicSinkChoice.`
// qualifier) for use in error messages and golden-file output.
func (k PanicSinkKind) String() string {
	switch k {
	case PanicSinkConsole:
		return "Console"
	case PanicSinkEventLog:
		return "EventLog"
	case PanicSinkMail:
		return "Mail"
	case PanicSinkCrashDump:
		return "CrashDump"
	case PanicSinkComposite:
		return "Composite"
	case PanicSinkSilent:
		return "Silent"
	case PanicSinkUser:
		return "User"
	}
	return fmt.Sprintf("PanicSinkChoice(%d)", int(k))
}

// MailConfig mirrors the `MailConfig` group: SMTP delivery details
// for a Mail floor sink.
type MailConfig struct {
	Server string
	Port   int
	From   string
	To     string
}

// PanicSink is the discriminated Go-side representation of a
// PanicSinkChoice variant. Only the field(s) named on the active
// variant are populated; the rest carry zero values.
type PanicSink struct {
	Kind      PanicSinkKind
	Mail      *MailConfig // PanicSinkMail
	CrashDir  string      // PanicSinkCrashDump
	Parts     []PanicSink // PanicSinkComposite
	UserClass string      // PanicSinkUser
}

// ProviderBinding mirrors one `ProviderBinding` group: a consumer
// package with `is separate` slots and the provider unit the build
// links to fill them (brief 80, §12.14).
type ProviderBinding struct {
	Consumer string
	Provider string
}

// Manifest is the Go-side mirror of the `BuildManifest` group: the
// build's target triple, the floor sink the link step should install,
// and the explicit consumer→provider bindings consumed at link. Future
// BuildManifest members land as additional fields with sensible Go
// defaults so older manifests stay valid.
type Manifest struct {
	TargetTriple string
	PanicSink    PanicSink
	Providers    []ProviderBinding
	// Roots are the library roots the manifest lists (R-14-MANIFEST-18),
	// as written: `/`-separated paths relative to the program's source
	// root. The driver validates and resolves them (E_ROOT_NOT_FOUND).
	Roots []string
	// CteStepLimit / CteAllocationLimit are the compile-time-evaluation
	// limits (R-14-MANIFEST-12, R-12-CONST-7/-10); 0 means the default.
	CteStepLimit       int64
	CteAllocationLimit int64
	// SteadyStateFunction is non-empty when memory_discipline is
	// MemoryDiscipline.Static(steady_state_function = ...): the certified
	// no-allocation profile (§14.5, R-14-NOALLOC-1).
	SteadyStateFunction string
	// LibraryAxiomsRefused: library_axioms is LibraryAxioms.Refused, the
	// no-library-axiom profile (§14.6, R-14-NOAXIOM-1).
	LibraryAxiomsRefused bool
	// ForeignFaultExitCode is the ForeignFault exit code
	// (R-14-MANIFEST-19); 0 means the default 139.
	ForeignFaultExitCode int
	// KillTimeoutExitCode is the KillTimeout exit code (R-14-MANIFEST-21);
	// 0 means the default 137.
	KillTimeoutExitCode int
	// KillGraceMilliseconds is the kill grace period (R-14-MANIFEST-22);
	// 0 means the default 5000.
	KillGraceMilliseconds int
	// CallbackValues is the most callback values the program constructs over
	// its whole run (R-14-MANIFEST-24, R-16-CB-18): the size of the table of
	// callback entry points the image carries; 0 means none declared.
	CallbackValues int
	// MemoryRegion is the size in bytes of the one memory region the
	// program's image asks the operating system for at start-up
	// (R-14-MANIFEST-25, R-16-REGION-1); 0 means none declared.
	MemoryRegion int64
	// Workers is the scheduler pool size (R-13-SCHED-1, R-14-MANIFEST-20):
	// 0 selects one worker per processor, 1 the deterministic
	// single-worker mode.
	Workers int
	// InstructionSet is the x86-64 level the build targets
	// (R-14-MANIFEST-23): "Level3" or "AvxFma"; "" means the default,
	// Level3.
	InstructionSet string
	// Path is the manifest file the values were read from; empty for the
	// synthesised default.
	Path string
}

// manifestFieldError is an extractManifest failure that carries its own
// diagnostic code (e.g. E_GROUP_MISSING_FIELD for a manifest omitting
// the undefaulted target_triple, R-14-MANIFEST-15) instead of the
// generic E_MANIFEST_PARSE.
type manifestFieldError struct {
	code string
	msg  string
}

func (e *manifestFieldError) Error() string { return e.msg }

// LoadManifest reads, parses, and structurally validates the manifest
// file at path. Returns the populated Manifest on success or an error
// whose message starts with one of the E_MANIFEST_* codes on failure.
//
// The caller is responsible for path resolution — the default
// `./manifest.brava` discovery and the `--manifest <path>` flag both
// happen one layer up in the driver (finding #63 M4).
func LoadManifest(path string) (*Manifest, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, fmt.Errorf("E_MANIFEST_NOT_FOUND: %s", path)
		}
		return nil, fmt.Errorf("E_MANIFEST_NOT_FOUND: %s: %v", path, err)
	}
	file, pdiags := parse.Parse(src, path)
	if diag.HasErrors(pdiags) {
		return nil, fmt.Errorf("E_MANIFEST_PARSE: %s", diag.Report(pdiags, src))
	}
	cd := findManifestConst(file)
	if cd == nil {
		return nil, fmt.Errorf(
			"E_MANIFEST_NO_CONSTANT: %s: no MANIFEST constant", path)
	}
	if !isBuildManifestType(cd.Typ) {
		return nil, fmt.Errorf(
			"E_MANIFEST_WRONG_TYPE: %s: MANIFEST has type %s, expected BuildManifest",
			path, renderManifestType(cd.Typ))
	}
	m, perr := extractManifest(cd.Init)
	if perr != nil {
		if fe, ok := perr.(*manifestFieldError); ok {
			return nil, fmt.Errorf("%s: %s: %s", fe.code, path, fe.msg)
		}
		return nil, fmt.Errorf("E_MANIFEST_PARSE: %s: %v", path, perr)
	}
	m.Path = path
	return m, nil
}

// findManifestConst returns the top-level `MANIFEST` ConstDecl from
// file, or nil if no constant of that name exists. The manifest file
// is a program-unit (no package wrapper) per §14.3, so a flat walk of
// top-level declarations suffices.
func findManifestConst(file *parse.File) *parse.ConstDecl {
	for _, d := range file.Decls {
		if cd, ok := d.(*parse.ConstDecl); ok && cd.Name.Name == "MANIFEST" {
			return cd
		}
	}
	return nil
}

// isBuildManifestType reports whether the declared type names the
// BuildManifest package's group type. The dotted forms
// `BuildManifest.BuildManifest` and the bare `BuildManifest`
// resolve to the same group (M2's stdlib package has a single public
// group whose name matches its containing package).
func isBuildManifestType(t parse.TypeExpr) bool {
	nt, ok := t.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	leaf := nt.Name[len(nt.Name)-1].Name
	return leaf == "BuildManifest"
}

// renderManifestType formats a TypeExpr for inclusion in the
// E_MANIFEST_WRONG_TYPE message. Only the named and parameterised
// forms appear in practice; anything else renders as "?".
// IsBuildManifestType is the exported form of isBuildManifestType, used
// by the driver's R-14-MANIFEST-7 check (no manifest content in user
// source).
func IsBuildManifestType(t parse.TypeExpr) bool { return isBuildManifestType(t) }

func renderManifestType(t parse.TypeExpr) string {
	switch t := t.(type) {
	case *parse.NamedType:
		parts := make([]string, len(t.Name))
		for i, n := range t.Name {
			parts[i] = n.Name
		}
		return strings.Join(parts, ".")
	case *parse.ParamType:
		return renderManifestType(t.Base) + "(...)"
	case nil:
		return "<no type>"
	}
	return "?"
}

// extractManifest walks the Init expression — required to be a
// `BuildManifest(...)` constructor call — and pulls the field values
// out by argument name. Unknown fields, missing target_triple, or
// malformed argument shapes return an error suitable for wrapping in
// E_MANIFEST_PARSE.
//
// `panic_sink` is optional: the BuildManifest group declares a
// default of PanicSinkChoice.Console, so an absent argument resolves
// to PanicSinkConsole here too.
func extractManifest(init parse.Expr) (*Manifest, error) {
	call, ok := init.(*parse.CallExpr)
	if !ok {
		return nil, fmt.Errorf(
			"MANIFEST initialiser is not a BuildManifest(...) constructor call")
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "BuildManifest" {
		return nil, fmt.Errorf(
			"MANIFEST initialiser must call BuildManifest, got %s",
			renderCallName(call.Func))
	}
	m := &Manifest{
		PanicSink: PanicSink{Kind: PanicSinkConsole},
	}
	sawTarget := false
	for _, arg := range call.Args {
		if arg.Name.Name == "" {
			return nil,
				fmt.Errorf("BuildManifest constructor requires named arguments")
		}
		switch arg.Name.Name {
		case "target_triple":
			s, err := extractString(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("target_triple: %v", err)
			}
			m.TargetTriple = s
			sawTarget = true
		case "panic_sink":
			sink, err := extractPanicSink(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("panic_sink: %v", err)
			}
			m.PanicSink = sink
		case "providers":
			ps, err := extractProviders(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("providers: %v", err)
			}
			m.Providers = ps
		case "roots":
			rs, err := extractStringSet(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("roots: %v", err)
			}
			m.Roots = rs
		case "cte_step_limit":
			n, err := extractLimit(arg.Value, "CteSteps")
			if err != nil {
				return nil, fmt.Errorf("cte_step_limit: %v", err)
			}
			m.CteStepLimit = n
		case "cte_allocation_limit":
			n, err := extractLimit(arg.Value, "CteAllocationUnits")
			if err != nil {
				return nil, fmt.Errorf("cte_allocation_limit: %v", err)
			}
			m.CteAllocationLimit = n
		case "instruction_set":
			set, err := extractInstructionSet(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("instruction_set: %v", err)
			}
			m.InstructionSet = set
		case "library_axioms":
			refused, err := extractLibraryAxioms(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("library_axioms: %v", err)
			}
			m.LibraryAxiomsRefused = refused
		case "memory_discipline":
			fn, err := extractMemoryDiscipline(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("memory_discipline: %v", err)
			}
			m.SteadyStateFunction = fn
		case "foreign_fault_exit_code":
			n, err := extractLimit(arg.Value, "FaultExitCode")
			if err != nil {
				return nil, fmt.Errorf("foreign_fault_exit_code: %v", err)
			}
			if n < 1 || n > 255 {
				return nil, fmt.Errorf("foreign_fault_exit_code %d out of FaultExitCode 1..255", n)
			}
			m.ForeignFaultExitCode = int(n)
		case "kill_timeout_exit_code":
			n, err := extractLimit(arg.Value, "FaultExitCode")
			if err != nil {
				return nil, fmt.Errorf("kill_timeout_exit_code: %v", err)
			}
			if n < 1 || n > 255 {
				return nil, fmt.Errorf("kill_timeout_exit_code %d out of FaultExitCode 1..255", n)
			}
			m.KillTimeoutExitCode = int(n)
		case "kill_grace_milliseconds":
			n, err := extractLimit(arg.Value, "KillGraceMilliseconds")
			if err != nil {
				return nil, fmt.Errorf("kill_grace_milliseconds: %v", err)
			}
			if n < 1 || n > 3600000 {
				return nil, fmt.Errorf("kill_grace_milliseconds %d out of KillGraceMilliseconds 1..3_600_000", n)
			}
			m.KillGraceMilliseconds = int(n)
		case "callback_values":
			n, err := extractInt(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("callback_values: %v", err)
			}
			if n < 0 || n > MaxCallbackValues {
				return nil, fmt.Errorf("callback_values %d out of CallbackValues 0..1_000_000", n)
			}
			m.CallbackValues = int(n)
		case "memory_region":
			n, err := extractInt(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("memory_region: %v", err)
			}
			if n < 0 || int64(n) > MaxMemoryRegion {
				return nil, fmt.Errorf("memory_region %d out of MemoryRegion 0..2**40", n)
			}
			m.MemoryRegion = int64(n)
		case "workers":
			n, err := extractInt(arg.Value)
			if err != nil {
				return nil, fmt.Errorf("workers: %v", err)
			}
			if n < 0 || n > 1024 {
				return nil, fmt.Errorf("workers %d out of WorkerCount 0..1024", n)
			}
			m.Workers = int(n)
		default:
			return nil, fmt.Errorf(
				"unknown BuildManifest field %q", arg.Name.Name)
		}
	}
	if !sawTarget {
		// R-14-MANIFEST-15: target_triple has no default, so omitting it
		// is a group construction missing an undefaulted member.
		return nil, &manifestFieldError{
			code: "E_GROUP_MISSING_FIELD",
			msg:  "BuildManifest(...) omits target_triple, a member with no default (R-14-MANIFEST-15)",
		}
	}
	return m, nil
}

// MaxCallbackValues is the top of the manifest's CallbackValues range
// (R-14-MANIFEST-24).
const MaxCallbackValues = 1000000

// MaxMemoryRegion is the top of the manifest's MemoryRegion range, 2**40
// bytes (R-14-MANIFEST-25).
const MaxMemoryRegion = 1 << 40

// extractStringSet unpacks `Set("a", "b")` (or `Set()`) into its string
// members, in source order with duplicates removed (the set is
// unordered; R-14-MANIFEST-18).
func extractStringSet(e parse.Expr) ([]string, error) {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return nil, fmt.Errorf("must be a Set(...) literal")
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "Set" {
		return nil, fmt.Errorf("must be a Set(...) literal, got %s", renderCallName(call.Func))
	}
	var out []string
	seen := map[string]bool{}
	for _, a := range call.Args {
		if a.Name.Name != "" {
			return nil, fmt.Errorf("Set literal takes positional elements")
		}
		s, err := extractString(a.Value)
		if err != nil {
			return nil, err
		}
		if !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	return out, nil
}

// extractLimit reads a positive integer field written either as a
// literal (`10_000_000`) or as a conversion to its range type
// (`CteSteps(10_000_000)`).
func extractLimit(e parse.Expr, typeName string) (int64, error) {
	if call, ok := e.(*parse.CallExpr); ok {
		id, ok := call.Func.(*parse.IdentExpr)
		if !ok || id.Name.Name != typeName || len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return 0, fmt.Errorf("must be an integer literal or %s(N)", typeName)
		}
		e = call.Args[0].Value
	}
	n, err := extractInt(e)
	if err != nil {
		return 0, err
	}
	if n < 1 {
		return 0, fmt.Errorf("must be positive, got %d", n)
	}
	return int64(n), nil
}

// extractLibraryAxioms reads `LibraryAxioms.Accepted` (or bare `Accepted`),
// returning false, or `LibraryAxioms.Refused`, returning true (§14.6).
func extractLibraryAxioms(e parse.Expr) (bool, error) {
	variant := ""
	switch v := e.(type) {
	case *parse.MemberExpr:
		if id, ok := v.Object.(*parse.IdentExpr); !ok || id.Name.Name != "LibraryAxioms" {
			return false, fmt.Errorf("unknown library_axioms expression %s", renderCallName(v))
		}
		variant = v.Member.Name
	case *parse.IdentExpr:
		variant = v.Name.Name
	default:
		return false, fmt.Errorf("unknown library_axioms expression shape")
	}
	switch variant {
	case "Accepted":
		return false, nil
	case "Refused":
		return true, nil
	}
	return false, fmt.Errorf("unknown LibraryAxioms variant %q", variant)
}

// extractInstructionSet reads `InstructionSet.Level3` or
// `InstructionSet.AvxFma` (or the bare variant), R-14-MANIFEST-23.
func extractInstructionSet(e parse.Expr) (string, error) {
	variant := ""
	switch v := e.(type) {
	case *parse.MemberExpr:
		if id, ok := v.Object.(*parse.IdentExpr); !ok || id.Name.Name != "InstructionSet" {
			return "", fmt.Errorf("unknown instruction_set expression %s", renderCallName(v))
		}
		variant = v.Member.Name
	case *parse.IdentExpr:
		variant = v.Name.Name
	default:
		return "", fmt.Errorf("unknown instruction_set expression shape")
	}
	switch variant {
	case "Level3", "AvxFma":
		return variant, nil
	}
	return "", fmt.Errorf("unknown InstructionSet variant %q", variant)
}

// extractMemoryDiscipline reads `MemoryDiscipline.Unrestricted` (or bare
// `Unrestricted`), returning "", or
// `MemoryDiscipline.Static(steady_state_function = "name")`, returning
// the steady-state function's name (§14.5).
func extractMemoryDiscipline(e parse.Expr) (string, error) {
	variant := ""
	var call *parse.CallExpr
	switch v := e.(type) {
	case *parse.MemberExpr:
		if id, ok := v.Object.(*parse.IdentExpr); !ok || id.Name.Name != "MemoryDiscipline" {
			return "", fmt.Errorf("unknown memory_discipline expression %s", renderCallName(v))
		}
		variant = v.Member.Name
	case *parse.IdentExpr:
		variant = v.Name.Name
	case *parse.CallExpr:
		call = v
		switch f := v.Func.(type) {
		case *parse.MemberExpr:
			if id, ok := f.Object.(*parse.IdentExpr); !ok || id.Name.Name != "MemoryDiscipline" {
				return "", fmt.Errorf("unknown variant qualifier %s", renderCallName(f.Object))
			}
			variant = f.Member.Name
		case *parse.IdentExpr:
			variant = f.Name.Name
		default:
			return "", fmt.Errorf("malformed MemoryDiscipline constructor")
		}
	default:
		return "", fmt.Errorf("unknown memory_discipline expression shape")
	}
	switch variant {
	case "Unrestricted":
		if call != nil {
			return "", fmt.Errorf("Unrestricted takes no arguments")
		}
		return "", nil
	case "Static":
		if call == nil {
			return "", fmt.Errorf("Static requires a steady_state_function argument")
		}
		s, err := extractNamedString(call, "steady_state_function")
		if err != nil {
			return "", err
		}
		if s == "" {
			return "", fmt.Errorf("steady_state_function must name a function")
		}
		return s, nil
	}
	return "", fmt.Errorf("unknown MemoryDiscipline variant %q", variant)
}

// extractProviders unpacks the `providers = List(ProviderBinding(...),
// ...)` shape into a slice of ProviderBinding (brief 80, §12.14). The
// value must be a List(...) literal whose elements are each a
// ProviderBinding constructor with named `consumer` and `provider`
// string arguments. An empty List() yields no bindings.
func extractProviders(e parse.Expr) ([]ProviderBinding, error) {
	listCall, ok := e.(*parse.CallExpr)
	if !ok {
		return nil, fmt.Errorf("providers must be a List(...) literal")
	}
	id, ok := listCall.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "List" {
		return nil, fmt.Errorf("providers must be a List(...) literal, got %s",
			renderCallName(listCall.Func))
	}
	out := make([]ProviderBinding, 0, len(listCall.Args))
	for _, a := range listCall.Args {
		if a.Name.Name != "" {
			return nil, fmt.Errorf("providers list takes positional elements")
		}
		inner, ok := a.Value.(*parse.CallExpr)
		if !ok {
			return nil, fmt.Errorf("each providers element must be a ProviderBinding(...) call")
		}
		iid, ok := inner.Func.(*parse.IdentExpr)
		if !ok || iid.Name.Name != "ProviderBinding" {
			return nil, fmt.Errorf("each providers element must be ProviderBinding(...), got %s",
				renderCallName(inner.Func))
		}
		var pb ProviderBinding
		for _, fa := range inner.Args {
			switch fa.Name.Name {
			case "consumer":
				s, err := extractString(fa.Value)
				if err != nil {
					return nil, fmt.Errorf("ProviderBinding.consumer: %v", err)
				}
				pb.Consumer = s
			case "provider":
				s, err := extractString(fa.Value)
				if err != nil {
					return nil, fmt.Errorf("ProviderBinding.provider: %v", err)
				}
				pb.Provider = s
			case "":
				return nil, fmt.Errorf("ProviderBinding requires named arguments")
			default:
				return nil, fmt.Errorf("unknown ProviderBinding field %q", fa.Name.Name)
			}
		}
		if pb.Consumer == "" || pb.Provider == "" {
			return nil, fmt.Errorf("ProviderBinding requires consumer and provider")
		}
		out = append(out, pb)
	}
	return out, nil
}

// renderCallName formats the function-position expression of a
// constructor CallExpr for inclusion in error messages. Identifier
// and dotted-member forms are both expected here.
func renderCallName(e parse.Expr) string {
	switch e := e.(type) {
	case *parse.IdentExpr:
		return e.Name.Name
	case *parse.MemberExpr:
		return renderCallName(e.Object) + "." + e.Member.Name
	}
	return "?"
}

// extractString unwraps a StringLiteral, removing the surrounding
// double quotes the parser preserves verbatim in Text. Triple-quoted
// and f-strings are rejected — the manifest never needs either.
func extractString(e parse.Expr) (string, error) {
	sl, ok := e.(*parse.StringLiteral)
	if !ok {
		return "", fmt.Errorf("expected a string literal")
	}
	if sl.IsFmt {
		return "", fmt.Errorf("f-strings not allowed in manifest")
	}
	if sl.IsTriple {
		return "", fmt.Errorf("triple-quoted strings not allowed in manifest")
	}
	text := sl.Text
	if len(text) < 2 || text[0] != '"' || text[len(text)-1] != '"' {
		return "", fmt.Errorf("malformed string literal %q", text)
	}
	// Brava strings have no backslash escapes; embedded `""` is an
	// escaped double quote (§3). Reverse that on the way to Go.
	return strings.ReplaceAll(text[1:len(text)-1], `""`, `"`), nil
}

// extractInt reads a positive non-negative integer literal value used
// for the PortNumber subtype's underlying value. The parser hands us
// the raw text (`587`, `1_024`); strconv accepts the underscored
// form once underscores are stripped.
func extractInt(e parse.Expr) (int, error) {
	il, ok := e.(*parse.IntLiteral)
	if !ok {
		return 0, fmt.Errorf("expected an integer literal")
	}
	clean := strings.ReplaceAll(il.Text, "_", "")
	n, err := strconv.Atoi(clean)
	if err != nil {
		return 0, fmt.Errorf("malformed integer literal %q: %v", il.Text, err)
	}
	return n, nil
}

// extractPanicSink resolves the panic_sink argument to a typed
// PanicSink. Three forms appear in §14.3.1's examples:
//
//	PanicSinkChoice.Console                  // no-payload variant
//	PanicSinkChoice.Mail(config = ...)       // payload variant call
//	PanicSinkChoice.User(class_name = "...") // payload variant call
//
// The Composite variant nests recursively. The bare variant name (no
// `PanicSinkChoice.` prefix) is also allowed because Brava permits
// it when the expected union is unambiguous (§5).
func extractPanicSink(e parse.Expr) (PanicSink, error) {
	switch v := e.(type) {
	case *parse.MemberExpr:
		// Qualified no-payload variant: PanicSinkChoice.Console.
		if !isPanicSinkChoiceIdent(v.Object) {
			return PanicSink{},
				fmt.Errorf("unknown panic_sink expression %s",
					renderCallName(v))
		}
		return panicSinkFromVariant(v.Member.Name, nil)
	case *parse.IdentExpr:
		// Bare no-payload variant: Console / Silent.
		return panicSinkFromVariant(v.Name.Name, nil)
	case *parse.CallExpr:
		// Variant with payload.
		variant, err := variantNameFromCall(v.Func)
		if err != nil {
			return PanicSink{}, err
		}
		return panicSinkFromVariant(variant, v)
	}
	return PanicSink{}, fmt.Errorf("unknown panic_sink expression shape")
}

// isPanicSinkChoiceIdent reports whether the leaf of the dotted
// chain is `PanicSinkChoice` — the only legal qualifier on a
// variant constructor in this context.
func isPanicSinkChoiceIdent(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	return ok && id.Name.Name == "PanicSinkChoice"
}

// variantNameFromCall extracts the variant name from the function
// position of a variant-constructor call. Recognised shapes:
//
//	PanicSinkChoice.Mail(...)  → "Mail"
//	Mail(...)                    → "Mail"
func variantNameFromCall(fn parse.Expr) (string, error) {
	switch v := fn.(type) {
	case *parse.MemberExpr:
		if !isPanicSinkChoiceIdent(v.Object) {
			return "", fmt.Errorf("unknown variant qualifier %s",
				renderCallName(v.Object))
		}
		return v.Member.Name, nil
	case *parse.IdentExpr:
		return v.Name.Name, nil
	}
	return "", fmt.Errorf("malformed variant constructor")
}

// panicSinkFromVariant builds a PanicSink for the named variant,
// dispatching to a per-variant payload extractor when call is non-nil.
// Called with call == nil for no-payload variants reached by their
// bare identifier or qualified member form.
func panicSinkFromVariant(name string, call *parse.CallExpr) (PanicSink, error) {
	switch name {
	case "Console":
		return PanicSink{Kind: PanicSinkConsole}, nil
	case "EventLog":
		return PanicSink{Kind: PanicSinkEventLog}, nil
	case "Silent":
		return PanicSink{Kind: PanicSinkSilent}, nil
	case "Mail":
		if call == nil {
			return PanicSink{},
				fmt.Errorf("Mail variant requires a config argument")
		}
		cfg, err := extractMailFromCall(call)
		if err != nil {
			return PanicSink{}, err
		}
		return PanicSink{Kind: PanicSinkMail, Mail: cfg}, nil
	case "CrashDump":
		if call == nil {
			return PanicSink{},
				fmt.Errorf("CrashDump variant requires a dir argument")
		}
		dir, err := extractNamedString(call, "dir")
		if err != nil {
			return PanicSink{}, err
		}
		return PanicSink{Kind: PanicSinkCrashDump, CrashDir: dir}, nil
	case "User":
		if call == nil {
			return PanicSink{},
				fmt.Errorf("User variant requires a class_name argument")
		}
		cls, err := extractNamedString(call, "class_name")
		if err != nil {
			return PanicSink{}, err
		}
		return PanicSink{Kind: PanicSinkUser, UserClass: cls}, nil
	case "Composite":
		if call == nil {
			return PanicSink{},
				fmt.Errorf("Composite variant requires a parts argument")
		}
		parts, err := extractCompositeParts(call)
		if err != nil {
			return PanicSink{}, err
		}
		return PanicSink{Kind: PanicSinkComposite, Parts: parts}, nil
	}
	return PanicSink{}, fmt.Errorf("unknown PanicSinkChoice variant %q", name)
}

// extractMailFromCall accepts the documented Panic.MailSinkConfig and
// the original manifest spelling. Both describe the same SMTP envelope.
func extractMailFromCall(call *parse.CallExpr) (*MailConfig, error) {
	if len(call.Args) != 1 || call.Args[0].Name.Name != "config" {
		return nil, fmt.Errorf("Mail requires a single named `config` argument")
	}
	inner, ok := call.Args[0].Value.(*parse.CallExpr)
	if !ok {
		return nil, fmt.Errorf("Mail.config must be a MailSinkConfig(...) call")
	}
	switch renderCallName(inner.Func) {
	case "Panic.MailSinkConfig", "MailSinkConfig", "BuildManifest.MailSinkConfig", "MailConfig", "BuildManifest.MailConfig":
	default:
		return nil, fmt.Errorf("Mail.config constructor must be Panic.MailSinkConfig")
	}
	cfg := &MailConfig{}
	seen := map[string]bool{}
	for _, arg := range inner.Args {
		name := arg.Name.Name
		switch name {
		case "from":
			name = "sender"
		case "to":
			name = "recipient"
		}
		if seen[name] {
			return nil, fmt.Errorf("MailSinkConfig.%s occurs twice", name)
		}
		seen[name] = true
		var err error
		switch name {
		case "server":
			cfg.Server, err = extractString(arg.Value)
		case "port":
			cfg.Port, err = extractPort(arg.Value)
		case "sender":
			cfg.From, err = extractString(arg.Value)
		case "recipient":
			cfg.To, err = extractString(arg.Value)
		default:
			return nil, fmt.Errorf("unexpected MailSinkConfig argument %q", name)
		}
		if err != nil {
			return nil, fmt.Errorf("MailSinkConfig.%s: %v", name, err)
		}
	}
	for _, field := range []string{"server", "port", "sender", "recipient"} {
		if !seen[field] {
			return nil, fmt.Errorf("MailSinkConfig.%s is required", field)
		}
	}
	return cfg, nil
}

func extractPort(e parse.Expr) (int, error) {
	if call, ok := e.(*parse.CallExpr); ok {
		switch renderCallName(call.Func) {
		case "Panic.SmtpPort", "SmtpPort", "PortNumber":
		default:
			return 0, fmt.Errorf("port must be SmtpPort(N) or an integer literal")
		}
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return 0, fmt.Errorf("SmtpPort takes one positional argument")
		}
		e = call.Args[0].Value
	}
	n, err := extractInt(e)
	if err != nil {
		return 0, err
	}
	if n < 0 || n > 65535 {
		return 0, fmt.Errorf("port %d out of 0..65535", n)
	}
	return n, nil
}

// extractNamedString resolves a single-argument variant call whose
// one named argument is a string-typed payload. Used for CrashDump
// (`dir = ...`) and User (`class_name = ...`).
func extractNamedString(call *parse.CallExpr, name string) (string, error) {
	if len(call.Args) != 1 || call.Args[0].Name.Name != name {
		return "", fmt.Errorf("expected a single named `%s` argument", name)
	}
	return extractString(call.Args[0].Value)
}

// extractCompositeParts unpacks the `Composite(parts = List(...))`
// shape into a slice of PanicSink. The parts argument is a List(E)
// literal whose elements are themselves PanicSinkChoice variants;
// each element is recursively extracted via extractPanicSink.
func extractCompositeParts(call *parse.CallExpr) ([]PanicSink, error) {
	if len(call.Args) != 1 || call.Args[0].Name.Name != "parts" {
		return nil, fmt.Errorf("Composite requires a single named `parts` argument")
	}
	listCall, ok := call.Args[0].Value.(*parse.CallExpr)
	if !ok {
		return nil, fmt.Errorf("Composite.parts must be a List(...) literal")
	}
	id, ok := listCall.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "List" {
		return nil, fmt.Errorf("Composite.parts must be a List(...) literal, got %s",
			renderCallName(listCall.Func))
	}
	parts := make([]PanicSink, 0, len(listCall.Args))
	for _, a := range listCall.Args {
		if a.Name.Name != "" {
			return nil, fmt.Errorf("Composite.parts list takes positional elements")
		}
		ps, err := extractPanicSink(a.Value)
		if err != nil {
			return nil, fmt.Errorf("Composite.parts: %v", err)
		}
		parts = append(parts, ps)
	}
	return parts, nil
}

// SynthesizeDefaultManifest returns the in-memory default manifest
// used when neither `--manifest <path>` nor `./manifest.brava` is
// present. The default carries `panic_sink = Console` and a caller-
// supplied target triple — the driver injects the host triple or the
// `--target` flag's value. R-14-MANIFEST-14 leaves providers unbound.
//
// Lives in this package alongside LoadManifest so M4's driver glue
// has one home for both manifest paths (file or default-synthesised).
func SynthesizeDefaultManifest(targetTriple string) *Manifest {
	return &Manifest{
		TargetTriple: targetTriple,
		PanicSink:    PanicSink{Kind: PanicSinkConsole},
	}
}
