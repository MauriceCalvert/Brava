package lower

// Platform compile-time constant folding (finding #123 M1).
//
// The `Platform` package (standard_source/Platform/platform.brava) exposes the
// build target as a closed set of compile-time constants — OS,
// ARCHITECTURE, ENDIAN, memory/cache geometry, filesystem/text
// conventions, and the build-baseline CPU-feature flags (§17.27). The
// stdlib declares each member without an initialiser (`OS:
// OperatingSystem`), so a bare member read `Platform.OS` has no value
// to fold and previously fell through to the runtime
// `field_get(null, "OS")` path, returning zero or segfaulting on the
// String members.
//
// This file folds every Platform member to a literal derived from the
// driver's resolved target triple (ctx.Manifest.TargetTriple, threaded
// in via LowerWithTarget). Enum members fold to their i8 ordinal,
// String members to an interned String literal, Count members to an
// i64 literal, Boolean members to i1. Substitution happens at lowering
// time, so a `case Platform.OS is ...` dispatch sees a constant and the
// non-matching arms are dead-code-eliminated downstream (§17.27).
//
// The member list mirrors platform.brava exactly and is closed for v1;
// the enum ordinals match the declaration order of OperatingSystem /
// Architecture / Endian in that file.

import (
	"strconv"
	"strings"
)

// platformFacts holds the folded values for one target triple.
type platformFacts struct {
	osOrd     int64 // OperatingSystem ordinal
	archOrd   int64 // Architecture ordinal
	endianOrd int64 // Endian ordinal (0=Little, 1=Big)

	pageBytes     int64
	cacheLine     int64
	maxPathBytes  int64
	pathSeparator string
	lineEnding    string
	caseSensitive bool

	hasAVX2   bool
	hasAVX512 bool
	hasNEON   bool
	hasAESNI  bool
}

// OperatingSystem / Architecture / Endian ordinals — declaration order
// in standard_source/Platform/platform.brava (closed for v1).
const (
	osWindows     = 0
	osLinux       = 1
	osMacos       = 2
	osFreebsd     = 3
	osEmbededNone = 4

	archX8664   = 0
	archArm64   = 1
	archRiscv64 = 2
	archX8632   = 3
	archArm32   = 4

	endianLittle = 0
	endianBig    = 1
)

// platformFactsFromTriple parses an LLVM-style target triple
// (`<arch>-<vendor>-<os>[-<abi>]`) into the folded Platform values. The
// arch / os tokens are matched case-insensitively against the families
// Brava ships on; an unrecognised triple falls back to a little-endian
// x86_64 / EmbeddedNone shape so every member still folds to a defined
// literal.
func platformFactsFromTriple(triple string) platformFacts {
	t := strings.ToLower(triple)

	f := platformFacts{
		osOrd:         osEmbededNone,
		archOrd:       archX8664,
		endianOrd:     endianLittle,
		pageBytes:     4096,
		cacheLine:     64,
		maxPathBytes:  4096,
		pathSeparator: "/",
		lineEnding:    "\n",
		caseSensitive: true,
	}

	// Architecture — match the more specific tokens first so `x86_64`
	// is not captured by the `x86` / `arm` prefixes.
	switch {
	case strings.Contains(t, "x86_64"), strings.Contains(t, "amd64"):
		f.archOrd = archX8664
	case strings.Contains(t, "aarch64"), strings.Contains(t, "arm64"):
		f.archOrd = archArm64
		f.hasNEON = true
	case strings.Contains(t, "riscv64"):
		f.archOrd = archRiscv64
	case strings.Contains(t, "i386"), strings.Contains(t, "i686"),
		strings.Contains(t, "x86"):
		f.archOrd = archX8632
	case strings.Contains(t, "arm"):
		f.archOrd = archArm32
		f.hasNEON = true
	}

	// Operating system — drives the filesystem / text conventions.
	switch {
	case strings.Contains(t, "windows"), strings.Contains(t, "win32"),
		strings.Contains(t, "msvc"), strings.Contains(t, "mingw"):
		f.osOrd = osWindows
		f.pathSeparator = "\\"
		f.lineEnding = "\r\n"
		f.maxPathBytes = 260
		f.caseSensitive = false
	case strings.Contains(t, "linux"):
		f.osOrd = osLinux
		f.maxPathBytes = 4096
		f.caseSensitive = true
	case strings.Contains(t, "darwin"), strings.Contains(t, "macos"),
		strings.Contains(t, "apple"):
		f.osOrd = osMacos
		f.maxPathBytes = 1024
		f.caseSensitive = false
	case strings.Contains(t, "freebsd"):
		f.osOrd = osFreebsd
		f.maxPathBytes = 1024
		f.caseSensitive = true
	}

	return f
}

// lowerPlatformMember folds a `Platform.<member>` reference to its
// compile-time literal. Returns (value, true) when member is a known
// Platform constant; (zero, false) otherwise so the caller falls
// through to the generic member-access path (which also covers the
// Platform type names — OperatingSystem / Architecture / Endian — that
// appear only in type position and never reach value lowering).
func (l *lowerer) lowerPlatformMember(member string) (value, bool) {
	f := platformFactsFromTriple(l.targetTriple)
	enumV := func(ord int64) (value, bool) {
		return value{reg: strconv.FormatInt(ord, 10), ty: "i8"}, true
	}
	countV := func(n int64) (value, bool) {
		return value{reg: strconv.FormatInt(n, 10), ty: "i64"}, true
	}
	boolV := func(b bool) (value, bool) {
		if b {
			return vTrue, true
		}
		return vFalse, true
	}
	stringV := func(s string) (value, bool) {
		r := l.staticString(s).reg
		return value{reg: r, ty: "ptr"}, true
	}

	switch member {
	case "OS":
		return enumV(f.osOrd)
	case "ARCHITECTURE":
		return enumV(f.archOrd)
	case "ENDIAN":
		return enumV(f.endianOrd)
	case "PAGE_BYTES":
		return countV(f.pageBytes)
	case "CACHE_LINE_BYTES":
		return countV(f.cacheLine)
	case "MAX_PATH_BYTES":
		return countV(f.maxPathBytes)
	case "PATH_SEPARATOR":
		return stringV(f.pathSeparator)
	case "LINE_ENDING":
		return stringV(f.lineEnding)
	case "FILENAME_CASE_SENSITIVE":
		return boolV(f.caseSensitive)
	case "HAS_AVX2":
		return boolV(f.hasAVX2)
	case "HAS_AVX512":
		return boolV(f.hasAVX512)
	case "HAS_NEON":
		return boolV(f.hasNEON)
	case "HAS_AES_NI":
		return boolV(f.hasAESNI)
	}
	return value{}, false
}

// isLinux reports whether the build target is a Linux one: an ELF image
// the runtime starts itself (no C library) and reaches the system through
// system calls (R-16-INTR-16, Runtime/linux.brava).
func (l *lowerer) isLinux() bool {
	return strings.Contains(strings.ToLower(l.targetTriple), "linux")
}
