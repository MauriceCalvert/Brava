package lower

import "bravac/check"

// PlatformFact is the value of the Platform member `member` for the build
// target triple, in the form the compile-time evaluator reads
// (check.CheckResult.PlatformFact): the same facts lowerPlatformMember folds
// at a read (finding #123 M1), so a constant computed from a Platform member
// agrees with a read of the member itself. ok is false for a name that is no
// Platform constant.
func PlatformFact(triple, member string) (check.PlatformValue, bool) {
	f := platformFactsFromTriple(triple)
	switch member {
	case "OS":
		return check.PlatformValue{Kind: check.PlatformEnum, N: f.osOrd}, true
	case "ARCHITECTURE":
		return check.PlatformValue{Kind: check.PlatformEnum, N: f.archOrd}, true
	case "ENDIAN":
		return check.PlatformValue{Kind: check.PlatformEnum, N: f.endianOrd}, true
	case "PAGE_BYTES":
		return check.PlatformValue{Kind: check.PlatformCount, N: f.pageBytes}, true
	case "CACHE_LINE_BYTES":
		return check.PlatformValue{Kind: check.PlatformCount, N: f.cacheLine}, true
	case "MAX_PATH_BYTES":
		return check.PlatformValue{Kind: check.PlatformCount, N: f.maxPathBytes}, true
	case "PATH_SEPARATOR":
		return check.PlatformValue{Kind: check.PlatformText, S: f.pathSeparator}, true
	case "LINE_ENDING":
		return check.PlatformValue{Kind: check.PlatformText, S: f.lineEnding}, true
	case "FILENAME_CASE_SENSITIVE":
		return check.PlatformValue{Kind: check.PlatformFlag, B: f.caseSensitive}, true
	case "HAS_AVX2":
		return check.PlatformValue{Kind: check.PlatformFlag, B: f.hasAVX2}, true
	case "HAS_AVX512":
		return check.PlatformValue{Kind: check.PlatformFlag, B: f.hasAVX512}, true
	case "HAS_NEON":
		return check.PlatformValue{Kind: check.PlatformFlag, B: f.hasNEON}, true
	case "HAS_AES_NI":
		return check.PlatformValue{Kind: check.PlatformFlag, B: f.hasAESNI}, true
	}
	return check.PlatformValue{}, false
}
