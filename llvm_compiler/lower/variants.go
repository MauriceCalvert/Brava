package lower

import "strings"

// The suffixes of the symbols the lowerer derives from a function's symbol
// (its variants). A reader of an image's symbol names (the stack bound, the
// reachability report) takes the list from here, so a variant added here is
// known to every reader: a variant is added as a constant of this block and
// a row of variantSuffixes, nowhere else (TestVariantSuffixesAreTheTable).
const (
	SuffixOwn         = "$own"   // the owned entry of a function taking a parameter by move
	SuffixReuse       = "$reuse" // the template-reuse form of a constructor
	SuffixCoro        = "$coro"  // a generator's coroutine body
	SuffixSole        = "$sole"  // the sole-owner variant (followed by `.<i>` per owned parameter)
	SuffixBor         = "$bor"   // the borrowing variant of a projection (its result is a reference its argument holds)
	SuffixLeaf        = ".leaf"  // the stack-check twin that may raise (status ABI)
	SuffixNR          = ".nr"    // the stack-check twin that cannot raise
	SuffixSret        = ".sret"  // the result-slot variant
	SuffixVP          = ".vp"    // the by-value-parameter variant
	SuffixFrame       = ".frame" // the body behind a stack-check guard
	SuffixStatusEntry = ".sa"    // a local status entry for another unit's no-raise function
)

// variantSuffixes are the suffixes above, each the head of a symbol's tail.
var variantSuffixes = []string{
	SuffixOwn, SuffixReuse, SuffixCoro, SuffixSole, SuffixBor,
	SuffixLeaf, SuffixNR, SuffixSret, SuffixVP, SuffixFrame, SuffixStatusEntry,
}

// optimiserTails are the tails the optimiser and the coroutine split add to
// a symbol: `.cold` and `.llvm.<n>` and `.<n>` clones, a generator's
// `.resume`, `.destroy` and `.cleanup` parts.
var optimiserTails = []string{"cold", "llvm", "resume", "destroy", "cleanup"}

// VariantSuffixes returns the lowerer's variant suffixes (a copy).
func VariantSuffixes() []string { return append([]string(nil), variantSuffixes...) }

// SymbolTail classifies sym against base, a function's symbol: ok is true
// when sym is base itself or base followed by variant suffixes, optimiser
// tails and numeric tails only (`base.nr.625`, `base.vp.sret`); unknown is
// true when sym is base followed by `.` or `$` and something else, a name
// no table here knows. A symbol that is neither is another function.
func SymbolTail(sym, base string) (ok, unknown bool) {
	if !strings.HasPrefix(sym, base) {
		return false, false
	}
	rest := sym[len(base):]
	if rest == "" {
		return true, false
	}
	if rest[0] != '.' && rest[0] != '$' {
		return false, false
	}
	for rest != "" {
		head, tail := rest[:1], rest[1:]
		end := strings.IndexAny(tail, ".$")
		if end < 0 {
			end = len(tail)
		}
		word := tail[:end]
		if !knownTail(head+word) && !numericTail(word) && !optimiserTail(word) {
			return false, true
		}
		rest = tail[end:]
	}
	return true, false
}

func knownTail(s string) bool {
	for _, v := range variantSuffixes {
		if s == v {
			return true
		}
	}
	return false
}

func optimiserTail(w string) bool {
	for _, t := range optimiserTails {
		if w == t {
			return true
		}
	}
	return false
}

func numericTail(w string) bool {
	if w == "" {
		return false
	}
	for _, c := range w {
		if c < '0' || c > '9' {
			return false
		}
	}
	return true
}

// BaseSymbol is sym without its trailing variant suffixes, optimiser tails and
// numeric tails (the function's own symbol), except a generator's `$coro`
// body, which the modules hold as a function of its own.
func BaseSymbol(sym string) string {
	for {
		i := strings.LastIndexAny(sym, ".$")
		if i <= 0 {
			return sym
		}
		tail := sym[i:]
		word := tail[1:]
		if tail != SuffixCoro && (knownTail(tail) || numericTail(word) || optimiserTail(word)) {
			sym = sym[:i]
			continue
		}
		return sym
	}
}
