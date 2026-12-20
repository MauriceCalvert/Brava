package facts

// Checks (docs/spec/design/llvm_facts_design.md 5.2, 7.2, 7.3). Every run-time check the
// lowerer emits goes through one emitter (the lowerer's emitCheck), which
// names the check's kind and asks Check for its form. The form decides
// what the check's failure edge is: Keep, a panic; ProofGuarded, a panic
// guarded by `@brava.proven` (7.3), which the link defines `true` only for
// a program that meets R-00-VERIFY-11 (V1), and LTO then folds the failure
// edge into `unreachable`.

// CheckKind is what a run-time check tests: a row of the design's 7.2.
type CheckKind int

const (
	// CheckRange: an integer value bound to a range type (assignment,
	// initialisation, return, parameter, conversion).
	CheckRange CheckKind = iota + 1
	// CheckIndex: an index or ordinal in range.
	CheckIndex
	// CheckDivZero: a divisor that is not zero.
	CheckDivZero
	// CheckEnsure: an `ensure` at return.
	CheckEnsure
	// CheckInvariant: a loop `invariant`.
	CheckInvariant
	// CheckAssert: an `assert`, and the reads the checker's flow analysis
	// admits (an Option present, a union variant).
	CheckAssert
	// CheckRequire: a `require` at the callee's entry, the library's
	// included (an empty query, a parse of a non-image, Clock's ranges).
	CheckRequire
	// CheckShift: a shift amount (a `require` of Bits.shift_left).
	CheckShift
	// CheckFloat: a float value bound to its type: range, NaN, infinity.
	CheckFloat
	// CheckLimit: an implementation limit (i64 overflow, a wide value
	// narrowed, a bounded collection's capacity, a step of zero).
	CheckLimit
	// CheckExternalEnsure: the `ensure` of an external function.
	CheckExternalEnsure
	// CheckResource: a resource panic (the stack, an allocation).
	CheckResource
	// CheckUnbacked: a logic check the proof raises no obligation for, so
	// nothing discharges it: the bounds of a range of keys a Map's `at`
	// takes. (A range bound to a `Range(T)`, List or Set slot and the sign
	// of a `Countable` result are obligations since finding #2380.) Never
	// on the allow-list.
	CheckUnbacked
)

var checkKindNames = map[CheckKind]string{
	CheckRange: "range", CheckIndex: "index", CheckDivZero: "div-zero",
	CheckEnsure: "ensure", CheckInvariant: "invariant", CheckAssert: "assert",
	CheckRequire: "require", CheckShift: "shift", CheckFloat: "float",
	CheckLimit: "limit", CheckExternalEnsure: "external-ensure",
	CheckResource: "resource", CheckUnbacked: "unbacked",
}

func (k CheckKind) String() string {
	if s, ok := checkKindNames[k]; ok {
		return s
	}
	return "unknown"
}

// CheckSite is one check: its kind, and whether the function it stands in
// is translated by the proof (7.2: a check in the runtime, synthesised
// code, an adapter, a helper or an erased generic body is always Keep).
type CheckSite struct {
	Kind         CheckKind
	Untranslated bool
}

// CheckForm is how a check's failure edge is emitted.
type CheckForm int

const (
	// Keep: the failure edge panics.
	Keep CheckForm = iota
	// ProofGuarded: the failure edge reads `@brava.proven` and goes to
	// `unreachable` when it is true, to the panic when it is false (7.3).
	ProofGuarded
)

// proofGuarded is the allow-list of 7.2: the kinds whose check the proof
// discharges. Empty until F8, whose prerequisites (7.1) are not met: every
// check is Keep.
var proofGuarded = map[CheckKind]bool{}

// neverGuarded are the kinds 7.2 keeps whatever the allow-list says: no
// proof obligation stands behind them (a `require` is the caller's, a
// float binding rests on the float model, a limit, an external `ensure`
// or a resource panic has none, an unbacked check is not raised).
var neverGuarded = map[CheckKind]bool{
	CheckRequire: true, CheckShift: true, CheckFloat: true, CheckLimit: true,
	CheckExternalEnsure: true, CheckResource: true, CheckUnbacked: true,
}

// Check is the form of a check (7.2).
func Check(site CheckSite) CheckForm {
	if site.Kind == 0 {
		panic("facts: a check without a kind")
	}
	if site.Untranslated || neverGuarded[site.Kind] || !proofGuarded[site.Kind] {
		return Keep
	}
	return ProofGuarded
}

// ProvenSymbol is the external `i1` constant a ProofGuarded check reads
// (7.3): defined only by a module the driver generates at the link, `false`
// until F8 defines it `true` for a program that meets V1.
const ProvenSymbol = "@brava.proven"

// TestProofGuard puts kinds on the allow-list until the function it
// returns restores the list: for the lowerer's tests of the ProofGuarded
// form while the list is empty (until F8). Never called by the compiler.
func TestProofGuard(kinds ...CheckKind) (restore func()) {
	saved := proofGuarded
	proofGuarded = make(map[CheckKind]bool, len(saved)+len(kinds))
	for k, v := range saved {
		proofGuarded[k] = v
	}
	for _, k := range kinds {
		proofGuarded[k] = true
	}
	return func() { proofGuarded = saved }
}
