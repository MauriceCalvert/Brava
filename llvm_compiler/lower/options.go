package lower

import (
	"bravac/lower/facts"
	"bravac/lower/ir"
)

// Options selects lowering variants. The zero value is the default path.
// Every function of every unit is emitted from its ownership IR
// (oir_auto.go): since docs/implement/rc_migration_plan.md P11 there is no other
// lowering of a function body.
type Options struct {
	// DebugInfo emits DWARF source locations. DebugProducer and
	// DebugOptimized describe this build in the compile unit.
	DebugInfo      bool
	DebugProducer  string
	DebugOptimized bool
	// DebugMode keeps dynamic checks that can otherwise rely on source facts.
	DebugMode bool
	// Proven: the proof discharged every obligation of the unit in this
	// build (R-00-VERIFY-4). A unit not proven (--prove=false, Core, a
	// pending unit) checks at run time each binding a proof would have
	// covered (R-00-VERIFY-2, finding #2109).
	Proven bool
	// Core: the unit is a package of the standard library (Core)
	Core bool
	// OIRStats, when set, is a file each function's OIR record is appended
	// to as a JSON line (accepted or refused, sizes; "{pid}" expands).
	OIRStats string
	// OIRExport, when set, is a file the unit's functions inside the Lean
	// fragment are written to, one `Counted.Prog` per function in a JSON
	// array ("{unit}" and "{pid}" expand): the input of the W4 agreement
	// test (oir/export.go). The export builds the unit's OIR a second
	// time, apart from the lowering, which does not read it.
	OIRExport string
	// DebugHeap: the unit is linked with the guarded debug runtime; the
	// Store's count primitives check each header first (store.go).
	DebugHeap bool
	// TestCellAlign (bravac -test-cell-align, a testing knob): every
	// class, group and variant cell is acquired on at least this boundary
	// (a power of two up to 64; 0 for the layout's own alignment), so that
	// the Store's aligned acquire and its free (value-representation plan
	// step 6) run under fixtures before any layout needs more than 16.
	TestCellAlign int
	// TestInlineValues (bravac -test-inline-values, which defaults to 3; the
	// zero value here is 0): the level to which inline values are held by
	// value (value-representation plan step 7, inline_value.go): 0 off, 1
	// types holding no reference (k = 0), 2 also those holding one (k = 1),
	// 3 also data unions, Result, member unions, optionals and mutable
	// parameters (sub-steps 7.6 and 7.7, inline_value_union.go).
	TestInlineValues int
	// TestKeep (bravac -test-keep, a testing knob): the symbols of the
	// unit's functions, comma separated, that its @llvm.used lists. The
	// reachability gate (R-14-REACH-1) must fail the build of an image that
	// holds such a function the report does not reach: the knob is that
	// gate's mutation.
	TestKeep string
	// testAfterBodies is a test hook, run once the bodies are lowered.
	testAfterBodies func(l *lowerer)
	// KeepWideBoxes: -rc-free=counted, the heap boxes of 128-bit
	// collection elements are not counted and live for the program
	// (phase P3's revert switch; the default counts and frees them).
	KeepWideBoxes bool
	// Runtime: the unit is the language runtime itself (bravac
	// --runtime-unit, set by rt.bat and rt_debug.bat). Its own functions
	// link as `@brava_rt_<name>`, it raises catalogue panics directly, and
	// it gets no stack check, panic site or frame-table label. The status
	// is the build's, never the package's name (finding #904).
	Runtime bool
	// RuntimeEntry: the runtime unit is the runtime's entry (the build's
	// root), which defines the image's one-per-image runtime data: the
	// thread locals, the static block, the TLS directory, the function
	// table's markers and the platform's start (emitRuntimeImageData). The
	// runtime's other units declare what they use of it.
	RuntimeEntry bool
	// PlatformEntries: in a runtime unit, the runtime functions the
	// platform calls (every name a `brava.code_address` binding of the
	// runtime names, the driver's scan of its sources). The unit that
	// defines one exports its address as `@brava_ca.<f>`, which marks it a
	// platform entry for the status pass; a unit that takes the address
	// of one it does not define reads that constant (emitCodeAddresses).
	PlatformEntries map[string]bool
	// Promises: the program's -promises mode (docs/spec/design/llvm_facts_design.md 5.4):
	// normal, none (only the irreducible promises) or check.
	Promises ir.Mode
	// RuntimeFacts: the facts record of the runtime the unit links
	// (docs/spec/design/llvm_facts_design.md 2.4): C4, C5, C6 and the plain signature of
	// each runtime function. Every unit but the runtime itself is lowered
	// against one; nil is a record that names nothing (every runtime
	// function may raise and may return).
	RuntimeFacts *facts.RuntimeRecord
	// RecordOut: with Runtime, the lowering fills it with the runtime's
	// own record (its mode is the caller's to set).
	RecordOut *facts.RuntimeRecord
	// InstructionSet: the build's x86-64 level (B2, the manifest's
	// `instruction_set`); "" is facts.DefaultInstructionSet. Every
	// definition carries its features.
	InstructionSet facts.InstructionSet
	// LoopReport: print each loop the loop pass saw (oir/loops.go): "on"
	// the loops kept as specified with the reason, "all" the versioned
	// ones too (-loop-report).
	LoopReport string
	// NoLoops: do not version loops (-loops=off), for comparing builds.
	NoLoops bool
	// NoIntervals: the loop pass without the interval analysis, LR8
	// (-loops=shapes), for comparing builds.
	NoIntervals bool
}

// testRuntimeFacts is the record a unit is lowered against when Options
// names none: set only by this package's tests (TestMain, from the built
// runtime's record); the driver always names one.
var testRuntimeFacts *facts.RuntimeRecord
