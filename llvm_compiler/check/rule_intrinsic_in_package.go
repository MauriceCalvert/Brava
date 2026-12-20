package check

import (
	"strings"

	"bravac/parse"
)

// ruleIntrinsicInPackage enforces R-16-INTR-PURE-1/2 (§16.9.9):
// `is intrinsic` outside a gateway names an entry of the normative
// allowlist, and only such an entry. Any other intrinsic there is
// E_INTRINSIC_IMPURE_IN_PACKAGE, whatever LLVM's attributes say.
//
// Exemption (narrow, finding #752): the compiler-built units — the
// standard library's own packages (isStdlib) and the runtime units (inRuntimeUnit) — bind
// the compiler-provided `brava.*` primitives (R-12-RESOLVE-IDENT-1: "compiler-provided
// primitives bound `is intrinsic` in the standard library"; the
// R-16-INTR-PURE-2 parenthetical for `brava.runtime.*`/`brava.panic.*`).
// The raw-memory intrinsics of R-16-INTR-15 are gateway intrinsics: a
// standard-library package binds none of them; the runtime, the
// allocator and memory layer beneath every gateway, keeps them.
//
// The rule-pass dispatcher (rules.go ruleDecl) never recurses into a
// GatewayDecl, so every is-intrinsic FunctionDecl this rule sees is
// outside a gateway — exactly the population the rule governs.
func (c *checker) ruleIntrinsicInPackage(fd *parse.FunctionDecl) {
	if fd.IntrinsicName == "" {
		return
	}
	name := fd.IntrinsicName
	if c.ruleRuntimeOnlyIntrinsic(fd) {
		return
	}
	if intrinsicIsPureInPackage(name) {
		return
	}
	if strings.HasPrefix(name, "brava.") {
		if c.inRuntimeUnit() {
			return
		}
		if c.isStdlib && !rawMemoryIntrinsics[name] {
			return
		}
	}
	c.errorf(fd.Span, "E_INTRINSIC_IMPURE_IN_PACKAGE",
		"`is intrinsic \"%s\"` is not permitted outside a gateway: only the "+
			"allowlisted pure intrinsics of R-16-INTR-PURE-1 may be bound in a "+
			"package (§16.9.9); move the binding into a gateway", name)
}

// runtimeOnlyIntrinsics is the R-16-INTR-16 table
// (D-RC-19, docs/spec/design/rc_reliability.md 5.2): the static block, the atomic
// intrinsics, the status ABI's, the scheduler's, the Store's, the
// panic machinery's and the List accessors' below. They exist so
// the runtime can be written in Brava; no other unit may bind one, a
// gateway included (a program has no package-level state, R-12-PUBCONT-2,
// and shares mutable state only through channels, §13).
var runtimeOnlyIntrinsics = map[string]bool{
	"brava.static_block": true,
	// a runtime record's typed address from a foreign `@Byte`, the
	// binding's result type naming the record (R-16-INTR-17)
	"brava.record_at": true,
	"brava.atomic_add":   true,
	"brava.atomic_load":  true,
	"brava.atomic_store": true,
	"brava.cmpxchg":      true,
	"brava.fence":        true,
	// the status ABI's (R11a): the end of a raise, a status call
	"brava.raise":       true,
	"brava.call_status": true,
	// the scheduler's (Runtime/sched.brava, tasks.brava; D-RC-19): a
	// runtime function's code address the platform calls back, a word the
	// program's build defines, the thread's preemption budget, the
	// spin-wait hint and the cycle counter
	"brava.code_address":   true,
	"brava.link_word":      true,
	"brava.preempt_budget": true,
	"brava.cpu_pause":      true,
	"brava.cycle_counter":  true,
	// the Windows DWARF runtime's suspended fiber stack capture
	"brava.debug_task_stacks":    true,
	"brava.debug_task_registers": true,
	// the platform layer's entry on a system-call target
	// (Runtime/linux.brava): the operating system call
	"brava.syscall": true,
	// the threads and stacks of the same platform file: a stack switch, a
	// new thread and a call of a code address
	"brava.stack_switch":   true,
	"brava.fiber_entry":    true,
	"brava.clone_thread":   true,
	"brava.call_code":      true,
	"brava.call_code_word": true,
	"brava.stack_capture":  true,
	// the Store's (Runtime/release.brava, memory.brava; R-00-PERF-4):
	// the running thread's Store words (its release queue, its free
	// blocks)
	"brava.store_thread": true,
	// the panic machinery's (Runtime/panic_info.brava; R11a): the bounds
	// of the function table the units emit (R-15-INFO-1)
	"brava.function_table": true,
	// the List accessors' (Runtime/sequences.brava, finding #1540): a slot
	// of a List's data block read or written at the width its tag gives
	"brava.slot_load":  true,
	"brava.slot_store": true,
	// the ordered Map kernels' (Runtime/collections.brava): the key type's
	// derived `<` held in a Map's descriptor as a function value, called
	// with the two key words
	"brava.call_less": true,
}

// ruleRuntimeOnlyIntrinsic rejects a binding of a runtime-only intrinsic
// (R-16-INTR-16) outside the runtime units (inRuntimeUnit), in a package or a gateway, with
// E_INTRINSIC_RUNTIME_ONLY, and reports whether the binding was one.
func (c *checker) ruleRuntimeOnlyIntrinsic(fd *parse.FunctionDecl) bool {
	if !runtimeOnlyIntrinsics[fd.IntrinsicName] {
		return false
	}
	if !c.inRuntimeUnit() {
		c.errorf(fd.Span, "E_INTRINSIC_RUNTIME_ONLY",
			"`is intrinsic \"%s\"` is bound only in the language runtime: the static "+
				"block and the atomic intrinsics are not available to programs or "+
				"libraries, a gateway included (R-16-INTR-16)", fd.IntrinsicName)
	}
	return true
}

// rawMemoryIntrinsics is the R-16-INTR-15 table: the Brava-defined
// raw-memory intrinsics a gateway binds over Hardware types.
var rawMemoryIntrinsics = map[string]bool{
	"brava.load_byte": true, "brava.store_byte": true,
	"brava.load_i64": true, "brava.store_i64": true,
	"brava.load_ptr": true, "brava.store_ptr": true,
	"brava.ptr_add": true, "brava.ptr_to_int": true, "brava.int_to_ptr": true,
	"brava.mem.copy": true, "brava.mem.fill": true,
}

// intrinsicIsPureInPackage reports whether `name` is an entry of the
// R-16-INTR-PURE-1 allowlist: `brava.simd.*`, or an `llvm.*` intrinsic
// of an allowlisted family (type-suffixed forms share the entry).
func intrinsicIsPureInPackage(name string) bool {
	if strings.HasPrefix(name, "brava.simd.") {
		return true
	}
	return llvmIntrinsicMemoryNone(name)
}

// llvmIntrinsicMemoryNone reports whether the LLVM intrinsic `name`
// belongs to an allowlisted family of R-16-INTR-PURE-1. The family is
// the segment after the `llvm.` prefix (`llvm.ctpop.i64` -> `ctpop`);
// the checked-arithmetic families are admitted only in their
// `.with.overflow` form.
func llvmIntrinsicMemoryNone(name string) bool {
	rest, ok := strings.CutPrefix(name, "llvm.")
	if !ok {
		return false
	}
	family := rest
	if i := strings.IndexByte(rest, '.'); i >= 0 {
		family = rest[:i]
	}
	if allowlistOverflowFamilies[family] {
		return strings.HasPrefix(rest[len(family):], ".with.overflow")
	}
	return memoryNoneIntrinsics[family]
}

// memoryNoneIntrinsics is the R-16-INTR-PURE-1 allowlist's LLVM
// families (Brava specifies each entry's semantics; LLVM's attribute
// table is not the criterion, R-16-INTR-PURE-4).
var memoryNoneIntrinsics = map[string]bool{
	"ctpop": true, "bswap": true, "ctlz": true, "cttz": true,
	"fshl": true, "fshr": true,
	"sqrt": true, "fabs": true, "fma": true,
}

// allowlistOverflowFamilies are the `llvm.{s,u}{add,sub,mul}.with.overflow.*`
// entries.
var allowlistOverflowFamilies = map[string]bool{
	"sadd": true, "uadd": true, "ssub": true, "usub": true,
	"smul": true, "umul": true,
}
