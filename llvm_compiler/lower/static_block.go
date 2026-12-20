package lower

import "fmt"

// The runtime's static block (R-16-INTR-16, D-RC-19, docs/spec/design/rc_reliability.md
// 5.2): storage reserved in the image, zero at start, whose address
// `brava.static_block` returns. It is raw words only (the Store's pool
// cells, the debug heap's counters; later the scheduler's queues), laid out
// by Runtime/static_block.brava, whose STATIC_BLOCK_BYTES must equal
// staticBlockBytes (TestStaticBlockInStep). Only the runtime unit binds the
// intrinsic, so only the runtime's module defines the global; it has
// external linkage so that a second definition would fail the link rather
// than give the image two blocks.
const (
	staticBlockGlobal = "@brava_rt_static_block"
	staticBlockBytes  = 33472
)

// lowerStaticBlock returns the static block's address, defining the block
// in the module on first use; a unit of the runtime other than its entry
// declares it (the entry defines it: emitRuntimeImageData).
func (l *lowerer) lowerStaticBlock() value {
	if !l.declaredExterns[staticBlockGlobal] {
		l.declaredExterns[staticBlockGlobal] = true
		def := "global [%d x i8] zeroinitializer"
		if l.runtime && !l.runtimeEntry {
			def = "external global [%d x i8]"
		}
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = "+def+", align 64", staticBlockGlobal, staticBlockBytes))
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" [%d x i8], ptr %s, i64 0, i64 0",
		r, staticBlockBytes, staticBlockGlobal)
	return value{reg: r, ty: "ptr"}
}

// defineStaticBlock defines the static block in the runtime's entry, which
// defines it whether or not its own code uses it.
func (l *lowerer) defineStaticBlock() {
	if !l.declaredExterns[staticBlockGlobal] {
		l.declaredExterns[staticBlockGlobal] = true
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = global [%d x i8] zeroinitializer, align 64", staticBlockGlobal, staticBlockBytes))
	}
}
