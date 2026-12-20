package lower

import (
	"bravac/lower/ir"
	"fmt"
	"strings"
)

// Gateway `is intrinsic` bindings (§16.9, R-16-INTR-2..5, finding #709).
//
// A gateway function bound with `is intrinsic "name" ["operand"...]` is
// lowered at each call site to the instruction its name documents. Names
// that are LLVM intrinsics with a call form lower to that instruction;
// the x86 system instructions LLVM exposes no callable intrinsic for
// (invlpg, invpcid, control registers, cpuid, rdmsr / wrmsr, rdgsbase,
// cli / sti / wbinvd, the fences and pause) lower to the equivalent inline
// assembly; the `llvm.atomic.*` and `brava.mem.*` names lower to atomic,
// volatile and bulk (copy / fill) memory instructions; the raw-memory
// family (load / store byte, word and pointer, address arithmetic)
// lowers as in the runtime (R-16-INTR-15). A name outside the table is a loud
// lowering failure (never a silent no-op).

// lowerGatewayIntrinsic emits the call of a gateway function bound to
// the intrinsic name with metadata operands meta (R-16-INTR-5).
func (l *lowerer) lowerGatewayIntrinsic(name string, meta []string, retTy string, args []value) value {
	arg := func(i int, ty string) string {
		if i >= len(args) {
			panic(fmt.Sprintf("lower: intrinsic %q: missing argument %d (R-16-INTR-3)", name, i+1))
		}
		return coerce(l.b, args[i], ty)
	}
	asmVoid := func(text, cons string, ops ...string) value {
		l.b.Emit("call void asm sideeffect \"%s\", \"%s\"(%s)", text, cons, strings.Join(ops, ", "))
		return value{reg: "void", ty: "void"}
	}
	asmRet := func(ty, text, cons string, ops ...string) value {
		r := l.b.FreshReg()
		l.b.Emit("%s = call %s asm sideeffect \"%s\", \"%s\"(%s)", r, ty, text, cons, strings.Join(ops, ", "))
		return l.intrinsicResult(value{reg: r, ty: ty}, retTy)
	}
	register := func() string {
		if len(meta) == 0 {
			panic(fmt.Sprintf("lower: intrinsic %q needs a register operand string (R-16-INTR-5)", name))
		}
		switch meta[0] {
		case "cr0", "cr2", "cr3", "cr4", "cr8":
			return meta[0]
		}
		panic(fmt.Sprintf("lower: intrinsic %q: register %q is not a control register (R-16-INTR-5)", name, meta[0]))
	}
	switch name {
	case "llvm.x86.invlpg":
		return asmVoid("invlpg ($0)", "r,~{memory}", "ptr "+arg(0, "ptr"))
	case "llvm.x86.invpcid":
		t := arg(0, "i64")
		return asmVoid("invpcid ($1), $0", "r,r,~{memory}", "i64 "+t, "ptr "+arg(1, "ptr"))
	case "llvm.read_register.i64":
		return asmRet("i64", "mov %"+register()+", $0", "=r")
	case "llvm.write_register.i64":
		return asmVoid("mov $0, %"+register(), "r,~{memory}", "i64 "+arg(0, "i64"))
	case "llvm.x86.rdgsbase.64":
		return asmRet("i64", "rdgsbase $0", "=r")
	case "llvm.x86.cpuid":
		leaf := arg(0, "i32")
		r := l.b.FreshReg()
		l.b.Emit("%s = call { i32, i32, i32, i32 } asm sideeffect \"cpuid\", \"={ax},={bx},={cx},={dx},{ax},{cx}\"(i32 %s, i32 0)", r, leaf)
		// Several results are one aggregate of words, as every
		// several-result call's (R-16-INTR-4, finding #1092): the
		// destructuring brings each to its target.
		agg := "zeroinitializer"
		for i := 0; i < 4; i++ {
			e := l.b.FreshReg()
			l.b.Emit("%s = extractvalue { i32, i32, i32, i32 } %s, %d", e, r, i)
			w := l.b.FreshReg()
			l.b.Emit("%s = zext i32 %s to i64", w, e)
			n := l.b.FreshReg()
			l.b.Emit("%s = insertvalue {i64, i64, i64, i64} %s, i64 %s, %d", n, agg, w, i)
			agg = n
		}
		return value{reg: agg, ty: "{i64, i64, i64, i64}"}
	case "llvm.x86.rdmsr":
		idx := arg(0, "i32")
		r := l.b.FreshReg()
		l.b.Emit("%s = call { i32, i32 } asm sideeffect \"rdmsr\", \"={ax},={dx},{cx}\"(i32 %s)", r, idx)
		lo, hi := l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = extractvalue { i32, i32 } %s, 0", lo, r)
		l.b.Emit("%s = extractvalue { i32, i32 } %s, 1", hi, r)
		lo64, hi64, sh, v := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = zext i32 %s to i64", lo64, lo)
		l.b.Emit("%s = zext i32 %s to i64", hi64, hi)
		l.b.Emit("%s = shl i64 %s, 32", sh, hi64)
		l.b.Emit("%s = or i64 %s, %s", v, sh, lo64)
		return l.intrinsicResult(value{reg: v, ty: "i64"}, retTy)
	case "llvm.x86.wrmsr":
		idx := arg(0, "i32")
		v := arg(1, "i64")
		lo, sh, hi := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to i32", lo, v)
		l.b.Emit("%s = lshr i64 %s, 32", sh, v)
		l.b.Emit("%s = trunc i64 %s to i32", hi, sh)
		return asmVoid("wrmsr", "{cx},{ax},{dx},~{memory}", "i32 "+idx, "i32 "+lo, "i32 "+hi)
	case "llvm.x86.cli":
		return asmVoid("cli", "~{memory}")
	case "llvm.x86.sti":
		return asmVoid("sti", "~{memory}")
	case "llvm.x86.wbinvd":
		return asmVoid("wbinvd", "~{memory}")
	case "llvm.x86.mfence", "llvm.x86.sse2.mfence":
		return asmVoid("mfence", "~{memory}")
	case "llvm.x86.lfence", "llvm.x86.sse2.lfence":
		return asmVoid("lfence", "~{memory}")
	case "llvm.x86.sse2.pause", "llvm.x86.pause":
		return asmVoid("pause", "~{memory}")
	case "llvm.fence":
		l.b.Emit("fence seq_cst")
		return value{reg: "void", ty: "void"}
	case "llvm.atomic.load.add.i32.p0":
		pa, inc := arg(0, "ptr"), arg(1, "i32")
		r := l.b.FreshReg()
		l.b.Emit("%s = atomicrmw add ptr %s, i32 %s seq_cst, "+pAl4+"", r, pa, inc)
		return l.intrinsicResult(value{reg: r, ty: "i32"}, retTy)
	case "llvm.atomic.load.acquire.i32.p0":
		pa := arg(0, "ptr")
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "i32", Addr: pa, Atomic: "acquire", Align: pAl4})
		return l.intrinsicResult(value{reg: r, ty: "i32"}, retTy)
	case "brava.mem.volatile.load.i32", "brava.mem.volatile.load.i64":
		ty := "i32"
		if strings.HasSuffix(name, "i64") {
			ty = "i64"
		}
		pa := arg(0, "ptr")
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: ty, Addr: pa, Volatile: true})
		if ty == "i32" && retTy == "i64" {
			// Hardware.Uint32 read as an unsigned 32-bit word.
			w := l.b.FreshReg()
			l.b.Emit("%s = zext i32 %s to i64", w, r)
			return value{reg: w, ty: "i64"}
		}
		return l.intrinsicResult(value{reg: r, ty: ty}, retTy)
	case "brava.mem.volatile.store.i32", "brava.mem.volatile.store.i64":
		ty := "i32"
		if strings.HasSuffix(name, "i64") {
			ty = "i64"
		}
		v, pa := arg(1, ty), arg(0, "ptr")
		l.b.Emit("store volatile %s %s, ptr %s", ty, v, pa)
		return value{reg: "void", ty: "void"}
	case "brava.mem.address_of.i64":
		// The value in a fresh cell of the caller's frame: the pointer
		// lives as long as the calling function's activation.
		v := arg(0, "i64")
		slot := l.b.FreshReg()
		l.b.Emit("%s = alloca i64", slot)
		l.b.Emit("store i64 %s, ptr %s", v, slot)
		return value{reg: slot, ty: "ptr"}
	case "brava.load_byte", "brava.store_byte", "brava.load_i64", "brava.store_i64",
		"brava.load_ptr", "brava.store_ptr", "brava.ptr_add", "brava.ptr_to_int",
		"brava.int_to_ptr":
		// The raw-memory family (R-16-INTR-15, finding #751): the same
		// instructions the runtime's own bindings lower to, carried to the
		// binding's Hardware result type.
		if len(args) < rawMemArity(name) {
			panic(fmt.Sprintf("lower: intrinsic %q: missing argument %d (R-16-INTR-3)", name, len(args)+1))
		}
		v := l.lowerIntrinsicCall(name, retTy, args)
		if v.ty == "void" {
			return v
		}
		if v.ty == "i8" && (retTy == "i16" || retTy == "i32" || retTy == "i64") {
			// A byte read is unsigned (Hardware.Uint8 widened to its carrier).
			w := l.b.FreshReg()
			l.b.Emit("%s = zext i8 %s to %s", w, v.reg, retTy)
			return value{reg: w, ty: retTy}
		}
		return l.intrinsicResult(v, retTy)
	case "brava.export_address":
		// the code address of the gateway's `is exported` function whose
		// symbol the binding names (R-16-CEXP-7): its C entry, defined in
		// this unit (the checker keeps the name within the gateway)
		if len(meta) != 1 || meta[0] == "" {
			panic(fmt.Sprintf("lower: intrinsic %q names no exported symbol (R-16-CEXP-7)", name))
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = getelementptr i8, ptr @%s, i64 0", r, meta[0])
		return l.intrinsicResult(value{reg: r, ty: "ptr"}, retTy)
	case "brava.mem.copy":
		// copy(dst, src, n): n bytes, the regions may overlap (memmove), as
		// an IR loop: a Brava program links no C library, so the memmove
		// intrinsic would leave an undefined `memmove` for a length the
		// backend does not expand (the bounded copy's reason, bounded_inline.go)
		d, s, n := arg(0, "ptr"), arg(1, "ptr"), arg(2, "i64")
		l.emitByteLoop(d, s, "", n)
		return value{reg: "void", ty: "void"}
	case "brava.mem.fill":
		// fill(dst, byte, n): n bytes set to byte, as an IR loop (as copy)
		d, v, n := arg(0, "ptr"), arg(1, "i8"), arg(2, "i64")
		l.emitByteLoop(d, "", v, n)
		return value{reg: "void", ty: "void"}
	}
	panic(fmt.Sprintf("lower: gateway intrinsic %q has no lowering (§16.9; finding #709)", name))
}

// emitByteLoop writes n bytes at dst: from src when src is given, else
// the byte `fill`. A copy picks its direction once (forward when dst is
// below src, else backward, so overlapping regions copy as memmove does)
// and runs one plain counted loop, which the optimiser can vectorise.
// The enclosing function is "no-builtins", so no loop is turned back
// into a library call.
func (l *lowerer) emitByteLoop(dst, src, fill, n string) {
	done := l.b.FreshLabel("mem_done")
	if src == "" {
		l.emitCountedByteLoop(dst, "", fill, n, false, done)
		l.b.StartBlock(done)
		return
	}
	di, si, back := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = ptrtoint ptr %s to i64", di, dst)
	l.b.Emit("%s = ptrtoint ptr %s to i64", si, src)
	l.b.Emit("%s = icmp ugt i64 %s, %s", back, di, si)
	fwd, bwd := l.b.FreshLabel("mem_fwd"), l.b.FreshLabel("mem_bwd")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", back, bwd, fwd)
	l.b.StartBlock(fwd)
	l.emitCountedByteLoop(dst, src, "", n, false, done)
	l.b.StartBlock(bwd)
	l.emitCountedByteLoop(dst, src, "", n, true, done)
	l.b.StartBlock(done)
}

// emitCountedByteLoop is one loop of emitByteLoop, from the current
// block, ending with a branch to `exit`: i runs 0..n-1 and the byte at
// i (or at n-1-i when backward) is written.
func (l *lowerer) emitCountedByteLoop(dst, src, fill, n string, backward bool, exit string) {
	pre := l.b.Block.Label
	head, body := l.b.FreshLabel("mem_head"), l.b.FreshLabel("mem_body")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	i, i1, more := "%"+head+".i", "%"+head+".i1", "%"+head+".more"
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, i1, body)
	l.b.Emit("%s = icmp ult i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, exit)
	l.b.StartBlock(body)
	at := i
	if backward {
		last, rev := "%"+head+".last", "%"+head+".rev"
		l.b.Emit("%s = sub i64 %s, 1", last, n)
		l.b.Emit("%s = sub i64 %s, %s", rev, last, i)
		at = rev
	}
	if src != "" {
		sp, v := "%"+head+".sp", "%"+head+".v"
		l.b.Emit("%s = getelementptr i8, ptr %s, i64 %s", sp, src, at)
		l.b.Emit("%s = load i8, ptr %s", v, sp)
		fill = v
	}
	dp := "%" + head + ".dp"
	l.b.Emit("%s = getelementptr i8, ptr %s, i64 %s", dp, dst, at)
	l.b.Emit("store i8 %s, ptr %s", fill, dp)
	l.b.Emit("%s = add i64 %s, 1", i1, i)
	l.b.Emit("br label %%%s", head)
}

// rawMemArity is the operand count of a raw-memory intrinsic.
func rawMemArity(name string) int {
	switch name {
	case "brava.store_byte", "brava.store_i64", "brava.store_ptr", "brava.ptr_add":
		return 2
	}
	return 1
}

// intrinsicResult brings an intrinsic's machine result to the Brava
// result type of the binding (a Hardware integer is carried at its
// declared width or the 64-bit word).
func (l *lowerer) intrinsicResult(v value, retTy string) value {
	if retTy == "" || retTy == "void" || retTy == v.ty {
		return v
	}
	if retTy == "ptr" && v.ty == "i64" {
		r := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", r, v.reg)
		return value{reg: r, ty: "ptr"}
	}
	return value{reg: coerce(l.b, v, retTy), ty: retTy}
}

// gatewayIntrinsicBinding reports the intrinsic name and metadata of a
// gateway `is intrinsic` function entry: registered from the gateway's
// function list, or from its declaration (whose preregistration can
// replace the gateway entry under the same name).
func (e funcEntry) gatewayIntrinsicBinding() (string, []string, bool) {
	if e.gatewayIntrinsic {
		return e.intrinsicName, e.intrinsicArgs, true
	}
	if fd := e.overloadDecl; fd != nil && fd.Gateway != "" && fd.IntrinsicName != "" {
		return fd.IntrinsicName, fd.IntrinsicArgs, true
	}
	return "", nil, false
}
