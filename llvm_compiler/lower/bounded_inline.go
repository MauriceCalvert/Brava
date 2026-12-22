package lower

import (
	"bravac/lower/facts"
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Finding #839 (R-17-BOUNDED-2, R-14-NOALLOC-3): a bounded collection
// stores its elements inside the value. The inline value is a block of
// 5 + Capacity i64 slots: the Store's uniform header (D-RC-1) with the
// immortal count, the runtime seq header (length, capacity, data pointer)
// and the element storage; the value is the address of the seq header
// (inlineHeaderWords in), its data pointer points into the block itself,
// and the immortal count is one no retain/release walk changes, so the
// block is never freed (frame storage, docs/spec/design/rc_reliability.md 2.1). Every read
// operation (length, subscript, iteration, contains) works on the block
// unchanged.
//
// Stage 1 covered a frame local of a BoundedList of non-holding elements
// whose every use stays in the frame: an assignment to it (copied by
// value into the block), `xs = append(xs, e)` / `xs = clear(xs)` (done
// in the block's own storage), and the reads count / length / contains /
// first / last / `xs[i]` / `for x in xs`. Stage 2 widens it: every
// other read (a result, a call argument, a group field, a list element,
// a channel send) is an escape and passes a fresh heap copy of the
// value (inlineEscapeRead), so no escaped value points into the frame.
// Stage 2b removes the copy for three escapes: a call whose result is
// assigned to an inline local writes it into the block through the
// callee's result-slot variant (sretEligible), a copy between inline
// locals moves the slots, and an argument whose parameter the callee
// only reads (paramReadOnly) passes the block itself. A local captured
// by a task or a nested function, or written back through a `mutable` /
// `from` argument, keeps the heap representation.

// The geometry of an inline block, in i64 words: the Store header in
// front of the value, the seq header, then the elements at
// inlineElemWord from the value.
const (
	inlineHeaderWords = 2
	inlineElemWord    = 3
	inlineSeqWords    = inlineHeaderWords + inlineElemWord // [inlineSeqWords+cap x i64]
)

// maxInlineCap bounds the frame storage of one inline value.
const maxInlineCap = check.MaxFrameStorageWords

type inlineLocal struct {
	block string // the value: the seq header inside the entry-block alloca [5+cap x i64]
	ti    *check.TypeInfo
}

// inlineReadCalls are the calls that only read their first argument.
var inlineReadCalls = map[string]bool{
	"count": true, "length": true, "contains": true, "first": true, "last": true, "is_empty": true,
}

func calleeIdent(x *parse.CallExpr) string {
	if id, ok := x.Func.(*parse.IdentExpr); ok {
		return id.Name.Name
	}
	return ""
}

// inlineEligible reports whether the local declared by st is stored
// inline (stage 1).
func (l *lowerer) inlineEligible(name parse.Ident, sym *check.Symbol) (map[*parse.IdentExpr]bool, bool) {
	if sym == nil || name.Name == "_" || l.curFd == nil || l.curFd.Body == nil ||
		l.instSubst != nil || functionYields(l.curFd) {
		return nil, false
	}
	ti := check.AsList(sym.Type) // a BoundedString is a BoundedList(CodePoint, N)
	if !check.IsBounded(ti) || inlineWords(ti) == 0 || inlineWords(ti) > maxInlineCap || l.collPartsHold(ti) {
		return nil, false
	}
	if ti.Kind != check.TkSequence && !l.inlineSetMapOK(sym) {
		return nil, false
	}
	refs := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		return ok && l.cr.Refs[id] == sym
	}
	ok := true
	allowed := map[*parse.IdentExpr]bool{}
	stmtCalls := map[*parse.CallExpr]bool{}
	var nestedRefs []*parse.IdentExpr
	parse.Walk(l.curFd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.ExprStmt:
			if c, isCall := x.Expr.(*parse.CallExpr); isCall {
				stmtCalls[c] = true
			}
		case *parse.NestedFuncStmt:
			// A nested function captures the block by address (finding
			// #847): its references must all read in place.
			parse.Walk(x, func(m parse.Node) {
				if id, isID := m.(*parse.IdentExpr); isID && l.cr.Refs[id] == sym {
					nestedRefs = append(nestedRefs, id)
				}
			})
		case *parse.SpawnStmt:
			parse.Walk(x, func(m parse.Node) {
				if id, isID := m.(*parse.IdentExpr); isID && l.cr.Refs[id] == sym {
					ok = false
				}
			})
		case *parse.NameBindStmt:
			// `xs[i] = v` stores into the block in place (stage 3).
			if ix, isIx := x.LHS.(*parse.IndexExpr); isIx && refs(ix.Array) {
				if ix.Via != "" {
					ok = false
				}
				allowed[ix.Array.(*parse.IdentExpr)] = true
			}
			if !refs(x.LHS) {
				return
			}
			allowed[x.LHS.(*parse.IdentExpr)] = true
			if bx, isCat := x.RHS.(*parse.ConcatExpr); isCat && refs(bx.Left) {
				// `xs = xs & e` and its shorthand `xs &= e` append in the
				// block (finding #847).
				allowed[bx.Left.(*parse.IdentExpr)] = true
				if refs(bx.Right) {
					allowed[bx.Right.(*parse.IdentExpr)] = true
				}
			}
			if c, isCall := x.RHS.(*parse.CallExpr); isCall && len(c.Args) > 0 && refs(c.Args[0].Value) {
				switch calleeIdent(c) {
				case "append":
					if len(c.Args) == 2 {
						allowed[c.Args[0].Value.(*parse.IdentExpr)] = true
					}
				case "clear":
					if len(c.Args) == 1 {
						allowed[c.Args[0].Value.(*parse.IdentExpr)] = true
					}
				}
			}
		case *parse.CompoundAssignStmt:
			// `xs[i] op= v` is a read and an in-place store (stage 3).
			if ix, isIx := x.LHS.(*parse.IndexExpr); isIx && refs(ix.Array) {
				if ix.Via != "" {
					ok = false
				}
				allowed[ix.Array.(*parse.IdentExpr)] = true
			}
			if refs(x.LHS) {
				ok = false
			}
		case *parse.DestructureStmt:
			// A target written by a tuple result-slot call receives the
			// result in its block (finding #847).
			_, tfd, tup := l.tupCall(x.RHS)
			for i, nm := range x.Names {
				if nm.Name == name.Name {
					if !tup || i >= len(l.cr.Symbols[tfd].Type.Returns) ||
						!l.inlineResultType(l.cr.Symbols[tfd].Type.Returns[i]) {
						ok = false
					}
				}
			}
		case *parse.CallExpr:
			// A `mutable` argument of a call statement to a user function
			// passes the block (finding #847, bounded_inline_mut.go); a
			// `from` argument and any other reference in a call taking
			// loans keep the heap representation.
			mutOK := stmtCalls[x] && l.inlineMutCall(x)
			loanArg := map[parse.Expr]bool{}
			for _, a := range x.Args {
				if a.From && refs(a.Value) {
					ok = false
				}
				if a.Mutable && refs(a.Value) {
					if !mutOK {
						ok = false
					}
					loanArg[a.Value] = true
					allowed[a.Value.(*parse.IdentExpr)] = true
				}
			}
			if cs := l.calleeSym(x); cs != nil {
				if fd, isFd := cs.Decl.(*parse.FunctionDecl); isFd {
					for _, p := range fd.Params {
						if p.Mutable || p.From {
							parse.Walk(x, func(m parse.Node) {
								if id, isID := m.(*parse.IdentExpr); isID && l.cr.Refs[id] == sym && !loanArg[id] {
									ok = false
								}
							})
						}
					}
				}
			}
			// A parameter its callee only reads takes the block itself
			// (stage 2b): the callee sees the value in place.
			if fd := l.calleeDecl(x); fd != nil {
				for i, a := range x.Args {
					if refs(a.Value) && !a.Mutable && !a.From && a.Name.Name == "" && l.paramReadOnly(fd, i) {
						allowed[a.Value.(*parse.IdentExpr)] = true
					}
				}
			}
			if inlineReadCalls[calleeIdent(x)] && len(x.Args) > 0 && refs(x.Args[0].Value) {
				allowed[x.Args[0].Value.(*parse.IdentExpr)] = true
			}
		case *parse.IndexExpr:
			if x.Via == "" && refs(x.Array) {
				allowed[x.Array.(*parse.IdentExpr)] = true
			}
		case *parse.ForStmt:
			if refs(x.Iter) {
				allowed[x.Iter.(*parse.IdentExpr)] = true
			}
		}
	})
	for _, id := range nestedRefs {
		if !allowed[id] {
			ok = false
		}
	}
	return allowed, ok
}

// emitInlineHeader writes the empty inline value of capacity c into the
// block at base ([5+c x i64]) and returns the value: the Store header
// {STORE_RAW_SEQ, immortal} (an inline value holds no owning slot,
// inlineCandidate), then the seq header with length 0,
// capacity c and the data pointer into the block.
func (l *lowerer) emitInlineHeader(base string, c int64, tag int) string {
	l.emitImmortalHeader(base, storeKindRawSeq)
	block := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", block, base, inlineHeaderWords)
	l.b.Emit("store i64 0, ptr %s", block)
	cp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 1", cp, block)
	// (the capacity word carries the slot tag of the element type,
	// finding #1540)
	l.b.Emit("store i64 %d, ptr %s", capWord(c, tag), cp)
	dp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 2", dp, block)
	data := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", data, block, inlineElemWord)
	l.b.Emit("store ptr %s, ptr %s", data, dp)
	return block
}

// emitImmortalHeader writes the Store's uniform header with the immortal
// count at base, the start of frame or interior storage whose value
// follows it (D-RC-1, docs/spec/design/rc_reliability.md 2.1): desc is a kind code or a
// descriptor record's address (a constant expression).
func (l *lowerer) emitImmortalHeader(base string, desc any) {
	l.b.Emit("store i64 %v, ptr %s", desc, base)
	cp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 1", cp, base)
	l.b.Emit("store i64 %d, ptr %s", storeImmortal, cp)
}

// emitInlineFull panics RangeOverflow unless n satisfies op against the
// capacity (the R-17-BOUNDED-3 growth obligation).
func (l *lowerer) emitInlineFull(n, op string, c int64) {
	over := l.b.FreshReg()
	l.b.Emit("%s = icmp %s i64 %s, %d", over, op, n, c)
	failL := l.b.FreshLabel("bounded_full")
	okL := l.b.FreshLabel("bounded_ok")
	l.checkBranch(facts.CheckLimit, over, false, okL, failL, panicWith(fmt.Sprintf("RangeOverflow: the result exceeds the capacity %d of its bounded type", c)))
	l.b.StartBlock(okL)
}

// inlineCopyFrom copies the elements of the seq src into the inline
// block of capacity c and sets its length.
func (l *lowerer) inlineCopyFrom(block, src string, c int64) {
	l.inlineCopyFromAs(block, src, c, true)
}

// inlineCopyFromAs is inlineCopyFrom; check false omits the capacity
// check for a src of the block's own bounded type, whose count its type
// already bounds (R-17-BOUNDED-3: checked where it was bound).
func (l *lowerer) inlineCopyFromAs(block, src string, c int64, checked bool) {
	l.inlineCopyFromTag(block, src, c, checked, -1)
}

// inlineCopyFromTag is inlineCopyFromAs for a block whose slot tag the
// caller knows (tag >= 0: the element type's, finding #1774). A source
// of that tag (every seq of the block's own element type has it) is
// copied by a loop at the slot's width, written for that width alone; any
// other source takes the slot-by-slot path out of line. tag < 0 reads the
// block's own tag at run time.
func (l *lowerer) inlineCopyFromTag(block, src string, c int64, checked bool, tag int) {
	n := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: src})
	if checked {
		l.emitInlineFull(n, "sgt", c)
	}
	sdp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 2", sdp, src)
	sd := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: sd, Ty: "ptr", Addr: sdp})
	dst := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", dst, block, inlineElemWord)
	// The slot copy is an IR loop: the program links no C library, so
	// the memmove intrinsic has no target (a self-copy is a no-op).
	// The slots are as wide as the tags of the two capacity words say
	// (finding #1540): two word seqs copy by the word loop, any other pair
	// slot by slot through the tag-dispatching helpers.
	l.ensureSlotHelpers()
	if tag >= 0 {
		l.inlineCopyTyped(dst, sd, src, n, tag)
		l.b.Emit("store i64 %s, ptr %s", n, block)
		return
	}
	scp, sc, dcp, dc, st, dt, both := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 1", scp, src)
	l.b.EmitLoad(ir.Load{Dst: sc, Ty: "i64", Addr: scp})
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", dcp, block, 1)
	l.b.EmitLoad(ir.Load{Dst: dc, Ty: "i64", Addr: dcp})
	l.b.Emit("%s = lshr i64 %s, %d", st, sc, check.SlotTagShift)
	l.b.Emit("%s = lshr i64 %s, %d", dt, dc, check.SlotTagShift)
	l.b.Emit("%s = or i64 %s, %s", both, st, dt)
	isWord := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", isWord, both)
	pre := l.b.Block.Label
	headL, bodyL, doneL := l.b.FreshLabel("inl_copy_head"), l.b.FreshLabel("inl_copy_body"), l.b.FreshLabel("inl_copy_done")
	genL, genBodyL, genDoneL := l.b.FreshLabel("inl_copy_ghead"), l.b.FreshLabel("inl_copy_gbody"), l.b.FreshLabel("inl_copy_gdone")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", isWord, headL, genL)
	l.b.StartBlock(genL)
	// two seqs of the same narrow tag copy as bytes (n slots of the width)
	sameT, bw, bsh, nb := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, %s", sameT, st, dt)
	l.b.Emit("%s = and i64 %s, 3", bw, st)
	l.b.Emit("%s = sub i64 3, %s", bsh, bw)
	l.b.Emit("%s = shl i64 %s, %s", nb, n, bsh)
	byL := genL + "_by"
	l.b.Emit("br i1 %s, label %%%s, label %%%s", sameT, byL, genL+"_sl")
	l.b.StartBlock(byL)
	bi, bi1 := "%"+byL+".i", "%"+byL+".i1"
	l.b.Emit("br label %%%s", byL+"_c")
	l.b.StartBlock(byL + "_c")
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", bi, byL, bi1, byL+"_b")
	bmore := "%" + byL + ".more"
	l.b.Emit("%s = icmp slt i64 %s, %s", bmore, bi, nb)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", bmore, byL+"_b", genDoneL)
	l.b.StartBlock(byL + "_b")
	bsp, bdp, bv := "%"+byL+".sp", "%"+byL+".dp", "%"+byL+".v"
	l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %s", bsp, sd, bi)
	l.b.EmitLoad(ir.Load{Dst: bv, Ty: "i8", Addr: bsp})
	l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %s", bdp, dst, bi)
	l.b.Emit("store i8 %s, ptr %s", bv, bdp)
	l.b.Emit("%s = add i64 %s, 1", bi1, bi)
	l.b.Emit("br label %%%s", byL+"_c")
	l.b.StartBlock(genL + "_sl")
	gi, gi1 := "%"+genL+".i", "%"+genL+".i1"
	l.b.Emit("br label %%%s", genL+"_c")
	l.b.StartBlock(genL + "_c")
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", gi, genL+"_sl", gi1, genBodyL)
	gmore := "%" + genL + ".more"
	l.b.Emit("%s = icmp slt i64 %s, %s", gmore, gi, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", gmore, genBodyL, genDoneL)
	l.b.StartBlock(genBodyL)
	ge := "%" + genL + ".e"
	l.b.Emit("%s = call i64 @brava_slot_load(ptr %s, i64 %s, i64 %s)", ge, sd, gi, st)
	l.b.Emit("call void @brava_slot_store(ptr %s, i64 %s, i64 %s, i64 %s)", dst, gi, dt, ge)
	l.b.Emit("%s = add i64 %s, 1", gi1, gi)
	l.b.Emit("br label %%%s", genL+"_c")
	l.b.StartBlock(genDoneL)
	l.b.Emit("br label %%%s", doneL+"_j")
	l.b.StartBlock(headL)
	// Named loop registers: a builder numbering registers in emission
	// order (a layout codec body) rejects the forward phi operand.
	i, i1 := "%"+headL+".i", "%"+headL+".i1"
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, i1, bodyL)
	more := "%" + headL + ".more"
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	sp, dp, e := "%"+headL+".sp", "%"+headL+".dp", "%"+headL+".e"
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", sp, sd, i)
	l.b.EmitLoad(ir.Load{Dst: e, Ty: "i64", Addr: sp})
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", dp, dst, i)
	l.b.Emit("store i64 %s, ptr %s", e, dp)
	l.b.Emit("%s = add i64 %s, 1", i1, i)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	l.b.Emit("br label %%%s", doneL+"_j")
	l.b.StartBlock(doneL + "_j")
	l.b.Emit("store i64 %s, ptr %s", n, block)
}

// inlineCopyTyped copies the n slots of the seq src (data block sd) into
// the block data dst, whose slots have the tag tag (inlineCopyFromTag): a
// source of the same tag by a loop at the slot's width (the likely way, so
// the loop is straight-line code), another by slot through the
// dispatching helpers.
func (l *lowerer) inlineCopyTyped(dst, sd, src, n string, tag int) {
	scp, sc, st, same := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 1", scp, src)
	l.b.EmitLoad(ir.Load{Dst: sc, Ty: "i64", Addr: scp})
	l.b.Emit("%s = lshr i64 %s, %d", st, sc, check.SlotTagShift)
	l.b.Emit("%s = icmp eq i64 %s, %d", same, st, tag)
	pre := l.b.Block.Label
	fHead, gHead, gBody, doneL := l.b.FreshLabel("inl_tcopy_head"), l.b.FreshLabel("inl_tcopy_ghead"), l.b.FreshLabel("inl_tcopy_gbody"), l.b.FreshLabel("inl_tcopy_done")
	l.b.Emit("br i1 %s, label %%%s, label %%%s, !prof %s", same, fHead, gHead, l.mdLikely())
	l.b.StartBlock(fHead)
	l.emitCopySlots(dst, sd, n, tag)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(gHead)
	gi, gi1, gmore := "%"+gHead+".i", "%"+gHead+".i1", "%"+gHead+".more"
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", gi, pre, gi1, gBody)
	l.b.Emit("%s = icmp slt i64 %s, %s", gmore, gi, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", gmore, gBody, doneL)
	l.b.StartBlock(gBody)
	ge := "%" + gHead + ".e"
	l.b.Emit("%s = call i64 @brava_slot_load(ptr %s, i64 %s, i64 %s)", ge, sd, gi, st)
	l.b.Emit("call void @brava_slot_store(ptr %s, i64 %s, i64 %d, i64 %s)", dst, gi, tag, ge)
	l.b.Emit("%s = add i64 %s, 1", gi1, gi)
	l.b.Emit("br label %%%s", gHead)
	l.b.StartBlock(doneL)
}

// Stage 2b (R-14-NOALLOC-3): a function whose result is a bounded List
// of non-holding elements also has a result-slot variant `<name>.sret`
// taking the caller's block first. The variant writes its result into
// that block (inlineAssign) and returns it, so a call whose result is
// assigned to an inline local allocates nothing. Every other call keeps
// the plain function and its heap result.

// sretEligible reports whether fd has a result-slot variant for a bounded
// result. The predicate depends on fd alone, so every module agrees on it.
func (l *lowerer) sretEligible(fd *parse.FunctionDecl) bool { return l.sretDecl(fd, false) }

// vretEligible reports whether fd has a result-slot variant, under the same
// name, for a group result held by value (sub-step 7.4, knob
// -test-inline-values; with the knob off, never).
func (l *lowerer) vretEligible(fd *parse.FunctionDecl) bool { return l.sretDecl(fd, true) }

func (l *lowerer) sretDecl(fd *parse.FunctionDecl, byValue bool) bool {
	if fd == nil || fd.Body == nil || fd.IntrinsicName != "" || fd.IsExternal ||
		fd.IsSeparate || functionYields(fd) || len(fd.Returns) != 1 || fd.Name.Name == "main" || ownsEndReturn(fd) {
		return false
	}
	sym := l.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != 1 {
		return false
	}
	for _, pt := range sym.Type.Params {
		if pt == nil || pt.Kind == check.TkTypeParam {
			return false
		}
	}
	rt := sym.Type.Returns[0]
	if byValue {
		// a result held by value: the variant writes the layout bytes into
		// the caller's block. A generic function's instances have names of
		// their own and no variant.
		if !l.vretByValue(rt) || mentionsTypeParamFn(sym.Type) || len(genericParamNamesIn(l.cr, fd, l.instOrigParam)) > 0 {
			return false
		}
	} else if !check.IsBounded(rt) || !isCollKind(rt.Kind) || inlineWords(rt) <= 0 || inlineWords(rt) > maxInlineCap || l.collPartsHold(rt) {
		return false
	}
	ok := true
	parse.Walk(fd.Body, func(n parse.Node) {
		switch n.(type) {
		case *parse.NestedFuncStmt, *parse.SpawnStmt:
			ok = false
		}
	})
	return ok
}

// lowerSretVariant emits fd's result-slot variant under name.sret.
func (l *lowerer) lowerSretVariant(fd *parse.FunctionDecl, pkg, name string) {
	saved := l.curSret
	l.curSret = "%__sret"
	defer func() { l.curSret = saved }()
	l.lowerFunctionNamed(fd, pkg, sretName(name))
}

func sretName(mangled string) string {
	if strings.HasPrefix(mangled, "@\"") {
		return mangled[:len(mangled)-1] + SuffixSret + "\""
	}
	return mangled + SuffixSret
}

// sretRewrite turns the plain call being emitted into its result-slot
// variant when the call is the pending one (lowerCallOverload).
func (l *lowerer) sretRewrite(x *parse.CallExpr, fd *parse.FunctionDecl, mangled string, parts []string) (string, []string, bool) {
	if l.sretCall == nil || l.sretCall != x {
		return mangled, parts, false
	}
	l.sretCall = nil
	name := sretName(mangled)
	defined := false
	for _, f := range l.b.Mod.Funcs {
		if f.Name == name {
			defined = true
			break
		}
	}
	if !defined {
		ps := []string{"ptr"}
		if fs := l.cr.Symbols[fd]; fs != nil && fs.Type != nil {
			for i, pt := range fs.Type.Params {
				t := ir.LLVMType(pt)
				if i < len(fd.Params) && fd.Params[i].Mutable {
					t = "ptr"
				}
				ps = append(ps, t)
			}
		}
		l.addExtern("ptr " + name + "(" + strings.Join(ps, ", ") + ")")
	}
	return name, append([]string{"ptr " + l.sretDest}, parts...), true
}

// paramReadOnly reports whether fd's i-th parameter is only read in
// place by fd's body (count / length / contains / first / last /
// is_empty, a subscript, iteration): the caller may pass an inline
// block for it, since no use outlives the call.
func (l *lowerer) paramReadOnly(fd *parse.FunctionDecl, i int) bool {
	if fd == nil || fd.Body == nil || i >= len(fd.Params) || fd.Params[i].Mutable || fd.Params[i].From ||
		functionYields(fd) {
		return false
	}
	name := fd.Params[i].Name.Name
	isParam := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		if !ok || id.Name.Name != name {
			return false
		}
		s := l.cr.Refs[id]
		return s != nil && s.Kind == check.SymParameter
	}
	ok := true
	allowed := map[parse.Expr]bool{}
	var nodes []parse.Node
	for _, r := range fd.Requires {
		nodes = append(nodes, r)
	}
	for _, r := range fd.Ensures {
		nodes = append(nodes, r)
	}
	for _, d := range fd.Locals {
		nodes = append(nodes, d)
	}
	nodes = append(nodes, fd.Body)
	for _, root := range nodes {
		parse.Walk(root, func(n parse.Node) {
			switch x := n.(type) {
			case *parse.NestedFuncStmt, *parse.SpawnStmt:
				parse.Walk(x, func(m parse.Node) {
					if e, isE := m.(parse.Expr); isE && isParam(e) {
						ok = false
					}
				})
			case *parse.NameBindStmt:
				if ix, isIx := x.LHS.(*parse.IndexExpr); isIx && isParam(ix.Array) {
					ok = false
				}
			case *parse.CompoundAssignStmt:
				if ix, isIx := x.LHS.(*parse.IndexExpr); isIx && isParam(ix.Array) {
					ok = false
				}
			case *parse.CallExpr:
				if inlineReadCalls[calleeIdent(x)] && len(x.Args) > 0 && isParam(x.Args[0].Value) {
					allowed[x.Args[0].Value] = true
				}
				if len(x.Args) > 0 && isParam(x.Args[0].Value) && l.collUpdateCall(x) {
					// `grown = append(xs, v)`: the Core update builds a new
					// value from the parameter and keeps nothing of it
					// (frameFromUpdate writes it into a frame block; a
					// persistent update copies; an in-place one needs a
					// sole holder, which a caller's block never is)
					allowed[x.Args[0].Value] = true
				}
			case *parse.ConcatExpr:
				// `grown = xs & ys`: a new value, each operand only read
				for _, side := range []parse.Expr{x.Left, x.Right} {
					if isParam(side) {
						allowed[side] = true
					}
				}
			case *parse.IndexExpr:
				if x.Via == "" && isParam(x.Array) {
					allowed[x.Array] = true
				}
			case *parse.ForStmt:
				if isParam(x.Iter) {
					allowed[x.Iter] = true
				}
			}
		})
	}
	for _, root := range nodes {
		parse.Walk(root, func(n parse.Node) {
			if e, isE := n.(parse.Expr); isE && isParam(e) && !allowed[e] {
				ok = false
			}
			// An unresolved use (a body the checker did not resolve here)
			// is unknown: the parameter takes a heap value.
			if id, isID := n.(*parse.IdentExpr); isID && id.Name.Name == name && l.cr.Refs[id] == nil {
				ok = false
			}
		})
	}
	return ok
}

// collUpdateOps are the Core updates of a collection that return a new
// value of it: `t = op(xs, ...)` builds t from xs and keeps nothing of xs.
var collUpdateOps = map[string]bool{"append": true, "insert": true, "prepend": true, "remove": true,
	"add": true, "put": true, "clear": true}

// collUpdateCall reports a call of one of collUpdateOps resolved to the
// Core operation (no user function of that name).
func (l *lowerer) collUpdateCall(x *parse.CallExpr) bool {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || !collUpdateOps[id.Name.Name] {
		return false
	}
	sym := l.calleeSymOf(x)
	if sym == nil {
		return true
	}
	if fd, isFd := sym.Decl.(*parse.FunctionDecl); isFd {
		return universeStub(fd)
	}
	return sym.Decl == nil && check.BuiltinFunctionNames()[id.Name.Name]
}

// Finding #855 (R-17-BOUNDED-1/-2): a BoundedSet(T, C) and a
// BoundedMap(K, V, C) of non-holding parts are seq-backed like a
// BoundedList, so a frame local of either is an inline block too: C
// element slots for a Set, 2C key-value slots for a Map. Its literal
// fills the block (litDest), an assignment copies the value in, the
// reads count / contains / `m[k]` / `for` work on the block, and every
// other read is an escape reading a heap copy.

// inlineWords is the storage slots of an inline block of ti: C for a
// BoundedList or BoundedSet, 2C for a BoundedMap, 0 for any other type.
func inlineWords(ti *check.TypeInfo) int64 {
	if !check.IsBounded(ti) {
		return 0
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet:
		return ti.BoundedCap
	case check.TkCollection:
		return 2 * ti.BoundedCap
	}
	return 0
}

// inlineSetMapOK reports whether every reference to the Set or Map
// local sym is an inline use: a plain assignment target, an in-place
// read, or an escape. A `mutable` / `from` argument, a compound
// assignment, a destructure target, a concatenation and a capture by a
// nested function or task keep the heap representation.
func (l *lowerer) inlineSetMapOK(sym *check.Symbol) bool {
	refs := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		return ok && l.cr.Refs[id] == sym
	}
	ok := true
	parse.Walk(l.curFd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NestedFuncStmt, *parse.SpawnStmt:
			parse.Walk(x, func(m parse.Node) {
				if id, isID := m.(*parse.IdentExpr); isID && l.cr.Refs[id] == sym {
					ok = false
				}
			})
		case *parse.CallExpr:
			for _, a := range x.Args {
				if (a.Mutable || a.From) && refs(a.Value) {
					ok = false
				}
			}
			if name, _ := l.callNameAndPkg(x); name == "start" {
				for _, a := range x.Args {
					if refs(a.Value) {
						ok = false
					}
				}
			}
		case *parse.CompoundAssignStmt:
			if refs(x.LHS) {
				ok = false
			}
			if ix, isIx := x.LHS.(*parse.IndexExpr); isIx && refs(ix.Array) {
				ok = false
			}
		case *parse.NameBindStmt:
			if ix, isIx := x.LHS.(*parse.IndexExpr); isIx && refs(ix.Array) {
				ok = false
			}
		case *parse.DestructureStmt:
			for _, nm := range x.Names {
				if nm.Name == sym.Name {
					ok = false
				}
			}
		case *parse.ConcatExpr:
			if refs(x.Left) || refs(x.Right) {
				ok = false
			}
		}
	})
	return ok
}

// inlineMutCall reports a call statement whose `mutable` arguments may
// name an inline local: a user function taking the loan slots.
func (l *lowerer) inlineMutCall(x *parse.CallExpr) bool {
	fd := l.calleeDecl(x)
	return fd != nil && hasBody(fd) && !fd.IsExternal && l.takesMutableSlots(fd)
}
