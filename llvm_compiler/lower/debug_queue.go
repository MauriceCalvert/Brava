package lower

import (
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// debugQueueEdit is the pair of Collections instances that checked
// debugger edits of one heap-form queue local call: enqueue for
// `q = enqueue(q, e)` and dequeue for `x = dequeue(mutable q)`.
type debugQueueEdit struct {
	instance string // the enqueue instance's symbol, without '@'
	dequeue  string // the dequeue instance's symbol, without '@'
	element  string // the LLVM type of the element
	capacity int64  // a BoundedPriorityQueue's capacity, else 0
}

// prepareDebugQueueEdits queues, before generic instances drain, the
// Collections enqueue and dequeue instances of each editable queue local.
// The writers are emitted with the other edit writers, after the status
// ABI pass has fixed the instances' signatures. A BoundedPriorityQueue
// that the emitter later places in a frame block uses the in-place writers
// instead (emitDebugBoundedQueueWriters).
func (l *lowerer) prepareDebugQueueEdits(pkg *parse.Package) {
	if !l.debugMode || l.runtime || !l.p6() || !pkg.IsProgramUnit || len(pkg.Files) != 1 {
		return
	}
	if safe, _ := l.debugEditProgram(pkg.Files[0]); !safe {
		return
	}
	type candidate struct {
		fd    *parse.FunctionDecl
		entry funcEntry
	}
	found := map[string]candidate{}
	for _, ext := range l.externs {
		if ext.CR == nil || !ext.IsLibrary {
			continue
		}
		for node := range ext.CR.Symbols {
			fd, ok := node.(*parse.FunctionDecl)
			if !ok || !(fd.Name.Name == "enqueue" && len(fd.Params) == 2 || fd.Name.Name == "dequeue" && len(fd.Params) == 1) {
				continue
			}
			if cd := l.classDeclOf(ext.CR, fd); cd == nil || cd.Name.Name != "PriorityQueue" {
				continue
			}
			if e, ok := l.foreignFnEntry(ext, fd); ok && e.mangled != "" {
				found[fd.Name.Name] = candidate{fd, e}
			}
		}
	}
	enqueue, okEnqueue := found["enqueue"]
	dequeue, okDequeue := found["dequeue"]
	if !okEnqueue || !okDequeue {
		return
	}
	locals := map[parse.Node]*check.TypeInfo{}
	collect := func(node parse.Node) {
		switch decl := node.(type) {
		case *parse.TypedVarDecl:
			locals[decl] = l.cr.LocalTypes[decl]
		case *parse.MutableVarDecl:
			// A mutable local's type is on its symbol (debugEditProgram).
			if sym := l.cr.Symbols[decl]; sym != nil {
				locals[decl] = sym.Type
			}
		}
	}
	for _, decl := range pkg.Files[0].Decls {
		if fd, ok := decl.(*parse.FunctionDecl); ok && fd.Body != nil {
			parse.Walk(fd.Body, collect)
		}
	}
	for node, ti := range locals {
		if ti == nil {
			continue
		}
		var elem *check.TypeInfo
		var capacity int64
		switch {
		case check.DebugQueueOwner(ti):
			elem = ti.Params[0]
		case check.DebugBoundedQueueElement(ti) != nil:
			elem, capacity = check.DebugBoundedQueueElement(ti), ti.BoundedCap
		default:
			continue
		}
		element := ir.LLVMType(elem)
		if element != "i64" && element != "i32" && element != "i16" && element != "i8" && element != "i1" {
			continue
		}
		add, _, ok := l.instantiateTypes(enqueue.fd, enqueue.entry.mangled, []*check.TypeInfo{ti, elem}, ti)
		if !ok {
			continue
		}
		remove, _, ok := l.instantiateTypes(dequeue.fd, dequeue.entry.mangled, []*check.TypeInfo{ti}, elem)
		if !ok {
			continue
		}
		if l.debugQueueEnqueue == nil {
			l.debugQueueEnqueue = map[string]debugQueueEdit{}
		}
		l.debugQueueEnqueue[check.DebugLocalEditKey(node)] = debugQueueEdit{instance: strings.TrimPrefix(add, "@"),
			dequeue: strings.TrimPrefix(remove, "@"), element: element, capacity: capacity}
	}
}

// emitDebugQueueWriters emits the checked enqueue and dequeue writers of
// each heap-form queue local. An enqueue keeps the original queue until the
// instance returns its successor, then publishes the successor and
// releases the original; a BoundedPriorityQueue first checks its capacity.
// A dequeue first checks Core's precondition, then lends the local's slot
// to the instance as the source call does. Other holders keep the queue
// they share.
func (l *lowerer) emitDebugQueueWriters(file string) {
	if len(l.debugQueueEnqueue) == 0 {
		return
	}
	for _, decl := range []string{
		"void @brava_rt_store_release.nr(ptr)",
		"void @brava_rt_panic_save_state.nr(ptr)",
		"void @brava_rt_panic_restore_state.nr(ptr)",
		"void @brava_rt_panic_discard_saved.nr(ptr, i1)",
		"void @brava_rt_panic_release_current.nr()",
	} {
		l.b.Mod.AddExtern(decl)
	}
	body := `define internal i64 @FUNCTION(ptr %slot, i64 %unused, i64 %value) {
entry:
  %queue = load volatile ptr, ptr %slot
  %live = icmp ne ptr %queue, null
  br i1 %live, label %edit, label %unavailable
unavailable:
  ret i64 2
edit:
  %itemsP = load ptr, ptr %queue
  %itemsLive = icmp ne ptr %itemsP, null
  br i1 %itemsLive, label %counted, label %measured
counted:
  %stored = load i64, ptr %itemsP
  br label %measured
measured:
  %n = phi i64 [ 0, %edit ], [ %stored, %counted ]
  br label %CHECK
full:
  ret i64 4
run:
  %saved = alloca [PANIC_STATE_SIZE x i8], align 8
  %status = alloca i1
  store i1 false, ptr %status
  call void @brava_rt_panic_save_state.nr(ptr %saved)
ELEMENT  %grown = call ptr @INSTANCE(ptr %status, ptr %queue, ELEMENT_TYPE %element)
  %failed = load i1, ptr %status
  br i1 %failed, label %fail, label %commit
fail:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %saved)
  ret i64 3
commit:
  store volatile ptr %grown, ptr %slot
  call void @brava_rt_store_release.nr(ptr %queue)
  call void @brava_rt_panic_discard_saved.nr(ptr %saved, i1 false)
  ret i64 0
capacity:
  %atCapacity = icmp sge i64 %n, CAPACITY
  br i1 %atCapacity, label %full, label %run
}`
	// Core's dequeue requires a nonempty queue (R-17-PQ-3): the writer
	// returns status 1 before the call when it is empty.
	removal := `define internal i64 @FUNCTION(ptr %slot, i64 %unused, i64 %value) {
entry:
  %queue = load volatile ptr, ptr %slot
  %live = icmp ne ptr %queue, null
  br i1 %live, label %edit, label %unavailable
unavailable:
  ret i64 2
edit:
  %itemsP = load ptr, ptr %queue
  %itemsLive = icmp ne ptr %itemsP, null
  br i1 %itemsLive, label %counted, label %empty
counted:
  %n = load i64, ptr %itemsP
  %some = icmp sgt i64 %n, 0
  br i1 %some, label %run, label %empty
empty:
  ret i64 1
run:
  %saved = alloca [PANIC_STATE_SIZE x i8], align 8
  %status = alloca i1
  store i1 false, ptr %status
  call void @brava_rt_panic_save_state.nr(ptr %saved)
  %removed = call ELEMENT_TYPE @INSTANCE(ptr %status, ptr %slot)
  %failed = load i1, ptr %status
  br i1 %failed, label %fail, label %commit
fail:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %saved)
  ret i64 3
commit:
  call void @brava_rt_panic_discard_saved.nr(ptr %saved, i1 false)
  ret i64 0
}`
	d := l.debug
	publish := func(symbol, fn string) {
		address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
		expr := d.global(symbol, file, address, 0, false, 0)
		l.b.Mod.AddGlobal("@" + symbol + " = constant ptr @" + fn + ", align 8, !dbg " + expr)
	}
	for _, name := range sortedKeys(l.debugQueueEnqueue) {
		edit := l.debugQueueEnqueue[name]
		if _, frame := l.debugBoundedQueues[name]; frame && edit.capacity > 0 {
			continue // the frame form edits its block in place
		}
		element := "  %element = trunc i64 %value to " + edit.element + "\n"
		if edit.element == "i64" {
			element = "  %element = add i64 %value, 0\n"
		}
		check, symbol := "run", "brava_debug_queue_enqueue_writer_"+name
		if edit.capacity > 0 {
			check, symbol = "capacity", "brava_debug_heap_bounded_queue_enqueue_writer_"+name
		}
		fn := "brava_debug_edit_queue_enqueue_" + name
		l.b.Mod.AddGlobal(strings.NewReplacer("FUNCTION", fn, "PANIC_STATE_SIZE", strconv.Itoa(panicStateSize),
			"CHECK", check, "CAPACITY", strconv.FormatInt(edit.capacity, 10),
			"ELEMENT_TYPE", edit.element, "ELEMENT", element, "INSTANCE", edit.instance).Replace(body))
		publish(symbol, fn)
		fn = "brava_debug_edit_queue_dequeue_" + name
		l.b.Mod.AddGlobal(strings.NewReplacer("FUNCTION", fn, "PANIC_STATE_SIZE", strconv.Itoa(panicStateSize),
			"ELEMENT_TYPE", edit.element, "INSTANCE", edit.dequeue).Replace(removal))
		publish("brava_debug_queue_dequeue_writer_"+name, fn)
	}
}

// debugBoundedQueue is the frame block layout of one BoundedPriorityQueue
// local that a debugger edit can extend in place (bounded_pq.go).
type debugBoundedQueue struct {
	capacity int64
	entry    string // the KeyValue entry header's descriptor word
}

// emitDebugBoundedQueueWriters emits the in-place enqueue of each
// frame-form queue: the same capacity check, entry link, sift-up and
// ticket as the source enqueue (pqEnqueue). A full queue returns status 4
// before any store.
func (l *lowerer) emitDebugBoundedQueueWriters(file string) {
	body := `define internal i64 @FUNCTION(ptr %slot, i64 %unused, i64 %value) {
entry:
  %inst = load volatile ptr, ptr %slot
  %live = icmp ne ptr %inst, null
  br i1 %live, label %edit, label %unavailable
unavailable:
  ret i64 2
edit:
  %block = getelementptr i64, ptr %inst, i64 -2
  %lenP = getelementptr i64, ptr %block, i64 6
  %n = load i64, ptr %lenP
  %full = icmp sge i64 %n, CAPACITY
  br i1 %full, label %atCapacity, label %link
atCapacity:
  ret i64 4
link:
  %n1 = add i64 %n, 1
  %m = mul i64 %n1, 4
  %headerIndex = add i64 %m, HEADER_OFFSET
  %header = getelementptr i64, ptr %block, i64 %headerIndex
  store i64 ENTRY_DESCRIPTOR, ptr %header
  %count = getelementptr i64, ptr %header, i64 1
  store i64 STORE_IMMORTAL, ptr %count
  %keyIndex = add i64 %m, KEY_OFFSET
  %key = getelementptr i64, ptr %block, i64 %keyIndex
  %slotIndex = add i64 %n1, SLOT_OFFSET
  %slotWord = getelementptr i64, ptr %block, i64 %slotIndex
  store ptr %key, ptr %slotWord
  %ticketWord = getelementptr i64, ptr %block, i64 3
  %ticket = load i64, ptr %ticketWord
  br label %up
up:
  %hole = phi i64 [ %n1, %link ], [ %parent, %move ]
  %more = icmp sgt i64 %hole, 1
  br i1 %more, label %compare, label %place
compare:
  %parent = lshr i64 %hole, 1
  %pm = mul i64 %parent, 4
  %parentIndex = add i64 %pm, KEY_OFFSET
  %parentKeyWord = getelementptr i64, ptr %block, i64 %parentIndex
  %parentKey = load i64, ptr %parentKeyWord
  %parentTicketWord = getelementptr i64, ptr %parentKeyWord, i64 1
  %parentTicket = load i64, ptr %parentTicketWord
  %smaller = icmp slt i64 %value, %parentKey
  %larger = icmp slt i64 %parentKey, %value
  %notLarger = xor i1 %larger, true
  %earlier = icmp slt i64 %ticket, %parentTicket
  %tie = and i1 %notLarger, %earlier
  %before = or i1 %smaller, %tie
  br i1 %before, label %move, label %place
move:
  %hm = mul i64 %hole, 4
  %holeIndex = add i64 %hm, KEY_OFFSET
  %holeKeyWord = getelementptr i64, ptr %block, i64 %holeIndex
  store i64 %parentKey, ptr %holeKeyWord
  %holeTicketWord = getelementptr i64, ptr %holeKeyWord, i64 1
  store i64 %parentTicket, ptr %holeTicketWord
  br label %up
place:
  %fm = mul i64 %hole, 4
  %finalIndex = add i64 %fm, KEY_OFFSET
  %finalKeyWord = getelementptr i64, ptr %block, i64 %finalIndex
  store i64 %value, ptr %finalKeyWord
  %finalTicketWord = getelementptr i64, ptr %finalKeyWord, i64 1
  store i64 %ticket, ptr %finalTicketWord
  store i64 %n1, ptr %lenP
  %below = icmp slt i64 %ticket, 4611686018427387903
  %advanced = add i64 %ticket, 1
  %next = select i1 %below, i64 %advanced, i64 %ticket
  store i64 %next, ptr %ticketWord
  ret i64 0
}`
	// The in-place dequeue of pqDequeue: the last entry moves to the root
	// and sifts down with a hole. An empty queue returns status 1 before any
	// store, as Core's precondition requires (R-17-PQ-3).
	removal := `define internal i64 @FUNCTION(ptr %slot, i64 %unused, i64 %value) {
entry:
  %inst = load volatile ptr, ptr %slot
  %live = icmp ne ptr %inst, null
  br i1 %live, label %edit, label %unavailable
unavailable:
  ret i64 2
edit:
  %block = getelementptr i64, ptr %inst, i64 -2
  %lenP = getelementptr i64, ptr %block, i64 6
  %n = load i64, ptr %lenP
  %some = icmp sgt i64 %n, 0
  br i1 %some, label %take, label %empty
empty:
  ret i64 1
take:
  %lm = mul i64 %n, 4
  %lastIndex = add i64 %lm, KEY_OFFSET
  %lastKeyWord = getelementptr i64, ptr %block, i64 %lastIndex
  %lastKey = load i64, ptr %lastKeyWord
  %lastTicketWord = getelementptr i64, ptr %lastKeyWord, i64 1
  %lastTicket = load i64, ptr %lastTicketWord
  %n1 = sub i64 %n, 1
  store i64 %n1, ptr %lenP
  br label %down
down:
  %hole = phi i64 [ 1, %take ], [ %next, %move ]
  %child = shl i64 %hole, 1
  %more = icmp sle i64 %child, %n1
  br i1 %more, label %compare, label %place
compare:
  %right = add i64 %child, 1
  %rm = mul i64 %right, 4
  %rightIndex = add i64 %rm, KEY_OFFSET
  %rightKeyWord = getelementptr i64, ptr %block, i64 %rightIndex
  %rightKey = load i64, ptr %rightKeyWord
  %rightTicketWord = getelementptr i64, ptr %rightKeyWord, i64 1
  %rightTicket = load i64, ptr %rightTicketWord
  %cm = mul i64 %child, 4
  %childIndex = add i64 %cm, KEY_OFFSET
  %childKeyWord = getelementptr i64, ptr %block, i64 %childIndex
  %childKey = load i64, ptr %childKeyWord
  %childTicketWord = getelementptr i64, ptr %childKeyWord, i64 1
  %childTicket = load i64, ptr %childTicketWord
  %rSmaller = icmp slt i64 %rightKey, %childKey
  %rLarger = icmp slt i64 %childKey, %rightKey
  %rNotLarger = xor i1 %rLarger, true
  %rEarlier = icmp slt i64 %rightTicket, %childTicket
  %rTie = and i1 %rNotLarger, %rEarlier
  %rightFirst = or i1 %rSmaller, %rTie
  %hasRight = icmp sle i64 %right, %n1
  %useRight = and i1 %hasRight, %rightFirst
  %next = select i1 %useRight, i64 %right, i64 %child
  %nextKey = select i1 %useRight, i64 %rightKey, i64 %childKey
  %nextTicket = select i1 %useRight, i64 %rightTicket, i64 %childTicket
  %smaller = icmp slt i64 %nextKey, %lastKey
  %larger = icmp slt i64 %lastKey, %nextKey
  %notLarger = xor i1 %larger, true
  %earlier = icmp slt i64 %nextTicket, %lastTicket
  %tie = and i1 %notLarger, %earlier
  %before = or i1 %smaller, %tie
  br i1 %before, label %move, label %place
move:
  %hm = mul i64 %hole, 4
  %holeIndex = add i64 %hm, KEY_OFFSET
  %holeKeyWord = getelementptr i64, ptr %block, i64 %holeIndex
  store i64 %nextKey, ptr %holeKeyWord
  %holeTicketWord = getelementptr i64, ptr %holeKeyWord, i64 1
  store i64 %nextTicket, ptr %holeTicketWord
  br label %down
place:
  %fm = mul i64 %hole, 4
  %finalIndex = add i64 %fm, KEY_OFFSET
  %finalKeyWord = getelementptr i64, ptr %block, i64 %finalIndex
  store i64 %lastKey, ptr %finalKeyWord
  %finalTicketWord = getelementptr i64, ptr %finalKeyWord, i64 1
  store i64 %lastTicket, ptr %finalTicketWord
  ret i64 0
}`
	for _, name := range sortedKeys(l.debugBoundedQueues) {
		queue := l.debugBoundedQueues[name]
		entryBase := pqWSlots + queue.capacity
		d := l.debug
		publish := func(symbol, fn string) {
			address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
			expr := d.global(symbol, file, address, 0, false, 0)
			l.b.Mod.AddGlobal("@" + symbol + " = constant ptr @" + fn + ", align 8, !dbg " + expr)
		}
		fn := "brava_debug_edit_bounded_queue_enqueue_" + name
		l.b.Mod.AddGlobal(strings.NewReplacer("FUNCTION", fn, "CAPACITY", strconv.FormatInt(queue.capacity, 10),
			"HEADER_OFFSET", strconv.FormatInt(entryBase-4, 10), "KEY_OFFSET", strconv.FormatInt(entryBase-2, 10),
			"SLOT_OFFSET", strconv.Itoa(pqWSlots-1), "ENTRY_DESCRIPTOR", queue.entry,
			"STORE_IMMORTAL", strconv.Itoa(storeImmortal)).Replace(body))
		publish("brava_debug_bounded_queue_enqueue_writer_"+name, fn)
		fn = "brava_debug_edit_bounded_queue_dequeue_" + name
		l.b.Mod.AddGlobal(strings.NewReplacer("FUNCTION", fn, "KEY_OFFSET", strconv.FormatInt(entryBase-2, 10)).Replace(removal))
		publish("brava_debug_bounded_queue_dequeue_writer_"+name, fn)
	}
}
