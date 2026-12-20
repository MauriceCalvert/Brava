package lower

import (
	"sort"
	"strconv"
	"strings"
)

func (l *lowerer) emitDebugBoundedListWriters(file string) {
	for _, decl := range []string{
		"i1 @brava_rt_seq_append(ptr, i64)",
		"i64 @brava_rt_seq_remove(ptr, ptr, i64)",
		"void @brava_rt_panic_save_state.nr(ptr)",
		"void @brava_rt_panic_restore_state.nr(ptr)",
		"void @brava_rt_panic_discard_saved.nr(ptr, i1)",
		"void @brava_rt_panic_release_current.nr()",
	} {
		l.b.Mod.AddExtern(decl)
	}
	// (the replacement's slot write, %at checked below %size: the
	// module's slot helper, rt_accessors.go)
	l.ensureSlotHelpers()
	// The certified frame block has no shared holders. Its physical room
	// already covers the declared capacity, so an append within that
	// capacity never grows the store.
	const body = `define internal i64 @FUNCTION(ptr %list, i64 %index, i64 %value) {
entry:
  %size = load i64, ptr %list
  %append = icmp eq i64 %index, 0
  br i1 %append, label %capacity, label %bounds
capacity:
  %room = icmp ult i64 %size, CAPACITY
  br i1 %room, label %edit, label %full
full:
  ret i64 4
bounds:
  %remove = icmp slt i64 %index, 0
  %positive = sub i64 0, %index
  %position = select i1 %remove, i64 %positive, i64 %index
  %offset = sub i64 %position, 1
  %inside = icmp ult i64 %offset, %size
  br i1 %inside, label %edit, label %outside
outside:
  ret i64 1
edit:
  %shrink = phi i1 [ false, %capacity ], [ %remove, %bounds ]
  %at = phi i64 [ 0, %capacity ], [ %offset, %bounds ]
  %saved = alloca [PANIC_STATE_SIZE x i8], align 8
  %status = alloca i1
  call void @brava_rt_panic_save_state.nr(ptr %saved)
  br i1 %append, label %grow, label %change
grow:
  %growFailed = call i1 @brava_rt_seq_append(ptr %list, i64 %value)
  br i1 %growFailed, label %failed, label %commit
change:
  br i1 %shrink, label %delete, label %replace
delete:
  %old = call i64 @brava_rt_seq_remove(ptr %status, ptr %list, i64 %at)
  %removeFailed = load i1, ptr %status
  br i1 %removeFailed, label %failed, label %commit
replace:
  %acc.set.dp = getelementptr i8, ptr %list, i64 16
  %acc.set.d = load ptr, ptr %acc.set.dp
  %acc.set.cp = getelementptr i8, ptr %list, i64 8
  %acc.set.c = load i64, ptr %acc.set.cp
  %acc.set.t = lshr i64 %acc.set.c, 56
  call void @brava_slot_store(ptr %acc.set.d, i64 %at, i64 %acc.set.t, i64 %value)
  br label %commit
failed:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %saved)
  ret i64 3
commit:
  call void @brava_rt_panic_discard_saved.nr(ptr %saved, i1 false)
  ret i64 0
}`
	names := make([]string, 0, len(l.debugBoundedSlots))
	for name := range l.debugBoundedSlots {
		names = append(names, name)
	}
	sort.Strings(names)
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	for _, name := range names {
		fn := "brava_debug_bounded_list_" + name
		replacer := strings.NewReplacer("FUNCTION", fn, "CAPACITY", strconv.FormatInt(l.debugBoundedSlots[name], 10),
			"PANIC_STATE_SIZE", strconv.Itoa(panicStateSize))
		l.b.Mod.AddGlobal(replacer.Replace(body))
		symbol := "brava_debug_bounded_list_writer_" + name
		expr := d.global(symbol, file, address, 0, false, 0)
		l.b.Mod.AddGlobal("@" + symbol + " = constant ptr @" + fn + ", align 8, !dbg " + expr)
	}
}
