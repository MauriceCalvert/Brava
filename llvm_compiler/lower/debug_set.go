package lower

import (
	"strconv"
	"strings"

	"bravac/check"
)

func (l *lowerer) prepareDebugRecordSetWriters(name string, set, elem *check.TypeInfo) {
	eq, equal := l.collKeyEq(set)
	lt, ordered := l.groupLtMangled(elem)
	if !equal || !ordered {
		return
	}
	comparators := ", ptr " + eq + ", ptr " + l.cmpClosure(lt)
	l.debugRecordSetEdits = append(l.debugRecordSetEdits, []debugCollectionEdit{
		{name: "set_add_record_" + name, runtime: "@brava_rt_set_edit_borrowed_eq", slotIndex: true,
			staticArgs: ", i1 true" + comparators, resultCapacity: check.AsList(set).BoundedCap},
		{name: "set_remove_record_" + name, runtime: "@brava_rt_set_edit_borrowed_eq", slotIndex: true,
			staticArgs: ", i1 false" + comparators},
	}...)
}

func (l *lowerer) emitDebugSetWriter(file string, heapBounded map[string]int64) {
	for _, decl := range []string{
		"ptr @brava_rt_set_add(ptr, ptr, i64)",
		"ptr @brava_rt_set_remove(ptr, ptr, i64)",
		"i1 @brava_rt_seq_sort(ptr, i64)",
		"i1 @brava_rt_set_contains.nr(ptr, i64)",
		"void @brava_rt_store_release.nr(ptr)",
		"void @brava_rt_panic_save_state.nr(ptr)",
		"void @brava_rt_panic_restore_state.nr(ptr)",
		"void @brava_rt_panic_discard_saved.nr(ptr, i1)",
		"void @brava_rt_panic_release_current.nr()",
	} {
		l.b.Mod.AddExtern(decl)
	}
	// Keep the original owner until the persistent operation and any
	// required sort both succeed. Scalar keys use the signed-word kernel.
	body := `define internal i64 @brava_debug_edit_set_checked(ptr %slot, i64 %add, i64 %value, i64 %capacity) {
entry:
  %set = load volatile ptr, ptr %slot
  %live = icmp ne ptr %set, null
  br i1 %live, label %dispatch, label %unavailable
unavailable:
  ret i64 2
dispatch:
  %insert = icmp eq i64 %add, 1
  br i1 %insert, label %capacityCheck, label %edit
capacityCheck:
  %size = load i64, ptr %set
  %room = icmp ult i64 %size, %capacity
  br i1 %room, label %edit, label %maybePresent
maybePresent:
  %known = call i1 @brava_rt_set_contains.nr(ptr %set, i64 %value)
  %result = select i1 %known, i64 0, i64 4
  ret i64 %result
edit:
  %saved = alloca [PANIC_STATE_SIZE x i8], align 8
  %status = alloca i1
  call void @brava_rt_panic_save_state.nr(ptr %saved)
  br i1 %insert, label %grow, label %shrink
grow:
  %grown = call ptr @brava_rt_set_add(ptr %status, ptr %set, i64 %value)
  %growFailed = load i1, ptr %status
  br i1 %growFailed, label %failed, label %sort
sort:
  %sortFailed = call i1 @brava_rt_seq_sort(ptr %grown, i64 0)
  br i1 %sortFailed, label %failedWithCopy, label %commit
shrink:
  %shrunk = call ptr @brava_rt_set_remove(ptr %status, ptr %set, i64 %value)
  %removeFailed = load i1, ptr %status
  br i1 %removeFailed, label %failed, label %commit
failedWithCopy:
  call void @brava_rt_store_release.nr(ptr %grown)
  br label %failed
failed:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %saved)
  ret i64 3
commit:
  %replacement = phi ptr [ %grown, %sort ], [ %shrunk, %shrink ]
  store volatile ptr %replacement, ptr %slot
  call void @brava_rt_store_release.nr(ptr %set)
  call void @brava_rt_panic_discard_saved.nr(ptr %saved, i1 false)
  ret i64 0
}`
	l.b.Mod.AddGlobal(strings.ReplaceAll(body, "PANIC_STATE_SIZE", strconv.Itoa(panicStateSize)))
	const implementation = "brava_debug_edit_set_checked"
	l.emitDebugCapacityWriter(file, "brava_debug_set_writer", "brava_debug_edit_set", implementation, -1)
	for _, name := range sortedKeys(heapBounded) {
		l.emitDebugCapacityWriter(file, "brava_debug_heap_bounded_set_writer_"+name,
			"brava_debug_edit_heap_bounded_set_"+name, implementation, heapBounded[name])
	}
}
