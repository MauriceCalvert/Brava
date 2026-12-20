package lower

import (
	"fmt"
	"sort"
	"strconv"
	"strings"
)

type debugCollectionEdit struct {
	name, runtime string
	hasValue      bool
	slotIndex     bool
	staticArgs    string
	keyedCapacity int64
	// resultCapacity bounds the edited store's length in words: an edit
	// whose result exceeds it releases the result and changes nothing.
	resultCapacity int64
}

func (l *lowerer) emitDebugMapWriters(file string, recordKeys bool) {
	edits := []debugCollectionEdit{
		{name: "map_put", runtime: "@brava_rt_coll_put_persistent", hasValue: true},
		{name: "map_put_owned", runtime: "@brava_rt_coll_put_borrowed", hasValue: true},
		{name: "map_remove", runtime: "@brava_rt_coll_remove"},
		{name: "map_remove_string", runtime: "@brava_rt_coll_remove_seq"},
	}
	if recordKeys {
		edits = append(edits,
			debugCollectionEdit{name: "map_put_record_key", runtime: "@brava_rt_coll_put_ordered_borrowed", hasValue: true},
			debugCollectionEdit{name: "map_remove_record_key", runtime: "@brava_rt_coll_remove_ordered_borrowed"})
	}
	l.emitDebugCollectionWriters(file, true, edits)
}

// sortedKeys gives a map's names in a deterministic emission order.
func sortedKeys[V any](m map[string]V) []string {
	names := make([]string, 0, len(m))
	for name := range m {
		names = append(names, name)
	}
	sort.Strings(names)
	return names
}

func (l *lowerer) emitDebugHeapBoundedMapWriters(file string, capacities map[string]int64) {
	edits := make([]debugCollectionEdit, 0, 2*len(capacities))
	for _, name := range sortedKeys(capacities) {
		edits = append(edits,
			debugCollectionEdit{name: "heap_bounded_map_upsert_" + name, runtime: "@brava_rt_coll_put_persistent",
				hasValue: true, keyedCapacity: capacities[name]},
			debugCollectionEdit{name: "heap_bounded_map_remove_" + name, runtime: "@brava_rt_coll_remove"})
	}
	l.emitDebugCollectionWriters(file, true, edits)
}

func (l *lowerer) emitDebugCollectionWriters(file string, mapLayout bool, edits []debugCollectionEdit) {
	settle := ""
	if mapLayout {
		l.b.Mod.AddExtern("void @brava_rt_coll_settle.nr(ptr)")
		settle = "  call void @brava_rt_coll_settle.nr(ptr %replacement)\n"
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
	const body = `define internal i64 @FUNCTION(ptr %slot, i64 %key, i64 %value) {
entry:
  %collection = load volatile ptr, ptr %slot
  %live = icmp ne ptr %collection, null
  br i1 %live, label %ENTRY, label %unavailable
unavailable:
  ret i64 2
CAPACITY_CHECKedit:
  %saved = alloca [PANIC_STATE_SIZE x i8], align 8
  %status = alloca i1
  call void @brava_rt_panic_save_state.nr(ptr %saved)
  %keyptr = inttoptr i64 %key to ptr
  %replacement = call ptr EDIT_CALL
  %raised = load i1, ptr %status
  br i1 %raised, label %failed, label %commit
failed:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %saved)
  ret i64 3
commit:
RESULT_CHECKSETTLE  store volatile ptr %replacement, ptr %slot
  call void @brava_rt_store_release.nr(ptr %collection)
  call void @brava_rt_panic_discard_saved.nr(ptr %saved, i1 false)
  ret i64 0
}`
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	for _, edit := range edits {
		params, args := "ptr, ptr, ptr", "ptr %status, ptr %collection, ptr %keyptr"
		if edit.slotIndex {
			params, args = "ptr, ptr, i64", "ptr %status, ptr %collection, i64 %key"
		}
		if edit.hasValue {
			params += ", i64"
			args += ", i64 %value"
		}
		if edit.staticArgs != "" {
			params += ", i1, ptr, ptr"
			args += edit.staticArgs
		}
		l.b.Mod.AddExtern("ptr " + edit.runtime + "(" + params + ")")
		entry, capacityCheck, resultCheck := "edit", "", ""
		if edit.resultCapacity > 0 {
			// Every edit builds a new store, so an oversized result is released
			// before the local sees it (DebugBoundedOwned).
			resultCheck = fmt.Sprintf(`  %%resultLength = load i64, ptr %%replacement
  %%fits = icmp ule i64 %%resultLength, %d
  br i1 %%fits, label %%publish, label %%oversized
oversized:
  call void @brava_rt_store_release.nr(ptr %%replacement)
  call void @brava_rt_panic_discard_saved.nr(ptr %%saved, i1 false)
  ret i64 4
publish:
`, edit.resultCapacity)
		}
		if edit.keyedCapacity > 0 {
			l.b.Mod.AddExtern("i1 @brava_rt_coll_contains.nr(ptr, ptr)")
			entry = "capacity"
			capacityCheck = fmt.Sprintf(`capacity:
  %%used = load i64, ptr %%collection
  %%room = icmp ult i64 %%used, %d
  br i1 %%room, label %%edit, label %%maybePresent
maybePresent:
  %%capacityKey = inttoptr i64 %%key to ptr
  %%present = call i1 @brava_rt_coll_contains.nr(ptr %%collection, ptr %%capacityKey)
  br i1 %%present, label %%edit, label %%full
full:
  ret i64 4
`, edit.keyedCapacity*2)
		}
		fn := "brava_debug_" + edit.name
		replace := strings.NewReplacer("FUNCTION", fn, "PANIC_STATE_SIZE", strconv.Itoa(panicStateSize),
			"EDIT_CALL", edit.runtime+"("+args+")", "SETTLE", settle, "ENTRY", entry, "CAPACITY_CHECK", capacityCheck, "RESULT_CHECK", resultCheck)
		l.b.Mod.AddGlobal(replace.Replace(body))
		symbol := fn + "_writer"
		expr := d.global(symbol, file, address, 0, false, 0)
		l.b.Mod.AddGlobal("@" + symbol + " = constant ptr @" + fn + ", align 8, !dbg " + expr)
	}
}
