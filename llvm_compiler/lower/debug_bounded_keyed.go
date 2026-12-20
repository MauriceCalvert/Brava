package lower

import (
	"strconv"
	"strings"

	"bravac/check"
)

// Bounded scalar Sets and Maps use word slots in their frame blocks.
// These writers check capacity before shifting slots. No calls
// can allocate or raise after mutation starts.
func (l *lowerer) emitDebugBoundedKeyedWriters(file string) {
	// (a slot read or written at the width its block's tag gives,
	// through the module's slot helpers: rt_accessors.go)
	l.ensureSlotHelpers()
	const body = `define internal i64 @FUNCTION(ptr %block, i64 %key, i64 %value) {
entry:
  %len = load i64, ptr %block
  br label %search
search:
  %pos = phi i64 [ 0, %entry ], [ %advanced, %advance ]
  %inside = icmp ult i64 %pos, %len
  br i1 %inside, label %inspect, label %absent
inspect:
  %acc.known.dp = getelementptr i8, ptr %block, i64 16
  %acc.known.d = load ptr, ptr %acc.known.dp
  %acc.known.cp = getelementptr i8, ptr %block, i64 8
  %acc.known.c = load i64, ptr %acc.known.cp
  %acc.known.t = lshr i64 %acc.known.c, 56
  %known = call i64 @brava_slot_load(ptr %acc.known.d, i64 %pos, i64 %acc.known.t)
  %less = icmp COMPARE i64 %known, %key
  br i1 %less, label %advance, label %compare
advance:
  %advanced = add i64 %pos, STRIDE
  br label %search
compare:
  %found = icmp eq i64 %known, %key
  br i1 %found, label %present, label %absent
present:
  br i1 REMOVE, label %shrink, label %replace
replace:
  br label %publish
shrink:
  %shorter = sub i64 %len, STRIDE
  br label %shiftLeft
shiftLeft:
  %write = phi i64 [ %pos, %shrink ], [ %leftNext, %moveLeft ]
  %tail = icmp ult i64 %write, %shorter
  br i1 %tail, label %moveLeft, label %removed
moveLeft:
  %read = add i64 %write, STRIDE
  %acc.left.dp = getelementptr i8, ptr %block, i64 16
  %acc.left.d = load ptr, ptr %acc.left.dp
  %acc.left.cp = getelementptr i8, ptr %block, i64 8
  %acc.left.c = load i64, ptr %acc.left.cp
  %acc.left.t = lshr i64 %acc.left.c, 56
  %left = call i64 @brava_slot_load(ptr %acc.left.d, i64 %read, i64 %acc.left.t)
  %acc.set.write.dp = getelementptr i8, ptr %block, i64 16
  %acc.set.write.d = load ptr, ptr %acc.set.write.dp
  %acc.set.write.cp = getelementptr i8, ptr %block, i64 8
  %acc.set.write.c = load i64, ptr %acc.set.write.cp
  %acc.set.write.t = lshr i64 %acc.set.write.c, 56
  call void @brava_slot_store(ptr %acc.set.write.d, i64 %write, i64 %acc.set.write.t, i64 %left)
  %leftNext = add i64 %write, 1
  br label %shiftLeft
removed:
  store i64 %shorter, ptr %block
  br label %finish
absent:
  br i1 REMOVE, label %unchanged, label %capacity
unchanged:
  ret i64 0
capacity:
  %room = icmp ult i64 %len, CAPACITY
  br i1 %room, label %grow, label %full
full:
  ret i64 4
grow:
  %longer = add i64 %len, STRIDE
  %insertion = select i1 IS_MAP, i64 %len, i64 %pos
  br label %shiftRight
shiftRight:
  %next = phi i64 [ %len, %grow ], [ %old, %moveRight ]
  %remaining = icmp ugt i64 %next, %insertion
  br i1 %remaining, label %moveRight, label %inserted
moveRight:
  %old = sub i64 %next, 1
  %dest = add i64 %old, STRIDE
  %acc.right.dp = getelementptr i8, ptr %block, i64 16
  %acc.right.d = load ptr, ptr %acc.right.dp
  %acc.right.cp = getelementptr i8, ptr %block, i64 8
  %acc.right.c = load i64, ptr %acc.right.cp
  %acc.right.t = lshr i64 %acc.right.c, 56
  %right = call i64 @brava_slot_load(ptr %acc.right.d, i64 %old, i64 %acc.right.t)
  %acc.set.dest.dp = getelementptr i8, ptr %block, i64 16
  %acc.set.dest.d = load ptr, ptr %acc.set.dest.dp
  %acc.set.dest.cp = getelementptr i8, ptr %block, i64 8
  %acc.set.dest.c = load i64, ptr %acc.set.dest.cp
  %acc.set.dest.t = lshr i64 %acc.set.dest.c, 56
  call void @brava_slot_store(ptr %acc.set.dest.d, i64 %dest, i64 %acc.set.dest.t, i64 %right)
  br label %shiftRight
inserted:
  %acc.set.insertion.dp = getelementptr i8, ptr %block, i64 16
  %acc.set.insertion.d = load ptr, ptr %acc.set.insertion.dp
  %acc.set.insertion.cp = getelementptr i8, ptr %block, i64 8
  %acc.set.insertion.c = load i64, ptr %acc.set.insertion.cp
  %acc.set.insertion.t = lshr i64 %acc.set.insertion.c, 56
  call void @brava_slot_store(ptr %acc.set.insertion.d, i64 %insertion, i64 %acc.set.insertion.t, i64 %key)
  br label %publish
publish:
  %length = phi i64 [ %len, %replace ], [ %longer, %inserted ]
  %keyPos = phi i64 [ %pos, %replace ], [ %insertion, %inserted ]
REPLACE_VALUE  store i64 %length, ptr %block
  br label %finish
finish:
SORT  ret i64 0
}`
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	for _, name := range sortedKeys(l.debugBoundedKeyed) {
		ti := l.debugBoundedKeyed[name]
		kind, stride, compare, replace, sort := "set", int64(1), "slt", "", ""
		isMap := ti.Kind == check.TkCollection
		if isMap {
			kind, stride, compare = "map", 2, "ne"
			replace = "  %cell = add i64 %keyPos, 1\n  %acc.set.cell.dp = getelementptr i8, ptr %block, i64 16\n  %acc.set.cell.d = load ptr, ptr %acc.set.cell.dp\n  %acc.set.cell.cp = getelementptr i8, ptr %block, i64 8\n  %acc.set.cell.c = load i64, ptr %acc.set.cell.cp\n  %acc.set.cell.t = lshr i64 %acc.set.cell.c, 56\n  call void @brava_slot_store(ptr %acc.set.cell.d, i64 %cell, i64 %acc.set.cell.t, i64 %value)\n"
			l.b.Mod.AddExtern("void @brava_rt_coll_sort.nr(ptr, i64)")
			sort = "  call void @brava_rt_coll_sort.nr(ptr %block, i64 0)\n"
		}
		for _, remove := range []bool{false, true} {
			action := "upsert"
			if remove {
				action = "remove"
			}
			fn := "brava_debug_bounded_" + kind + "_" + action + "_" + name
			replacer := strings.NewReplacer("FUNCTION", fn, "STRIDE", strconv.FormatInt(stride, 10),
				"CAPACITY", strconv.FormatInt(stride*ti.BoundedCap, 10), "REMOVE", strconv.FormatBool(remove),
				"REPLACE_VALUE", replace, "COMPARE", compare, "IS_MAP", strconv.FormatBool(isMap), "SORT", sort)
			l.b.Mod.AddGlobal(replacer.Replace(body))
			symbol := "brava_debug_bounded_" + kind + "_writer_" + action + "_" + name
			expr := d.global(symbol, file, address, 0, false, 0)
			l.b.Mod.AddGlobal("@" + symbol + " = constant ptr @" + fn + ", align 8, !dbg " + expr)
		}
	}
}
