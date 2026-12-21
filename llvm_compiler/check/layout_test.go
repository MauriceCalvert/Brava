package check

import (
	"reflect"
	"testing"
)

// Hand-built types for the layout tests (design value_representation_design.md
// 2.3 and 4).

func lrange(lo, hi int64) *TypeInfo {
	return &TypeInfo{Kind: TkRange, Low: lo, High: hi, BoundsExact: true, Named: true}
}

func lgroup(fields ...Field) *TypeInfo { return &TypeInfo{Kind: TkGroup, Fields: fields} }

func lf(name string, t *TypeInfo) Field { return Field{Name: name, Type: t} }

func lopt(t *TypeInfo) *TypeInfo { return &TypeInfo{Kind: TkRef, Elem: t} }

func llist(t *TypeInfo) *TypeInfo { return &TypeInfo{Kind: TkSequence, Elem: t} }

func lenum(n int) *TypeInfo {
	names := make([]string, n)
	for i := range names {
		names[i] = "m"
	}
	return &TypeInfo{Kind: TkEnum, EnumNames: names}
}

var (
	lBool  = &TypeInfo{Kind: TkBoolean}
	lCount = &TypeInfo{Kind: TkCountable}
	lReal  = &TypeInfo{Kind: TkReal}
	lText  = &TypeInfo{Kind: TkSequence, Elem: &TypeInfo{Kind: TkChar}}
)

func TestLayoutStorageOf(t *testing.T) {
	hw := func(name string, bits int, signed bool) *TypeInfo {
		return &TypeInfo{Kind: TkRange, Low: -1, High: 1, BoundsExact: true, Named: true,
			HwBits: bits, HwSigned: signed, HardwareName: name}
	}
	cases := []struct {
		name string
		ti   *TypeInfo
		want string
	}{
		{"0..200", lrange(0, 200), "u8"},
		{"0..500", lrange(0, 500), "u16"},
		{"-150..150", lrange(-150, 150), "s16"},
		{"-100..100", lrange(-100, 100), "s8"},
		{"0..70000", lrange(0, 70000), "u32"},
		{"0..1e12", lrange(0, 1_000_000_000_000), "u64"},
		{"-1..1e12", lrange(-1, 1_000_000_000_000), "s64"},
		{"inexact", &TypeInfo{Kind: TkRange, Low: 0, High: 10, Named: true}, "s64"},
		{"Boolean", lBool, "u8"},
		{"Byte", &TypeInfo{Kind: TkByte}, "u8"},
		{"enum 3", lenum(3), "u8"},
		{"enum 300", lenum(300), "u32"},
		{"CodePoint", &TypeInfo{Kind: TkChar}, "u32"},
		{"AsciiChar", &TypeInfo{Kind: TkChar, CharSubset: true, Low: 0, High: 127}, "u8"},
		{"Count", lCount, "s64"},
		{"Integral", &TypeInfo{Kind: TkIntegral}, "s64"},
		{"Real", lReal, "f64"},
		{"Decimal", &TypeInfo{Kind: TkDecimal}, "d128"},
		{"Int16", hw("Int16", 16, true), "s16"},
		{"Uint8", hw("Uint8", 8, false), "u8"},
		{"Uint64", &TypeInfo{Kind: TkIntegral, HwBits: 64, HardwareName: "Uint64"}, "u64"},
		{"Float32", &TypeInfo{Kind: TkReal, HardwareName: "Float32"}, "f32"},
		{"Unit", &TypeInfo{Kind: TkUnit}, "unit"},
		{"List", lText, "ptr"},
	}
	for _, c := range cases {
		if got := StorageOf(c.ti).String(); got != c.want {
			t.Errorf("StorageOf(%s) = %s, want %s", c.name, got, c.want)
		}
	}
}

// layoutWant is the part of a layout a case checks.
type layoutWant struct {
	form       Form
	size       int
	align      int
	refs       int
	refOffset  int
	eightbytes []string
}

func checkLayout(t *testing.T, name string, l *Layout, w layoutWant) {
	t.Helper()
	if l.Form != w.form || l.Size != w.size || l.Align != w.align || l.Refs != w.refs || l.RefOffset != w.refOffset {
		t.Errorf("%s: got %s, want form=%s size=%d align=%d k=%d ref@%d", name, l, w.form, w.size, w.align, w.refs, w.refOffset)
	}
	if w.eightbytes != nil && !reflect.DeepEqual(l.Eightbytes, w.eightbytes) {
		t.Errorf("%s: eightbytes %v, want %v", name, l.Eightbytes, w.eightbytes)
	}
}

func offsets(l *Layout) map[string]int {
	out := map[string]int{}
	for _, c := range l.Components {
		out[c.Name] = c.Offset
	}
	return out
}

func TestLayoutDesignExamples(t *testing.T) {
	T := DefaultTarget

	// Bounce Ball: 4 ranges 0..500 and -150..150 → {i16 x4}, 8 B, align 2.
	ball := lgroup(lf("x", lrange(0, 500)), lf("y", lrange(0, 500)),
		lf("dx", lrange(-150, 150)), lf("dy", lrange(-150, 150)))
	bl := LayoutOf(ball, T)
	checkLayout(t, "Ball", bl, layoutWant{Inline, 8, 2, 0, -1, []string{"i64"}})
	if got := offsets(bl); !reflect.DeepEqual(got, map[string]int{"x": 0, "y": 2, "dx": 4, "dy": 6}) {
		t.Errorf("Ball offsets %v", got)
	}
	if n := bl.Niche; n == nil || n.Flag || n.Offset != 0 || n.Pattern != 501 {
		t.Errorf("Ball niche %v, want x@0=501", n)
	}

	// Richards TaskState: 3 Booleans → 3 B.
	ts := lgroup(lf("packet_pending", lBool), lf("task_waiting", lBool), lf("task_holding", lBool))
	tl := LayoutOf(ts, T)
	checkLayout(t, "TaskState", tl, layoutWant{Inline, 3, 1, 0, -1, []string{"i64"}})
	if n := tl.Niche; n == nil || n.Pattern != 2 || n.Offset != 0 {
		t.Errorf("TaskState niche %v, want packet_pending@0=2", n)
	}

	// Richards TaskData: a union of members of at most two scalars →
	// tag + 8 B payload = 12 B.
	td := &TypeInfo{Kind: TkUnion, Cases: []UnionCase{
		{Name: "Device", Fields: []Field{lf("pending", lrange(0, 1_000_000))}},
		{Name: "Handler", Fields: []Field{lf("work_in", lrange(-1, 100_000)), lf("device_in", lrange(-1, 100_000))}},
		{Name: "Idle", Fields: []Field{lf("control", lrange(0, 1<<20)), lf("count", lrange(0, 10_000))}},
	}}
	tdl := LayoutOf(td, T)
	checkLayout(t, "TaskData", tdl, layoutWant{Inline, 12, 4, 0, -1, []string{"i64", "i64"}})
	if tdl.PayloadOffset != 4 {
		t.Errorf("TaskData payload at %d, want 4", tdl.PayloadOffset)
	}
	if n := tdl.Niche; n == nil || n.Pattern != 3 || n.Offset != 0 {
		t.Errorf("TaskData niche %v, want $tag@0=3", n)
	}

	// NBody Body: 7 doubles, 56 B inline; CD Vector3D 24 B (memory class).
	body := lgroup(lf("x", lReal), lf("y", lReal), lf("z", lReal), lf("vx", lReal),
		lf("vy", lReal), lf("vz", lReal), lf("mass", lReal))
	checkLayout(t, "Body", LayoutOf(body, T), layoutWant{Inline, 56, 8, 0, -1, nil})
	if eb := LayoutOf(body, T).Eightbytes; eb != nil {
		t.Errorf("Body eightbytes %v, want nil (memory)", eb)
	}
	pt := lgroup(lf("x", lReal), lf("y", lReal))
	checkLayout(t, "Point", LayoutOf(pt, T), layoutWant{Inline, 16, 8, 0, -1, []string{"double", "double"}})

	// A group of 20 Reals: 160 B, by reference.
	var reals []Field
	for i := 0; i < 20; i++ {
		reals = append(reals, lf("r", lReal))
	}
	checkLayout(t, "20 Reals", LayoutOf(lgroup(reals...), T), layoutWant{ByRef, 160, 8, 0, -1, []string{"i64"}})

	// One List field: 8 B inline, k = 1; NONE is the list pointer's null.
	one := lgroup(lf("xs", llist(lCount)))
	ol := LayoutOf(one, T)
	checkLayout(t, "one List", ol, layoutWant{Inline, 8, 8, 1, 0, []string{"i64"}})
	if n := ol.Niche; n == nil || n.Flag || n.Pattern != 0 || !reflect.DeepEqual(n.Path, []string{"xs"}) {
		t.Errorf("one List niche %v, want xs@0=0", n)
	}

	// One List and four small ranges: 12 B, raised to 16 (design 3.2); the
	// spare bytes widen all but one pair of same-width fields (finding #2380).
	packet := lgroup(lf("link", lrange(0, 10)), lf("id", lrange(0, 10)), lf("kind", lrange(0, 10)),
		lf("a1", lrange(0, 10)), lf("data", llist(lCount)))
	pl := LayoutOf(packet, T)
	checkLayout(t, "Packet-like", pl, layoutWant{Inline, 16, 16, 1, 0, []string{"i64", "i64"}})
	if got := offsets(pl); !reflect.DeepEqual(got, map[string]int{"data": 0, "kind": 8, "id": 12, "link": 14, "a1": 15}) {
		t.Errorf("Packet-like offsets %v", got)
	}

	// Richards Packet: 4 ranges at 4 bytes and a List: 24 B → 32 B.
	rp := lgroup(lf("link", lrange(-1, 1_000_000)), lf("id", lrange(-1, 1_000_000)),
		lf("kind", lrange(-1, 1_000_000)), lf("a1", lrange(-1, 1_000_000)), lf("data", llist(lCount)))
	checkLayout(t, "Packet", LayoutOf(rp, T), layoutWant{Inline, 32, 32, 1, 0, nil})

	// Two List fields: k = 2, by reference.
	two := lgroup(lf("a", llist(lCount)), lf("b", lText))
	checkLayout(t, "two Lists", LayoutOf(two, T), layoutWant{ByRef, 16, 8, 2, -1, []string{"i64"}})
}

func TestLayoutRecursion(t *testing.T) {
	T := DefaultTarget

	// Node { value: Count; next: @Node }: next by reference, Node 16 B inline.
	node := &TypeInfo{Kind: TkGroup}
	node.Fields = []Field{lf("value", lCount), lf("next", lopt(node))}
	nl := LayoutOf(node, T)
	checkLayout(t, "linked Node", nl, layoutWant{Inline, 16, 16, 1, 8, []string{"i64", "i64"}})
	if c := nl.Components[1]; c.Name != "next" || !c.Ref || !c.Nullable {
		t.Errorf("linked Node next: %+v, want a nullable reference", c)
	}
	if !nl.Niche.Flag {
		t.Errorf("linked Node niche %v, want a flag (next may be null, Count is full)", nl.Niche)
	}

	// Storage Node { elements: List(@Node) }: no containment edge, 8 B inline.
	tree := &TypeInfo{Kind: TkGroup}
	tree.Fields = []Field{lf("elements", llist(lopt(tree)))}
	checkLayout(t, "tree Node", LayoutOf(tree, T), layoutWant{Inline, 8, 8, 1, 0, []string{"i64"}})
	if ol := LayoutOf(lopt(tree), T); ol.Size != 8 || ol.Niche.Flag {
		t.Errorf("@tree Node: %s, want 8 B with the list pointer's null as NONE", ol)
	}

	// Expr is (Num(v: Count), Add(l: Expr, r: Expr)): k = 2, by reference.
	expr := &TypeInfo{Kind: TkUnion}
	expr.Cases = []UnionCase{
		{Name: "Num", Fields: []Field{lf("v", lCount)}},
		{Name: "Add", Fields: []Field{lf("l", expr), lf("r", expr)}},
	}
	el := LayoutOf(expr, T)
	checkLayout(t, "Expr", el, layoutWant{ByRef, 24, 8, 2, -1, []string{"i64"}})
	if add := el.Variants[1]; !add.Components[0].Ref || !add.Components[1].Ref {
		t.Errorf("Expr Add payload not by reference: %s", el)
	}

	// Mutual recursion A { b: @B; x: Count }, B { a: @A; y: Boolean }: the
	// SCC {A, B}; the result does not depend on which is asked first.
	mk := func() (*TypeInfo, *TypeInfo) {
		a, b := &TypeInfo{Kind: TkGroup}, &TypeInfo{Kind: TkGroup}
		a.Fields = []Field{lf("b", lopt(b)), lf("x", lCount)}
		b.Fields = []Field{lf("a", lopt(a)), lf("y", lBool)}
		return a, b
	}
	a1, b1 := mk()
	lz1 := NewLayouter(T)
	la1, lb1 := lz1.LayoutOf(a1).String(), lz1.LayoutOf(b1).String()
	a2, b2 := mk()
	lz2 := NewLayouter(T)
	lb2 := lz2.LayoutOf(b2).String()
	la2 := lz2.LayoutOf(a2).String()
	if la1 != la2 || lb1 != lb2 {
		t.Errorf("SCC layouts depend on order:\n A %s\n A %s\n B %s\n B %s", la1, la2, lb1, lb2)
	}
	checkLayout(t, "A", lz1.LayoutOf(a1), layoutWant{Inline, 16, 16, 1, 0, nil})
	checkLayout(t, "B", lz1.LayoutOf(b1), layoutWant{Inline, 16, 16, 1, 0, nil})

	// A type parameter is an unknown word, held by reference.
	gen := lgroup(lf("item", &TypeInfo{Kind: TkTypeParam, ParamName: "T"}), lf("n", lrange(0, 5)))
	checkLayout(t, "generic", LayoutOf(gen, T), layoutWant{Inline, 16, 16, 1, 0, nil})

	// Self-containment through a bounded collection is one SCC: its slots
	// and the field are references.
	bn := &TypeInfo{Kind: TkGroup}
	bkids := &TypeInfo{Kind: TkSequence, Elem: bn, BoundedCap: 2}
	bn.Fields = []Field{lf("kids", bkids)}
	bl := LayoutOf(bn, T)
	checkLayout(t, "bounded tree", bl, layoutWant{Inline, 8, 8, 1, 0, nil})
	if kl := LayoutOf(bkids, T); kl.Refs != 2 || kl.Form != ByRef {
		t.Errorf("bounded kids: %s, want two references, by reference", kl)
	}
}

func TestLayoutOptionalNiches(t *testing.T) {
	T := DefaultTarget
	ball := lgroup(lf("x", lrange(0, 500)), lf("y", lrange(-150, 150)))
	twoLists := lgroup(lf("a", lText), lf("b", lText))
	cases := []struct {
		name    string
		ti      *TypeInfo
		size    int
		align   int
		flag    bool
		pattern uint64
		offset  int
	}{
		{"@Boolean", lopt(lBool), 1, 1, false, 2, 0},
		{"@enum3", lopt(lenum(3)), 1, 1, false, 3, 0},
		{"@enum256", lopt(lenum(256)), 2, 1, true, 0, 0},
		{"@0..100", lopt(lrange(0, 100)), 1, 1, false, 101, 0},
		{"@-5..5", lopt(lrange(-5, 5)), 1, 1, false, 6, 0},
		{"@0..255", lopt(lrange(0, 255)), 2, 1, true, 0, 0},
		{"@Count", lopt(lCount), 16, 8, true, 0, 0},
		{"@Real", lopt(lReal), 16, 8, true, 0, 0},
		{"@Ball", lopt(ball), 4, 2, false, 501, 0},
		{"@String", lopt(lText), 8, 8, false, 0, 0},
		{"@twoLists", lopt(twoLists), 8, 8, false, 0, 0},
		{"@@Boolean", lopt(lopt(lBool)), 1, 1, false, 2, 0},
	}
	for _, c := range cases {
		l := LayoutOf(c.ti, T)
		n := l.Niche
		if l.Kind != "optional" || l.Form != Inline || l.Size != c.size || l.Align != c.align ||
			n == nil || n.Flag != c.flag || (!c.flag && (n.Pattern != c.pattern || n.Offset != c.offset)) {
			t.Errorf("%s: got %s, want size=%d align=%d flag=%v pattern=%d@%d",
				c.name, l, c.size, c.align, c.flag, c.pattern, c.offset)
		}
	}

	// An optional of a 64-byte inline group does not fit a line with its
	// flag: a nullable reference to a box.
	var eight []Field
	for i := 0; i < 8; i++ {
		eight = append(eight, lf("r", lReal))
	}
	if l := LayoutOf(lopt(lgroup(eight...)), T); l.Form != ByRef || l.Size != 64 {
		t.Errorf("@64 B group: %s, want by reference", l)
	}
}

func TestLayoutFieldOrder(t *testing.T) {
	T := DefaultTarget
	g := lgroup(lf("a", lBool), lf("b", lReal), lf("c", lrange(0, 1000)), lf("d", lReal), lf("e", lenum(2)))
	l := LayoutOf(g, T)
	checkLayout(t, "mixed", l, layoutWant{Inline, 24, 8, 0, -1, nil})
	want := map[string]int{"b": 0, "d": 8, "c": 16, "a": 18, "e": 19}
	if got := offsets(l); !reflect.DeepEqual(got, want) {
		t.Errorf("mixed offsets %v, want %v", got, want)
	}

	// A group of Hardware fields keeps declaration order and C alignment.
	u8 := &TypeInfo{Kind: TkRange, Low: 0, High: 255, BoundsExact: true, Named: true, HwBits: 8, HardwareName: "Uint8"}
	i32 := &TypeInfo{Kind: TkRange, Low: -1 << 31, High: 1<<31 - 1, BoundsExact: true, Named: true, HwBits: 32, HwSigned: true, HardwareName: "Int32"}
	hw := lgroup(lf("a", u8), lf("b", i32), lf("c", u8))
	hl := LayoutOf(hw, T)
	if hl.Kind != "hardware" {
		t.Errorf("hardware group kind %q", hl.Kind)
	}
	checkLayout(t, "hardware", hl, layoutWant{Inline, 12, 4, 0, -1, []string{"i64", "i64"}})
	if got := offsets(hl); !reflect.DeepEqual(got, map[string]int{"a": 0, "b": 4, "c": 8}) {
		t.Errorf("hardware offsets %v", got)
	}

	// A bounded list of 4 u16: slots first (align 2), then the u8 length.
	bl := LayoutOf(&TypeInfo{Kind: TkSequence, Elem: lrange(0, 1000), BoundedCap: 4}, T)
	checkLayout(t, "BoundedList(u16, 4)", bl, layoutWant{Inline, 10, 2, 0, -1, nil})
	if got := offsets(bl); !reflect.DeepEqual(got, map[string]int{"slots": 0, "length": 8}) {
		t.Errorf("bounded offsets %v", got)
	}

	// A function value: code and environment, 16 B, one reference.
	fn := LayoutOf(&TypeInfo{Kind: TkFunc}, T)
	checkLayout(t, "function", fn, layoutWant{Inline, 16, 16, 1, 8, []string{"i64", "i64"}})
	if fn.Niche == nil || fn.Niche.Flag || fn.Niche.Offset != 0 {
		t.Errorf("function niche %v, want code@0=0", fn.Niche)
	}

	// A Range value: two bounds at the element's storage.
	rv := LayoutOf(&TypeInfo{Kind: TkRange, Elem: lrange(0, 1000)}, T)
	checkLayout(t, "Range", rv, layoutWant{Inline, 4, 2, 0, -1, []string{"i64"}})

	// A union whose one reference is in one member only: that member holds
	// it in the first payload word, the other is laid out as any aggregate,
	// and RefWhen marks the member that holds it (design 2.2). Tag 8 +
	// payload 8 = 16 B.
	u := &TypeInfo{Kind: TkUnion, Cases: []UnionCase{
		{Name: "S", Fields: []Field{lf("s", lText)}},
		{Name: "N", Fields: []Field{lf("n", lCount)}},
	}}
	ul := LayoutOf(u, T)
	checkLayout(t, "union S|N", ul, layoutWant{Inline, 16, 16, 1, 8, nil})
	if s := ul.Variants[0].Components; len(s) != 1 || !s[0].Ref || s[0].Offset != 0 {
		t.Errorf("union S|N: member S %s, want its String at payload 0", ul)
	}
	if n := ul.Variants[1].Components; len(n) != 1 || n[0].Name != "n" || n[0].Offset != 0 {
		t.Errorf("union S|N: member N %s, want n at payload 0", ul)
	}
	if got := ul.RefWhen.String(); got != "tag@0/1:0" {
		t.Errorf("union S|N RefWhen %q, want tag@0/1:0", got)
	}
	// In a group, the condition moves with the union's offset.
	gl := LayoutOf(&TypeInfo{Kind: TkGroup, Fields: []Field{lf("b", lBool), lf("u", u)}}, T)
	if gl.RefOffset != 8 || gl.RefWhen.String() != "tag@0/1:0" {
		t.Errorf("group {b, u}: %s, want ref@8 of u when its tag names S", gl)
	}

	// A member whose reference is not its first word (a nested union of
	// k = 1, its reference after its tag) is held by reference there.
	outer := &TypeInfo{Kind: TkUnion, Cases: []UnionCase{
		{Name: "U", Member: true, Type: u},
		{Name: "M", Fields: []Field{lf("m", lBool)}},
	}}
	ol := LayoutOf(outer, T)
	checkLayout(t, "union U|M", ol, layoutWant{Inline, 16, 16, 1, 8, nil})
	if c := ol.Variants[0].Components; len(c) != 1 || !c[0].Ref || c[0].Nullable {
		t.Errorf("union U|M: member U %s, want a never-null reference at payload 0", ol)
	}
	if got := ol.RefWhen.String(); got != "tag@0/1:0" {
		t.Errorf("union U|M RefWhen %q, want tag@0/1:0", got)
	}

	// L = 128 holds the 20-Real group's 160 B by reference still, and a
	// 96-byte group inline.
	var twelve []Field
	for i := 0; i < 12; i++ {
		twelve = append(twelve, lf("r", lReal))
	}
	if l := LayoutOf(lgroup(twelve...), Target{LineBytes: 128}); l.Form != Inline {
		t.Errorf("96 B at L=128: %s, want inline", l)
	}
	if l := LayoutOf(lgroup(twelve...), T); l.Form != ByRef {
		t.Errorf("96 B at L=64: %s, want by reference", l)
	}
}
