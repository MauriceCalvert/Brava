package check

// The layout of a value (docs/spec/design/value_representation_design.md,
// sections 2 to 4 and 6.1; plan step 1 of
// docs/implement/value_representation_plan.md).
//
// Every type has one layout, computed from its declaration by LayoutOf: the
// form it is held in (inline, or by reference to a Store cell), its size and
// alignment, its components and their offsets, the number of counted
// references it holds (k), where NONE goes in an optional of it (the niche),
// and how a value of it crosses a call (its eightbytes). StorageOf gives the
// storage of a scalar: the narrowest addressable width holding its range.
//
// Nothing reads these layouts yet: code generation is unchanged until the
// later steps of the plan adopt them. The function is pure; a Layouter
// memoises per TypeInfo pointer, so it must only be asked about types the
// checker has finished resolving.

import (
	"fmt"
	"sort"
	"strings"
)

// StorageKind classifies the bits of a scalar storage.
type StorageKind uint8

const (
	SkInt     StorageKind = iota // an integer (ranges, Count, enumerations, Booleans, Bytes, CodePoints)
	SkReal                       // an IEEE float
	SkDecimal                    // an exact decimal, scaled integer
	SkPtr                        // an address (a reference, a code pointer, a raw address)
)

// Storage is the machine storage of a scalar: its width in bytes, whether a
// load sign-extends it, and the kind of its bits.
type Storage struct {
	Bytes  int
	Signed bool
	Kind   StorageKind
}

// Align is the storage's alignment: its width (one for a zero-width Unit).
func (s Storage) Align() int {
	if s.Bytes == 0 {
		return 1
	}
	return s.Bytes
}

func (s Storage) String() string {
	switch s.Kind {
	case SkReal:
		return fmt.Sprintf("f%d", s.Bytes*8)
	case SkDecimal:
		return fmt.Sprintf("d%d", s.Bytes*8)
	case SkPtr:
		return "ptr"
	}
	if s.Bytes == 0 {
		return "unit"
	}
	if s.Signed {
		return fmt.Sprintf("s%d", s.Bytes*8)
	}
	return fmt.Sprintf("u%d", s.Bytes*8)
}

var (
	storageU64  = Storage{Bytes: 8}
	storageS64  = Storage{Bytes: 8, Signed: true}
	storagePtr  = Storage{Bytes: 8, Kind: SkPtr}
	storageU8   = Storage{Bytes: 1}
	storageUnit = Storage{}
)

// IsScalarType reports whether ti is a scalar: a value with one storage
// (StorageOf), rather than an aggregate or a reference.
func IsScalarType(ti *TypeInfo) bool {
	if ti == nil || IsRangeValue(ti) || IsHardwareRaw(ti) {
		return false
	}
	switch ti.Kind {
	case TkUnit, TkBoolean, TkByte, TkChar, TkEnum, TkRange, TkIntegral,
		TkCountable, TkReal, TkDecimal:
		return true
	}
	return false
}

// StorageOf is the storage of a scalar of type ti (design 2.1), the same in
// a field, a slot or an inline aggregate. A type that is not a scalar
// (IsScalarType) is held as an address: StorageOf answers the pointer.
func StorageOf(ti *TypeInfo) Storage {
	if !IsScalarType(ti) {
		return storagePtr
	}
	if s, ok := hardwareStorage(ti); ok {
		return s // a Hardware type keeps its declared width
	}
	switch ti.Kind {
	case TkUnit:
		return storageUnit
	case TkBoolean, TkByte, TkChar, TkEnum:
		// One rule with the list slots: SlotTag (charSubsetTag for a
		// glyph subset) is the narrowest of 1, 2, 4 bytes.
		return storageOfTag(SlotTag(ti))
	case TkRange:
		if t := SlotTag(ti); t != SlotTagWord {
			return storageOfTag(t)
		}
		if isExactRange(ti) {
			// SlotTag stops at 4 bytes; a field goes to 8.
			if ti.Low >= 0 {
				return storageU64
			}
			return storageS64
		}
		return storageS64 // inexact bounds, WordHigh, HwBits
	case TkIntegral:
		if IsWide(ti) || ti.Courier {
			return Storage{Bytes: 16, Signed: !IsWideUnsigned(ti)}
		}
		if ti.HwBits == 64 && !ti.HwSigned {
			return storageU64 // Uint64, a word range
		}
		return storageS64
	case TkCountable:
		return storageS64
	case TkReal:
		return Storage{Bytes: 8, Signed: true, Kind: SkReal} // double, as today
	case TkDecimal:
		return Storage{Bytes: 16, Signed: true, Kind: SkDecimal}
	}
	return storageS64
}

// hardwareStorage is the declared width of a Hardware scalar type.
func hardwareStorage(ti *TypeInfo) (Storage, bool) {
	if ti.HardwareName == "" {
		return Storage{}, false
	}
	switch ti.HardwareName {
	case "Float32":
		return Storage{Bytes: 4, Signed: true, Kind: SkReal}, true
	case "Float64":
		return Storage{Bytes: 8, Signed: true, Kind: SkReal}, true
	}
	switch ti.HwBits {
	case 8, 16, 32, 64:
		return Storage{Bytes: ti.HwBits / 8, Signed: ti.HwSigned}, true
	}
	return storageS64, true // Pointer, Size
}

func storageOfTag(t int) Storage {
	return Storage{Bytes: SlotBytes(t), Signed: SlotSigned(t)}
}

// isExactRange reports whether ti is an integer range whose bounds are
// known exactly and fit int64: one whose storage StorageOf narrows.
func isExactRange(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRange && !IsRangeValue(ti) && ti.BoundsExact &&
		ti.WideHigh == nil && ti.WordHigh == 0 && ti.HwBits == 0 && ti.Low <= ti.High
}

// ---------------------------------------------------------------------------
// Layouts

// Form is how a value is held (design section 0).
type Form uint8

const (
	// Inline: the layout's bytes, in the holder.
	Inline Form = iota
	// ByRef: an 8-byte pointer to a Store cell holding the layout's bytes
	// after the header.
	ByRef
)

func (f Form) String() string {
	if f == ByRef {
		return "ref"
	}
	return "inline"
}

// LayoutVersion is the version of the layout algorithm (design sections 2
// to 5), part of every unit's build key (design 9, `layout:<N>:<L>` in the
// driver's writeObjectConfig). Raise it with every change of the layout
// algorithm: a change of any layout this file computes for some type,
// or of the cells the lowerer lays out by it (2: plan step 5, each
// instance of a generic group, class or union its own cell; 3: plan step
// 7, a union tag at its narrow width; 4: plan step 7, an optional scalar
// or a Range value field in its layout; 5: adjacent same-width narrow
// integer fields of a cell separated by widening one, separateNarrowRuns).
const LayoutVersion = 5

// Target is what the layout depends on in the target: the line size of its
// data cache, L (design 3.1).
type Target struct {
	LineBytes int
}

// DefaultTarget is x86-64, Windows and Linux: 64-byte lines.
var DefaultTarget = Target{LineBytes: 64}

func (t Target) line() int {
	if t.LineBytes <= 0 {
		return 64
	}
	return t.LineBytes
}

// Component is one part of a layout, at its offset. Exactly one of Storage
// (a scalar or a raw address), Layout (an inline aggregate) and Ref (a
// counted reference, eight bytes) describes it, except a union's payload
// area, which has none (its contents are Layout.Variants).
type Component struct {
	Name   string
	Offset int
	Size   int
	Align  int
	Type   *TypeInfo
	// Storage is set for a scalar, and for an uncounted address (a code
	// pointer, a compiler-private raw address).
	Storage *Storage
	// Layout is set for an inline aggregate held in place.
	Layout *Layout
	// Ref marks a counted reference: a pointer to a cell, or to a runtime
	// object (a List, a String, a channel record).
	Ref bool
	// Nullable marks an address that may be null: an optional's NONE, a
	// type parameter's unknown word, a raw address. A pointer that is not
	// Nullable is never null, so its 0 is a niche.
	Nullable bool
	// Count > 0 marks an array: Count slots of Stride bytes each (a bounded
	// collection's slots), each described by Storage, Layout or Ref.
	Count  int
	Stride int
	// Tag > 0 marks a union's tag; it is the number of members.
	Tag int
}

// Niche says how an optional of a type encodes NONE (design 2.2): the
// component at Path (Offset, Bytes wide) holds Pattern, a bit pattern no
// value of the type has; or, when Flag is set, `@T` adds a presence byte
// (at Offset in the optional's layout; 0 is NONE).
type Niche struct {
	Path    []string
	Offset  int
	Bytes   int
	Pattern uint64
	Flag    bool
}

func (n *Niche) String() string {
	if n == nil {
		return "none"
	}
	if n.Flag {
		return fmt.Sprintf("flag@%d", n.Offset)
	}
	return fmt.Sprintf("%s@%d=%d", strings.Join(n.Path, "."), n.Offset, n.Pattern)
}

// Layout is the layout of one type (design sections 2 to 4).
type Layout struct {
	Type *TypeInfo
	// Kind names what was laid out: scalar, group, class, hardware (a group
	// of Hardware fields, R-16-CIF-4), union, optional, range, function,
	// bounded, reference (an unbounded collection, a String, a channel, a
	// contract value, Hardware.Raw), param (a type parameter or an
	// unresolved type: an unknown word).
	Kind string
	Form Form
	// Size and Align are the layout bytes: the value when Inline, the
	// cell's contents after its header when ByRef. A type without a static
	// size has Size 0.
	Size, Align   int
	HasStaticSize bool
	Components    []Component
	// Variants are a union's payloads, one per member in declaration order
	// (a member without payload has an empty layout), at PayloadOffset.
	Variants      []*Layout
	PayloadOffset int
	// Refs is k: the counted references in the flattened layout (a union's
	// is the largest of its members').
	Refs int
	// RefOffset is the offset of the one reference when Refs == 1 and it
	// has one place, -1 otherwise. A union of k = 1 always has one place:
	// the first word of its payload, in every member that holds one
	// (design 2.2).
	RefOffset int
	// RefWhen, when not nil, says the reference at RefOffset is there only
	// for some members of a union of k = 1 (design 2.2): those whose tag
	// at RefWhen.TagOffset is marked in RefWhen.Members. nil means always.
	RefWhen *RefPresence
	// Niche is how `@T` of this type encodes NONE; for an optional, how it
	// does itself.
	Niche *Niche
	// Eightbytes are the classes of the held form at a call (design 6.1):
	// "i64" or "double" per eight bytes, up to 16 bytes; nil above. A type
	// held by reference passes its pointer: ["i64"].
	Eightbytes []string
}

// RefPresence is the condition under which a layout's one reference is
// present: a union's tag, at TagOffset in TagBytes bytes, names a member
// marked in Members.
type RefPresence struct {
	TagOffset, TagBytes int
	Members             []bool
}

// String renders the condition as `tag@<offset>/<bytes>:<member>.<member>`.
func (p *RefPresence) String() string {
	if p == nil {
		return ""
	}
	var ms []string
	for i, m := range p.Members {
		if m {
			ms = append(ms, fmt.Sprint(i))
		}
	}
	return fmt.Sprintf("tag@%d/%d:%s", p.TagOffset, p.TagBytes, strings.Join(ms, "."))
}

// Layouter computes layouts for one target and memoises them per TypeInfo
// pointer. It is not safe for concurrent use.
type Layouter struct {
	target Target
	// boxed: the cell layout of plan step 4 (CellLayoutOf), every
	// component that is not a scalar held in today's by-reference form
	boxed      bool
	memo       map[*TypeInfo]*Layout
	optMemo    map[*TypeInfo]*Layout
	inProgress map[*TypeInfo]bool
}

// NewLayouter is an empty layouter for target t.
func NewLayouter(t Target) *Layouter {
	return &Layouter{
		target:     t,
		memo:       map[*TypeInfo]*Layout{},
		optMemo:    map[*TypeInfo]*Layout{},
		inProgress: map[*TypeInfo]bool{},
	}
}

// LayoutOf is the layout of ti on target t. Each call computes afresh (the
// types it reaches, once each); a caller asking about many types keeps a
// Layouter, which memoises across calls.
func LayoutOf(ti *TypeInfo, t Target) *Layout {
	return NewLayouter(t).LayoutOf(ti)
}

// LayoutOf is the layout of ti.
func (lz *Layouter) LayoutOf(ti *TypeInfo) *Layout {
	if l := lz.memo[ti]; l != nil {
		return l
	}
	if isLayoutNode(ti) {
		if lz.inProgress[ti] {
			// Only reachable if the containment graph missed an edge: hold
			// it by reference rather than recurse forever.
			return paramLayout(ti)
		}
		lz.solve(ti)
		return lz.memo[ti]
	}
	l := lz.leaf(ti)
	lz.memo[ti] = l
	return l
}

// isLayoutNode reports whether ti is a node of the containment graph
// (design 4): a group, class or union, or a bounded collection.
func isLayoutNode(ti *TypeInfo) bool {
	if ti == nil || IsHardwareRaw(ti) {
		return false
	}
	switch ti.Kind {
	case TkGroup, TkClass, TkUnion:
		return true
	case TkSequence, TkSet, TkCollection:
		return IsBounded(ti)
	}
	return false
}

// containmentTargets are the nodes a component of type t is an edge to:
// t itself or, through `@`, its element, when that is a node. An unbounded
// collection is a pointer: no edge.
func containmentTargets(t *TypeInfo) *TypeInfo {
	for t != nil && t.Kind == TkRef {
		t = t.Elem
	}
	if isLayoutNode(t) {
		return t
	}
	return nil
}

// layoutEdges are the containment edges out of node ti.
func layoutEdges(ti *TypeInfo) []*TypeInfo {
	var out []*TypeInfo
	add := func(t *TypeInfo) {
		if n := containmentTargets(t); n != nil {
			out = append(out, n)
		}
	}
	switch ti.Kind {
	case TkGroup, TkClass:
		for _, f := range ti.Fields {
			add(f.Type)
		}
	case TkUnion:
		for _, uc := range ti.Cases {
			if uc.Member {
				add(uc.Type)
			}
			for _, f := range uc.Fields {
				add(f.Type)
			}
		}
	case TkSequence, TkSet:
		add(ti.Elem)
	case TkCollection:
		add(ti.Key)
		add(ti.Value)
	}
	return out
}

// solve lays out every node reachable from root that is not laid out yet:
// Tarjan's strongly connected components of the containment graph, each
// laid out once every SCC it reaches is (Tarjan completes them sinks
// first). An edge inside an SCC is held by reference (design 4). The SCCs
// are canonical, so the result depends on no declaration order.
func (lz *Layouter) solve(root *TypeInfo) {
	index := map[*TypeInfo]int{}
	low := map[*TypeInfo]int{}
	onStack := map[*TypeInfo]bool{}
	var stack []*TypeInfo
	next := 0
	var visit func(v *TypeInfo)
	visit = func(v *TypeInfo) {
		index[v], low[v] = next, next
		next++
		stack = append(stack, v)
		onStack[v] = true
		for _, w := range layoutEdges(v) {
			if lz.memo[w] != nil {
				continue
			}
			if _, seen := index[w]; !seen {
				visit(w)
				low[v] = min(low[v], low[w])
			} else if onStack[w] {
				low[v] = min(low[v], index[w])
			}
		}
		if low[v] != index[v] {
			return
		}
		scc := map[*TypeInfo]bool{}
		var members []*TypeInfo
		for {
			w := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			onStack[w] = false
			scc[w] = true
			members = append(members, w)
			if w == v {
				break
			}
		}
		for _, m := range members {
			lz.inProgress[m] = true
		}
		for _, m := range members {
			lz.memo[m] = lz.node(m, scc)
		}
		for _, m := range members {
			delete(lz.inProgress, m)
		}
	}
	visit(root)
}

// ---------------------------------------------------------------------------
// Held forms of components

// held is the component a value of type t takes inside a node of SCC scc
// (nil outside any node): its layout bytes when inline, a pointer when by
// reference or when t is in the same SCC.
func (lz *Layouter) held(name string, t *TypeInfo, scc map[*TypeInfo]bool) Component {
	if lz.boxed {
		return lz.boxedComponent(name, t)
	}
	if t != nil && t.Kind == TkRef {
		return lz.heldOptional(name, t, scc)
	}
	if t != nil && scc[t] {
		return refComponent(name, t, false)
	}
	return lz.heldOf(name, t, lz.LayoutOf(t))
}

// heldOf is the component a value of layout l takes.
func (lz *Layouter) heldOf(name string, t *TypeInfo, l *Layout) Component {
	if l.Form == ByRef {
		return refComponent(name, t, l.Kind == "param")
	}
	if l.Kind == "scalar" {
		s := StorageOf(t)
		return Component{Name: name, Size: s.Bytes, Align: s.Align(), Type: t, Storage: &s}
	}
	return Component{Name: name, Size: l.Size, Align: l.Align, Type: t, Layout: l}
}

func refComponent(name string, t *TypeInfo, nullable bool) Component {
	return Component{Name: name, Size: 8, Align: 8, Type: t, Ref: true, Nullable: nullable}
}

// heldOptional is the component of type opt = `@T`.
func (lz *Layouter) heldOptional(name string, opt *TypeInfo, scc map[*TypeInfo]bool) Component {
	elem := opt.Elem
	for elem != nil && elem.Kind == TkRef {
		elem = elem.Elem // `@T` of an optional T is T (R-08-MAP_OPT-1)
	}
	if opt.RawAddress {
		s := storagePtr
		return Component{Name: name, Size: 8, Align: 8, Type: opt, Storage: &s, Nullable: true}
	}
	if elem != nil && scc[elem] {
		return refComponent(name, opt, true)
	}
	l := lz.optionalLayout(opt, elem)
	if l.Form == ByRef {
		return refComponent(name, opt, true)
	}
	return Component{Name: name, Size: l.Size, Align: l.Align, Type: opt, Layout: l}
}

// ---------------------------------------------------------------------------
// Leaves: every layout that is not a node

func (lz *Layouter) leaf(ti *TypeInfo) *Layout {
	switch {
	case ti == nil:
		return paramLayout(ti)
	case IsScalarType(ti):
		s := StorageOf(ti)
		l := &Layout{Type: ti, Kind: "scalar", Size: s.Bytes, Align: s.Align(), HasStaticSize: true,
			Components: []Component{{Size: s.Bytes, Align: s.Align(), Type: ti, Storage: &s}}}
		lz.finish(l)
		return l
	case IsRangeValue(ti):
		// Two bounds at the element's storage (design 2.2).
		s := StorageOf(ti.Elem)
		lo := Component{Name: "low", Size: s.Bytes, Align: s.Align(), Type: ti.Elem, Storage: &s}
		hi := lo
		hi.Name = "high"
		l := &Layout{Type: ti, Kind: "range", HasStaticSize: true}
		lz.place(l, []Component{lo, hi}, false)
		lz.finish(l)
		return l
	case ti.Kind == TkRef:
		elem := ti.Elem
		for elem != nil && elem.Kind == TkRef {
			elem = elem.Elem
		}
		if ti.RawAddress {
			s := storagePtr
			l := &Layout{Type: ti, Kind: "scalar", Size: 8, Align: 8, HasStaticSize: true,
				Components: []Component{{Size: 8, Align: 8, Type: ti, Storage: &s, Nullable: true}}}
			lz.finish(l)
			return l
		}
		return lz.optionalLayout(ti, elem)
	case ti.Kind == TkFunc:
		// Code pointer and environment (design 2.2): the environment is a
		// counted reference when it escapes, so a function value holds one.
		code := storagePtr
		comps := []Component{
			{Name: "code", Size: 8, Align: 8, Type: ti, Storage: &code},
			{Name: "env", Size: 8, Align: 8, Type: ti, Ref: true, Nullable: true},
		}
		l := &Layout{Type: ti, Kind: "function", HasStaticSize: true}
		lz.place(l, comps, true)
		lz.finish(l)
		return l
	case IsHardwareRaw(ti), ti.Kind == TkString, ti.Kind == TkSequence, ti.Kind == TkSet,
		ti.Kind == TkCollection, ti.Kind == TkChannel, ti.Kind == TkContract:
		// Unbounded: no static size, always by reference (H1).
		l := &Layout{Type: ti, Kind: "reference", Form: ByRef, Align: 8, RefOffset: -1,
			Niche: &Niche{Path: []string{"$ref"}, Bytes: 8}, Eightbytes: []string{"i64"}}
		return l
	}
	return paramLayout(ti)
}

// paramLayout is the layout of a type parameter or an unresolved type: an
// unknown word, held by reference, every bit pattern possibly used.
func paramLayout(ti *TypeInfo) *Layout {
	return &Layout{Type: ti, Kind: "param", Form: ByRef, Size: 8, Align: 8, RefOffset: -1,
		Niche: &Niche{Flag: true}, Eightbytes: []string{"i64"}}
}

// optionalLayout is the layout of opt = `@T`, T = elem not an optional
// (design 2.2): T's held form with NONE in a niche of it, else a presence
// byte before it.
func (lz *Layouter) optionalLayout(opt, elem *TypeInfo) *Layout {
	if l := lz.optMemo[elem]; l != nil {
		return l
	}
	el := lz.LayoutOf(elem)
	var l *Layout
	if el.Form == ByRef && el.Kind != "param" {
		// A pointer that is never null: NONE is null.
		l = &Layout{Type: opt, Kind: "optional", HasStaticSize: true}
		lz.place(l, []Component{refComponent("value", elem, true)}, true)
		lz.finish(l)
		l.Niche = &Niche{Path: []string{"value"}, Bytes: 8}
	} else {
		value := lz.heldOf("value", elem, el)
		if el.Niche != nil && !el.Niche.Flag {
			l = &Layout{Type: opt, Kind: "optional", HasStaticSize: true}
			lz.place(l, []Component{value}, true)
			lz.finish(l)
			n := *el.Niche
			n.Path = append([]string{"value"}, n.Path...)
			l.Niche = &n
		} else {
			flag := Component{Name: "$present", Size: 1, Align: 1, Storage: &storageU8}
			l = &Layout{Type: opt, Kind: "optional", HasStaticSize: true}
			// The presence byte goes before the payload (design 2.2); the
			// size is the same as after it, the payload's size being a
			// multiple of its alignment.
			lz.place(l, []Component{flag, value}, true)
			lz.finish(l)
			l.Niche = &Niche{Path: []string{"$present"}, Bytes: 1, Flag: true}
			if l.Form == ByRef {
				// Too large inline with its flag: a nullable pointer to a
				// cell holding T; NONE is null.
				l.Components = []Component{value}
				l.Size, l.Align = el.Size, el.Align
				l.Niche = &Niche{Path: []string{"$ref"}, Bytes: 8}
			}
		}
	}
	lz.optMemo[elem] = l
	return l
}

// ---------------------------------------------------------------------------
// Nodes: groups, classes, unions, bounded collections

func (lz *Layouter) node(ti *TypeInfo, scc map[*TypeInfo]bool) *Layout {
	switch ti.Kind {
	case TkGroup, TkClass:
		kind := "group"
		if ti.Kind == TkClass {
			kind = "class"
		}
		if isHardwareGroup(ti, nil) {
			kind = "hardware"
		}
		l := &Layout{Type: ti, Kind: kind, HasStaticSize: true}
		comps := make([]Component, 0, len(ti.Fields))
		for _, f := range ti.Fields {
			comps = append(comps, lz.held(f.Name, f.Type, scc))
		}
		// A group of Hardware fields is a C struct: declaration order
		// (R-16-CIF-4). Every other aggregate orders by alignment.
		lz.place(l, comps, kind == "hardware")
		if kind != "hardware" {
			separateNarrowRuns(l)
		}
		lz.finish(l)
		return l
	case TkUnion:
		return lz.union(ti, scc)
	}
	return lz.bounded(ti, scc)
}

// union lays out a union (design 2.2): a tag of the narrowest storage
// holding the number of members, then the payload area, the largest
// member's.
func (lz *Layouter) union(ti *TypeInfo, scc map[*TypeInfo]bool) *Layout {
	l := &Layout{Type: ti, Kind: "union", HasStaticSize: true}
	tagS := storageU8
	if len(ti.Cases) > 256 {
		tagS = Storage{Bytes: 4}
	}
	// The members' components first: k of the union is the largest
	// member's, and k = 1 decides where every member puts its reference.
	members := make([][]Component, len(ti.Cases))
	maxRefs := 0
	for i, uc := range ti.Cases {
		var comps []Component
		if uc.Member && uc.Type != nil {
			comps = append(comps, lz.held(uc.Name, uc.Type, scc))
		}
		for _, f := range uc.Fields {
			comps = append(comps, lz.held(f.Name, f.Type, scc))
		}
		members[i] = comps
		maxRefs = max(maxRefs, componentRefs(comps))
	}
	pSize, pAlign := 0, 1
	for i, uc := range ti.Cases {
		v := &Layout{Type: uc.Type, Kind: "payload", HasStaticSize: true}
		if maxRefs == 1 {
			lz.placeRefWord(v, members[i])
		} else {
			lz.place(v, members[i], false)
		}
		v.Refs = componentRefs(v.Components)
		v.RefOffset = refOffsetOf(v)
		l.Variants = append(l.Variants, v)
		pSize, pAlign = max(pSize, v.Size), max(pAlign, v.Align)
		if !v.HasStaticSize {
			l.HasStaticSize = false
		}
	}
	tag := Component{Name: "$tag", Size: tagS.Bytes, Align: tagS.Align(), Storage: &tagS, Tag: len(ti.Cases)}
	// The tag first (design 2.2: "a tag ..., then the payload area"); the
	// size is the same as with the payload first.
	l.PayloadOffset = alignUp(tag.Size, pAlign)
	payload := Component{Name: "$payload", Offset: l.PayloadOffset, Size: pSize, Align: pAlign}
	l.Components = []Component{tag, payload}
	l.Align = max(tag.Align, pAlign)
	l.Size = alignUp(l.PayloadOffset+pSize, l.Align)
	l.Refs = maxRefs
	if maxRefs == 1 {
		p := &RefPresence{TagOffset: 0, TagBytes: tagS.Bytes, Members: make([]bool, len(l.Variants))}
		all := true
		for i, v := range l.Variants {
			p.Members[i] = v.Refs == 1
			all = all && p.Members[i]
		}
		if !all {
			l.RefWhen = p
		}
	}
	lz.finish(l)
	return l
}

// bounded lays out a bounded collection (design 2.2): its length, then its
// capacity's slots of the element's held form.
func (lz *Layouter) bounded(ti *TypeInfo, scc map[*TypeInfo]bool) *Layout {
	l := &Layout{Type: ti, Kind: "bounded", HasStaticSize: true}
	var slot Component
	if ti.Kind == TkCollection {
		pair := &Layout{Kind: "pair", HasStaticSize: true}
		lz.place(pair, []Component{lz.held("key", ti.Key, scc), lz.held("value", ti.Value, scc)}, false)
		pair.Refs = componentRefs(pair.Components)
		pair.RefOffset = refOffsetOf(pair)
		slot = Component{Size: pair.Size, Align: pair.Align, Layout: pair}
	} else {
		slot = lz.held("", ti.Elem, scc)
	}
	slot.Name = "slots"
	slot.Count = int(ti.BoundedCap)
	slot.Stride = slot.Size
	slot.Size = slot.Stride * slot.Count
	lenType := &TypeInfo{Kind: TkRange, Low: 0, High: ti.BoundedCap, BoundsExact: true, Named: true}
	ls := StorageOf(lenType)
	length := Component{Name: "length", Size: ls.Bytes, Align: ls.Align(), Type: lenType, Storage: &ls}
	lz.place(l, []Component{length, slot}, false)
	lz.finish(l)
	return l
}

// isHardwareGroup reports whether ti is a group whose fields are all
// Hardware types or such groups (R-16-CIF-4): a C struct.
func isHardwareGroup(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil || ti.Kind != TkGroup || ti.HardwareName != "" || len(ti.Fields) == 0 {
		return false
	}
	if seen == nil {
		seen = map[*TypeInfo]bool{}
	}
	if seen[ti] {
		return false
	}
	seen[ti] = true
	for _, f := range ti.Fields {
		ft := f.Type
		if ft == nil {
			return false
		}
		if ft.HardwareName != "" && IsScalarType(ft) {
			continue
		}
		if !isHardwareGroup(ft, seen) {
			return false
		}
	}
	delete(seen, ti) // a guard on the path only: siblings may repeat a type
	return true
}

// ---------------------------------------------------------------------------
// Placement, k, form

func alignUp(n, a int) int {
	if a <= 1 {
		return n
	}
	return (n + a - 1) / a * a
}

// place orders comps (by decreasing alignment, declaration order among
// equals, unless keepOrder) and gives each its offset; it sets l's
// components, size and alignment.
func (lz *Layouter) place(l *Layout, comps []Component, keepOrder bool) {
	if !keepOrder {
		sort.SliceStable(comps, func(i, j int) bool { return comps[i].Align > comps[j].Align })
	}
	placeInOrder(l, comps)
}

// placeRefWord places the components of a member of a union whose k is 1
// (design 2.2): a member holding the reference holds it in the first
// payload word; a member holding none is laid out as any aggregate, and
// the union's RefWhen says which members hold it. A component whose one reference
// is not its own first word (an inline aggregate holding it further in, a
// nested union, an optional with a flag) cannot put it there: it is held
// by reference, its pointer being the word.
func (lz *Layouter) placeRefWord(v *Layout, comps []Component) {
	var rest []Component
	for i, c := range comps {
		n := 0
		switch {
		case c.Ref:
			n = 1
		case c.Layout != nil:
			n = c.Layout.Refs
		}
		if c.Count > 0 {
			n *= c.Count
		}
		if n == 0 {
			continue
		}
		if !c.Ref && (c.Count > 1 || c.Layout == nil || refOffsetOf(c.Layout) != 0) {
			c = refComponent(c.Name, c.Type, c.Type != nil && c.Type.Kind == TkRef)
		}
		rest = append(append([]Component(nil), comps[:i]...), comps[i+1:]...)
		sort.SliceStable(rest, func(i, j int) bool { return rest[i].Align > rest[j].Align })
		placeInOrder(v, append([]Component{c}, rest...))
		return
	}
	lz.place(v, comps, false)
}

// placeInOrder gives comps their offsets in the order given; it sets l's
// components, size and alignment.
func placeInOrder(l *Layout, comps []Component) {
	off, align := 0, 1
	for i := range comps {
		a := max(comps[i].Align, 1)
		off = alignUp(off, a)
		comps[i].Offset = off
		off += comps[i].Size
		align = max(align, a)
	}
	l.Components = comps
	l.Align = align
	l.Size = alignUp(off, align)
}

// componentRefs is k of a component list: the counted references in it,
// flattened.
func componentRefs(comps []Component) int {
	k := 0
	for _, c := range comps {
		n := 0
		switch {
		case c.Ref:
			n = 1
		case c.Layout != nil:
			n = c.Layout.Refs
		}
		if c.Count > 0 {
			n *= c.Count
		}
		k += n
	}
	return k
}

// finish computes k, applies the holding rule (design 3.2) and derives the
// reference offset, the niche and the eightbytes.
func (lz *Layouter) finish(l *Layout) {
	L := lz.target.line()
	if l.Kind != "union" {
		l.Refs = componentRefs(l.Components)
	}
	if l.HasStaticSize && l.Refs == 1 && l.Size > 0 && l.Size <= L {
		// A type with one reference never spans two lines (3.2).
		p := 1
		for p < l.Size {
			p <<= 1
		}
		l.Align = max(l.Align, p)
		l.Size = p
	}
	if l.HasStaticSize && l.Size <= L && l.Refs <= 1 {
		l.Form = Inline
	} else {
		l.Form = ByRef
	}
	l.RefOffset = refOffsetOf(l)
	if l.Kind != "union" {
		l.RefWhen = refWhenOf(l)
	}
	l.Niche = findNiche(l)
	l.Eightbytes = eightbytes(l)
}

// refOffsetOf is the offset of l's one reference, -1 when l does not hold
// exactly one or it has no one place (an array of them).
func refOffsetOf(l *Layout) int {
	if l.Refs != 1 {
		return -1
	}
	if l.Kind == "union" {
		// The first payload word, in every member (placeRefWord).
		return l.PayloadOffset
	}
	for _, c := range l.Components {
		switch {
		case c.Ref && c.Count <= 1:
			return c.Offset
		case c.Layout != nil && c.Layout.Refs == 1 && c.Count <= 1:
			if r := refOffsetOf(c.Layout); r >= 0 {
				return c.Offset + r
			}
			return -1
		}
	}
	return -1
}

// refWhenOf is the presence condition of l's one reference when it lies
// in a union component of k = 1 whose members do not all hold it, shifted
// to l's offsets; nil when the reference is always there.
func refWhenOf(l *Layout) *RefPresence {
	if l.Refs != 1 || l.RefOffset < 0 {
		return nil
	}
	for _, c := range l.Components {
		if c.Ref {
			return nil
		}
		if c.Layout != nil && c.Layout.Refs == 1 && c.Count <= 1 {
			p := c.Layout.RefWhen
			if p == nil {
				return nil
			}
			return &RefPresence{TagOffset: c.Offset + p.TagOffset, TagBytes: p.TagBytes, Members: p.Members}
		}
	}
	return nil
}

// findNiche is the niche of l (design 2.2): an unused bit pattern of its
// held form, searched in this order of kinds, each in layout order: a
// pointer that is never null (0); a Boolean byte (2); an enumeration of
// fewer than 256 members or a union tag (its member count); an exact
// range in a storage leaving a value above its high bound (that value).
// Union payloads, an optional's parts and a bounded collection's slots
// vary with the value and are not searched. No niche: a flag byte.
func findNiche(l *Layout) *Niche {
	if l.Form == ByRef {
		return &Niche{Path: []string{"$ref"}, Bytes: 8}
	}
	for class := 1; class <= 4; class++ {
		if n := nicheIn(l, class, 0, nil); n != nil {
			return n
		}
	}
	return &Niche{Flag: true}
}

func nicheIn(l *Layout, class, base int, path []string) *Niche {
	for _, c := range l.Components {
		if c.Count > 0 || c.Name == "$payload" {
			continue
		}
		p := append(append([]string(nil), path...), c.Name)
		if c.Layout != nil {
			if c.Layout.Kind == "optional" {
				continue
			}
			if n := nicheIn(c.Layout, class, base+c.Offset, p); n != nil {
				return n
			}
			continue
		}
		pat, ok := nichePattern(c, class)
		if ok {
			if len(p) == 1 && p[0] == "" {
				p = nil
			}
			return &Niche{Path: p, Offset: base + c.Offset, Bytes: c.Size, Pattern: pat}
		}
	}
	return nil
}

// nichePattern is the unused pattern of a leaf component of the given kind
// class (findNiche), if it has one.
func nichePattern(c Component, class int) (uint64, bool) {
	isPtr := c.Ref || (c.Storage != nil && c.Storage.Kind == SkPtr)
	switch class {
	case 1:
		return 0, isPtr && !c.Nullable
	case 2:
		return 2, !isPtr && c.Type != nil && c.Type.Kind == TkBoolean
	case 3:
		if c.Tag > 0 && c.Tag < 256 && c.Size == 1 {
			return uint64(c.Tag), true
		}
		t := c.Type
		if !isPtr && t != nil && t.Kind == TkEnum && t.HardwareName == "" && len(t.EnumNames) < 256 {
			return uint64(len(t.EnumNames)), true
		}
	case 4:
		t := c.Type
		if isPtr || c.Storage == nil || !isExactRange(t) {
			return 0, false
		}
		s := *c.Storage
		var top int64
		switch {
		case s.Bytes >= 8 && s.Signed:
			top = 1<<63 - 1
		case s.Bytes >= 8:
			// u64 storage of an int64-bounded range: High+1 always fits.
			return uint64(t.High) + 1, true
		case s.Signed:
			top = 1<<(uint(s.Bytes)*8-1) - 1
		default:
			top = 1<<(uint(s.Bytes)*8) - 1
		}
		if t.High < top {
			v := uint64(t.High + 1)
			if s.Bytes < 8 {
				v &= 1<<(uint(s.Bytes)*8) - 1
			}
			return v, true
		}
	}
	return 0, false
}

// eightbytes are the call classes of l's held form (design 6.1).
func eightbytes(l *Layout) []string {
	if l.Form == ByRef {
		return []string{"i64"}
	}
	if l.Size > 16 {
		return nil
	}
	out := []string{}
	for lo := 0; lo < l.Size; lo += 8 {
		if ebDouble(l, lo) {
			out = append(out, "double")
		} else {
			out = append(out, "i64")
		}
	}
	return out
}

// ebDouble reports whether the eight bytes of l at lo are all one double.
func ebDouble(l *Layout, lo int) bool {
	if l.Kind == "union" {
		if lo < l.PayloadOffset || len(l.Variants) == 0 {
			return false
		}
		for _, v := range l.Variants {
			if !ebDouble(v, lo-l.PayloadOffset) {
				return false
			}
		}
		return true
	}
	for _, c := range l.Components {
		if lo < c.Offset || lo+8 > c.Offset+c.Size {
			continue
		}
		rel := lo - c.Offset
		if c.Count > 0 {
			if c.Stride == 0 {
				return false
			}
			rel %= c.Stride
			if rel+8 > c.Stride {
				return false
			}
		}
		switch {
		case c.Layout != nil:
			return ebDouble(c.Layout, rel)
		case c.Storage != nil:
			return rel == 0 && c.Storage.Kind == SkReal && c.Storage.Bytes == 8
		}
		return false
	}
	return false
}

// ---------------------------------------------------------------------------
// The cell layout of plan step 4

// CellLayoutOf is the layout of the Store cell of the group or class ti
// while aggregates are still held by reference (plan step 4 of
// docs/implement/value_representation_plan.md, until step 7 holds them
// inline): every scalar field at its storage (StorageOf), every other
// field in the form the lowerer gives it today (boxedComponent), the
// components ordered as LayoutOf orders them (decreasing alignment,
// declaration order among equals; declaration order for a group of
// Hardware fields, R-16-CIF-4). Only its order and its scalar storages
// are read: the lowerer emits the cell as an LLVM struct of those
// components, whose offsets LLVM computes.
func CellLayoutOf(ti *TypeInfo, t Target) *Layout {
	lz := NewLayouter(t)
	lz.boxed = true
	kind := "group"
	if ti.Kind == TkClass {
		kind = "class"
	}
	if isHardwareGroup(ti, nil) {
		kind = "hardware"
	}
	l := &Layout{Type: ti, Kind: kind, HasStaticSize: true}
	comps := make([]Component, 0, len(ti.Fields))
	for _, f := range ti.Fields {
		comps = append(comps, lz.held(f.Name, f.Type, nil))
	}
	lz.place(l, comps, kind == "hardware")
	if kind != "hardware" {
		separateNarrowRuns(l)
	}
	return l
}

// separateNarrowRuns widens, in the cell layout l, one field of each pair
// of adjacent same-width sub-word integer fields to the next width when
// that leaves the cell's size unchanged. LLVM's SLP vectoriser fuses such
// a pair into one wide load; the stores that produce the fields (one per
// field, in user code) cannot be fused to match, and x86 does not forward
// two narrow stores into one wide load, so every read stalls on the
// stores just made (finding #2380, AWFY Permute: two adjacent i16 fields).
// Different widths are never fused. The widening is free: the cell is
// padded to its alignment anyway. Deterministic: the second field of the
// first pair is tried first, in layout order; a pair that cannot be
// separated for free ends the pass.
func separateNarrowRuns(l *Layout) {
	before := narrowPairs(l.Components)
	for before > 0 {
		done := false
	search:
		for k := 1; k < len(l.Components); k++ {
			a, b := &l.Components[k-1], &l.Components[k]
			if !narrowIntStorage(a) || !narrowIntStorage(b) || a.Storage.Bytes != b.Storage.Bytes {
				continue
			}
			for _, c := range []int{k, k - 1} {
				for w := 2 * l.Components[c].Storage.Bytes; w <= 8; w *= 2 {
					trial := append([]Component(nil), l.Components...)
					st := *trial[c].Storage
					st.Bytes = w
					trial[c].Storage = &st
					trial[c].Size, trial[c].Align = w, st.Align()
					sort.SliceStable(trial, func(i, j int) bool { return trial[i].Align > trial[j].Align })
					var tl Layout
					placeInOrder(&tl, trial)
					if tl.Size != l.Size || tl.Align != l.Align {
						break // wider only grows
					}
					if n := narrowPairs(tl.Components); n < before {
						l.Components, before, done = tl.Components, n, true
						break search
					}
				}
			}
		}
		if !done {
			return
		}
	}
}

// narrowPairs counts the adjacent same-width narrow integer field pairs.
func narrowPairs(comps []Component) int {
	n := 0
	for i := 1; i < len(comps); i++ {
		a, b := &comps[i-1], &comps[i]
		if narrowIntStorage(a) && narrowIntStorage(b) && a.Storage.Bytes == b.Storage.Bytes {
			n++
		}
	}
	return n
}

// narrowIntStorage reports whether c is a 1, 2 or 4 byte integer scalar
// field (not a Boolean) that separateNarrowRuns may widen.
func narrowIntStorage(c *Component) bool {
	s := c.Storage
	return s != nil && s.Kind == SkInt && (s.Bytes == 1 || s.Bytes == 2 || s.Bytes == 4) &&
		c.Count <= 1 && c.Type != nil && c.Type.Kind != TkBoolean
}

// CellPayloadLayout is CellLayoutOf for the payload fields of one member
// of a union, laid out after its tag (LayoutOf's union payload, without
// the reference word: no member is inline in this step).
func CellPayloadLayout(fields []Field, t Target) *Layout {
	lz := NewLayouter(t)
	lz.boxed = true
	l := &Layout{Kind: "payload", HasStaticSize: true}
	comps := make([]Component, 0, len(fields))
	for _, f := range fields {
		comps = append(comps, lz.held(f.Name, f.Type, nil))
	}
	lz.place(l, comps, false)
	return l
}

// CellStorage is the storage of a field of type ti in a cell of plan step
// 4, and whether it is a scalar storage (StorageOf); a field that is not
// a scalar keeps today's form, which the lowerer names.
func CellStorage(ti *TypeInfo) (Storage, bool) {
	if ti == nil || !IsScalarType(ti) {
		return Storage{}, false
	}
	return StorageOf(ti), true
}

// CellOptional describes the cell form of a field of the optional type
// ti = `@T` of a scalar T (plan step 7; design 2.2): T at its storage
// (StorageOf), NONE a pattern no value of T has (pattern), or, when T
// has none (flag), a presence byte at offset 0 before T. ok is false for
// any other type.
func CellOptional(ti *TypeInfo) (elem Storage, flag bool, pattern uint64, ok bool) {
	if !cellOptionalType(ti) {
		return Storage{}, false, 0, false
	}
	l := NewLayouter(DefaultTarget).LayoutOf(ti)
	if l.Niche == nil || l.Form != Inline {
		return Storage{}, false, 0, false
	}
	return StorageOf(ti.Elem), l.Niche.Flag, l.Niche.Pattern, true
}

// cellOptionalType reports whether ti is an optional of a scalar the
// lowerer holds in a register as `{i1, T}` (an optional of a Boolean,
// Byte, CodePoint, enumeration, integer, real or decimal).
func cellOptionalType(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkRef || ti.RawAddress || ti.Elem == nil {
		return false
	}
	e := ti.Elem
	if !IsScalarType(e) {
		return false
	}
	switch e.Kind {
	case TkBoolean, TkChar, TkEnum, TkByte, TkRange, TkIntegral, TkCountable, TkReal, TkDecimal:
		return true
	}
	return false
}

// CellRange is the storage of each bound of a field of the Range value
// type ti in a cell (plan step 7; design 2.2: two bounds at the element's
// storage); ok is false for any other type.
func CellRange(ti *TypeInfo) (Storage, bool) {
	if ti == nil || !IsRangeValue(ti) || ti.Elem == nil {
		return Storage{}, false
	}
	return StorageOf(ti.Elem), true
}

// boxedComponent is the component of a field of type t in a cell of plan
// step 4: a scalar at its storage; an optional scalar and a Range value
// in their layout (plan step 7: NONE in a niche or after a presence byte;
// two bounds at the element's storage); any other value in today's form,
// a pointer.
func (lz *Layouter) boxedComponent(name string, t *TypeInfo) Component {
	if IsScalarType(t) {
		s := StorageOf(t)
		return Component{Name: name, Size: s.Bytes, Align: s.Align(), Type: t, Storage: &s}
	}
	if cellOptionalType(t) || (t != nil && IsRangeValue(t) && t.Elem != nil) {
		il := NewLayouter(lz.target).LayoutOf(t)
		if il.Form == Inline && il.HasStaticSize {
			return Component{Name: name, Size: il.Size, Align: il.Align, Type: t}
		}
	}
	a := 8
	switch {
	case t != nil && IsRangeValue(t):
		if IsWide(t.Elem) {
			a = 16
		}
		return Component{Name: name, Size: 2 * a, Align: a, Type: t}
	case t != nil && t.Kind == TkRef && !t.RawAddress && t.Elem != nil && t.Elem.Kind != TkRef:
		switch e := t.Elem; e.Kind {
		case TkBoolean, TkByte:
			a = 1
		case TkEnum:
			a = 1
			if len(e.EnumNames) > 256 {
				a = 4
			}
		case TkDecimal:
			a = 16
		case TkIntegral, TkRange:
			if IsWide(e) {
				a = 16
			}
		case TkChar, TkCountable, TkReal:
		default:
			return Component{Name: name, Size: 8, Align: 8, Type: t, Ref: true, Nullable: true}
		}
		return Component{Name: name, Size: 2 * a, Align: a, Type: t}
	}
	return Component{Name: name, Size: 8, Align: 8, Type: t, Ref: true}
}

// ---------------------------------------------------------------------------
// Printing

// String renders the layout on one line, for -dump-layouts and tests.
func (l *Layout) String() string {
	if l == nil {
		return "<nil>"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "%s %s", l.Kind, l.Form)
	if l.HasStaticSize {
		fmt.Fprintf(&b, " size=%d align=%d", l.Size, l.Align)
	} else {
		b.WriteString(" size=dynamic")
	}
	fmt.Fprintf(&b, " k=%d", l.Refs)
	if l.RefOffset >= 0 {
		fmt.Fprintf(&b, " ref@%d", l.RefOffset)
		if l.RefWhen != nil {
			fmt.Fprintf(&b, "?%s", l.RefWhen)
		}
	}
	fmt.Fprintf(&b, " niche=%s", l.Niche)
	if l.Eightbytes == nil {
		b.WriteString(" eb=mem")
	} else {
		fmt.Fprintf(&b, " eb=[%s]", strings.Join(l.Eightbytes, ","))
	}
	if len(l.Components) > 0 {
		b.WriteString(" {")
		writeComponents(&b, l)
		b.WriteString("}")
	}
	return b.String()
}

func writeComponents(b *strings.Builder, l *Layout) {
	for i, c := range l.Components {
		if i > 0 {
			b.WriteString(" ")
		}
		name := c.Name
		if name == "" {
			name = "_"
		}
		fmt.Fprintf(b, "%s@%d:", name, c.Offset)
		if c.Count > 0 {
			fmt.Fprintf(b, "%dx", c.Count)
		}
		switch {
		case c.Ref:
			b.WriteString("ref")
			if c.Nullable {
				b.WriteString("?")
			}
		case c.Storage != nil:
			b.WriteString(c.Storage.String())
		case c.Layout != nil:
			b.WriteString("{")
			writeComponents(b, c.Layout)
			b.WriteString("}")
		case c.Name == "$payload":
			fmt.Fprintf(b, "%dB[", c.Size)
			for j, v := range l.Variants {
				if j > 0 {
					b.WriteString("|")
				}
				writeComponents(b, v)
			}
			b.WriteString("]")
		}
	}
}
