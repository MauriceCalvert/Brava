// union_eq.go — direct `==` / `<>` on a union value (R-05-NARROW-1,
// R-05-CONTRACT-3).
//
// Two union values are equal when they hold the same member (the same
// tag) and equal payloads, each payload compared with its own type's
// equality. A union value is a box `{i64 tag, payload...}`; the member
// layouts are the variantLayouts registered by preregisterUnion. Each
// union compared at a `==` site gets one internal function
//
//	define internal i1 @brava_ueq_<Union>(ptr %a, ptr %b)
//
// that loads both tags, returns FALSE when they differ, and otherwise
// switches on the tag to a block comparing that member's payload slots
// (a nullary variant compares equal on the tag alone). A nested union
// member calls its own union's function. The checker (ruleUnionOp)
// admits only the member types emitPayloadEq handles.

package lower

import (
	"fmt"
	"sort"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/scan"
)

// unionEqEntry is one requested union equality function.
type unionEqEntry struct {
	union   string // unqualified union name (variantLayout.unionName)
	mangled string
	emitted bool
}

// unionEqFunc returns the name of the equality function for the union
// type ti, requesting its emission. ok is false when ti has no
// registered member layouts.
func (l *lowerer) unionEqFunc(ti *check.TypeInfo) (string, bool) {
	name := l.baseTypeName(ti)
	if name == "" {
		return "", false
	}
	if i := strings.LastIndex(name, "."); i >= 0 {
		name = name[i+1:]
	}
	if len(l.unionMemberLayouts(name)) == 0 {
		return "", false
	}
	if l.unionEqFuncs == nil {
		l.unionEqFuncs = map[string]*unionEqEntry{}
	}
	if e, ok := l.unionEqFuncs[name]; ok {
		return e.mangled, true
	}
	e := &unionEqEntry{union: name, mangled: "@brava_ueq_" + sanitizeIdent(name)}
	l.unionEqFuncs[name] = e
	l.unionEqOrder = append(l.unionEqOrder, name)
	return e.mangled, true
}

// sanitizeIdent keeps [A-Za-z0-9_] and maps everything else to '_'.
func sanitizeIdent(s string) string {
	var b strings.Builder
	for _, r := range s {
		if r == '_' || (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
}

// unionMemberLayouts returns the member layouts of the named union in
// tag order, one per tag.
func (l *lowerer) unionMemberLayouts(union string) []variantLayout {
	byTag := map[int64]variantLayout{}
	for _, vl := range l.variantLayouts {
		if vl.unionName != union {
			continue
		}
		if _, dup := byTag[vl.tag]; !dup {
			byTag[vl.tag] = vl
		}
	}
	out := make([]variantLayout, 0, len(byTag))
	for _, vl := range byTag {
		out = append(out, vl)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].tag < out[j].tag })
	return out
}

// lowerUnionEq emits a call comparing the union boxes pa and pb.
func (l *lowerer) lowerUnionEq(ti *check.TypeInfo, pa, pb string) (string, bool) {
	fn, ok := l.unionEqFunc(ti)
	if !ok {
		return "", false
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, fn, pa, pb)
	return r, true
}

// emitUnionEqFuncs emits every requested union equality function. A
// body may request further (nested) unions, so it loops to a fixpoint.
func (l *lowerer) emitUnionEqFuncs() {
	for i := 0; i < len(l.unionEqOrder); i++ {
		e := l.unionEqFuncs[l.unionEqOrder[i]]
		if e.emitted {
			continue
		}
		e.emitted = true
		l.emitUnionEqBody(e)
	}
}

func (l *lowerer) emitUnionEqBody(e *unionEqEntry) {
	layouts := l.unionMemberLayouts(e.union)
	l.b.NewFunction("internal i1 "+e.mangled+"(ptr %a, ptr %b)", e.mangled)
	l.b.StartBlock("entry")
	retTrue := l.b.FreshLabel("ueq_true")
	retFalse := l.b.FreshLabel("ueq_false")
	same := l.b.FreshLabel("ueq_same_tag")
	if len(layouts) == 0 {
		panic(fmt.Sprintf("lower: the equality of the union %s, which has no layouts", e.union))
	}
	tagA := l.loadTag(layouts[0].tagType(), "%a")
	tagB := l.loadTag(layouts[0].tagType(), "%b")
	tagEq := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, %s", tagEq, tagA, tagB)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", tagEq, same, retFalse)
	l.b.StartBlock(same)
	labels := make([]string, len(layouts))
	var cases []string
	for i, vl := range layouts {
		labels[i] = l.b.FreshLabel("ueq_member")
		cases = append(cases, fmt.Sprintf("i64 %d, label %%%s", vl.tag, labels[i]))
	}
	// An unknown tag cannot occur; treat it as unequal.
	l.b.Emit("switch i64 %s, label %%%s [ %s ]", tagA, retFalse, strings.Join(cases, " "))
	for i, vl := range layouts {
		l.b.StartBlock(labels[i])
		for j := range vl.fieldTypes {
			llty := vl.fieldTypes[j]
			var fti *check.TypeInfo
			if j < len(vl.fieldTypeInfos) {
				fti = vl.fieldTypeInfos[j]
			}
			fa := l.variantGEP(vl, "%a", j)
			fb := l.variantGEP(vl, "%b", j)
			va := l.loadPayload(vl, fa, j, nil)
			vb := l.loadPayload(vl, fb, j, nil)
			eq := l.emitPayloadEq(fti, llty, va, vb, e.union+"."+vl.variantName)
			next := l.b.FreshLabel("ueq_next")
			l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, next, retFalse)
			l.b.StartBlock(next)
		}
		l.b.Emit("br label %%%s", retTrue)
	}
	l.b.StartBlock(retTrue)
	l.b.Emit("ret i1 true")
	l.b.StartBlock(retFalse)
	l.b.Emit("ret i1 false")
}

// emitPayloadEq compares two loaded payload values of type ti (LLVM type
// llty) with ti's own equality and returns the i1 register. The checker
// (check.payloadEqUnsupported) admits only the shapes handled here; any
// other shape is a compiler bug and panics (lowering diagnostics are not
// surfaced).
func (l *lowerer) emitPayloadEq(ti *check.TypeInfo, llty, va, vb, where string) string {
	if ir.IsRangeRep(llty) {
		return l.emitRangeEq(llty, va, vb) // finding #1075
	}
	r := l.b.FreshReg()
	if ti == nil {
		if llty == "ptr" || llty == "" || llty == "double" || llty == "float" {
			panic(fmt.Sprintf("lower: union equality: untyped %s payload of %s", llty, where))
		}
		l.b.Emit("%s = icmp eq %s %s, %s", r, llty, va, vb)
		return r
	}
	ti = check.AsList(ti) // a String is a List(CodePoint)
	switch ti.Kind {
	case check.TkGroup, check.TkClass:
		if fn, ok := l.groupEqMangled(ti); ok {
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, fn, va, vb)
			return r
		}
	case check.TkUnion:
		if fn, ok := l.unionEqFunc(ti); ok {
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, fn, va, vb)
			return r
		}
	case check.TkSequence, check.TkSet, check.TkCollection:
		if !needsDeepEq(ti) {
			// (an older arm below compares it)
		} else if fn, ok := l.slotEqFn(ti); ok {
			// nested collections compare each element by its own equality
			// (finding #1580)
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, fn, va, vb)
			return r
		}
		if ti.Kind != check.TkSequence {
			// a Set or Map payload compares structurally (R-17-SET-5,
			// R-17-MAP-6), as the same field of a group does
			if v, ok := l.collCompareV(scan.EQEQ, nil, ti, value{reg: va, ty: "ptr"}, value{reg: vb, ty: "ptr"}); ok {
				return v.reg
			}
		}
		if et := setElemType(ti); ti.Kind == check.TkSequence && et != nil {
			switch et.Kind {
			case check.TkGroup, check.TkClass:
				if fn, ok := l.groupEqMangled(et); ok {
					return l.emitSeqEqInline(va, vb, fn)
				}
			default:
				if seqByContent(et) {
					// List elements (Strings among them) by content
					l.ensureExtern("@brava_rt_seq_eq_nested")
					l.b.Emit("%s = call i1 @brava_rt_seq_eq_nested(ptr %s, ptr %s)", r, va, vb)
					return r
				}
				if isBoxedElem(et) || isOptElem(et) {
					fn, _ := l.groupEqMangled(et)
					return l.emitSeqEqInline(va, vb, fn)
				}
				if fieldKind(et) == fkScalar && et.Kind != check.TkDecimal {
					l.ensureExtern("@brava_rt_seq_eq")
					l.b.Emit("%s = call i1 @brava_rt_seq_eq(ptr %s, ptr %s)", r, va, vb)
					return r
				}
			}
		}
	default:
		if fieldKind(ti) == fkScalar && llty != "ptr" {
			l.b.Emit("%s = icmp eq %s %s, %s", r, llty, va, vb)
			return r
		}
	}
	panic(fmt.Sprintf("lower: union equality: no equality for %s payload of %s", check.DisplayName(l.cr, ti), where))
}
