package lower

import (
	"bravac/check"
	"bravac/parse"
)

// lowerFlatMap lowers the query combinator `xs.flat_map(e)` (§9.6,
// R-09-QUERY-3, finding #671): e is an element-bound expression — a
// field of the element or an expression over a `.from` alias — whose
// value is a List; the result is the concatenation of those Lists, in
// source order.
func (l *lowerer) lowerFlatMap(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo) value {
	seqReg := l.lowerQuerySource(mem.Object)
	res := l.b.FreshReg()
	l.emitProjectionSeqNew(res, x)
	elemLLTy := l.elementLLVMType(elemName, elemType)
	l.emitSeqLoop(seqReg, func(raw string) {
		elemVal := l.unpackElem(raw, elemLLTy)
		inner := l.extractDSLKey(elemName, elemType, elemVal, x.Args[0].Value)
		innerSeq := coerce(l.b, inner, "ptr")
		innerElem := listElem(l.exprTypeInfo(x.Args[0].Value))
		l.emitSeqLoop(innerSeq, func(slot string) {
			l.emitAppendSlot(res, slot, innerElem)
		})
	})
	l.dropFreshSource(mem.Object, seqReg)
	return value{reg: res, ty: "ptr"}
}
