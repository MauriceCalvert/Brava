package lower

import (
	"bravac/check"
	"bravac/parse"
)

// collKeyType is a Map's key type or a Set's element type: the field the
// checker fills, else the first type argument (instantiate() stores type
// arguments on Params). nil when neither is known.
func collKeyType(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Kind == check.TkCollection && ti.Key != nil {
		return ti.Key
	}
	if ti.Kind == check.TkSet && ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) >= 1 {
		return ti.Params[0]
	}
	return nil
}

// lowerListEndPosition emits `first_position(s)` / `last_position(s)`
// (R-17-LIST-12, finding #466): the @Position(s) holding 1 or count(s),
// NONE for an empty list.
func (l *lowerer) lowerListEndPosition(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "first_position" && calleeName != "last_position" {
		return value{}, false
	}
	if len(args) != 1 || len(x.Args) != 1 {
		return value{}, false
	}
	ti := check.AsList(l.cr.TypeOf[x.Args[0].Value]) // a String is a List(CodePoint)
	if ti == nil || ti.Kind != check.TkSequence {
		return value{}, false
	}
	n := l.seqCount(coerce(l.b, args[0], "ptr"))
	nonEmpty := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, 0", nonEmpty, n)
	pos := "1"
	if calleeName == "last_position" {
		pos = n
	}
	o1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue {i1, i64} zeroinitializer, i1 %s, 0", o1, nonEmpty)
	o2 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue {i1, i64} %s, i64 %s, 1", o2, o1, pos)
	return value{reg: o2, ty: "{i1, i64}"}, true
}
