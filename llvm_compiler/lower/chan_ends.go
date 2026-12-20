package lower

import (
	"bravac/check"
	"bravac/parse"
)

// chan_ends.go — channel-end helpers. A channel end is a counted reference
// to its channel record (R-13-CLIFE-1, P9): the OIR dups and drops it like
// any counted value (retainEnd is its dup). The old lowering's end-scope
// tracking, pins and borrow marks are deleted (docs/implement/rc_migration_plan.md P11).

// retainEnd is a channel end's dup: the record's count and its side's.
func (l *lowerer) retainEnd(v value, side int) {
	l.emitRTCall("void @brava_rt_chan_retain(ptr %s, i64 %d)", coerce(l.b, v, "ptr"), side)
}

// endTypeSide is the end code of a declared type expression: 0 for
// `Sender(...)`, 1 for `Receiver(...)`, else -1.
func endTypeSide(te parse.TypeExpr) int {
	// A channel end is always an instance (`Receiver(T)`): a bare name
	// is some other type, such as a user class named Receiver (#731).
	pt, ok := te.(*parse.ParamType)
	if !ok {
		return -1
	}
	nt, ok := pt.Base.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return -1
	}
	switch check.EndBaseName(nt.Name[len(nt.Name)-1].Name) {
	case "Sender":
		return 0
	case "Receiver":
		return 1
	}
	return -1
}

// ownsEndReturn reports a function whose result is a channel end it
// hands over with a reference (lowerReturn takes it).
func ownsEndReturn(fd *parse.FunctionDecl) bool {
	return fd != nil && fd.Body != nil && !fd.IsExternal && !functionYields(fd) &&
		len(fd.Returns) == 1 && endTypeSide(fd.Returns[0]) >= 0
}

// calleeDecl resolves a call's target function declaration.
func (l *lowerer) calleeDecl(x *parse.CallExpr) *parse.FunctionDecl {
	sym := l.calleeSym(x)
	if sym == nil {
		return nil
	}
	fd, _ := sym.Decl.(*parse.FunctionDecl)
	return fd
}

// calleeSym resolves a call's target function symbol.
func (l *lowerer) calleeSym(x *parse.CallExpr) *check.Symbol {
	var sym *check.Symbol
	if s := l.cr.Overload[x]; s != nil {
		sym = s
	} else if s := l.cr.MethodOverload[x]; s != nil {
		sym = s
	} else {
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
			sym = l.cr.Refs[f]
		case *parse.MemberExpr:
			if id, ok := f.Object.(*parse.IdentExpr); ok {
				if p := l.cr.Refs[id]; p != nil && p.Kind == check.SymPackage && p.Members != nil {
					sym = p.Members.Lookup(f.Member.Name)
				}
			}
		}
	}
	if sym == nil || sym.Kind != check.SymFunction {
		return nil
	}
	return sym
}
