package core

import (
	"crypto/sha256"
	"os"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// panicSite matches the source coordinates emitted by the native panic hook.
// Wide numeric payloads occupy a reserved address even when their value is zero.
func (t *translator) panicSite(x *parse.PanicStmt) T {
	if t.proof || t.cr.RuntimeUnit || t.panicSiteFn == nil {
		return nil
	}
	line := 0
	if sym := t.cr.Symbols[t.panicSiteFn]; sym != nil && sym.File != nil && sym.File.Name != "" {
		if t.panicSiteFiles == nil {
			t.panicSiteFiles = make(map[*parse.File][]byte)
		}
		src, cached := t.panicSiteFiles[sym.File]
		if !cached {
			src, _ = os.ReadFile(sym.File.Name)
			if sha256.Sum256(src) != sym.File.SourceDigest() {
				src = nil
			}
			t.panicSiteFiles[sym.File] = src
		}
		if at := parse.NodeSpan(x).Start; at >= 0 && at < len(src) {
			line, _ = diag.LineCol(src, at)
		}
	}
	ty := t.typeOf(x.Value)
	if ty == nil {
		ty = check.PanicPayloadType(t.cr, x.Value)
	}
	boxed := ty != nil && (ty.Kind == check.TkDecimal || check.IsWide(ty))
	return map[string]T{"source": t.panicSiteFn.Name.Name, "line": num64(int64(line)), "boxed": boxed}
}

func (t *translator) panicPayloadView(id *parse.IdentExpr) string {
	if sym := t.cr.Refs[id]; sym != nil {
		if stmt, ok := sym.Decl.(*parse.TryStmt); ok && stmt.PanicVar.Name == sym.Name {
			return t.panicViews[stmt]
		}
	}
	return ""
}

// panicObservation identifies uses handled by the event view. Time, stack,
// and first-class PanicInfo need their own representation.
func (t *translator) panicObservation(x *parse.TryStmt) (observe, unsupported bool) {
	direct := make(map[*parse.IdentExpr]bool)
	walk := func(n parse.Node) {
		switch e := n.(type) {
		case *parse.ExistenceExpr:
			if id, ok := e.X.(*parse.IdentExpr); ok {
				direct[id] = true
				if sym := t.cr.Refs[id]; sym != nil && sym.Decl == x && sym.Name == x.PanicVar.Name {
					observe = true
				}
			}
		case *parse.MemberExpr:
			if id, ok := e.Object.(*parse.IdentExpr); ok && t.panicInfoBinder(id) == x &&
				(e.Member.Name == "source" || e.Member.Name == "line") {
				observe, direct[id] = true, true
			}
		case *parse.IdentExpr:
			if t.panicInfoBinder(e) == x && !direct[e] {
				unsupported = true
			}
		}
	}
	if x.Handler != nil {
		parse.Walk(x.Handler, walk)
	}
	if x.HandlerCase != nil {
		parse.Walk(x.HandlerCase, walk)
	}
	return observe, unsupported
}

// panicArm inserts the checked event view outside the regular payload binding.
// An ordinary typed payload view is still optional on its own: an invalid
// typed payload takes the same defined failure path it took before observation.
func (t *translator) panicArm(x *parse.TryStmt, filter T, payload string, payloadTy T, body []T) T {
	name := t.panicViews[x]
	if name == "" {
		return pair(filter, pair(payload, list(body)))
	}
	if payloadTy != nil {
		body = append([]T{sDecl(payload, payloadTy, eField(eVar(name), "payload"))}, body...)
	}
	option := t.binder("panic_event")
	branch := sCase(eVar(option), []T{patSome(name), patNone}, [][]T{body, {sRaise("foreignFault")}})
	return pair(ctor("observed", map[string]T{"arm": filter}), pair(option, list([]T{branch})))
}
