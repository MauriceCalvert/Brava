package check

import (
	"strconv"

	"bravac/parse"
)

// R-13-SCOPE-6 (E_CHANNEL_SCOPE, finding #1319): the two ends of a Core
// channel are held only by tasks of one scope and by the task that owns
// that scope.
//
// The analysis is per function and by name, in source order, and bounded:
//
//   - a channel is the binding that makes both its ends (a destructuring
//     `with out: Sender(T), in: Receiver(T) = channel(...)` or the
//     plain form); its ends are named by the targets;
//   - a scope is the `with` binding of a TaskScope (a TaskScope
//     parameter is a scope of its own);
//   - a single-holder end given to a task, as an argument of `start` / `detach` or
//     as its `panic_to`, ties the channel to that task's scope: a second,
//     different scope for the same channel is E_CHANNEL_SCOPE;
//   - a single-holder end sent through a channel (`send(tx, end)`) is held by the
//     task that receives from it, so the sent channel and the carrier
//     channel must be tied to the same scope.
//
// A channel whose ends go to tasks through a helper function (the scope
// passed on as a parameter) is not followed: the rule is decided inside
// each function, and a helper that starts tasks is checked there against
// the scope it is given.
func (c *checker) checkChannelScope() {
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.FunctionDecl:
			c.channelScopeFunction(d)
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

type chanScopeState struct {
	endChannel map[string]int    // end name -> channel id
	scopeOf    map[string]string // scope name -> scope key
	scopes     map[int]string    // channel id -> the scope its ends are tied to
	nextChan   int
	nextScope  int
}

func (c *checker) channelScopeFunction(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil {
		return
	}
	st := &chanScopeState{
		endChannel: map[string]int{},
		scopeOf:    map[string]string{},
		scopes:     map[int]string{},
	}
	for _, p := range fd.Params {
		if p.Name.Name != "" {
			st.scopeOf[p.Name.Name] = "param:" + p.Name.Name
		}
	}
	type send struct {
		carrier, sent int
		span          parse.Span
	}
	var sends []send
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.WithStmt:
			for _, b := range x.Bindings {
				names := []parse.Ident{b.Name}
				if b.Pack != nil {
					names = b.Pack.Names
				}
				var ends []string
				for _, id := range names {
					if id.Name != "" {
						ends = append(ends, id.Name)
					}
				}
				if b.Pack != nil && c.isChannelMaker(b.Pack.RHS) {
					st.nextChan++
					for _, e := range ends {
						st.endChannel[e] = st.nextChan
					}
					continue
				}
				if b.Typ != nil && contractName(b.Typ) == "TaskScope" {
					st.nextScope++
					st.scopeOf[b.Name.Name] = "with:" + b.Name.Name + "#" + strconv.Itoa(st.nextScope)
				}
			}
		case *parse.DestructureStmt:
			if c.isChannelMaker(x.RHS) {
				st.nextChan++
				for _, id := range x.Names {
					if id.Name != "" {
						st.endChannel[id.Name] = st.nextChan
					}
				}
			}
		case *parse.CallExpr:
			name := calleeBareName(x)
			switch name {
			case "start", "detach":
				if len(x.Args) < 2 {
					return
				}
				sid, ok := x.Args[0].Value.(*parse.IdentExpr)
				if !ok {
					return
				}
				scope, ok := st.scopeOf[sid.Name.Name]
				if !ok {
					return
				}
				for i, a := range x.Args {
					if i < 2 {
						continue
					}
					id, ok := a.Value.(*parse.IdentExpr)
					if !ok {
						continue
					}
					ch, isEnd := st.endChannel[id.Name.Name]
					if !isEnd || !c.singleHolderEndIdent(id) {
						continue
					}
					if prev, tied := st.scopes[ch]; tied && prev != scope {
						c.errorf(id.Span, "E_CHANNEL_SCOPE",
							"the ends of a channel stay in one scope: %q goes to a task of scope %q, but the channel's other end is held in another scope (R-13-SCOPE-6)",
							id.Name.Name, sid.Name.Name)
						continue
					}
					st.scopes[ch] = scope
				}
			case "send":
				if len(x.Args) != 2 {
					return
				}
				cid, ok1 := x.Args[0].Value.(*parse.IdentExpr)
				eid, ok2 := x.Args[1].Value.(*parse.IdentExpr)
				if !ok1 || !ok2 {
					return
				}
				carrier, isC := st.endChannel[cid.Name.Name]
				sent, isE := st.endChannel[eid.Name.Name]
				if isC && isE && c.singleHolderEndIdent(eid) && carrier != sent {
					sends = append(sends, send{carrier, sent, eid.Span})
				}
			}
		}
	})
	for _, s := range sends {
		a, okA := st.scopes[s.carrier]
		b, okB := st.scopes[s.sent]
		if okA && okB && a != b {
			c.errorf(s.span, "E_CHANNEL_SCOPE",
				"the ends of a channel stay in one scope: this end is sent to a task of a different scope than the channel it belongs to is held in (R-13-SCOPE-6)")
		}
	}
}

// isChannelMaker reports a call of Channel's `channel`.
func (c *checker) isChannelMaker(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	return ok && calleeBareName(call) == "channel"
}

// singleHolderEndIdent reports a name of a Core (single-owner) channel end.
func (c *checker) singleHolderEndIdent(id *parse.IdentExpr) bool {
	ti := c.cr.TypeOf[id]
	return ti != nil && c.channelEnd(ti) != "" && !c.sharedEnd(ti)
}

// calleeBareName is the last name segment of a call's callee.
func calleeBareName(call *parse.CallExpr) string {
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		return f.Name.Name
	case *parse.MemberExpr:
		return f.Member.Name
	}
	return ""
}
