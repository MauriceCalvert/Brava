package check

import (
	"fmt"

	"bravac/parse"
)

// checkSelect types a `select` statement (§13.3, finding #438).
//
//   - R-13-SELECT-6 (E_TYPE): a receive branch's binding is a declaration
//     and carries the channel's element type.
//   - R-13-SELECT-5 (E_TYPE): `timeout()` takes a `Time.Duration`; at
//     most one timeout branch per select.
//   - A receive branch receives from a channel: `when v: T = receive(c)`.
func (c *checker) checkSelect(st *parse.SelectStmt) {
	// R-13-DET-5: select is a gateway operation; the unit must import
	// Concurrent.
	if pkg := c.scope.Lookup("Concurrent"); pkg == nil || pkg.Kind != SymPackage {
		c.errorf(st.Span, "E_TYPE",
			"select is a Concurrent operation (R-13-DET-5): add `use Concurrent`")
	}
	timeouts := 0
	for i := range st.Branches {
		br := &st.Branches[i]
		switch {
		case br.Timeout != nil:
			timeouts++
			if timeouts > 1 {
				c.errorf(br.TimeoutSpan, "E_TYPE",
					"a select has at most one timeout branch (R-13-SELECT-5)")
			}
			// A timeout waits on the clock: the unit says `use Clock`, so its
			// import list shows that its result depends on when it runs
			// (R-13-SELECT-5, R-17-TIME-1).
			if pkg := c.scope.Lookup("Clock"); pkg == nil || pkg.Kind != SymPackage {
				c.errorf(br.TimeoutSpan, "E_TYPE",
					"a timeout branch waits on the clock (R-13-SELECT-5, R-17-TIME-1): add `use Clock`")
			}
			ti := c.checkExpr(br.Timeout)
			if !c.isDurationType(ti) {
				c.errorf(parse.NodeSpan(br.Timeout), "E_TYPE",
					"timeout() takes a Time.Duration, built exactly with milliseconds(n), seconds(n) and the like; this argument has type %s (R-13-SELECT-5, R-13-DURATION-1)",
					DisplayName(c.cr, ti))
			}
		case br.Recv != nil:
			var declared *TypeInfo
			if s := c.cr.Scopes[br.Body]; s != nil {
				if sym := s.Lookup(br.Var.Name); sym != nil {
					declared = sym.Type
				}
			}
			if br.Typ == nil {
				c.errorf(br.Var.Span, "E_TYPE",
					"select branch binding %q is a declaration and carries the channel's element type: write `when %s: T = receive(c)` (R-13-SELECT-6, R-04-ANNOT-1)",
					br.Var.Name, br.Var.Name)
			}
			if call, ok := br.Recv.(*parse.CallExpr); ok && br.Channel != nil {
				end := c.checkExpr(br.Channel)
				if RemoteLinkType(c.cr, c.scope, end) == "RemoteReceiver" {
					// Keep the select syntax, but bind this call to the
					// overload that produces a Result from an armed end.
					pkg := c.scope.Lookup("Concurrent")
					if sym := pkg.Members.Lookup("take_ready_remote"); sym != nil {
						id := &parse.IdentExpr{Name: parse.Ident{Name: sym.Name, Span: parse.NodeSpan(call.Func)}}
						c.cr.Refs[id] = sym
						call.Func = id
					}
				}
			}
			c.checkInitExpecting(br.Recv, declared)
			if br.Channel == nil {
				c.errorf(parse.NodeSpan(br.Recv), "E_TYPE",
					"a select branch receives from a channel: `when %s: T = receive(c)` (§13.3)", br.Var.Name)
			} else if endpoint := c.cr.TypeOf[br.Channel]; !c.isReceiveEnd(endpoint) &&
				RemoteLinkType(c.cr, c.scope, endpoint) != "RemoteReceiver" {
				c.errorf(parse.NodeSpan(br.Channel), "E_TYPE",
					"select receives from a Receiver(T) or RemoteReceiver(T); this operand has type %s (§13.3)",
					c.channelTypeName(endpoint))
			} else if declared != nil {
				c.checkBinding(br.Recv, declared, fmt.Sprintf("select binding %q", br.Var.Name))
			}
		}
		c.checkBlock(br.Body)
	}
}

// isDurationType reports the Time package's Duration (§13.4,
// R-13-DURATION-1), the one duration type `timeout()` takes.
func (c *checker) isDurationType(ti *TypeInfo) bool {
	return c.isTimeType(ti, "Duration")
}

// isTimeType reports whether ti is the Time package's type `name`,
// seen through a `use Time` or from a unit inside Time itself. An
// imported type's display name is not its declared name, so the type is
// matched against the Time package's own symbol.
func (c *checker) isTimeType(ti *TypeInfo, name string) bool {
	if ti == nil || ti.Kind == TkBad {
		return false
	}
	if pkg := c.scope.Lookup("Time"); pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
		for _, s := range pkg.Members.Symbols[name] {
			if s != nil && s.Type == ti {
				return true
			}
		}
	}
	// A unit inside the Time package itself.
	if sym := c.cr.SymbolForType(ti); sym != nil && sym.Name == name && sym.Scope != nil {
		if pd, ok := sym.Scope.Owner.(*parse.PackageDecl); ok && declName(pd) == "Time" {
			return true
		}
	}
	return false
}

// checkChannelEnds checks a destructured `channel()` call (§13.1,
// R-13-CHAN-1): its two targets are the send end and the receive end of
// one element type, `out: Sender(T), in: Receiver(T) = channel()`.
func (c *checker) checkChannelEnds(st *parse.DestructureStmt) {
	call, ok := st.RHS.(*parse.CallExpr)
	if !ok || calleeName(call.Func) != "channel" {
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	if sym == nil {
		return
	}
	if fd, ok := sym.Decl.(*parse.FunctionDecl); !ok || !fd.IsExternal || fd.Body != nil {
		return
	}
	if len(st.Names) != 2 {
		c.errorf(st.Span, "E_TYPE",
			"channel() returns the send end and the receive end: destructure it into two targets, `out: Sender(T), in: Receiver(T) = channel()` (R-13-CHAN-1)")
		return
	}
	want := []string{"Sender", "Receiver"}
	var elems [2]string
	for i := 0; i < 2; i++ {
		end, elem, shown := "", "", ""
		if i < len(st.Types) && st.Types[i] != nil {
			// A declaring target: read the end from its type expression
			// (a discarded `_` target has no symbol).
			pt, ok := st.Types[i].(*parse.ParamType)
			if !ok {
				shown = renderTypeExpr(st.Types[i])
			} else {
				for _, n := range []string{"Sender", "Receiver", "SharedSender", "SharedReceiver"} {
					if namedTypeLeafIs(pt.Base, n) {
						end = EndBaseName(n)
					}
				}
				if len(pt.Args) == 1 {
					elem = renderTypeExpr(pt.Args[0])
				}
				shown = renderTypeExpr(st.Types[i])
			}
		} else if st.Names[i].Name != "_" {
			s := c.scope.Lookup(st.Names[i].Name)
			if s == nil || s.Type == nil || s.Type.Kind == TkBad {
				continue
			}
			end = c.channelEnd(s.Type)
			if len(s.Type.Params) == 1 {
				elem = DisplayName(c.cr, s.Type.Params[0])
			}
			shown = c.channelTypeName(s.Type)
		} else {
			continue
		}
		if end != want[i] {
			c.errorf(st.Names[i].Span, "E_TYPE",
				"target %q of channel() is the channel's %s end: its type is %s(T), not %s (R-13-CHAN-1)",
				st.Names[i].Name, map[string]string{"Sender": "send", "Receiver": "receive"}[want[i]], want[i], shown)
			return
		}
		elems[i] = elem
	}
	if elems[0] != "" && elems[1] != "" && elems[0] != elems[1] {
		c.errorf(st.Names[1].Span, "E_TYPE",
			"the two ends of a channel carry one element type: Sender(%s) and Receiver(%s) differ (R-13-CHAN-1)", elems[0], elems[1])
		return
	}
	// R-13-CLIFE-6: the element type is read from a resolved end,
	// the receive end first.
	for _, i := range []int{1, 0} {
		var end *TypeInfo
		if i < len(st.Types) && st.Types[i] != nil {
			end = c.cr.TypeOf[st.Types[i]]
		} else if st.Names[i].Name != "_" {
			if s := c.scope.Lookup(st.Names[i].Name); s != nil {
				end = s.Type
			}
		}
		if end != nil && end.Kind != TkBad && len(end.Params) == 1 {
			c.checkChannelMessageType(call, end)
			c.checkChannelSelfReceiver(call, end)
			return
		}
	}
}

// channelTypeName names a type for a channel diagnostic: a channel end
// as `Sender(T)` / `Receiver(T)`.
func (c *checker) channelTypeName(ti *TypeInfo) string {
	if end := c.channelEnd(ti); end != "" && len(ti.Params) == 1 {
		return end + "(" + DisplayName(c.cr, ti.Params[0]) + ")"
	}
	return DisplayName(c.cr, ti)
}

// checkChannelOpEnd checks the end a channel operation uses (§13.1,
// R-13-CHAN-2): send and try_send take the send end, Sender(T); receive
// and try_receive the receive end, Receiver(T). A callback is checked by
// its own rules (§16.4).
func (c *checker) checkChannelOpEnd(call *parse.CallExpr) {
	if len(call.Args) == 0 {
		return
	}
	// Concurrent owns the try operations for both end families.
	// Qualified blocking operations name their respective family.
	qual := ""
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			qual = id.Name.Name
		}
		if qual != "Concurrent" && qual != "Channel" {
			return
		}
	default:
		return
	}
	want := ""
	switch calleeName(call.Func) {
	case "send", "try_send":
		want = "Sender"
	case "receive", "try_receive":
		want = "Receiver"
	default:
		return
	}
	ti := c.cr.TypeOf[call.Args[0].Value]
	got := c.channelEnd(ti)
	if got != "" && got == want && ti != nil && ti.Kind == TkClass && c.concurrentEnd(ti) != "" {
		switch calleeName(call.Func) {
		case "try_send", "try_receive":
			return
		}
		if qual != "" {
			wantShared := qual == "Concurrent"
			if gotShared := c.sharedEnd(ti); gotShared != wantShared {
				fam, other := "a Core", "a shared"
				if wantShared {
					fam, other = other, fam
				}
				c.errorf(parse.NodeSpan(call.Args[0].Value), "E_TYPE",
					"%s takes %s end; this operand is %s end, %s (R-13-DET-5, R-13-DET-6)",
					calleeName(call.Func), fam, other, c.channelTypeName(ti))
			}
		}
		return
	}
	if got == "" || got == want {
		return
	}
	c.errorf(parse.NodeSpan(call.Args[0].Value), "E_TYPE",
		"%s uses a channel's %s end, a %s(T); this operand is a %s (R-13-CHAN-2)",
		calleeName(call.Func), map[string]string{"Sender": "send", "Receiver": "receive"}[want], want, c.channelTypeName(ti))
}
