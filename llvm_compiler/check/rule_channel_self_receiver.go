package check

import (
	"fmt"
	"strings"

	"bravac/parse"
)

// R-13-CLIFE-6 (E_CHANNEL_SELF_RECEIVER): no receive end in its own queue.
//
// For channel element types, T -> U when a value of T can hold a
// Receiver(U) as one of its own components: through group and class
// fields, union variants and members, `@`, and the elements, keys and
// values of List, Set and Map. The walk stops at a channel end: a
// Receiver(U) contributes the edge T -> U and nothing of U (U's values
// live in that channel's queue, not in the T value), and a Sender(V)
// contributes nothing. A `channel()` whose element type lies on a cycle
// of this relation is a compile error.
//
// Why Sender(V) adds no edge: once the last Receiver of a channel is
// dropped, its queue is emptied (R-13-CLIFE-7). A run-time cycle that no
// binding or task can reach goes through some channel's non-empty queue;
// that channel still has a Receiver, held (since nothing outside the
// cycle holds it) as a component of a value queued in another channel of
// the cycle, whose queue is non-empty, and so on. Following "whose queue
// holds my Receiver" through finitely many channels closes a cycle of
// this relation among their element types. So the relation is sound
// with Sender ends left out, and taking them in would reject leak-free
// programs (a request carrying its reply Sender).
//
// A generic function's channel() of an element that mentions a type
// parameter is checked per instance: the element is substituted at each
// call whose type arguments the checker infers, and the instance
// travels up through generic callers until it is concrete.

// selfRecvMaxSites bounds the instance elements one function collects
// (polymorphic recursion, `f(List(T))` inside `f(T)`, would grow
// without end).
const selfRecvMaxSites = 32

// checkChannelSelfReceiver checks the channel() of a destructure
// (R-13-CLIFE-6). end is the type of one of its targets (a Sender(T)
// or a Receiver(T)), from which the element type is read.
func (c *checker) checkChannelSelfReceiver(call *parse.CallExpr, end *TypeInfo) {
	if end == nil || len(end.Params) != 1 || end.Params[0] == nil || end.Params[0].Kind == TkBad {
		return
	}
	elem := end.Params[0]
	if mentionsTypeParamDeep(elem, 0) {
		if c.currentFn != nil {
			c.addChanSite(c.currentFn, elem)
		}
		return
	}
	if path := receiverCycle(c.cr, elem, c.concurrentEnd); path != nil {
		c.errorf(call.Span, "E_CHANNEL_SELF_RECEIVER",
			"channel of %s: %s, so the channel's queue could hold its own receive end and never be emptied (R-13-CLIFE-6)",
			DisplayName(c.cr, elem), describeReceiverCycle(c.cr, path))
	}
}

// collectTypeParamsDeep appends the type-parameter names t mentions.
func collectTypeParamsDeep(t *TypeInfo, depth int, out *[]string) {
	if t == nil || depth > 8 {
		return
	}
	if t.Kind == TkTypeParam {
		for _, n := range *out {
			if n == t.ParamName {
				return
			}
		}
		*out = append(*out, t.ParamName)
		return
	}
	for _, p := range t.Params {
		collectTypeParamsDeep(p, depth+1, out)
	}
	collectTypeParamsDeep(t.Elem, depth+1, out)
	collectTypeParamsDeep(t.Key, depth+1, out)
	collectTypeParamsDeep(t.Value, depth+1, out)
}

func (c *checker) addChanSite(fd *parse.FunctionDecl, elem *TypeInfo) bool {
	if c.chanSites == nil {
		c.chanSites = map[*parse.FunctionDecl][]*TypeInfo{}
	}
	k := chanTypeKey(elem, 0)
	for _, e := range c.chanSites[fd] {
		if chanTypeKey(e, 0) == k {
			return false
		}
	}
	if len(c.chanSites[fd]) >= selfRecvMaxSites {
		return false
	}
	c.chanSites[fd] = append(c.chanSites[fd], elem)
	return true
}

// concurrentEnd names the Concurrent package's channel end that t
// instantiates, "Sender" or "Receiver", else "". The end is matched
// against the package's own declarations, not by name: a user class
// called Receiver is an ordinary value (finding #731).
func (c *checker) concurrentEnd(t *TypeInfo) string {
	if t == nil || t.Kind != TkClass || len(t.Params) != 1 {
		return ""
	}
	base := c.cr.GenericBase(t)
	if base == nil {
		return ""
	}
	if c.concurrentBases == nil {
		c.concurrentBases = map[*TypeInfo]string{}
		c.sharedEndBases = map[*TypeInfo]bool{}
		for _, pk := range []struct {
			pkg   string
			names []string
		}{
			{"Channel", []string{"Sender", "Receiver"}},
			{"Concurrent", []string{"SharedSender", "SharedReceiver"}},
		} {
			pkg := c.scope.Lookup(pk.pkg)
			if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
				continue
			}
			for _, n := range pk.names {
				for _, s := range pkg.Members.Symbols[n] {
					if s != nil && s.Kind == SymType && s.Type != nil {
						c.concurrentBases[s.Type] = EndBaseName(n)
						c.sharedEndBases[s.Type] = IsSharedEndName(n)
					}
				}
			}
		}
	}
	return c.concurrentBases[base]
}

// sharedEnd reports a shared end type of the Concurrent gateway,
// SharedSender(T) / SharedReceiver(T) (R-13-DET-6), as opposed to a Core
// end of the Channel package.
func (c *checker) sharedEnd(t *TypeInfo) bool {
	if c.concurrentEnd(t) == "" {
		return false
	}
	return c.sharedEndBases[c.cr.GenericBase(t)]
}

// receiverEdges appends to out the element type U of every Receiver(U)
// a value of t can hold as a component (the relation of R-13-CLIFE-6).
func receiverEdges(cr *CheckResult, t *TypeInfo, endOf func(*TypeInfo) string, seen map[string]bool, out *[]*TypeInfo) {
	if t == nil {
		return
	}
	k := chanTypeKey(t, 0)
	if seen[k] {
		return
	}
	seen[k] = true
	switch endOf(t) {
	case "Receiver":
		*out = append(*out, t.Params[0])
		return
	case "Sender":
		return
	}
	switch t.Kind {
	case TkGroup, TkClass:
		for _, f := range t.Fields {
			receiverEdges(cr, InstanceFieldType(cr, t, f.Type), endOf, seen, out)
		}
	case TkUnion:
		for _, uc := range t.Cases {
			for _, f := range uc.Fields {
				receiverEdges(cr, InstanceFieldType(cr, t, f.Type), endOf, seen, out)
			}
			if uc.Member {
				receiverEdges(cr, InstanceFieldType(cr, t, uc.Type), endOf, seen, out)
			}
		}
	case TkRef:
		receiverEdges(cr, t.Elem, endOf, seen, out)
	case TkSequence, TkSet:
		receiverEdges(cr, seqElementType(t), endOf, seen, out)
	case TkCollection:
		kt, vt := mapKeyValue(t)
		receiverEdges(cr, kt, endOf, seen, out)
		receiverEdges(cr, vt, endOf, seen, out)
	}
}

// receiverCycle returns a cycle of the R-13-CLIFE-6 relation through
// elem, as the types elem, U1, ..., Un with Un -> elem, or nil when elem
// lies on no cycle.
func receiverCycle(cr *CheckResult, elem *TypeInfo, endOf func(*TypeInfo) string) []*TypeInfo {
	start := chanTypeKey(elem, 0)
	parent := map[string]*TypeInfo{}
	types := map[string]*TypeInfo{start: elem}
	queue := []*TypeInfo{elem}
	visited := map[string]bool{start: true}
	for len(queue) > 0 {
		t := queue[0]
		queue = queue[1:]
		tk := chanTypeKey(t, 0)
		var next []*TypeInfo
		receiverEdges(cr, t, endOf, map[string]bool{}, &next)
		for _, u := range next {
			uk := chanTypeKey(u, 0)
			if uk == start {
				var path []*TypeInfo
				for k := tk; k != start; k = chanTypeKey(parent[k], 0) {
					path = append([]*TypeInfo{types[k]}, path...)
				}
				return append([]*TypeInfo{elem}, path...)
			}
			if visited[uk] {
				continue
			}
			visited[uk] = true
			parent[uk] = t
			types[uk] = u
			queue = append(queue, u)
		}
	}
	return nil
}

// describeReceiverCycle renders a cycle for the diagnostic: "a Msg
// value can hold a Receiver(Msg)", or a chain through several types.
func describeReceiverCycle(cr *CheckResult, path []*TypeInfo) string {
	var parts []string
	for i, t := range path {
		u := path[(i+1)%len(path)]
		parts = append(parts, fmt.Sprintf("a %s value can hold a Receiver(%s)", DisplayName(cr, t), DisplayName(cr, u)))
	}
	return strings.Join(parts, ", ")
}

// chanTypeKey identifies a type structurally where the checker may hold
// several TypeInfo copies of it (an optional, a collection, a generic
// instance) and by identity otherwise (a declared type).
func chanTypeKey(t *TypeInfo, depth int) string {
	if t == nil {
		return "nil"
	}
	if depth > 12 {
		return fmt.Sprintf("%p", t)
	}
	switch t.Kind {
	case TkRef:
		return "@" + chanTypeKey(t.Elem, depth+1)
	case TkSequence:
		return fmt.Sprintf("List%d(%s)", t.BoundedCap, chanTypeKey(seqElementType(t), depth+1))
	case TkSet:
		return fmt.Sprintf("Set%d(%s)", t.BoundedCap, chanTypeKey(seqElementType(t), depth+1))
	case TkCollection:
		k, v := mapKeyValue(t)
		return fmt.Sprintf("Map%d(%s,%s)", t.BoundedCap, chanTypeKey(k, depth+1), chanTypeKey(v, depth+1))
	case TkTypeParam:
		return "'" + t.ParamName
	}
	if t.InstanceOf != nil && len(t.Params) > 0 {
		var b strings.Builder
		fmt.Fprintf(&b, "%p(", t.InstanceOf)
		for _, p := range t.Params {
			b.WriteString(chanTypeKey(p, depth+1))
			b.WriteByte(',')
		}
		b.WriteByte(')')
		return b.String()
	}
	return fmt.Sprintf("%p", t)
}

// checkGenericChannelInstances carries each generic channel() element
// (recorded by checkChannelSelfReceiver) to the calls of its function,
// substitutes the call's type arguments, and checks every concrete
// instance (R-13-CLIFE-6). An instance that still mentions the caller's
// type parameters becomes a site of the caller.
func (c *checker) checkGenericChannelInstances() {
	if len(c.chanSites) == 0 {
		return
	}
	type callEdge struct {
		caller  *parse.FunctionDecl
		call    *parse.CallExpr
		callee  *parse.FunctionDecl
		sym     *Symbol
		targets []*TypeInfo
	}
	var edges []callEdge
	var visitFn func(fd *parse.FunctionDecl)
	visitFn = func(fd *parse.FunctionDecl) {
		if fd == nil {
			return
		}
		for _, l := range fd.Locals {
			if nf, ok := l.(*parse.FunctionDecl); ok {
				visitFn(nf)
			}
		}
		if fd.Body == nil {
			return
		}
		targets := map[*parse.CallExpr][]*TypeInfo{}
		w := astWalker{
			stmtPred: func(s parse.Stmt) bool {
				if st, ok := s.(*parse.DestructureStmt); ok {
					if call, ok := st.RHS.(*parse.CallExpr); ok {
						var ts []*TypeInfo
						for i := range st.Names {
							var t *TypeInfo
							if i < len(st.Types) && st.Types[i] != nil {
								t = c.cr.TypeOf[st.Types[i]]
							}
							ts = append(ts, t)
						}
						targets[call] = ts
					}
				}
				return false
			},
			exprPred: func(e parse.Expr) bool {
				call, ok := e.(*parse.CallExpr)
				if !ok {
					return false
				}
				sym := c.cr.Overload[call]
				if sym == nil {
					if id, ok := call.Func.(*parse.IdentExpr); ok {
						sym = c.cr.Refs[id]
					}
				}
				if sym == nil {
					return false
				}
				if callee, ok := sym.Decl.(*parse.FunctionDecl); ok {
					edges = append(edges, callEdge{caller: fd, call: call, callee: callee, sym: sym})
				}
				return false
			},
		}
		w.walkBlock(fd.Body)
		for i := range edges {
			if edges[i].caller == fd && edges[i].targets == nil {
				edges[i].targets = targets[edges[i].call]
			}
		}
	}
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.GatewayDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.FunctionDecl:
			visitFn(d)
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
	reported := map[string]bool{}
	for round := 0; round < 16; round++ {
		changed := false
		for _, e := range edges {
			sites := c.chanSites[e.callee]
			if len(sites) == 0 || e.sym.Type == nil || e.sym.Type.Kind != TkFunc {
				continue
			}
			subst := map[string]*TypeInfo{}
			for i, pt := range callParamTypes(e.call, e.sym) {
				if pt != nil && i < len(e.call.Args) {
					unifyTypeParamsAny(collectionViewKV(pt), c.cr.TypeOf[e.call.Args[i].Value], subst)
				}
			}
			for i, rt := range e.sym.Type.Returns {
				if i < len(e.targets) && e.targets[i] != nil {
					unifyTypeParamsAny(rt, e.targets[i], subst)
				}
			}
			for _, site := range sites {
				// Every type parameter of the site must be bound by
				// this call, or the instance is not known here.
				var need []string
				collectTypeParamsDeep(site, 0, &need)
				bound := len(need) > 0
				for _, n := range need {
					if subst[n] == nil {
						bound = false
					}
				}
				if !bound {
					continue
				}
				inst := c.substituteInstance(site, subst)
				if inst == nil {
					continue
				}
				if mentionsTypeParamDeep(inst, 0) {
					if e.caller != e.callee && c.addChanSite(e.caller, inst) {
						changed = true
					}
					continue
				}
				key := fmt.Sprintf("%p|%s", e.call, chanTypeKey(inst, 0))
				if reported[key] {
					continue
				}
				reported[key] = true
				if path := receiverCycle(c.cr, inst, c.concurrentEnd); path != nil {
					c.errorf(e.call.Span, "E_CHANNEL_SELF_RECEIVER",
						"this call of %s creates a channel of %s: %s, so the channel's queue could hold its own receive end and never be emptied (R-13-CLIFE-6)",
						e.callee.Name.Name, DisplayName(c.cr, inst), describeReceiverCycle(c.cr, path))
				}
			}
		}
		if !changed {
			break
		}
	}
}
