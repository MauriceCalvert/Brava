package check

import "bravac/parse"

// Sendable and message-type predicates (R-13-SEND-1, R-13-SEND-2,
// R-13-SEND-4, R-13-SEND-6; findings #1279, #1280).
//
// Both are closed, inductive allow-lists over the type graph: a kind not
// named here is not sendable and not a message type. Sendability governs
// task arguments and results; message-type membership governs a channel's
// element type. An unresolved type (TkBad, TkTypeParam) is accepted: the
// diagnostic belongs to the site where it resolves.

// sharedPrimitives are the library classes designed for sharing
// (R-13-SEND-1, last bullet): their changes go through the runtime's
// synchronised operations, or they are plain values.
var sharedPrimitives = map[string]bool{
	"CancelToken": true,
	"Instant":     true,
	"Generator":   true,
}

// netSockets are the library sockets that are task-movable (R-13-SEND-8,
// second bullet): Releasable handles of package Net.
var netSockets = map[string]bool{
	"TcpConnection": true,
	"TcpListener":   true,
	"UdpSocket":     true,
}

// taskMovableTI reports R-13-SEND-8: a Releasable type that may move into
// a started task. A single-holder channel end; a socket of Net; a
// Releasable class declared in Brava (not external) declaring at least one
// field, every field sendable or task-movable.
func (c *checker) taskMovableTI(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil {
		return false
	}
	if c.channelEnd(ti) != "" {
		// an instantiated end is a clone of its class (finding #438):
		// named by its generic base, before the Releasable test
		return !c.sharedEnd(ti)
	}
	if ti.Kind != TkClass || !c.relTI(ti) {
		return false
	}
	if seen[ti] {
		return true
	}
	seen[ti] = true
	sym := c.classSymbolVia(ti)
	if sym == nil {
		return false
	}
	cd := sym.Decl.(*parse.ClassDecl)
	if netSockets[cd.Name.Name] && sym.File != nil {
		for _, decl := range sym.File.Decls {
			if pkg, ok := decl.(*parse.PackageDecl); ok && len(pkg.Name) == 1 && pkg.Name[0].Name == "Net" {
				return true
			}
		}
	}
	if cd.External || ti.DeclaresNoField || len(ti.Fields) == 0 {
		return false
	}
	for _, f := range ti.Fields {
		if c.relTI(f.Type) {
			if !c.taskMovableTI(f.Type, seen) {
				return false
			}
			continue
		}
		if !c.sendableTI(f.Type, map[*TypeInfo]bool{}) {
			return false
		}
	}
	return true
}

func scalarKind(k TypeKind) bool {
	switch k {
	case TkUnit, TkBoolean, TkIntegral, TkCountable, TkReal, TkChar,
		TkByte, TkRange, TkEnum, TkDecimal:
		return true
	}
	return false
}

// sendableTI reports whether ti belongs to the sendable family of
// R-13-SEND-1. A Releasable is never sendable. The walk is coinductive on
// recursive declarations: a type already on the path adds no new failure.
func (c *checker) sendableTI(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return true
	}
	seen[ti] = true
	if c.relTI(ti) {
		return false
	}
	switch k := ti.Kind; {
	case k == TkBad || k == TkTypeParam || scalarKind(k) || k == TkFunc:
		return true
	case k == TkChannel:
		// A callback type is the gateway bridge's channel: a task may
		// hold it (the foreign side is the other end). It is no message.
		return ti.Callback != nil || c.messageTI(ti.Elem, map[*TypeInfo]bool{})
	case k == TkClass && c.concurrentEnd(ti) != "":
		// The ends of Concurrent are admitted with a message-type
		// element (SharedSender / SharedReceiver, R-13-SEND-1).
		return len(ti.Params) != 1 || c.messageTI(ti.Params[0], map[*TypeInfo]bool{})
	case k == TkRef:
		return c.sendableTI(ti.Elem, seen)
	case k == TkSequence || k == TkSet:
		return c.sendableTI(collArg(ti, ti.Elem, 0), seen)
	case k == TkCollection:
		return c.sendableTI(collArg(ti, ti.Key, 0), seen) &&
			c.sendableTI(collArg(ti, ti.Value, 1), seen)
	case k == TkGroup:
		for _, f := range ti.Fields {
			if !c.sendableTI(f.Type, seen) {
				return false
			}
		}
		return true
	case k == TkUnion:
		for _, uc := range ti.Cases {
			if uc.Member && !c.sendableTI(uc.Type, seen) {
				return false
			}
			for _, f := range uc.Fields {
				if !c.sendableTI(f.Type, seen) {
					return false
				}
			}
		}
		return true
	case k == TkClass:
		if sharedPrimitives[ti.ClassName] {
			return true
		}
		if cd := c.classDeclVia(ti); cd != nil && cd.External {
			return false
		}
		// A class with no declared field is an opaque handle whose
		// state lives in the runtime: not declared in Brava as data.
		if ti.DeclaresNoField || len(ti.Fields) == 0 {
			return false
		}
		for _, f := range ti.Fields {
			if !c.sendableTI(f.Type, seen) {
				return false
			}
		}
		return true
	}
	return false
}

// messageTI reports whether ti is a message type (R-13-SEND-6): bounded
// size from the type alone, acyclic, built from scalars, bounded
// collections, groups, unions, `@T` and the shared channel ends.
func (c *checker) messageTI(ti *TypeInfo, path map[*TypeInfo]bool) bool {
	if ti == nil {
		return true
	}
	if path[ti] {
		return false // recursive
	}
	path[ti] = true
	defer delete(path, ti)
	switch k := ti.Kind; {
	case k == TkBad || k == TkTypeParam || scalarKind(k):
		return true
	case k == TkChannel:
		return ti.Callback == nil && c.messageTI(ti.Elem, path)
	case k == TkClass && c.sharedEnd(ti):
		// An end is a reference to a channel: a type that carries an end
		// of a channel of itself (a reply end) stays bounded, so a cycle
		// through an end is not a recursion of the message (R-13-CLIFE-6
		// governs such cycles).
		return len(ti.Params) != 1 || path[ti.Params[0]] || c.messageTI(ti.Params[0], path)
	case k == TkRef:
		return c.messageTI(ti.Elem, path)
	case k == TkSequence || k == TkSet:
		return IsBounded(ti) && c.messageTI(collArg(ti, ti.Elem, 0), path)
	case k == TkCollection:
		return IsBounded(ti) && c.messageTI(collArg(ti, ti.Key, 0), path) &&
			c.messageTI(collArg(ti, ti.Value, 1), path)
	case k == TkGroup:
		for _, f := range ti.Fields {
			if !c.messageTI(f.Type, path) {
				return false
			}
		}
		return true
	case k == TkUnion:
		for _, uc := range ti.Cases {
			if uc.Member && !c.messageTI(uc.Type, path) {
				return false
			}
			for _, f := range uc.Fields {
				if !c.messageTI(f.Type, path) {
					return false
				}
			}
		}
		return true
	}
	return false // class, function value, primitives, gateway types
}

// checkChannelMessageType checks R-13-SEND-2 at a `channel()` destructure:
// the element type, read from a resolved end, is a message type. A
// Releasable element is reported by the ownership walk (R-13-TCS-6).
func (c *checker) checkChannelMessageType(call *parse.CallExpr, end *TypeInfo) {
	if end == nil || len(end.Params) != 1 || end.Params[0] == nil {
		return
	}
	elem := end.Params[0]
	if c.containsRelTI(elem, map[*TypeInfo]bool{}) || c.messageTI(elem, map[*TypeInfo]bool{}) {
		return
	}
	c.errorf(call.Span, "E_TYPE",
		"channel element type %s is not a message type: a message has a size bounded by its type alone (bounded collections and BoundedString only, no class, no recursion); move unbounded data as a task argument or result (R-13-SEND-2, R-13-SEND-6)",
		DisplayName(c.cr, elem))
}

// WireEncodableTI reports whether a value of ti can cross a remote link
// (R-13-SEND-7): the wire format is the type layout, so a type is
// wire-encodable iff it is a message type (R-13-SEND-6) and has a layout
// (R-16-LAYOUT-7): no class, Set, Map, function value, Releasable or
// channel end anywhere inside. The link gateway (#891) consults it for
// the element types of its ends.
func (c *checker) WireEncodableTI(ti *TypeInfo) bool {
	return c.messageTI(ti, map[*TypeInfo]bool{}) && LayoutMissing(ti) == ""
}

// WireEncodableReason is "" when ti is wire-encodable (WireEncodableTI) and
// otherwise the diagnostic text a link site reports (R-13-SEND-7, finding
// #1301): why a value of ti cannot cross a link, with the way out. A
// BoundedSet or BoundedMap is a message type, yet §16.11.5 derives no
// default layout for a set or a map, so it is wire-encodable only inside a
// type with an explicit layout (R-13-SEND-4).
func (c *checker) WireEncodableReason(ti *TypeInfo) string {
	if !c.messageTI(ti, map[*TypeInfo]bool{}) {
		return "is not a message type: a message has a size bounded by its type alone (R-13-SEND-6)"
	}
	what := LayoutMissing(ti)
	if what == "" {
		return ""
	}
	return "has no layout (" + what + " has no default layout, R-16-LAYOUT-7): declare an explicit `layout` for the type that holds it (R-13-SEND-4, R-13-SEND-7)"
}

// WireEncodingIssue checks a concrete type when a generic wire operation
// is specialized, after the ordinary source checker has run.
func WireEncodingIssue(cr *CheckResult, ti *TypeInfo) string {
	c := &checker{cr: cr}
	return c.WireEncodableReason(ti)
}
