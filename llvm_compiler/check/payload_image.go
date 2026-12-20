package check

import "bravac/parse"

// ImageWritable reports whether the image of a panic payload of type ti is
// written straight into the task's reserved block, with nothing allocated
// (R-15-SINK-20, R-14-NOALLOC-7): a scalar (integer, boolean, real,
// delta or digits value), a CodePoint, a String, an enumeration, or a
// non-generic group in its derived form whose every field is itself so
// written. A type with a declared `to_string` (every Formattable class,
// and a group that declares one) runs its author's code, which builds a
// String; so does the derived form of a group that holds a collection or a
// reference. declared reports whether a class or group type declares its
// own `to_string`; the checker and the lowerer each answer it from their
// own tables, and both decide by this one function.
func ImageWritable(ti *TypeInfo, declared func(*TypeInfo) bool) bool {
	return imageWritable(ti, declared, map[*TypeInfo]bool{})
}

func imageWritable(ti *TypeInfo, declared func(*TypeInfo) bool, open map[*TypeInfo]bool) bool {
	if ti == nil || open[ti] {
		return false
	}
	if IsText(ti) {
		return true // a String (List(CodePoint)) writes its code points
	}
	if IsCodePointList(ti) {
		return false
	}
	switch ti.Kind {
	case TkBoolean, TkIntegral, TkCountable, TkReal, TkChar, TkByte, TkRange, TkDecimal:
		return true
	case TkEnum:
		return len(ti.EnumNames) > 0
	case TkGroup:
		if len(ti.Params) > 0 || declared(ti) {
			return false
		}
		open[ti] = true
		defer delete(open, ti)
		for _, f := range ti.Fields {
			if f.Type == nil || f.Type.Kind == TkTypeParam || !imageWritable(f.Type, declared, open) {
				return false
			}
		}
		return true
	}
	return false
}

// declaredToString returns the `to_string(x: T) return String` declared for
// the class or group type ti, in this unit or in a package it uses, or nil.
func (c *checker) declaredToString(ti *TypeInfo) *parse.FunctionDecl {
	if ti == nil || (ti.Kind != TkClass && ti.Kind != TkGroup) {
		return nil
	}
	match := func(sym *Symbol) *parse.FunctionDecl {
		if sym == nil || sym.Kind != SymFunction || sym.Name != "to_string" || sym.Type == nil ||
			sym.Type.Kind != TkFunc || len(sym.Type.Params) != 1 || sym.Type.Params[0] != ti {
			return nil
		}
		fd, _ := sym.Decl.(*parse.FunctionDecl)
		return fd
	}
	for _, sym := range c.cr.Symbols {
		if fd := match(sym); fd != nil {
			return fd
		}
	}
	seen := map[*Scope]bool{}
	var inScope func(s *Scope) *parse.FunctionDecl
	inScope = func(s *Scope) *parse.FunctionDecl {
		for ; s != nil && !seen[s]; s = s.Parent {
			seen[s] = true
			for _, sym := range s.Symbols["to_string"] {
				if fd := match(sym); fd != nil {
					return fd
				}
			}
			for _, imp := range s.Imports {
				if fd := inScope(imp); fd != nil {
					return fd
				}
			}
		}
		return nil
	}
	return inScope(c.scope)
}

// payloadImageSite is the steady-state allocation site of a `panic` whose
// payload image is built through allocating code (R-14-NOALLOC-7): an edge
// to the payload type's own `to_string`, whose body the steady-state walk
// then judges, or, for a derived form that formats an allocating field, the
// operation itself. ok is false when the image allocates nothing.
func (c *checker) payloadImageSite(st *parse.PanicStmt) (allocSite, bool) {
	if st == nil || st.Value == nil {
		return allocSite{}, false
	}
	ti := PanicPayloadType(c.cr, st.Value)
	if ti == nil || ti.Kind == TkBad {
		return allocSite{}, false
	}
	declared := func(t *TypeInfo) bool { return t.Kind == TkClass || c.declaredToString(t) != nil }
	if ImageWritable(ti, declared) {
		return allocSite{}, false
	}
	if fd := c.declaredToString(ti); fd != nil {
		return allocSite{target: fd}, true
	}
	return allocSite{op: "the image of the panic payload " + DisplayName(c.cr, ti) +
		" (its derived form formats a field that allocates; derive the form from scalar, String and group fields)"}, true
}
