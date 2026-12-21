package check

import (
	"fmt"
	"sync"

	"bravac/parse"
)

// rule_releasable.go — §15.4.1 ownership of Releasable values (finding
// #428) and the class-release member check of §15.4.2 (finding #485).
//
// A Releasable value has exactly one owner and is released exactly once.
// The rule pass walks each top-level function body (nested functions
// inside it as well) in statement order, carrying the set of owners and
// whether each has been moved:
//
//   - R-15-WITH-23 (E_TYPE): a `with` binding carries a type annotation.
//   - R-15-WITH-16 (E_IMMUTABLE): a `with` binding is never rebound.
//   - R-15-WITH-3 / R-15-WITH-11 / R-15-REG-3 (E_RELEASABLE_LEAK): only a
//     `with` binding, a field of a Releasable class, an element of a
//     Releasable collection or a value in transit owns a Releasable; a
//     plain or `mutable` local cannot, and a Releasable produced by a call
//     must go straight to its owner (a `with` initialiser, a `return`, or
//     the constructor of a Releasable class / collection). A constructor
//     takes at most one argument that acquires a Releasable.
//   - R-15-WITH-17 (E_RELEASABLE_LEAK): a borrowed Releasable parameter
//     is not stored, returned, moved or panicked with.
//   - R-15-WITH-4 / R-15-WITH-18 (E_RELEASABLE_MOVED): an owner is moved
//     once — into a Releasable constructor or collection, by `return`, or
//     by `release(x)`; any later use is an error. Inside a class's
//     `release`, each Releasable field is released exactly once.
//   - R-15-WITH-8 (E_RELEASABLE_LEAK, finding #485): a class's `release`
//     releases every Releasable field on every path that completes.
//   - R-15-WITH-21 (E_RELEASABLE_BRANCH): where control paths merge an
//     owner is moved on all of them or on none.
//   - R-11-NEST-8 (E_RELEASABLE_MOVED): a nested function only borrows a
//     captured owner; it may not move it, and once the enclosing
//     function moves the owner the nested function may not be used.
//   - R-15-PANIC-5 (E_RELEASABLE_LEAK): a panic payload holds no
//     Releasable; R-15-PANIC-6 (E_CONTRACT_MISSING): it is Formattable.
//   - R-11-YIELD-13 (E_RELEASABLE_LEAK): the iterator of a yield function
//     suspended inside a `with` is Releasable, so copying it into a plain
//     local is rejected.
//   - R-13-SEND-2 / R-13-TCS-6 / R-13-START-3 (E_TYPE): a Releasable is
//     not sendable — not a channel element, not a task argument.
//   - R-15-SINK-19 (E_TYPE): a nested function is not registered as a
//     panic sink.
//
// Paths that leave the function (`return`, `panic`) do not merge with
// the fall-through path, so moving an owner on a returning branch only is
// legal: each exit statically knows what its `with` still owns.

// relKind classifies an owner the walk tracks.
type relKind int

const (
	relWith     relKind = iota // a `with` binding: owns, may move once
	relBorrow                  // an ordinary Releasable parameter: borrowed
	relCaptured                // an outer owner seen from a nested function
)

type relOwner struct {
	kind relKind
	name string
}

// relKey names one tracked slot: an owner binding, or (field != "") one
// Releasable field of a class's `release` subject.
type relKey struct {
	sym   *Symbol
	field string
}

// relState maps each moved slot to true. A slot absent from the map is
// still owned.
type relState map[relKey]bool

func (s relState) copy() relState {
	out := make(relState, len(s))
	for k, v := range s {
		out[k] = v
	}
	return out
}

// relPath is the state on one control path; reach=false means control
// cannot arrive (the path returned, panicked, exited or continued).
type relPath struct {
	st    relState
	reach bool
}

type relLoop struct {
	entry relState
	exits []relState
	nexts []relState
}

type relWalker struct {
	c      *checker
	owners map[*Symbol]*relOwner
	// subject is the parameter of a class's `release`; subjFields its
	// Releasable fields (R-15-WITH-8 / R-15-WITH-18).
	subject    *Symbol
	subjFields []string
	subjFn     *parse.FunctionDecl
	// nestedCaps maps a nested function to the outer owners its body
	// reads (R-11-NEST-8).
	nestedCaps map[*parse.FunctionDecl][]*Symbol
	// captured collects, while walking a nested body, the outer owners
	// it references.
	captured map[*Symbol]bool
	loops    []*relLoop
	reported map[string]bool
	// rebind is the symbol a `name = …` statement being walked rebinds:
	// `m = merge(m, o, …)` keeps m (the result replaces it), while any
	// other first argument of a Releasable merge moves in (R-15-WITH-29).
	rebind *Symbol
	// withSyms holds the `with` bindings in scope (R-15-WITH-16).
	withSyms map[*Symbol]bool
	// nestedDecls holds the nested functions seen (R-15-SINK-19).
	nestedDecls map[*parse.FunctionDecl]bool
	// params canonicalises parameter symbols by declaration and name.
	params map[relParam]*Symbol
	// scope resolves written type names in the function being walked.
	scope *Scope
	// owningReturn marks a function being walked that returns an owning
	// Result (R-15-WITH-26): its `return Ok(h)` moves h out.
	owningReturn bool
}

type relParam struct {
	fd   *parse.FunctionDecl
	name string
}

// ref resolves an identifier. A parameter may be bound by more than one
// Symbol (a class method's scope is built more than once), so parameters
// are matched by their function and name.
func (w *relWalker) ref(id *parse.IdentExpr) *Symbol {
	sym := w.c.cr.Refs[id]
	if sym != nil && sym.Kind == SymParameter {
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
			if canon := w.params[relParam{fd, sym.Name}]; canon != nil {
				return canon
			}
		}
	}
	return sym
}

func (c *checker) ruleReleasableOwnership(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil || c.inRuntimeUnit() {
		return
	}
	if c.isStdlib {
		// A fallible factory or composite release needs move metadata
		// even in the standard library.
		scope := c.cr.Scopes[fd]
		if scope == nil {
			scope = c.scope
		}
		ownsResult := false
		if len(fd.Returns) == 1 {
			ownsResult, _ = c.writtenOwning(scope, fd.Returns[0])
		}
		fields, _ := c.classReleaseFields(fd)
		if !ownsResult && len(fields) == 0 {
			return
		}
	}
	w := &relWalker{
		c:           c,
		owners:      map[*Symbol]*relOwner{},
		nestedCaps:  map[*parse.FunctionDecl][]*Symbol{},
		reported:    map[string]bool{},
		withSyms:    map[*Symbol]bool{},
		nestedDecls: map[*parse.FunctionDecl]bool{},
		params:      map[relParam]*Symbol{},
	}
	w.walkFunction(fd)
}

func (w *relWalker) errorf(span parse.Span, code, format string, args ...any) {
	key := fmt.Sprintf("%d:%d:%s", span.Start, span.End, code)
	if w.reported[key] {
		return
	}
	w.reported[key] = true
	w.c.errorf(span, code, format, args...)
}

// walkFunction checks one function body. Its Releasable parameters are
// borrowed; a class's `release` subject has its fields tracked instead.
func (w *relWalker) walkFunction(fd *parse.FunctionDecl) {
	fnScope := w.c.cr.Scopes[fd]
	paramSym := func(name string) *Symbol {
		if fnScope == nil {
			return nil
		}
		if syms := fnScope.Symbols[name]; len(syms) > 0 {
			w.params[relParam{fd, name}] = syms[0]
			return syms[0]
		}
		return nil
	}
	savedScope, savedOwning := w.scope, w.owningReturn
	w.scope = fnScope
	if w.scope == nil {
		w.scope = w.c.scope
	}
	w.owningReturn = false
	if len(fd.Returns) == 1 {
		w.owningReturn, _ = w.c.writtenOwning(w.scope, fd.Returns[0])
	}
	defer func() { w.scope, w.owningReturn = savedScope, savedOwning }()
	savedSubj, savedFields, savedFn := w.subject, w.subjFields, w.subjFn
	if fields, ok := w.c.classReleaseFields(fd); ok {
		w.subject = paramSym(fd.Params[0].Name.Name)
		w.subjFields = fields
		w.subjFn = fd
	} else {
		w.subject, w.subjFields, w.subjFn = nil, nil, nil
	}
	for i, p := range fd.Params {
		sym := paramSym(p.Name.Name)
		if sym == nil || p.Mutable {
			continue
		}
		if w.subjFn == fd && i == 0 {
			continue
		}
		if w.c.relTypeIn(w.scope, p.Typ) || w.c.relTI(sym.Type) {
			if fd.Ctor != nil {
				// §7.4 / R-15-WITH-22: a constructor's argument is moved
				// in by the call (it is in transit), so the body owns it
				// and may move it into a field.
				w.owners[sym] = &relOwner{kind: relWith, name: p.Name.Name}
				continue
			}
			w.owners[sym] = &relOwner{kind: relBorrow, name: p.Name.Name}
		}
	}
	for _, l := range fd.Locals {
		if s, ok := l.(parse.Stmt); ok {
			w.localDecl(s, relState{})
		}
	}
	end := w.block(fd.Body, relPath{st: relState{}, reach: true})
	if end.reach && w.subjFn == fd {
		w.checkFieldsReleased(end.st, fd.Name.Span)
	}
	w.subject, w.subjFields, w.subjFn = savedSubj, savedFields, savedFn
}

// checkFieldsReleased reports each Releasable field of the release
// subject still owned at an exit of the class's `release` (R-15-WITH-8).
func (w *relWalker) checkFieldsReleased(st relState, span parse.Span) {
	if w.subject == nil {
		return
	}
	for _, f := range w.subjFields {
		if !st[relKey{w.subject, f}] {
			w.errorf(span, "E_RELEASABLE_LEAK",
				"the release of %s does not release its Releasable member %q on every path (R-15-WITH-8)",
				simpleTypeName(w.subjFn.Params[0].Typ), f)
		}
	}
}

// classReleaseFields reports whether fd is the `release` of a Releasable
// class (one parameter of that class's type, declared in the class) and
// returns the class's Releasable fields.
func (c *checker) classReleaseFields(fd *parse.FunctionDecl) ([]string, bool) {
	if fd.Name.Name != "release" || len(fd.Params) != 1 {
		return nil, false
	}
	cd := c.enclosingClass(fd)

	if cd == nil || simpleTypeName(fd.Params[0].Typ) != cd.Name.Name {
		return nil, false
	}
	releasable := false
	for _, ie := range cd.Impls {
		if simpleTypeName(ie) == "Releasable" {
			releasable = true
		}
	}
	if !releasable {
		return nil, false
	}
	var fields []string
	for _, m := range cd.Private {
		if f, ok := m.(*parse.TypedVarDecl); ok && c.relTypeIn(c.cr.Scopes[cd], f.Typ) {
			fields = append(fields, f.Name.Name)
		}
	}
	return fields, true
}

// enclosingClass returns the class declaring fd as a member, searching
// the file's top-level and package-level classes.
func (c *checker) enclosingClass(fd *parse.FunctionDecl) *parse.ClassDecl {
	var find func(decls []parse.Node) *parse.ClassDecl
	find = func(decls []parse.Node) *parse.ClassDecl {
		for _, d := range decls {
			switch x := d.(type) {
			case *parse.ClassDecl:
				for _, m := range append(append([]parse.Node{}, x.Public...), x.Private...) {
					if m == fd {
						return x
					}
				}
			case *parse.PackageDecl:
				if cd := find(x.Decls); cd != nil {
					return cd
				}
			}
		}
		return nil
	}
	if c.file == nil {
		return nil
	}
	return find(c.file.Decls)
}

// ---------------------------------------------------------------------
// Types.

// relTI reports whether ti is Releasable: a class declared `is
// Releasable`, or a List / Set / Map whose element (value) is
// (R-15-WITH-10).
func (c *checker) relTI(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case TkClass:
		cd := c.classDeclVia(ti)
		if cd == nil {
			// An instantiation (including a Sender(T) carried in an
			// imported Result) has no declaration of its own.
			cd = c.classDeclVia(c.cr.GenericBase(ti))
		}
		if cd != nil {
			for _, ie := range cd.Impls {
				if simpleTypeName(ie) == "Releasable" {
					return true
				}
			}
			return false
		}
		// No declaration here: read the contracts the TypeInfo carries.
		if contractsReleasable(ti) {
			return true
		}
		// Panic.SinkHandle is a universe class with no declaration in
		// the checked program (universe.go); it is Releasable
		// (R-15-REG-3).
		if c.scope != nil {
			if sym := c.scope.Lookup("SinkHandle"); sym != nil && sym.Type == ti {
				return true
			}
		}
		return false
	case TkSequence, TkSet:
		return c.relTI(collArg(ti, ti.Elem, 0))
	case TkCollection:
		return c.relTI(collArg(ti, ti.Value, 1))
	}
	return false
}

// collArg returns a collection type's element (value) type: the field
// when set, else the instantiation's type argument i (instantiate records
// `List(T)`'s T in Params).
func collArg(ti, field *TypeInfo, i int) *TypeInfo {
	if field != nil {
		return field
	}
	if i < len(ti.Params) {
		return ti.Params[i]
	}
	return nil
}

// classSymbols memoises classSymbolVia's hits: a class TypeInfo is produced
// by exactly one declaration.
var classSymbols sync.Map // *TypeInfo -> *Symbol

func (c *checker) classDeclVia(ti *TypeInfo) *parse.ClassDecl {
	if sym := c.classSymbolVia(ti); sym != nil {
		return sym.Decl.(*parse.ClassDecl)
	}
	return nil
}

// classSymbolVia returns the class symbol that declared ti. A class of
// this program is found through cr.Symbols; a class of a loaded package
// (Task.TaskScope, Net.TcpConnection) through the scope chain, its
// imports and the members of the packages it can see.
func (c *checker) classSymbolVia(ti *TypeInfo) *Symbol {
	if ti == nil || ti.Kind != TkClass {
		return nil
	}
	if v, ok := classSymbols.Load(ti); ok {
		// (a generic instance overwrites a type-parameter node in place:
		// the pointer's earlier class is not this one's)
		if sym := v.(*Symbol); sym.Type != nil && sym.Type.ClassName == ti.ClassName {
			return sym
		}
	}
	decl := classSymbolForType(c.cr, ti)
	if decl == nil {
		seen := map[*Scope]bool{}
		var search func(s *Scope, depth int) *Symbol
		search = func(s *Scope, depth int) *Symbol {
			if s == nil || seen[s] {
				return nil
			}
			seen[s] = true
			for _, syms := range s.Symbols {
				for _, sym := range syms {
					if sym == nil {
						continue
					}
					if sym.Type == ti {
						if d, ok := sym.Decl.(*parse.ClassDecl); ok && d != nil {
							return sym
						}
					}
					if sym.Kind == SymPackage && depth < 2 {
						if d := search(sym.Members, depth+1); d != nil {
							return d
						}
					}
				}
			}
			for _, imp := range s.Imports {
				if d := search(imp, depth+1); d != nil {
					return d
				}
			}
			return nil
		}
		for cur := c.scope; cur != nil && decl == nil; cur = cur.Parent {
			decl = search(cur, 0)
		}
	}
	if decl != nil {
		classSymbols.Store(ti, decl)
	}
	return decl
}

// containsRelTI reports whether ti is Releasable or contains a
// Releasable component, transitively (R-13-SEND-1, R-15-PANIC-5,
// R-12-CONST-9). `@T` contains T.
func (c *checker) containsRelTI(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	seen[ti] = true
	if c.relTI(ti) {
		return true
	}
	switch ti.Kind {
	case TkClass, TkGroup:
		for _, f := range ti.Fields {
			if c.containsRelTI(f.Type, seen) {
				return true
			}
		}
	case TkUnion:
		for _, uc := range ti.Cases {
			for _, f := range uc.Fields {
				if c.containsRelTI(f.Type, seen) {
					return true
				}
			}
		}
	case TkRef, TkSequence, TkSet, TkChannel:
		return c.containsRelTI(ti.Elem, seen)
	case TkCollection:
		return c.containsRelTI(ti.Key, seen) || c.containsRelTI(ti.Value, seen)
	}
	return false
}

// typeSymIn resolves a written type name in scope s, preferring a type
// symbol at each level: inside a class body the class's name also names
// its constructor, which Scope.Lookup would return first.
func typeSymIn(s *Scope, x *parse.NamedType) *TypeInfo {
	if s == nil || x == nil || len(x.Name) == 0 {
		return nil
	}
	pick := func(syms []*Symbol, public bool) *Symbol {
		for _, sym := range syms {
			if sym == nil || (public && sym.Visibility != Public) {
				continue
			}
			if sym.Kind == SymType || sym.Kind == SymPackage {
				return sym
			}
		}
		return nil
	}
	var sym *Symbol
	for cur := s; cur != nil && sym == nil; cur = cur.Parent {
		sym = pick(cur.Symbols[x.Name[0].Name], false)
		for _, imp := range cur.Imports {
			if sym != nil {
				break
			}
			sym = pick(imp.Symbols[x.Name[0].Name], true)
		}
	}
	for i := 1; sym != nil && i < len(x.Name); i++ {
		if sym.Members == nil {
			return nil
		}
		sym = pick(sym.Members.Symbols[x.Name[i].Name], false)
	}
	if sym == nil {
		return nil
	}
	return sym.Type
}

// relTypeIn reports whether a written type, resolved in scope s, is
// Releasable: a class declared `is Releasable`, or a List / Set / Map of
// a Releasable element / value (R-15-WITH-10).
func (c *checker) relTypeIn(s *Scope, t parse.TypeExpr) bool {
	switch x := t.(type) {
	case *parse.NamedType:
		return c.relTI(typeSymIn(s, x))
	case *parse.ParamType:
		switch simpleTypeName(x.Base) {
		case "List", "Set":
			return len(x.Args) >= 1 && c.relTypeIn(s, x.Args[0])
		case "Map":
			return len(x.Args) >= 2 && c.relTypeIn(s, x.Args[1])
		}
		if base, ok := x.Base.(*parse.NamedType); ok {
			return c.relTI(typeSymIn(s, base))
		}
	}
	return false
}

// containsRelTypeIn is containsRelTI over a written type, whose
// collection arguments survive where the resolved TypeInfo may have
// dropped them.
func (c *checker) containsRelTypeIn(s *Scope, t parse.TypeExpr) bool {
	if t == nil {
		return false
	}
	if c.relTypeIn(s, t) {
		return true
	}
	switch x := t.(type) {
	case *parse.NamedType:
		return c.containsRelTI(typeSymIn(s, x), map[*TypeInfo]bool{})
	case *parse.RefType:
		return c.containsRelTypeIn(s, x.Elem)
	case *parse.ParamType:
		for _, a := range x.Args {
			if c.containsRelTypeIn(s, a) {
				return true
			}
		}
	}
	return false
}

// ---------------------------------------------------------------------
// Statements.

func (w *relWalker) block(b *parse.Block, in relPath) relPath {
	if b == nil {
		return in
	}
	p := in
	for _, s := range b.Stmts {
		if !p.reach {
			// Unreachable code is someone else's diagnostic; keep
			// checking it against the last known state.
			p.reach = true
		}
		p = w.stmt(s, p)
	}
	return p
}

// join merges paths at a control-flow merge point (R-15-WITH-21). Keys
// moved on some reaching paths but not all are reported; the result
// counts them moved so no cascade follows.
func (w *relWalker) join(span parse.Span, paths []relPath) relPath {
	var live []relState
	for _, p := range paths {
		if p.reach {
			live = append(live, p.st)
		}
	}
	if len(live) == 0 {
		return relPath{st: relState{}, reach: false}
	}
	keys := map[relKey]bool{}
	for _, s := range live {
		for k, v := range s {
			if v {
				keys[k] = true
			}
		}
	}
	out := relState{}
	for k := range keys {
		all := true
		for _, s := range live {
			if !s[k] {
				all = false
			}
		}
		if !all {
			w.errorf(span, "E_RELEASABLE_BRANCH",
				"%s is moved on one path but not on another; an owner must be moved on all paths or on none (R-15-WITH-21)",
				w.keyName(k))
		}
		out[k] = true
	}
	return relPath{st: out, reach: true}
}

func (w *relWalker) keyName(k relKey) string {
	name := "a Releasable value"
	if k.sym != nil {
		name = k.sym.Name
	}
	if k.field != "" {
		return fmt.Sprintf("%q", name+"."+k.field)
	}
	return fmt.Sprintf("%q", name)
}

func (w *relWalker) stmt(s parse.Stmt, p relPath) relPath {
	switch st := s.(type) {
	case *parse.TypedVarDecl, *parse.MutableVarDecl:
		w.localDecl(st, p.st)
	case *parse.NameBindStmt:
		w.assignTarget(st.LHS)
		transit := false
		if id, ok := st.LHS.(*parse.IdentExpr); ok {
			if sym := w.c.cr.Refs[id]; sym != nil && w.c.relTI(sym.Type) {
				// `files = append(files, handle)`: rebinding a
				// Releasable collection moves the new element in
				// (R-15-WITH-4).
				transit = true
			}
		}
		if ix, ok := st.LHS.(*parse.IndexExpr); ok && w.c.relTI(w.c.cr.TypeOf[ix.Array]) {
			// `m[k] = h` stores into a Releasable collection: it moves
			// h in (R-15-WITH-4), and the value it replaces is released
			// (R-15-WITH-24).
			transit = true
		}
		if transit {
			prev := w.rebind
			if id, ok := st.LHS.(*parse.IdentExpr); ok {
				w.rebind = w.c.cr.Refs[id]
			}
			w.expr(st.RHS, p.st, true)
			w.rebind = prev
		} else {
			w.storeExpr(st.RHS, p.st)
		}
		w.expr(st.LHS, p.st, false)
	case *parse.CompoundAssignStmt:
		w.assignTarget(st.LHS)
		w.expr(st.LHS, p.st, false)
		w.expr(st.RHS, p.st, false)
	case *parse.DestructureStmt:
		for _, n := range st.Names {
			w.assignName(n)
		}
		// `out: Sender(T), in: Receiver(T) = channel()`: a channel of a
		// Releasable element is not sendable (R-13-SEND-2).
		for i, t := range st.Types {
			if t != nil && w.channelEndOfReleasable(t) {
				w.errorf(st.Names[i].Span, "E_TYPE",
					"channel element type is Releasable and so not sendable (R-13-SEND-2, R-13-TCS-6)")
				if ce, ok := st.RHS.(*parse.CallExpr); ok {
					w.reported[w.channelKey(ce)] = true
				}
				break
			}
		}
		for i, t := range st.Types {
			if t != nil && w.singleHolderEndType(t) {
				w.errorf(st.Names[i].Span, "E_RELEASABLE_LEAK",
					"local %q holds a single-holder channel end outside a `with` binding; bind both ends with `with out: Sender(T), in: Receiver(T) = channel()` so that each end has one owner (R-13-DET-3)",
					st.Names[i].Name)
			}
		}
		w.expr(st.RHS, p.st, false)
	case *parse.ExprStmt:
		if ce, ok := st.Expr.(*parse.CallExpr); ok && w.c.acquires(ce) {
			w.errorf(ce.Span, "E_RELEASABLE_LEAK",
				"the Releasable result of this call is dropped; own it with `with` (R-15-WITH-3)")
			w.callArgs(ce, p.st)
		} else {
			w.expr(st.Expr, p.st, false)
		}
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			w.expr(v, p.st, true)
		}
		if w.subjFn != nil {
			w.checkFieldsReleased(p.st, st.Span)
		}
		return relPath{st: p.st, reach: false}
	case *parse.PanicStmt:
		w.panicPayload(st, p.st)
		if st.LocationID != nil {
			w.expr(st.LocationID, p.st, false)
		}
		return relPath{st: p.st, reach: false}
	case *parse.AssertStmt:
		w.expr(st.Cond, p.st, false)
		w.expr(st.Message, p.st, false)
	case *parse.IfStmt:
		w.expr(st.Cond, p.st, false)
		paths := []relPath{w.block(st.Then, relPath{st: p.st.copy(), reach: true})}
		for _, e := range st.Elsifs {
			w.expr(e.Cond, p.st, false)
			paths = append(paths, w.block(e.Body, relPath{st: p.st.copy(), reach: true}))
		}
		if st.Else != nil {
			paths = append(paths, w.block(st.Else, relPath{st: p.st.copy(), reach: true}))
		} else {
			paths = append(paths, relPath{st: p.st.copy(), reach: true})
		}
		return w.join(st.Span, paths)
	case *parse.CaseStmt:
		w.expr(st.Subject, p.st, false)
		var paths []relPath
		for _, wc := range st.Whens {
			paths = append(paths, w.block(wc.Body, relPath{st: p.st.copy(), reach: true}))
		}
		if len(paths) == 0 {
			return p
		}
		return w.join(st.Span, paths)
	case *parse.LoopStmt:
		return w.loop(st.Span, nil, st.Body, p, false)
	case *parse.WhileStmt:
		return w.loop(st.Span, st.Cond, st.Body, p, true)
	case *parse.ForStmt:
		// A fresh Releasable iterator is owned by the loop's hidden
		// binding, a `with mutable` binding (R-10-LOOP-4, R-11-YIELD-13),
		// which releases it when the loop ends by any path.
		w.expr(st.Iter, p.st, w.c.loopOwnsIterator(st.Iter))
		w.expr(st.Step, p.st, false)
		return w.loop(st.Span, nil, st.Body, p, true)
	case *parse.ExitWhenStmt:
		w.expr(st.Cond, p.st, false)
		if n := len(w.loops); n > 0 {
			w.loops[n-1].exits = append(w.loops[n-1].exits, p.st.copy())
		}
		if st.Cond == nil {
			return relPath{st: p.st, reach: false}
		}
	case *parse.NextWhenStmt:
		w.expr(st.Cond, p.st, false)
		if n := len(w.loops); n > 0 {
			w.loops[n-1].nexts = append(w.loops[n-1].nexts, p.st.copy())
		}
		if st.Cond == nil {
			return relPath{st: p.st, reach: false}
		}
	case *parse.TryStmt:
		body := w.block(st.Body, relPath{st: p.st.copy(), reach: true})
		paths := []relPath{body}
		// A handler starts from the state the body was entered with:
		// a move in the body may or may not have happened when the
		// panic arrived, and the join reports the disagreement.
		if st.Handler != nil {
			paths = append(paths, w.block(st.Handler, relPath{st: p.st.copy(), reach: true}))
		}
		if st.HandlerCase != nil {
			paths = append(paths, w.stmt(st.HandlerCase, relPath{st: p.st.copy(), reach: true}))
		}
		return w.join(st.Span, paths)
	case *parse.WithStmt:
		return w.with(st, p)
	case *parse.NestedFuncStmt:
		w.nested(st.Decl)
	case *parse.YieldStmt:
		w.expr(st.Value, p.st, false)
	case *parse.YieldFromStmt:
		w.expr(st.Iter, p.st, false)
	case *parse.SelectStmt:
		var paths []relPath
		for _, br := range st.Branches {
			w.expr(br.Channel, p.st, false)
			w.expr(br.Value, p.st, false)
			paths = append(paths, w.block(br.Body, relPath{st: p.st.copy(), reach: true}))
		}
		if len(paths) > 0 {
			return w.join(st.Span, paths)
		}
	case *parse.SpawnStmt:
		w.block(st.Body, relPath{st: p.st.copy(), reach: true})
	case *parse.RespondStmt:
		w.expr(st.Request, p.st, false)
		w.expr(st.Value, p.st, false)
	}
	return p
}

// loop checks a loop body: an outer owner moved on a path back to the
// head would be moved again by the next iteration (R-15-WITH-4); the
// paths leaving the loop must agree (R-15-WITH-21).
func (w *relWalker) loop(span parse.Span, cond parse.Expr, body *parse.Block, p relPath, condExit bool) relPath {
	w.expr(cond, p.st, false)
	lp := &relLoop{entry: p.st.copy()}
	w.loops = append(w.loops, lp)
	end := w.block(body, relPath{st: p.st.copy(), reach: true})
	w.loops = w.loops[:len(w.loops)-1]
	backs := lp.nexts
	if end.reach {
		backs = append(backs, end.st)
	}
	for _, b := range backs {
		for k, v := range b {
			if v && !lp.entry[k] {
				w.errorf(span, "E_RELEASABLE_MOVED",
					"%s is moved inside a loop; the next iteration would use it after the move (R-15-WITH-4)",
					w.keyName(k))
			}
		}
	}
	var outs []relPath
	if condExit {
		outs = append(outs, relPath{st: lp.entry.copy(), reach: true})
	}
	for _, e := range lp.exits {
		outs = append(outs, relPath{st: e, reach: true})
	}
	if len(outs) == 0 {
		return relPath{st: p.st, reach: false}
	}
	return w.join(span, outs)
}

// with checks a `with` statement: the annotation (R-15-WITH-23), the
// initialiser in transit (it may move owners in), then the body with the
// new owners.
func (w *relWalker) with(st *parse.WithStmt, p relPath) relPath {
	scope := w.c.cr.Scopes[st]
	var added, bound []*Symbol
	for _, b := range st.Bindings {
		if b.Typ == nil {
			w.errorf(b.Name.Span, "E_TYPE",
				"`with` binding %q has no type annotation; write `with %s: T = …` (R-15-WITH-23)",
				b.Name.Name, b.Name.Name)
		}
		w.expr(b.Init, p.st, true)
		if scope == nil {
			continue
		}
		if b.Pack != nil {
			// several results of one call (R-15-WITH-31): each is in
			// transit until this `with` binds them together, and is then
			// owned (a Releasable) or bound without ownership
			for i, n := range b.Pack.Names {
				if b.Pack.Types[i] == nil {
					if i > 0 {
						w.errorf(n.Span, "E_TYPE",
							"`with` binding %q has no type annotation; write `with %s: T = …` (R-15-WITH-23)",
							n.Name, n.Name)
					}
				}
				syms := scope.Symbols[n.Name]
				if len(syms) == 0 {
					continue
				}
				sym := syms[0]
				owns := w.c.relTI(sym.Type) || w.c.channelEnd(sym.Type) != ""
				if b.Pack.Types[i] != nil && w.c.relTypeIn(w.scope, b.Pack.Types[i]) {
					owns = true
				}
				if owns {
					w.owners[sym] = &relOwner{kind: relWith, name: n.Name}
					delete(p.st, relKey{sym: sym})
					added = append(added, sym)
				} else {
					w.owners[sym] = nil
				}
				w.withSyms[sym] = true
				bound = append(bound, sym)
			}
			continue
		}
		syms := scope.Symbols[b.Name.Name]
		if len(syms) == 0 {
			continue
		}
		sym := syms[0]
		owns := w.c.relTI(sym.Type) || w.c.relTI(w.c.cr.TypeOf[b.Init]) ||
			w.c.resourceIterator(b.Init) || w.c.channelEnd(sym.Type) != ""
		if b.Typ != nil && w.c.relTypeIn(w.scope, b.Typ) {
			owns = true
		}
		if owns {
			w.owners[sym] = &relOwner{kind: relWith, name: b.Name.Name}
			delete(p.st, relKey{sym: sym})
			added = append(added, sym)
		} else {
			// A non-owning `with` binding is still never rebound.
			w.owners[sym] = nil
		}
		w.withSyms[sym] = true
		bound = append(bound, sym)
	}
	// the failure arm (R-15-WITH-33) runs instead of the body, from the
	// state after the acquisition, with no binding: a second path
	var fail relPath
	if st.Fail != nil {
		fail = w.block(st.Fail.Body, relPath{st: p.st.copy(), reach: true})
	}
	body := w.block(st.Body, relPath{st: p.st.copy(), reach: true})
	out := body
	if st.Handler != nil {
		h := w.block(st.Handler, relPath{st: p.st.copy(), reach: true})
		out = w.join(st.Span, []relPath{body, h})
	}
	for _, sym := range added {
		delete(out.st, relKey{sym: sym})
	}
	if st.Fail != nil {
		out = w.join(st.Span, []relPath{out, fail})
	}
	for _, sym := range bound {
		delete(w.withSyms, sym)
	}
	return out
}

// nested checks a nested function: outer owners are captured read-only
// borrows (R-11-NEST-8).
func (w *relWalker) nested(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil {
		return
	}
	w.nestedDecls[fd] = true
	saved := w.owners
	savedCap := w.captured
	inner := map[*Symbol]*relOwner{}
	for sym, o := range saved {
		if o == nil {
			inner[sym] = nil
			continue
		}
		inner[sym] = &relOwner{kind: relCaptured, name: o.name}
	}
	w.owners = inner
	w.captured = map[*Symbol]bool{}
	savedLoops := w.loops
	w.loops = nil
	w.walkFunction(fd)
	w.loops = savedLoops
	var caps []*Symbol
	for sym := range w.captured {
		caps = append(caps, sym)
	}
	w.nestedCaps[fd] = caps
	w.owners = saved
	w.captured = savedCap
}

// localDecl checks a plain or `mutable` local: it cannot own a Releasable
// (R-15-WITH-3, R-15-WITH-11, R-15-REG-3), nor copy a resource-holding
// iterator (R-11-YIELD-13); a channel element is sendable (R-13-SEND-2).
func (w *relWalker) localDecl(s parse.Stmt, st relState) {
	var name parse.Ident
	var typ parse.TypeExpr
	var init parse.Expr
	switch d := s.(type) {
	case *parse.TypedVarDecl:
		name, typ, init = d.Name, d.Typ, d.Init
	case *parse.MutableVarDecl:
		name, typ, init = d.Name, d.Typ, d.Init
	default:
		return
	}
	if tv, ok := s.(*parse.TypedVarDecl); ok && tv.CtorField && w.c.relTypeIn(w.scope, typ) {
		// §7.4: a constructor's Releasable field. The assigned value
		// moves in (it is in transit), and the field owns it until the
		// construction at `end Name` moves it into the instance.
		if init != nil {
			w.expr(init, st, true)
		}
		if sym := w.c.cr.Symbols[tv]; sym != nil {
			w.owners[sym] = &relOwner{kind: relWith, name: name.Name}
			delete(st, relKey{sym: sym})
		}
		return
	}
	leak := false
	if w.c.relTypeIn(w.scope, typ) {
		leak = true
		w.errorf(name.Span, "E_RELEASABLE_LEAK",
			"local %q has a Releasable type; only a `with` binding can own a Releasable value (R-15-WITH-3)",
			name.Name)
	} else if init != nil && (w.c.resourceIterator(init) || w.ownerIdent(init) != nil) {
		leak = true
		w.errorf(name.Span, "E_RELEASABLE_LEAK",
			"local %q would hold a Releasable value (a copy of an owner or a resource-holding iterator); only a `with` binding can own one (R-15-WITH-3, R-11-YIELD-13)",
			name.Name)
	}
	if !leak && w.singleHolderEndType(typ) {
		leak = true
		w.errorf(name.Span, "E_RELEASABLE_LEAK",
			"local %q holds a single-holder channel end outside a `with` binding; an end has one owner (R-13-DET-3)",
			name.Name)
	}
	if w.channelEndOfReleasable(typ) {
		w.errorf(name.Span, "E_TYPE",
			"channel element type is Releasable and so not sendable (R-13-SEND-2, R-13-TCS-6)")
		if ce, ok := init.(*parse.CallExpr); ok {
			w.reported[w.channelKey(ce)] = true
		}
	}
	if init == nil {
		return
	}
	if leak {
		if ce, ok := init.(*parse.CallExpr); ok {
			w.callArgs(ce, st)
			return
		}
		if w.ownerIdent(init) != nil {
			w.expr(init, st, false)
			return
		}
	}
	w.storeExpr(init, st)
}

// storeExpr walks an expression whose value is stored in a plain binding:
// an owner named there would gain a second holder.
func (w *relWalker) storeExpr(e parse.Expr, st relState) {
	if o := w.ownerIdent(e); o != nil && o.kind == relBorrow {
		w.errorf(parse.NodeSpan(e), "E_RELEASABLE_LEAK",
			"borrowed Releasable parameter %q cannot be stored (R-15-WITH-17)", o.name)
	}
	w.expr(e, st, false)
}

// assignTarget reports an assignment to a `with` binding (R-15-WITH-16).
func (w *relWalker) assignTarget(lhs parse.Expr) {
	id, ok := lhs.(*parse.IdentExpr)
	if !ok {
		return
	}
	if sym := w.ref(id); sym != nil {
		if w.withSyms[sym] {
			w.withRebound(id.Name)
		}
		return
	}
	w.assignName(id.Name)
}

// assignName matches a name that is not resolved to a symbol (a
// destructure target) against the `with` bindings in scope.
func (w *relWalker) assignName(n parse.Ident) {
	for sym := range w.withSyms {
		if sym.Name == n.Name {
			w.withRebound(n)
			return
		}
	}
}

func (w *relWalker) withRebound(n parse.Ident) {
	w.errorf(n.Span, "E_IMMUTABLE",
		"`with` binding %q is never rebound (R-15-WITH-16)", n.Name)
}

// panicPayload checks R-15-PANIC-5 and R-15-PANIC-6.
func (w *relWalker) panicPayload(ps *parse.PanicStmt, st relState) {
	v := ps.Value
	if v == nil {
		return
	}
	ti := w.c.cr.TypeOf[v]
	if w.ownerIdent(v) != nil || w.c.containsRelTI(ti, map[*TypeInfo]bool{}) {
		w.errorf(parse.NodeSpan(v), "E_RELEASABLE_LEAK",
			"a panic payload cannot be or contain a Releasable value (R-15-PANIC-5)")
		if ce, ok := v.(*parse.CallExpr); ok {
			w.callArgs(ce, st)
			return
		}
		w.expr(v, st, false)
		return
	}
	if notFormattableCollection(ti) || notFormattableUnion(ti) {
		w.errorf(parse.NodeSpan(v), "E_CONTRACT_MISSING",
			"panic payload of type %s is not Formattable: a List, Set, Map or union with data cannot be a payload; carry it in a group that declares `is Formattable` (R-15-PANIC-6, R-06-BUILTIN-1)",
			w.c.typeName(ti))
	} else if !w.c.formattableTI(ti) {
		w.errorf(parse.NodeSpan(v), "E_CONTRACT_MISSING",
			"panic payload of type %s is not Formattable; declare `is Formattable` (R-15-PANIC-6)",
			w.c.typeName(ti))
	}
	w.expr(v, st, false)
}

// formattableTI reports whether a payload type is Formattable: strings,
// numbers and enumerations are; a group or class declares it; a List, Set
// or Map, and a union with data, are not (R-06-BUILTIN-1).
func (c *checker) formattableTI(ti *TypeInfo) bool {
	if ti == nil {
		return true
	}
	if notFormattableCollection(ti) || notFormattableUnion(ti) {
		return false
	}
	switch ti.Kind {
	case TkClass:
		for _, n := range ti.ContractNames {
			if n == "Formattable" { // through a composed contract (R-06-COMPOSE-1)
				return true
			}
		}
		if d := c.classDeclVia(ti); d != nil {
			for _, ie := range d.Impls {
				if simpleTypeName(ie) == "Formattable" {
					return true
				}
			}
			return false
		}
	case TkGroup:
		if d := groupDeclForType(c.cr, ti); d != nil {
			if d.Derives != nil {
				for _, di := range d.Derives.Contracts {
					if simpleTypeName(di.Contract) == "Formattable" {
						return true
					}
				}
			}
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------------
// Expressions.

// ownerIdent returns the tracked owner an expression names directly.
func (w *relWalker) ownerIdent(e parse.Expr) *relOwner {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := w.ref(id)
	if sym == nil {
		return nil
	}
	return w.owners[sym]
}

// expr walks an expression. transit marks a position that takes
// ownership: a `with` initialiser, a returned value, an argument of a
// Releasable constructor, or `release(x)`.
func (w *relWalker) expr(e parse.Expr, st relState, transit bool) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		w.ident(x, st, transit)
	case *parse.MemberExpr:
		w.member(x, st, transit)
	case *parse.CallExpr:
		w.call(x, st, transit)
	case *parse.BinaryExpr:
		w.expr(x.Left, st, false)
		w.expr(x.Right, st, false)
	case *parse.UnaryExpr:
		w.expr(x.X, st, false)
	case *parse.ConcatExpr:
		w.expr(x.Left, st, false)
		w.expr(x.Right, st, false)
	case *parse.RangeExpr:
		w.expr(x.Low, st, false)
		w.expr(x.High, st, false)
	case *parse.IndexExpr:
		// R-15-WITH-32: `slice` copies slots, so a slice of a Releasable
		// collection would give one resource two owners.
		if x.Via == "slice" {
			if src := w.c.cr.TypeOf[x.Array]; src != nil && w.c.relTI(src) &&
				(src.Kind == TkSequence || src.Kind == TkCollection || src.Kind == TkSet) {
				w.errorf(x.Span, "E_RELEASABLE_LEAK",
					"`slice` of a Releasable collection would give each selected element a second owner; iterate the collection and borrow the elements instead (R-15-WITH-32)")
			}
		}
		w.expr(x.Array, st, false)
		w.expr(x.Index, st, false)
	case *parse.SafeNavExpr:
		w.expr(x.Object, st, false)
	case *parse.ExistenceExpr:
		w.expr(x.X, st, false)
	case *parse.AttrExpr:
		w.expr(x.X, st, false)
	case *parse.StringLiteral:
		for _, part := range x.Parts {
			if part.IsExpr {
				w.expr(part.Expr, st, false)
			}
		}
	}
}

func (w *relWalker) ident(x *parse.IdentExpr, st relState, transit bool) {
	sym := w.ref(x)
	if sym == nil {
		return
	}
	if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && sym.Kind == SymFunction {
		for _, cap := range w.nestedCaps[fd] {
			if st[relKey{sym: cap}] {
				w.errorf(x.Span, "E_RELEASABLE_MOVED",
					"nested function %q captures %q, which has been moved (R-11-NEST-8)",
					x.Name.Name, cap.Name)
			}
		}
		return
	}
	o, tracked := w.owners[sym]
	if !tracked {
		return
	}
	if o == nil {
		// A `with` binding of a non-Releasable value: no ownership
		// rule applies, but a `return` of it still hands the value out,
		// so its with must not free it (cr.ReleasableMoves).
		if transit {
			w.recordMove(x)
		}
		return
	}
	if w.captured != nil && o.kind == relCaptured {
		w.captured[sym] = true
	}
	key := relKey{sym: sym}
	if st[key] {
		w.errorf(x.Span, "E_RELEASABLE_MOVED",
			"%q is used after it was moved (R-15-WITH-4)", o.name)
		return
	}
	if !transit {
		return
	}
	switch o.kind {
	case relWith:
		st[key] = true
		w.recordMove(x)
	case relBorrow:
		w.errorf(x.Span, "E_RELEASABLE_LEAK",
			"borrowed Releasable parameter %q cannot be moved, stored or returned; it stays owned by the caller (R-15-WITH-17)",
			o.name)
	case relCaptured:
		w.errorf(x.Span, "E_RELEASABLE_MOVED",
			"nested function moves captured %q; a capture is a read-only borrow (R-11-NEST-8)",
			o.name)
	}
}

// recordMove marks x as a reference that moves its `with` binding, for
// the lowerer (cr.ReleasableMoves).
func (w *relWalker) recordMove(x *parse.IdentExpr) {
	if w.c.cr.ReleasableMoves == nil {
		w.c.cr.ReleasableMoves = map[*parse.IdentExpr]bool{}
	}
	w.c.cr.ReleasableMoves[x] = true
}

func (w *relWalker) member(x *parse.MemberExpr, st relState, transit bool) {
	id, ok := x.Object.(*parse.IdentExpr)
	if ok && w.subject != nil && w.ref(id) == w.subject {
		for _, f := range w.subjFields {
			if f != x.Member.Name {
				continue
			}
			key := relKey{sym: w.subject, field: f}
			if st[key] {
				if transit {
					w.errorf(x.Span, "E_RELEASABLE_MOVED",
						"member %q is released twice; each Releasable member is released exactly once (R-15-WITH-18)",
						id.Name.Name+"."+f)
				} else {
					w.errorf(x.Span, "E_RELEASABLE_MOVED",
						"member %q is used after its release (R-15-WITH-18)", id.Name.Name+"."+f)
				}
				return
			}
			if transit {
				st[key] = true
			}
			return
		}
	}
	if transit && w.c.relTI(w.c.cr.TypeOf[x]) {
		if o := w.ownerIdent(x.Object); o != nil {
			switch o.kind {
			case relBorrow:
				w.errorf(x.Span, "E_RELEASABLE_LEAK",
					"a part of borrowed Releasable parameter %q cannot be moved (R-15-WITH-17)", o.name)
			default:
				w.errorf(x.Span, "E_RELEASABLE_MOVED",
					"a Releasable member of %q cannot be moved out; its owner still releases it (R-15-WITH-4)", o.name)
			}
		}
	}
	w.expr(x.Object, st, false)
}

// calleeName returns the final name a call's callee spells.
func relCalleeName(ce *parse.CallExpr) string {
	switch f := ce.Func.(type) {
	case *parse.IdentExpr:
		return f.Name.Name
	case *parse.MemberExpr:
		return f.Member.Name
	}
	return ""
}

// constructs reports whether ce constructs a Releasable value from its
// arguments: a Releasable class's constructor, or a List / Set / Map
// literal of Releasable elements.
func (c *checker) constructs(ce *parse.CallExpr) bool {
	id, ok := ce.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	ti := c.cr.TypeOf[ce]
	if ce.CtorClass != "" {
		// A call bound to a class's constructors (§7.4).
		return ti != nil && ti.Kind == TkClass && c.relTI(ti)
	}
	if ti != nil && ti.Kind == TkClass && c.relTI(ti) {
		// Inside the class body the name may resolve to the
		// constructor function rather than the type.
		if cd := c.classDeclVia(ti); cd != nil && cd.Name.Name == id.Name.Name {
			return true
		}
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymType {
		return false
	}
	if c.relTI(ti) {
		return true
	}
	switch id.Name.Name {
	case "List", "Set", "Map":
		for _, a := range ce.Args {
			if c.relTI(c.cr.TypeOf[a.Value]) {
				return true
			}
		}
	}
	return false
}

// acquires reports whether ce produces a fresh Releasable value that
// needs an owner: a Releasable construction, or a call of a function
// whose declared result is Releasable. A generic accessor (`get`, `at`,
// `first`) returns a borrowed element and does not acquire.
func (c *checker) acquires(ce *parse.CallExpr) bool {
	if relCalleeName(ce) == "release" {
		return false
	}
	if c.constructs(ce) {
		return true
	}
	if c.resourceIterator(ce) {
		return true
	}
	if !c.relTI(c.cr.TypeOf[ce]) {
		return false
	}
	var sym *Symbol
	if s := c.cr.Overload[ce]; s != nil {
		sym = s
	} else if id, ok := ce.Func.(*parse.IdentExpr); ok {
		sym = c.cr.Refs[id]
	} else if me, ok := ce.Func.(*parse.MemberExpr); ok {
		if id, ok := me.Object.(*parse.IdentExpr); ok {
			if ps := c.cr.Refs[id]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
				if syms := ps.Members.Symbols[me.Member.Name]; len(syms) > 0 {
					sym = syms[0]
				}
			}
		}
	}
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || len(fd.Returns) != 1 || fd.Yields {
		return false
	}
	// The callee's declared result names a Releasable type rather than
	// a type parameter: a generic accessor returns a borrowed element.
	return !c.mentionsTypeParam(fd, fd.Returns[0])
}

// mentionsTypeParam reports whether a written type names one of fd's
// type parameters (bound in its scope by bindImplicitTypeParams).
func (c *checker) mentionsTypeParam(fd *parse.FunctionDecl, t parse.TypeExpr) bool {
	switch x := t.(type) {
	case *parse.NamedType:
		if len(x.Name) != 1 {
			return false
		}
		if s := c.cr.Scopes[fd]; s != nil {
			if syms := s.Symbols[x.Name[0].Name]; len(syms) > 0 && syms[0].Type != nil &&
				syms[0].Type.Kind == TkTypeParam {
				return true
			}
		}
		return false
	case *parse.RefType:
		return true // `@T`: an optional element, never a fresh owner
	case *parse.ParamType:
		for _, a := range x.Args {
			if c.mentionsTypeParam(fd, a) {
				return true
			}
		}
	case *parse.ConstrainedType:
		return true
	}
	return false
}

func (w *relWalker) call(ce *parse.CallExpr, st relState, transit bool) {
	name := relCalleeName(ce)
	// Callee: a nested function named after its captured owner moved
	// (R-11-NEST-8), or a method receiver.
	switch f := ce.Func.(type) {
	case *parse.IdentExpr:
		w.ident(f, st, false)
	case *parse.MemberExpr:
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if ps := w.c.cr.Refs[id]; ps != nil && ps.Kind == SymPackage {
				break
			}
		}
		w.expr(f.Object, st, false)
	default:
		w.expr(ce.Func, st, false)
	}
	w.sendable(ce, name)
	w.sinkRegistration(ce)
	switch {
	case name == "release" && len(ce.Args) == 1:
		// R-15-WITH-18: release consumes its argument.
		w.expr(ce.Args[0].Value, st, true)
		return
	case w.c.constructs(ce):
		if !transit {
			w.errorf(ce.Span, "E_RELEASABLE_LEAK",
				"this Releasable value has no owner; construct it as a `with` initialiser, a returned value or a constructor argument (R-15-WITH-3)")
		}
		acq := 0
		for _, a := range ce.Args {
			if inner, ok := a.Value.(*parse.CallExpr); ok && w.c.acquires(inner) {
				acq++
				if acq == 2 {
					w.errorf(inner.Span, "E_RELEASABLE_LEAK",
						"a constructor takes at most one argument that acquires a Releasable; acquire the others in nested `with` blocks and move them in (R-15-WITH-3)")
				}
			}
			w.expr(a.Value, st, true)
		}
		return
	}
	if transit && (w.c.owningVariant(ce) || (w.owningReturn && ResultCtorTag(w.c.cr, ce) == resultOkTag)) {
		// `return Ok(h)` (R-15-WITH-26): the owning Result is in transit,
		// and so is what it holds: h moves to the caller
		for _, a := range ce.Args {
			w.expr(a.Value, st, true)
		}
		return
	}
	if !transit && w.c.acquires(ce) {
		w.errorf(ce.Span, "E_RELEASABLE_LEAK",
			"the Releasable result of this call has no owner; bind it with `with` (R-15-WITH-3)")
	}
	// A collection update returning a Releasable collection
	// (`append(files, handle)`) moves its element arguments in.
	resTI := w.c.cr.TypeOf[ce]
	if (resTI == nil || resTI.Kind == TkBad) && len(ce.Args) > 0 && !ce.Args[0].Mutable {
		// The universe stubs (`put`, `append`) leave the result untyped:
		// the persistent update returns its first argument's type.
		resTI = w.c.cr.TypeOf[ce.Args[0].Value]
	}
	moveElems := transit && w.c.relTI(resTI) && !w.c.acquires(ce)
	taskStart := (name == "start" || name == "detach") && w.startsTask(ce)
	for i, a := range ce.Args {
		if taskStart && i > 0 && w.taskMovableOwner(a.Value) {
			// R-13-START-3, R-13-SEND-8, R-15-WITH-4: a task-movable value
			// moves into the argument list of the started task, which owns
			// it until the task ends; its binding is dead after the call
			w.expr(a.Value, st, true)
			continue
		}
		if moveElems && i == 0 && !a.Mutable && isCallNamed(ce, "merge") {
			// R-15-WITH-29: a merge's result holds values of both
			// maps, so the first one moves in too, unless the
			// statement rebinds it to the result.
			if id, ok := a.Value.(*parse.IdentExpr); !ok || w.rebind == nil || w.c.cr.Refs[id] != w.rebind {
				w.expr(a.Value, st, true)
				continue
			}
		}
		if moveElems && i > 0 && !a.Mutable {
			w.expr(a.Value, st, true)
			continue
		}
		if a.KeyExpr != nil {
			w.expr(a.KeyExpr, st, false)
		}
		w.expr(a.Value, st, false)
	}
}

// channelEndOwner reports an expression naming a tracked owner that is a
// single-holder channel end: a `with` binding of a Sender(T) or Receiver(T).
func (w *relWalker) channelEndOwner(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok || w.ownerIdent(e) == nil {
		return false
	}
	sym := w.ref(id)
	return sym != nil && w.c.channelEnd(sym.Type) != "" && !w.c.sharedEnd(sym.Type)
}

// taskMovableOwner reports an expression naming a tracked owner whose type
// is task-movable (R-13-SEND-8): it may move into a started task.
func (w *relWalker) taskMovableOwner(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok || w.ownerIdent(e) == nil {
		return false
	}
	sym := w.ref(id)
	return sym != nil && w.c.taskMovableTI(sym.Type, map[*TypeInfo]bool{})
}

// startsTask reports a `Task.start` / `Task.detach` call: its first
// argument is a TaskScope.
func (w *relWalker) startsTask(ce *parse.CallExpr) bool {
	if len(ce.Args) == 0 {
		return false
	}
	pt := w.c.cr.TypeOf[ce.Args[0].Value]
	if pt == nil || pt.Kind != TkClass {
		return false
	}
	cd := w.c.classDeclVia(pt)
	return cd != nil && cd.Name.Name == "TaskScope"
}

// callArgs walks a call's arguments as an ordinary call does, for a call
// whose own result was already reported.
func (w *relWalker) callArgs(ce *parse.CallExpr, st relState) {
	for _, a := range ce.Args {
		if inner, ok := a.Value.(*parse.CallExpr); ok && w.c.constructs(ce) {
			w.expr(inner, st, true)
			continue
		}
		w.expr(a.Value, st, w.c.constructs(ce))
	}
}

func (w *relWalker) channelKey(ce *parse.CallExpr) string {
	return fmt.Sprintf("%d:%d:E_TYPE", ce.Span.Start, ce.Span.End)
}

// sendable checks R-13-SEND-2 at a `channel()` call and R-13-START-3 at
// a `Task.start` / `Task.detach` call: a Releasable is not sendable.
func (w *relWalker) sendable(ce *parse.CallExpr, name string) {
	switch name {
	case "channel":
		ti := w.c.cr.TypeOf[ce]
		if ti != nil && ti.Kind == TkChannel && ti.Callback == nil {
			switch {
			case w.c.containsRelTI(ti.Elem, map[*TypeInfo]bool{}):
				w.errorf(ce.Span, "E_TYPE",
					"Channel element type is Releasable and so not sendable (R-13-SEND-2, R-13-TCS-6)")
			case !w.c.messageTI(ti.Elem, map[*TypeInfo]bool{}):
				w.errorf(ce.Span, "E_TYPE",
					"Channel element type is not a message type: a message has a size bounded by its type alone (bounded collections and BoundedString only, no class, no recursion); move unbounded data as a task argument or result (R-13-SEND-2, R-13-SEND-6)")
			}
		}
	case "start", "detach":
		if len(ce.Args) == 0 {
			return
		}
		pt := w.c.cr.TypeOf[ce.Args[0].Value]
		if pt == nil || pt.Kind != TkClass {
			return
		}
		if cd := w.c.classDeclVia(pt); cd == nil || cd.Name.Name != "TaskScope" {
			return
		}
		if len(ce.Args) > 1 {
			// R-13-SEND-2: the task's result crosses back to the joiner, so
			// it must be sendable too; a Releasable result is refused.
			if ft := w.c.cr.TypeOf[ce.Args[1].Value]; ft != nil && ft.Kind == TkFunc && len(ft.Returns) == 1 {
				rt := ft.Returns[0]
				if w.c.containsRelTI(rt, map[*TypeInfo]bool{}) {
					w.errorf(parse.NodeSpan(ce.Args[1].Value), "E_TYPE",
						"a task result must be sendable; a Releasable result is not (R-13-SEND-2, R-13-START-3)")
				} else if !w.c.sendableTI(rt, map[*TypeInfo]bool{}) {
					w.errorf(parse.NodeSpan(ce.Args[1].Value), "E_TYPE",
						"a task result must be sendable: a type with state the runtime mutates is not (R-13-SEND-1, R-13-SEND-2)")
				}
			}
		}
		for _, a := range ce.Args[1:] {
			ti := w.c.cr.TypeOf[a.Value]
			if w.taskMovableOwner(a.Value) {
				continue // a task-movable value moves into the task (R-13-SEND-8, R-13-START-3)
			}
			if w.ownerIdent(a.Value) != nil || w.c.containsRelTI(ti, map[*TypeInfo]bool{}) {
				if w.c.taskMovableTI(ti, map[*TypeInfo]bool{}) {
					w.errorf(parse.NodeSpan(a.Value), "E_TYPE",
						"a task-movable argument is moved from a `with` binding the caller owns; bind the value with `with` first (R-13-START-3, R-13-SEND-8)")
				} else {
					w.errorf(parse.NodeSpan(a.Value), "E_TYPE",
						"a task argument must be sendable or task-movable; this Releasable value is neither (R-13-START-3, R-13-SEND-8, R-13-TCS-6)")
				}
			} else if !w.c.sendableTI(ti, map[*TypeInfo]bool{}) {
				w.errorf(parse.NodeSpan(a.Value), "E_TYPE",
					"a task argument must be sendable: a type with state the runtime mutates (an `is external` class, an opaque library handle, a gateway type) is not (R-13-SEND-1, R-13-START-3)")
			}
		}
	}
}

// sinkRegistration checks R-15-SINK-19: only a top-level function is
// registered as a panic sink.
func (w *relWalker) sinkRegistration(ce *parse.CallExpr) {
	if len(ce.Args) == 0 || !w.c.callResolvesToPanicRegister(ce) {
		return
	}
	id, ok := ce.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym := w.c.cr.Refs[id]
	if sym == nil {
		return
	}
	if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && sym.Kind == SymFunction && w.nestedDecls[fd] {
		w.errorf(id.Span, "E_TYPE",
			"nested function %q cannot be registered as a panic sink; a nested function is downward-only (R-15-SINK-19, R-11-NEST-2)",
			id.Name.Name)
	}
}

// loopOwnsIterator reports whether the source of a `for` is a fresh
// Releasable value of a class implementing Iterator(T): the call acquires
// it, and the loop's hidden binding owns and releases it (R-10-LOOP-4,
// R-11-YIELD-13).
func (c *checker) loopOwnsIterator(e parse.Expr) bool {
	ce, ok := e.(*parse.CallExpr)
	if !ok || !c.acquires(ce) {
		return false
	}
	ti := c.cr.TypeOf[ce]
	if ti == nil || ti.Kind != TkClass {
		return false
	}
	sym := c.cr.SymbolForType(ti)
	if sym == nil {
		return false
	}
	cd, ok := sym.Decl.(*parse.ClassDecl)
	if !ok || cd == nil {
		return false
	}
	for _, impl := range cd.Impls {
		base := impl
		if pt, ok := impl.(*parse.ParamType); ok {
			base = pt.Base
		}
		if nt, ok := base.(*parse.NamedType); ok && len(nt.Name) > 0 && nt.Name[len(nt.Name)-1].Name == "Iterator" {
			return true
		}
	}
	return false
}

// ---------------------------------------------------------------------
// Resource-holding iterators (R-11-YIELD-13).

// resourceIterator reports whether e obtains an iterator from a yield
// function that can be suspended holding a resource: `iterator(g(..))`
// or `g(..).iterator()` where g yields inside a `with`.
func (c *checker) resourceIterator(e parse.Expr) bool {
	ce, ok := e.(*parse.CallExpr)
	if !ok || relCalleeName(ce) != "iterator" {
		return false
	}
	var src parse.Expr
	if me, ok := ce.Func.(*parse.MemberExpr); ok {
		src = me.Object
	} else if len(ce.Args) == 1 {
		src = ce.Args[0].Value
	}
	return c.resourceGenCall(src)
}

func (c *checker) resourceGenCall(e parse.Expr) bool {
	ce, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	id, ok := ce.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := c.cr.Refs[id]
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok {
		return false
	}
	return c.holdsResource(fd, map[*parse.FunctionDecl]bool{})
}

// holdsResource reports whether a yield function's body yields inside a
// `with`, or yields from a resource-holding generator.
func (c *checker) holdsResource(fd *parse.FunctionDecl, seen map[*parse.FunctionDecl]bool) bool {
	if fd == nil || fd.Body == nil || seen[fd] {
		return false
	}
	seen[fd] = true
	var walk func(b *parse.Block, inWith bool) bool
	walk = func(b *parse.Block, inWith bool) bool {
		if b == nil {
			return false
		}
		for _, s := range b.Stmts {
			switch st := s.(type) {
			case *parse.YieldStmt:
				if inWith {
					return true
				}
			case *parse.YieldFromStmt:
				if inWith || c.resourceGenCallSeen(st.Iter, seen) {
					return true
				}
			case *parse.WithStmt:
				if walk(st.Body, true) || walk(st.FailBody(), inWith) || walk(st.Handler, inWith) {
					return true
				}
			case *parse.IfStmt:
				if walk(st.Then, inWith) || walk(st.Else, inWith) {
					return true
				}
				for _, e := range st.Elsifs {
					if walk(e.Body, inWith) {
						return true
					}
				}
			case *parse.CaseStmt:
				for _, wc := range st.Whens {
					if walk(wc.Body, inWith) {
						return true
					}
				}
			case *parse.LoopStmt:
				if walk(st.Body, inWith) {
					return true
				}
			case *parse.WhileStmt:
				if walk(st.Body, inWith) {
					return true
				}
			case *parse.ForStmt:
				if walk(st.Body, inWith) {
					return true
				}
			case *parse.TryStmt:
				if walk(st.Body, inWith) || walk(st.Handler, inWith) {
					return true
				}
			}
		}
		return false
	}
	return walk(fd.Body, false)
}

func (c *checker) resourceGenCallSeen(e parse.Expr, seen map[*parse.FunctionDecl]bool) bool {
	ce, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	id, ok := ce.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := c.cr.Refs[id]
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok {
		return false
	}
	return c.holdsResource(fd, seen)
}

// ---------------------------------------------------------------------
// Package constants (R-12-CONST-9).

// ruleReleasableConst rejects a package constant whose type is or
// contains a Releasable type: no `with` could ever consume it.
func (c *checker) ruleReleasableConst(d *parse.ConstDecl) {
	if d == nil || c.isStdlib {
		return
	}
	if c.containsRelTypeIn(c.scope, d.Typ) ||
		(d.Typ == nil && d.Init != nil && c.containsRelTI(c.cr.TypeOf[d.Init], map[*TypeInfo]bool{})) {
		c.errorf(d.Name.Span, "E_RELEASABLE_LEAK",
			"package constant %q has a Releasable type; no `with` could release it (R-12-CONST-9)",
			d.Name.Name)
	}
}

// channelEndOfReleasable reports a `Sender(T)` / `Receiver(T)` type
// expression whose element T is Releasable (R-13-SEND-2).
func (w *relWalker) channelEndOfReleasable(typ parse.TypeExpr) bool {
	pt, ok := typ.(*parse.ParamType)
	if !ok || len(pt.Args) != 1 {
		return false
	}
	if !namedTypeLeafIs(pt.Base, "Sender") && !namedTypeLeafIs(pt.Base, "Receiver") &&
		!namedTypeLeafIs(pt.Base, "SharedSender") && !namedTypeLeafIs(pt.Base, "SharedReceiver") {
		return false
	}
	return w.c.containsRelTypeIn(w.scope, pt.Args[0])
}

// isCallNamed reports whether ce calls a function spelled name.
func isCallNamed(ce *parse.CallExpr, name string) bool {
	id, ok := ce.Func.(*parse.IdentExpr)
	return ok && id.Name.Name == name
}

// singleHolderEndType reports a `Sender(T)` / `Receiver(T)` type expression: the
// ends of the Core `Channel` package have one owner (R-13-DET-3), so a
// plain local cannot hold one, in every unit. The shared ends of
// `Concurrent` (`SharedSender` / `SharedReceiver`, R-13-DET-6) are
// distinct types and ordinary counted values.
func (w *relWalker) singleHolderEndType(typ parse.TypeExpr) bool {
	pt, ok := typ.(*parse.ParamType)
	if !ok || len(pt.Args) != 1 {
		return false
	}
	if !namedTypeLeafIs(pt.Base, "Sender") && !namedTypeLeafIs(pt.Base, "Receiver") {
		return false
	}
	return true
}
