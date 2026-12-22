package check

import (
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"

	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// Resolve runs both name-resolution passes (Chapter 5 §4–§5) over a
// parsed package and returns the populated package scope along with
// any diagnostics. It does NOT require a prior Collect call — this
// function drives both phases internally for simplicity.
//
// The caller provides the universe scope (typically from BuildUniverse)
// and a fresh or reused CheckResult; Resolve writes Scopes / Symbols /
// Refs / TypeOf into it. One rewrite is made: unit operands are erased
// from expressions (eraseUnits, R-02-UNIT-11).
//
// Brief-17 stage 2: signature accepts *parse.Package. The internal
// walk still consumes pkg.Synthesize()'s merged *File until stage 6
// retires the zone-slice path; stage 3 will tag each Symbol with its
// originating file by walking pkg.Public/Internal/Private during the
// collect pass.
func Resolve(pkg *parse.Package, universe *Scope, cr *CheckResult) (*Scope, []diag.Diagnostic) {
	return ResolveWithLoader(pkg, universe, cr, nil)
}

// ResolveWithLoader is Resolve with an explicit PackageLoader: each
// `use X` declaration in pkg's files calls loader.LoadPackage to
// compile the stdlib file on demand and bind its public symbols into
// the user's package scope. Pass nil loader to disable stdlib loading
// (the single-file behaviour Resolve provides).
//
// Brief 08 stage 2 introduced the loader; brief-17 stage 2 threaded
// *parse.Package through the entry signature.
func ResolveWithLoader(pkg *parse.Package, universe *Scope, cr *CheckResult, loader PackageLoader) (*Scope, []diag.Diagnostic) {
	f := pkg.Synthesize()
	pkgScope := NewScope(ScopePackage, universe, f)
	cr.Scopes[f] = pkgScope
	if ds := checkUnboundedTypeInstantiation(f); len(ds) > 0 {
		return pkgScope, attributeToMemberFiles(pkg, ds) // R-04-PARAM-4: resolving would not end
	}
	if universe != nil {
		if sym := universe.Lookup("Iterator"); sym != nil && sym.Type != nil && sym.Type.Kind == TkContract {
			cr.IteratorContract = sym.Type
		}
	}
	r := &resolver{
		file:     f,
		cr:       cr,
		scope:    pkgScope,
		loader:   loader,
		declFile: buildDeclFileMap(pkg),
		universe: universe,
		unitPkg:  unitPackageName(pkg),
	}
	r.isProvider = len(pkg.Provides) > 0
	for _, d := range f.Decls {
		if gw, ok := d.(*parse.GatewayDecl); ok && len(gw.Provides) > 0 {
			r.isProvider = true
		}
		r.collect(d, pkgScope)
	}
	// A file whose unit is a gateway may carry its `use` clauses at file
	// level, ahead of `gateway X is` (R-12-PRELUDE-5).
	hasGateway, hasOther := false, false
	for _, d := range f.Decls {
		switch d.(type) {
		case *parse.GatewayDecl:
			hasGateway = true
		case *parse.UseDecl:
		default:
			hasOther = true
		}
	}
	gatewayFile := hasGateway && !hasOther
	if ops := r.listOperationsScope(pkg, pkgScope); ops != nil {
		// String's List operations, available wherever String is
		// (R-03-STRING-1): behind the unit's own names and imports
		r.listOps = ops
		cr.ListOps = ops
		if !usesPackage(f, "Collections") {
			pkgScope.Imports = append(pkgScope.Imports, ops)
		}
	}
	for _, d := range f.Decls {
		r.currentFile = r.declFile[d]
		if _, ok := d.(*parse.UseDecl); ok && gatewayFile {
			r.inGateway++
			r.resolve(d, pkgScope)
			r.inGateway--
			continue
		}
		r.resolve(d, pkgScope)
	}
	r.currentFile = nil
	r.finishClassFields()
	r.finishUnions()
	r.checkReferenceSyntaxNeedsMemory(pkg)
	r.eraseUnits(f) // R-02-UNIT-11: the checker sees the program without its unit operands
	return pkgScope, attributeToMemberFiles(pkg, r.diags)
}

// listOperationsScope is the scope of List's public operations, the
// functions of Collections' `class List(T)` (§17.1.1), which a String has
// wherever String is, without `use Collections` (R-03-STRING-1: String is
// Core's name for List(CodePoint); naming List itself still needs the
// `use`). nil for Collections itself and for the runtime units, which
// hold no Lists of their own the library could serve.
func (r *resolver) listOperationsScope(pkg *parse.Package, parent *Scope) *Scope {
	if r.loader == nil || r.cr.RuntimeUnit || pkg.Name == "Collections" || strings.HasPrefix(pkg.Name, "Collections.") {
		return nil
	}
	syms, err := r.loader.LoadPackage([]string{"Collections"})
	if err != nil {
		return nil
	}
	ops := NewScope(ScopePackage, parent, nil)
	for name, ss := range syms {
		if name == "" || name[0] < 'a' || name[0] > 'z' {
			continue // an operator or a type: Core's own
		}
		for _, s := range ss {
			if s == nil || s.Kind != SymFunction || s.Provided || s.Visibility != Public || s.Type == nil ||
				s.Type.Kind != TkFunc || len(s.Type.Params) == 0 {
				continue
			}
			if p0 := LibraryCollectionView(s.Type.Params[0]); p0 == nil || p0.Kind != TkSequence {
				continue // a Set's, a Map's or a PriorityQueue's
			}
			clone := *s
			clone.Scope = ops
			ops.Symbols[name] = append(ops.Symbols[name], &clone)
		}
	}
	if len(ops.Symbols) == 0 {
		return nil
	}
	return ops
}

// usesPackage reports whether the file says `use name` anywhere: at file
// level, in a package or in a gateway.
func usesPackage(f *parse.File, name string) bool {
	var walk func(ds []parse.Node) bool
	walk = func(ds []parse.Node) bool {
		for _, d := range ds {
			switch x := d.(type) {
			case *parse.UseDecl:
				if len(x.Path) == 1 && x.Path[0].Name == name {
					return true
				}
			case *parse.PackageDecl:
				if walk(x.Decls) {
					return true
				}
			case *parse.GatewayDecl:
				if walk(x.Decls) {
					return true
				}
			}
		}
		return false
	}
	return walk(f.Decls)
}

// buildDeclFileMap returns a Decl→File mapping for every top-level
// package member in pkg. For a multi-file package the file pointer
// comes from each PackageEntry; for a program-unit (single-file)
// input, every top-level Decl in Files[0] maps to Files[0]. The map
// is consulted by collectNamed to tag each Symbol with its origin
// file, which underlies brief-17 stage 4's cross-file private
// enforcement.
func buildDeclFileMap(pkg *parse.Package) map[parse.Node]*parse.File {
	m := map[parse.Node]*parse.File{}
	if pkg.IsProgramUnit {
		if len(pkg.Files) > 0 {
			f := pkg.Files[0]
			for _, d := range f.Decls {
				m[d] = f
				addNestedDeclFiles(m, d, f)
			}
		}
		return m
	}
	for _, e := range pkg.Public {
		m[e.Decl] = e.File
		addNestedDeclFiles(m, e.Decl, e.File)
	}
	for _, e := range pkg.Internal {
		m[e.Decl] = e.File
		addNestedDeclFiles(m, e.Decl, e.File)
	}
	for _, e := range pkg.Private {
		m[e.Decl] = e.File
		addNestedDeclFiles(m, e.Decl, e.File)
	}
	return m
}

// addNestedDeclFiles maps the declarations nested in a class to the class's
// file, so a type nested in the class resolves on demand from a reference
// written ahead of it (`root: @Node` before `group Node`, finding #992), as a
// package member does (resolveTypeDeclEarly).
func addNestedDeclFiles(m map[parse.Node]*parse.File, d parse.Node, f *parse.File) {
	if pd, ok := d.(*parse.PackageDecl); ok {
		for _, n := range pd.Decls {
			if _, mapped := m[n]; !mapped {
				m[n] = f
			}
			addNestedDeclFiles(m, n, f)
		}
		return
	}
	cd, ok := d.(*parse.ClassDecl)
	if !ok {
		return
	}
	for _, ms := range [][]parse.Node{cd.Private, cd.Public} {
		for _, n := range ms {
			m[n] = f
			addNestedDeclFiles(m, n, f)
		}
	}
}

// PackageLoader is the driver's hook for on-demand stdlib compile.
// LoadPackage receives a dotted use path (e.g. ["Collections", "Map"]),
// locates the corresponding .brava file under the driver's stdlib
// directory, runs it through the full compile pipeline, and returns
// its public top-level symbols. On failure the loader returns a
// *LoadError describing the diagnostic the resolver should emit
// (E_USE_CYCLE, E_USE_NOT_FOUND, etc.); other errors are reported by
// the resolver as a generic E_USE_FAILED.
type PackageLoader interface {
	LoadPackage(path []string) (map[string][]*Symbol, error)
}

// LoadError is the structured error a PackageLoader returns when it
// wants the resolver to emit a specific diagnostic code. When
// Warning is true the resolver routes to warnf instead of errorf —
// the lenient-loader paths (W_USE_NOT_FOUND / W_USE_FAILED) use
// this so the program still compiles while signalling the issue
// (brief 14 stage 6 Q6 step 1; step 2 flips them to errors).
type LoadError struct {
	Code    string
	Message string
	Warning bool
}

func (e *LoadError) Error() string {
	if e == nil {
		return "<nil LoadError>"
	}
	return e.Code + ": " + e.Message
}

// resolver holds the per-file state needed by both passes. The scope
// field is the "current" scope, updated as the resolver descends into
// function bodies, classes, and blocks.
type resolver struct {
	// unitRefs: the unit and scale names used as expressions
	// (R-02-UNIT-5, R-02-SCALE-2), each with its symbol; eraseUnits
	// removes them.
	unitRefs map[parse.Expr]*Symbol
	// paramUnitRefs: each `U'unit` (R-02-UNIT-12), the unit operand of
	// the type parameter U, with U's symbolic unit; eraseUnits removes it
	// like a unit name.
	paramUnitRefs map[parse.Expr]*Unit
	// toInfos: each conversion `x to U` with its unit and, for a static
	// x, its value (noteToExpr); eraseUnits rewrites them.
	toInfos map[*parse.ToExpr]*toInfo
	// calleeMembers marks the MemberExpr callees of calls (`x.f(...)`):
	// only a call names a function through a value receiver, so only a
	// callee member is checked against hidden imported functions
	// (finding #533: a field read `c.f` is not a function reference).
	calleeMembers map[*parse.MemberExpr]bool
	// countAttrBounds records each range bound `Count'last` & co. already
	// rejected (R-02-COUNT-9), so a bound read twice reports once.
	countAttrBounds map[*parse.AttrExpr]bool
	// rangeDeclReported records each integer range type (by its lower
	// bound) whose bounds R-02-INT_RANGE-7 already rejected, so a type
	// resolved twice reports once.
	rangeDeclReported map[parse.Expr]bool
	// inCtor is true while resolving a constructor body (§7.4).
	inCtor bool
	file   *parse.File
	cr     *CheckResult
	scope  *Scope
	diags  []diag.Diagnostic
	loader PackageLoader
	// declFile maps each top-level package-member Decl back to the
	// *parse.File it was parsed from. Built from pkg.Public/Internal/
	// Private (and Files[0].Decls for program-units) in
	// ResolveWithLoader. collectNamed reads it to tag every Symbol
	// with its origin file (brief-17 stage 3); the resolver's
	// currentFile tracker compares against this field to fire
	// E_VISIBILITY_PRIVATE_CROSS_FILE (brief-17 stage 4).
	declFile map[parse.Node]*parse.File
	// currentFile is the source file of the top-level Decl the
	// resolver is currently walking. Updated as resolve() enters
	// each top-level package member; consulted by the cross-file
	// private visibility check at every name-resolution site.
	currentFile *parse.File
	// dslPermissive >0 inside the argument of a Query DSL combinator
	// call (`xs.where(score > 0)`). Bare identifiers that fail to
	// resolve inside such an arg are treated as element-field
	// references rather than unresolved names — the type checker /
	// lowerer apply the per-element binding. Stack-counted so nested
	// calls of non-DSL methods inside a DSL arg still emit normally.
	dslPermissive int
	// dslReceivers is the stack of source-collection symbols for the
	// enclosing DSL combinator chains (one entry per dslPermissive level;
	// nil when the receiver is not a plain identifier). Used to reject a
	// member access on the chain's own receiver — `xs.where(xs.field …)` —
	// which is malformed (the element is named by a bare field or an
	// alias, never by the source-collection identifier) and otherwise
	// compiles and crashes (#294).
	dslReceivers []*Symbol
	// queryBinders are the `.from` names of the query chains whose
	// arguments are being resolved, outermost first: a nested chain's
	// binder must not reuse one (R-11-SHADOW-1, R-09-QUERY-3).
	queryBinders []string
	// inGateway >0 while the resolver walks a gateway's `use` clauses,
	// or the file-level `use` clauses of a file whose unit is a gateway:
	// the only places `use Hardware` is legal (R-12-PRELUDE-5).
	inGateway int
	// universe is the scope BuildUniverse returned; its Packages map
	// holds the compiler-built packages a `use` clause binds.
	universe *Scope
	// isProvider is set when the unit is a provider (`package P provides
	// C` or `gateway G provides C`, §12.14): its own functions realise
	// the consumer's `is separate` slots, so a slot and its realisation
	// are one meaning (checkNameAmbiguous).
	isProvider bool
	// unitPkg is the dotted name of the package being resolved (the
	// program's name for a program unit): the qualifier of the identity
	// of each unit and scale it declares (UnitKey).
	unitPkg string
	// unions lists every union of existing types (`A | B`) resolved in
	// this pass. A member type may be declared after the union, so the
	// member types are (re)bound and the declaration rules checked once
	// every declaration has been resolved (finishUnions).
	unions []pendingUnion
	// unresolvedTypeSeen dedupes E_UNRESOLVED_IDENTIFIER for a type name:
	// one type expression may be resolved more than once (finding #500).
	unresolvedTypeSeen map[*parse.NamedType]bool
	// typeDeclStarted marks the type, subtype and group declarations whose
	// resolution has begun, so one referenced before its declaration is
	// resolved on demand exactly once (finding #500).
	typeDeclStarted map[parse.Node]bool
	// classTypeDone marks the classes whose type and fields are made
	// (resolveClassType), early or in declaration order.
	classTypeDone map[*parse.ClassDecl]bool
	// classFields are the classes finishClassFields types again.
	classFields []pendingClassFields
	// unionFields are the unions finishClassFields types again.
	unionFields []pendingUnionFields
	// listOps is the scope of List's operations every unit has
	// (listOperationsScope, R-03-STRING-1); a unit that says `use
	// Collections` has them through that import, not this scope.
	listOps *Scope
}

// pendingUnion is one `A | B` declaration awaiting finishUnions.
type pendingUnion struct {
	ti    *TypeInfo
	body  *parse.UnionTypeBody
	scope *Scope
}

// resolveTypeDeclEarly resolves, on demand, a type, subtype or group
// declaration of this unit that a type expression names before the
// declaration's own turn in the resolve pass. Without it a reference
// ahead of the declaration — a public function's local of a group
// declared in the package's private zone, a field of a group declared
// later — read the still-unset symbol type as BadType: the value went
// untyped and every type rule (E_FIELD_WRITE among them) skipped it
// (finding #500). A declaration already in progress (a self-reference
// through `@`) keeps today's BadType.
// namesakeType maps the package symbol a `use P` introduces to the type
// the package declares under its own name (`use Task` binds `Task` as the
// package, which shadows the imported class `Task(T)`; in a type position
// the name means that class, finding #882). Any other symbol is returned
// unchanged.
func namesakeType(sym *Symbol) *Symbol {
	if sym == nil || sym.Kind != SymPackage || sym.Members == nil {
		return sym
	}
	for _, m := range sym.Members.Symbols[sym.Name] {
		if m != nil && m.Kind == SymType {
			return m
		}
	}
	return sym
}

func (r *resolver) resolveTypeDeclEarly(sym *Symbol) {
	if sym == nil || sym.Kind != SymType || sym.Scope == nil || sym.Decl == nil {
		return
	}
	if cd, ok := sym.Decl.(*parse.ClassDecl); ok {
		// a class: its type and fields (resolveClassType); its members
		// resolve in their own turn
		f, own := r.declFile[cd]
		if !own || r.classTypeDone[cd] {
			return
		}
		saved := r.currentFile
		r.currentFile = f
		r.resolveClassType(cd, sym.Scope)
		r.currentFile = saved
		return
	}
	switch sym.Decl.(type) {
	case *parse.TypeDecl, *parse.SubtypeDecl, *parse.GroupDecl:
	default:
		return
	}
	f, own := r.declFile[sym.Decl]
	if !own || r.typeDeclStarted[sym.Decl] {
		return
	}
	saved := r.currentFile
	r.currentFile = f
	r.resolve(sym.Decl, sym.Scope)
	r.currentFile = saved
}

// resolveClassType makes a class declaration's type and its fields, once:
// in declaration order, or on demand from a type expression written ahead
// of it (resolveTypeDeclEarly), as a group's (finding #500): a method
// signature naming a class declared later in the unit read the unset
// symbol type as BadType, and the value it typed went untyped.
func (r *resolver) resolveClassType(d *parse.ClassDecl, scope *Scope) {
	saved := r.scope
	r.scope = scope
	defer func() { r.scope = saved }()
	if r.classTypeDone[d] {
		return
	}
	if r.classTypeDone == nil {
		r.classTypeDone = make(map[*parse.ClassDecl]bool)
	}
	r.classTypeDone[d] = true
	class := &TypeInfo{Kind: TkClass}
	class.ContractNames = classContractClosure(d, scope)
	class.ClassName = d.Name.Name
	class.DeclaresNoField = true
	for _, m := range append(append([]parse.Node{}, d.Public...), d.Private...) {
		if _, ok := m.(*parse.TypedVarDecl); ok {
			class.DeclaresNoField = false
		}
	}
	// The class's symbol has its type before its fields resolve, so a
	// field naming the class, or a type that names it back (a union of
	// it, HtmlElement's Node), is typed by the class itself, as a group's
	// is (finding #992).
	if sym := r.cr.Symbols[d]; sym != nil {
		sym.Type = class
	}
	inner := r.cr.Scopes[d]
	if inner == nil {
		inner = NewScope(ScopeClass, scope, d)
		r.cr.Scopes[d] = inner
	}
	// Populate Fields from private TypedVarDecl members. A field's
	// type resolves in the class's own scope, so a group or type
	// nested in the class (declared before or after the field) is
	// visible to it.
	savedScope := r.scope
	r.scope = inner
	// A generic class's field types name its type parameters
	// (`items: List(T)`): bind them for the fields, as for a group,
	// so the field types carry TkTypeParam, not TkBad (finding #594:
	// `q.items[1]` in PriorityQueue(T) read an untyped element).
	if len(d.Params) > 0 {
		r.rejectTypeListUnits(d.Params, "class "+d.Name.Name)
		tp := NewScope(ScopeBlock, inner, d)
		for _, p := range d.Params {
			tp.Define(&Symbol{
				Name: p.Name.Name, Kind: SymTypeParam,
				Decl: d,
				Type: &TypeInfo{Kind: TkTypeParam, ParamName: p.Name.Name},
			})
		}
		r.scope = tp
	}
	fieldScope := r.scope
	pending := false
	for _, m := range d.Private {
		if f, ok := m.(*parse.TypedVarDecl); ok {
			ft := r.resolveTypeExpr(f.Typ)
			class.Fields = append(class.Fields, Field{
				Name: f.Name.Name,
				Type: ft,
			})
			pending = pending || mentionsBadType(ft, 0)
		}
	}
	r.scope = savedScope
	if pending {
		// a field naming a declaration whose own resolution was under
		// way (a union whose variant names this class): typed again once
		// every declaration is (finishClassFields)
		r.classFields = append(r.classFields, pendingClassFields{d: d, ti: class, scope: fieldScope})
	}
	r.refreshClassInstances(class)
}

// refreshClassInstances makes again, over the whole class, every
// instance of class made while its fields were (`kids:
// List(Parser(Match))`), in place (one TypeInfo per instance).
func (r *resolver) refreshClassInstances(class *TypeInfo) {
	// An instance of the class its own fields name (`kids:
	// List(Parser(Match))`) was made while the fields were: made again
	// over the whole class, in place (one TypeInfo per instance).
	for _, inst := range r.cr.Instances[class] {
		names := paramNames(r.cr, class)
		subst := make(map[string]*TypeInfo, len(inst.Params))
		for i, a := range inst.Params {
			if i < len(names) {
				subst[names[i]] = a
			}
		}
		fresh := cloneTypeInfo(class)
		fresh.Params = inst.Params
		fresh.InstanceOf = class
		substituteFields(fresh, subst)
		*inst = *fresh
	}
}

// pendingClassFields is a class whose fields are typed again by
// finishClassFields.
type pendingClassFields struct {
	d     *parse.ClassDecl
	ti    *TypeInfo
	scope *Scope
}

// finishClassFields types again, once every declaration is resolved, the
// fields of a class that named a declaration still under way (a union
// whose variant names the class back: Html's Node and HtmlElement).
func (r *resolver) finishClassFields() {
	saved := r.scope
	defer func() { r.scope = saved }()
	for _, pu := range r.unionFields {
		r.scope = pu.scope
		for i, m := range pu.body.Members {
			uc := &pu.ti.Cases[i]
			for j, f := range m.Fields {
				if j < len(uc.Fields) && mentionsBadType(uc.Fields[j].Type, 0) {
					uc.Fields[j].Type = r.resolveTypeExpr(f.Typ)
				}
			}
		}
		r.refreshClassInstances(pu.ti)
	}
	for _, pc := range r.classFields {
		r.scope = pc.scope
		k := 0
		for _, m := range pc.d.Private {
			f, ok := m.(*parse.TypedVarDecl)
			if !ok {
				continue
			}
			if k < len(pc.ti.Fields) && mentionsBadType(pc.ti.Fields[k].Type, 0) {
				pc.ti.Fields[k].Type = r.resolveTypeExpr(f.Typ)
			}
			k++
		}
		r.refreshClassInstances(pc.ti)
	}
}

// pendingUnionFields is a union of variants whose payload fields are
// typed again by finishClassFields.
type pendingUnionFields struct {
	body  *parse.UnionTypeBody
	ti    *TypeInfo
	scope *Scope
}

// mentionsBadType reports a type naming BadType at any depth.
func mentionsBadType(t *TypeInfo, depth int) bool {
	if t == nil || depth > 8 {
		return false
	}
	if t.Kind == TkBad {
		return true
	}
	if t.Elem != nil && mentionsBadType(t.Elem, depth+1) {
		return true
	}
	if t.Value != nil && mentionsBadType(t.Value, depth+1) {
		return true
	}
	for _, p := range t.Params {
		if mentionsBadType(p, depth+1) {
			return true
		}
	}
	return false
}

// unresolvedTypeName reports a single-segment type name that names no
// visible declaration (finding #500; R-11-TYPEPARAM-3, ruling R33/R50):
// a type position never reads an unknown name as a placeholder. A single
// capital letter is a type parameter (R-11-TYPEPARAM-3, ruling R50) and
// stays tolerated where no signature bound it: generic group and class
// bodies bind their parameters by writing them.
func (r *resolver) unresolvedTypeName(t *parse.NamedType, name string) {
	if len(name) == 1 && name[0] >= 'A' && name[0] <= 'Z' {
		return
	}
	// Names a later rule diagnoses more precisely: a contract in a type
	// position (E_TYPE, R-06-STD-3) and the library spelling of Integral
	// (E_UNIVERSAL_INTEGER_NAME, R-02-COUNT-14).
	if contractNames[name] || name == "UniversalInteger" {
		return
	}
	if r.unresolvedTypeSeen == nil {
		r.unresolvedTypeSeen = make(map[*parse.NamedType]bool)
	}
	if r.unresolvedTypeSeen[t] {
		return
	}
	r.unresolvedTypeSeen[t] = true
	r.errorf(parse.NodeSpan(t), "E_UNRESOLVED_IDENTIFIER",
		"unresolved type name %q: no type of that name is declared or imported", name)
}

// isQueryDSLMethod reports whether name is a Query DSL combinator
// that takes an implicit element-bound predicate / projection in its
// argument position. Names mirror the §17.2 Query surface.
func isQueryDSLMethod(name string) bool {
	switch name {
	case "where", "select", "order_by", "order_by_descending", "then_by",
		"group_by", "to_collection",
		"min_by", "max_by",
		"any", "all",
		"take_while", "skip_while",
		"distinct_by", "flat_map":
		return true
	}
	return false
}

func (r *resolver) errorf(span diag.Span, code, format string, args ...any) {
	r.diags = append(r.diags, diag.Diagnostic{
		File:     r.file.Name,
		Span:     span,
		Severity: diag.Error,
		Code:     code,
		Message:  fmt.Sprintf(format, args...),
	})
}

func (r *resolver) warnf(span diag.Span, code, format string, args ...any) {
	r.diags = append(r.diags, diag.Diagnostic{
		File:     r.file.Name,
		Span:     span,
		Severity: diag.Warning,
		Code:     code,
		Message:  fmt.Sprintf(format, args...),
	})
}

// checkShadow enforces R-11-SHADOW-1 (§11.3.1): a local declaration
// must not reuse a name already visible in an enclosing function or
// block scope — a function parameter, an outer block local, or a
// declaration-section local. Walks the parent chain of the scope the
// new name is about to be defined in, considering only Function and
// Block scopes (a same-scope collision is a duplicate-declaration, not
// shadowing; package/class/universe names are deliberately not treated
// as shadow targets — the §11.3.1 examples are function-local, and
// flagging globals would reject locals merely sharing a stdlib name).
// The discard sink `_` never shadows. Emits E_SHADOW on the first hit.
func (r *resolver) checkShadow(scope *Scope, name string, span diag.Span) {
	if name == "" || name == "_" {
		return
	}
	for cur := scope.Parent; cur != nil; cur = cur.Parent {
		if cur.Kind != ScopeFunction && cur.Kind != ScopeBlock {
			break
		}
		if syms, ok := cur.Symbols[name]; ok && len(syms) > 0 {
			r.errorf(span, "E_SHADOW",
				"declaration of %q shadows a name already visible in an enclosing scope (R-11-SHADOW-1)",
				name)
			return
		}
	}
}

// holdsCallable reports whether a call of s's name may call s itself: any
// symbol but a value (local, parameter, field) whose declared type is known
// and holds no function value.
func holdsCallable(s *Symbol) bool {
	switch s.Kind {
	case SymVariable, SymParameter, SymField:
	default:
		return true
	}
	t := s.Type
	if t != nil && t.Kind == TkRef {
		t = t.Elem
	}
	if t == nil {
		return true // not known yet: no guess
	}
	switch t.Kind {
	case TkFunc, TkBad, TkTypeParam:
		return true
	}
	return false
}

// isQueryChainOp reports whether name is any §9.6 query chain operation
// — combinator, element binder, or terminal. Used to enforce that
// `.from` is the first operation in its chain: its receiver must be the
// source iterable, not another chain op.
func isQueryChainOp(name string) bool {
	switch name {
	case "from",
		"where", "select", "order_by", "order_by_descending", "then_by",
		"then_by_descending", "group_by", "min_by", "max_by", "any", "all",
		"take_while", "skip_while", "distinct_by",
		"take", "skip", "reverse", "distinct",
		"to_list", "to_set", "to_sequence", "to_collection",
		"first", "first_or", "count", "sum", "average", "min", "max",
		"single", "flat_map", "reduce", "zip", "chunk", "union":
		return true
	}
	return false
}

// resolveQueryFromBinder validates the §9.6.3 `.from(name)` query
// element binder. The arguments are binding occurrences — fresh element
// names scoped to the remainder of the chain — so they are not
// value-resolved. Enforced here: `.from` is the first operation in its
// chain (and therefore at most one per chain); each argument is a bare
// lc_id that does not shadow a name already visible in an enclosing
// function/block scope; arity follows the source shape (§9.6.3 rule 4
// / finding #302 — a Map source takes the two-binder `.from(k, v)`
// form, every other Iterable exactly one binder).
func (r *resolver) resolveQueryFromBinder(x *parse.CallExpr) {
	mem := x.Func.(*parse.MemberExpr) // caller checked this is a `.from` call
	// First position: the receiver must be the source iterable, not
	// another chain op. A second `.from` is caught here too — its
	// receiver is a `.from` call.
	if recv, ok := mem.Object.(*parse.CallExpr); ok {
		if rm, ok := recv.Func.(*parse.MemberExpr); ok && isQueryChainOp(rm.Member.Name) {
			r.errorf(parse.NodeSpan(x), "E_QUERY_FROM_BINDER",
				"`.from` must be the first operation in a query chain (it precedes every step that references the element)")
			return
		}
	}
	if len(x.Args) == 0 {
		r.errorf(parse.NodeSpan(x), "E_QUERY_FROM_BINDER",
			"`.from` requires an element-binder name")
		return
	}
	// §9.6.3 rule 4 (finding #302): a Map source binds its key/value
	// entry with exactly TWO binders (`.from(k, v)`, mirroring
	// `for k, v in map`); every other Iterable takes exactly one. The
	// source kind is read from the receiver identifier's declared type
	// when available; an undeterminable receiver tolerates either
	// arity (the lowering binds by position).
	isMap := false
	known := false
	if recvID, ok := mem.Object.(*parse.IdentExpr); ok {
		if sym := r.cr.Refs[recvID]; sym != nil && sym.Type != nil {
			known = true
			isMap = sym.Type.Kind == TkCollection
		}
	}
	if known && isMap && len(x.Args) != 2 {
		r.errorf(parse.NodeSpan(x), "E_QUERY_FROM_BINDER",
			"a Map query source binds its entry with two binders — `.from(key_name, value_name)` (§9.6.3)")
		return
	}
	if known && !isMap && len(x.Args) > 1 {
		r.errorf(parse.NodeSpan(x), "E_QUERY_FROM_BINDER",
			"`.from` takes a single element binder for a non-Map source (§9.6.3)")
		return
	}
	if !known && len(x.Args) > 2 {
		r.errorf(parse.NodeSpan(x), "E_QUERY_FROM_BINDER",
			"`.from` takes at most two binders (Map key/value form)")
		return
	}
	for i := range x.Args {
		a := &x.Args[i]
		id, ok := a.Value.(*parse.IdentExpr)
		if !ok || a.Name.Name != "" || a.KeyExpr != nil {
			r.errorf(parse.NodeSpan(a.Value), "E_QUERY_FROM_BINDER",
				"`.from` argument must be a bare element-binder name")
			continue
		}
		name := id.Name.Name
		if name == "_" {
			continue
		}
		for _, b := range r.queryBinders {
			if b == name {
				r.errorf(parse.NodeSpan(id), "E_SHADOW",
					"query element binder %q shadows the binder of an enclosing query chain (R-11-SHADOW-1)",
					name)
				break
			}
		}
		for cur := r.scope; cur != nil; cur = cur.Parent {
			if cur.Kind != ScopeFunction && cur.Kind != ScopeBlock {
				break
			}
			if syms, ok := cur.Symbols[name]; ok && len(syms) > 0 {
				r.errorf(parse.NodeSpan(id), "E_SHADOW",
					"query element binder %q shadows a name already visible in an enclosing scope (R-11-SHADOW-1)",
					name)
				break
			}
		}
	}
}

// bindBuiltinPackage binds a compiler-built package (u.Packages) into
// scope the way the loader path binds a stdlib package: its members are
// imported for bare-name use and the package name resolves `P.x`.
func bindBuiltinPackage(scope *Scope, pkg *Symbol) {
	// A multi-file package merges every file's `use` into one scope; the
	// same package imported twice must not make its names ambiguous.
	for _, imp := range scope.Imports {
		if imp == pkg.Members {
			return
		}
	}
	scope.Imports = append(scope.Imports, pkg.Members)
	scope.Define(&Symbol{
		Name: pkg.Name, Kind: SymPackage,
		Visibility: Public, Members: pkg.Members, Imported: true,
	})
}

// builtinPackageOf names the compiler-built, non-implicit package that
// exports name (or is called name), for the suggested-import diagnostic
// (R-12-SUGGEST-1). Empty when no such package does.
func (r *resolver) builtinPackageOf(name string) string {
	if r.universe == nil {
		return ""
	}
	for _, p := range []string{"Memory", "Panic", "Hardware"} {
		pkg := r.universe.Packages[p]
		if pkg == nil {
			continue
		}
		if name == p {
			return p
		}
		// A member also bound flat in the universe is resolvable
		// without the `use`; no hint for it.
		if ss := pkg.Members.Symbols[name]; len(ss) > 0 && r.universe.Lookup(name) == nil {
			return p
		}
	}
	return ""
}

// unresolvedBuiltinName emits E_UNRESOLVED_IDENTIFIER for a name that a
// compiler-built package exports but no `use` brought into scope,
// naming the missing import (R-12-PRELUDE-3, R-12-SUGGEST-1/2). It
// reports whether it fired.
func (r *resolver) unresolvedBuiltinName(name string, span diag.Span) bool {
	p := r.builtinPackageOf(name)
	if p == "" {
		return false
	}
	if p == "Hardware" {
		r.errorf(span, "E_UNRESOLVED_IDENTIFIER",
			"unresolved identifier %q: this name is exported by package `Hardware`, which only a gateway may import with `use Hardware` (R-12-PRELUDE-5)",
			name)
		return true
	}
	r.errorf(span, "E_UNRESOLVED_IDENTIFIER",
		"unresolved identifier %q: this name is exported by package `%s`; add `use %s` to the imports of this file (R-12-PRELUDE-3)",
		name, p, p)
	r.diags[len(r.diags)-1].AddUse = p
	return true
}

// ----------------------------------------------------------------------
// Pass 3 — Collect
// ----------------------------------------------------------------------

// gatewaySourceFunction keeps a runtime stub's Brava signature and contracts
// visible to callers. Symbol-bound foreign externals still use the foreign
// binding record, which carries their linkage and call conventions.
func gatewaySourceFunction(fd *parse.FunctionDecl) bool {
	return fd.Body != nil || fd.IsExternal && len(fd.Locals) == 0
}

// collect registers names from one declaration into the given scope,
// recursing into package/class bodies so nested top-level names are
// also registered.
func (r *resolver) collect(n parse.Node, scope *Scope) {
	switch d := n.(type) {
	case *parse.UseDecl:
		// Use declarations bind a name-alias but create no new symbols
		// at this pass; the real work happens in resolve().
	case *parse.TypeDecl:
		r.collectNamed(scope, d.Name.Name, SymType, d)
		// Register enum variant names as constants so case-pattern
		// idents resolve. We define them directly (not via collectNamed)
		// because they share the same Decl node as the type.
		if et, ok := d.Body.(*parse.EnumType); ok {
			for _, v := range et.Variants {
				sym := &Symbol{Name: v.Name, Kind: SymConstant, Decl: d, Visibility: Public, File: r.declFile[d]}
				// Two enumerations in one scope may share literal names
				// (R-02-ENUM-6, finding #431): keep both; a bare use is
				// resolved by a case scrutinee or rejected as ambiguous.
				if prev := scope.Define(sym); prev != nil && isEnumVariantSym(prev) && prev.Decl != d {
					scope.Symbols[v.Name] = append(scope.Symbols[v.Name], sym)
				}
			}
		}
		// Brief 21 stage 7 (D4a): bind union variant names as
		// SymConstants into the surrounding scope. Mirrors the
		// brief-18 universe-bound SinkOutcome precedent
		// (Continue / Stop / StopSuppressPropagation). Each
		// variant — unit (`Quit`) or constructor (`Ok(value: T)`,
		// `Err(error: E)`) — gets a flat binding so case-pattern
		// idents and constructor calls resolve. The lowerer pulls
		// the discriminant ordinal and constructor shape from the
		// shared Decl node.
		// A union of existing types (`A | B`, R-05-SYNTAX-1) declares
		// no names of its own: its members are the types they name.
		if ut, ok := d.Body.(*parse.UnionTypeBody); ok && ut.VariantList {
			for _, m := range ut.Members {
				sym := &Symbol{
					Name: m.Name.Name, Kind: SymConstant,
					Decl: d, Visibility: Public, File: r.declFile[d],
				}
				scope.Define(sym)
			}
		}
	case *parse.SubtypeDecl:
		r.collectNamed(scope, d.Name.Name, SymType, d)
	case *parse.UnitDecl:
		r.collectNamed(scope, d.Name.Name, SymUnit, d) // R-02-UNIT-1
		r.newUnitSlot(d)
	case *parse.ScaleDecl:
		r.collectNamed(scope, d.Name.Name, SymUnit, d) // R-02-SCALE-1
		r.newUnitSlot(d)
	case *parse.GroupDecl:
		r.collectNamed(scope, d.Name.Name, SymType, d)
	case *parse.ClassDecl:
		r.collectNamed(scope, d.Name.Name, SymType, d)
		// Recurse into nested declarations so they are visible.
		inner := NewScope(ScopeClass, scope, d)
		r.cr.Scopes[d] = inner
		for _, m := range d.Private {
			r.collect(m, inner)
		}
		for _, m := range d.Public {
			r.collect(m, inner)
			// Class-public methods flatten into the surrounding scope
			// so they can be called bare (`make_box(50)` for
			// `Box.make_box`). The symbol's primary binding is in the
			// class's inner scope (cr.Symbols points there); the outer
			// binding shares the same Symbol so overload resolution
			// sees one canonical entry.
			if fn, ok := m.(*parse.FunctionDecl); ok {
				if sym := r.cr.Symbols[fn]; sym != nil {
					scope.Define(sym)
				}
			}
			if fn, ok := m.(*parse.YieldFunctionDecl); ok {
				if sym := r.cr.Symbols[fn]; sym != nil {
					scope.Define(sym)
				}
			}
			if fn, ok := m.(*parse.ExternalFunction); ok {
				if sym := r.cr.Symbols[fn]; sym != nil {
					scope.Define(sym)
				}
			}
		}
	case *parse.ContractDecl:
		r.collectNamed(scope, d.Name.Name, SymContract, d)
		// Contract methods flatten into the surrounding scope so that
		// generic callers can use the bare-name form
		// (`for i in items; acc += weight(i); end for`). Same shape as
		// the class-method flattening above.
		for _, fn := range d.Funcs {
			r.collect(fn, scope)
		}
	case *parse.PackageDecl:
		name := d.Name[len(d.Name)-1].Name
		r.collectNamed(scope, name, SymPackage, d)
		inner := NewScope(ScopePackage, scope, d)
		r.cr.Scopes[d] = inner
		// Wire the SymPackage symbol's Members back to its inner scope
		// so qualified access (`Pkg.member`) resolves structurally
		// through Symbol.Members (brief 18 stage 2). The collectNamed
		// just-defined symbol is the package's own entry.
		if sym := r.cr.Symbols[d]; sym != nil {
			sym.Members = inner
		}
		// Tag each member's visibility so the member-access pass
		// (and downstream visibility checks from BRIEF 2026-10) can
		// enforce R-12-VIS-*. Stage-6 retired the zone slices on
		// PackageDecl in favour of a parallel Visibilities slice
		// indexed alongside Decls.
		for i, m := range d.Decls {
			var v Visibility
			if i < len(d.Visibilities) {
				v = parseToCheckVisibility(d.Visibilities[i])
			}
			r.collectWithVisibility(m, inner, v)
		}
	case *parse.GatewayDecl:
		name := d.Name[len(d.Name)-1].Name
		r.collectNamed(scope, name, SymGateway, d)
		// Every gateway has an inner scope holding its declared surface
		// (types, callbacks, constants, bodied and external functions),
		// exposed as the gateway symbol's Members so `Gw.T`, `Gw.on_x`,
		// `Gw.CONST` and `Gw.f` resolve qualified whatever the gateway
		// holds (§16, R-12-GATEWAY-1). It used to exist only for a gateway
		// with a bodied function or a constant, so a qualified callback
		// type of an external-only gateway silently became BadType.
		if r.cr.Scopes[d] == nil {
			r.cr.Scopes[d] = NewScope(ScopePackage, scope, d)
		}
		if inner := r.cr.Scopes[d]; inner != nil {
			if sym := r.cr.Symbols[d]; sym != nil {
				sym.Members = inner
			}
			for _, m := range d.Decls {
				switch td := m.(type) {
				case *parse.TypeDecl, *parse.GroupDecl, *parse.ClassDecl:
					r.collect(td, inner)
				case *parse.CallbackDecl:
					// §16.4: a callback declares a type, the channel the
					// bridge delivers through.
					r.collect(td, inner)
				}
			}
		}
		// Finding #421: record a symbol per external function so the
		// resolve pass can attach its resolved signature (lowering reads
		// cr.Symbols[fn].Type). Not defined into any scope — gateway call
		// resolution is unchanged.
		for _, fn := range d.Funcs {
			if fn != nil && r.cr.Symbols[fn] == nil {
				r.cr.Symbols[fn] = &Symbol{Name: fn.Name.Name, Kind: SymFunction, Decl: fn, Visibility: Public}
			}
		}
		// Brief 80 / finding #210: a PROVIDER gateway (`gateway X
		// provides P`) supplies real Brava bodies for P's `is separate`
		// slots. Collect them into an inner scope so their bodies resolve
		// and check; external-form Funcs keep their existing collection
		// path. An ordinary gateway's bodied functions (§16.2) are
		// collected the same way so `Gw.f(...)` resolves and the bodies
		// — where Hardware lives — check and lower (finding #497).
		{
			inner := r.cr.Scopes[d]
			for _, m := range d.Decls {
				if fd, ok := m.(*parse.FunctionDecl); ok && gatewaySourceFunction(fd) {
					r.collectNamed(inner, fd.Name.Name, SymFunction, fd)
				}
				// Gateway constants (§16.2): visible to the gateway's bodies
				// and, qualified, to its users (`ArincBus.INVALID_BUS`).
				if cd, ok := m.(*parse.ConstDecl); ok {
					r.collect(cd, inner)
				}
			}
			// The bodies may call the gateway's own `is external`
			// bindings (§16.2): make them visible in the inner scope.
			for _, fn := range d.Funcs {
				if sym := r.cr.Symbols[fn]; sym != nil && len(inner.Symbols[fn.Name.Name]) == 0 {
					inner.Define(sym)
				}
			}
		}
	case *parse.FunctionDecl:
		r.collectNamed(scope, d.Name.Name, SymFunction, d)
	case *parse.YieldFunctionDecl:
		r.collectNamed(scope, d.Name.Name, SymFunction, d)
	case *parse.ExternalFunction:
		r.collectNamed(scope, d.Name.Name, SymFunction, d)
	case *parse.CallbackDecl:
		r.collectNamed(scope, d.Name.Name, SymType, d)
	case *parse.ConstDecl:
		r.collectNamed(scope, d.Name.Name, SymConstant, d)
		// TypedVarDecl and MutableVarDecl appear in two contexts:
		//   1. Inside a class body as fields — NOT registered in the
		//      class scope (they belong to the class's TypeInfo, not
		//      its symbol table, and collide with accessor functions
		//      that legitimately share their name).
		//   2. Inside a function's locals list — handled in
		//      resolveStmt when the function body is walked.
		// In either case, no work at the Collect pass is needed.
	}
}

// collectNamed adds a symbol to the scope and records it in the
// CheckResult.Symbols map. Duplicate non-function names produce an
// error diagnostic. Defaults visibility to Public; package zones
// override via collectWithVisibility.
func (r *resolver) collectNamed(scope *Scope, name string, kind SymbolKind, d parse.Node) {
	sym := &Symbol{Name: name, Kind: kind, Decl: d, Visibility: Public, File: r.declFile[d]}
	if prev := scope.Define(sym); prev != nil {
		r.errorf(parse.NodeSpan(d), "E2000", "duplicate declaration of %q", name)
	}
	r.cr.Symbols[d] = sym
}

// parseToCheckVisibility converts the parse-side Visibility tag
// (carried on PackageDecl.Visibilities after the brief-17 stage 6
// zone-slice retirement) into the check-side enum.
func parseToCheckVisibility(v parse.Visibility) Visibility {
	switch v {
	case parse.VisInternal:
		return Internal
	case parse.VisPrivate:
		return Private
	default:
		return Public
	}
}

// collectWithVisibility walks one package-zone member, registering its
// top-level symbol with the given Visibility and then recursing through
// any nested decls the member exposes (enum variants, package mates).
// Used by the *parse.PackageDecl branch of collect to honour the
// zone-tagging contract introduced by BRIEF 2026-10.
func (r *resolver) collectWithVisibility(n parse.Node, scope *Scope, vis Visibility) {
	r.collect(n, scope)
	// collect() funnels every named decl through collectNamed which
	// hard-codes Public. Walk r.cr.Symbols for the just-registered
	// node and downgrade it to the requested visibility.
	if sym, ok := r.cr.Symbols[n]; ok && sym != nil {
		sym.Visibility = vis
	}
	// The literals of an enumeration and the variants of a union are
	// declared by their type's declaration and live in its zone
	// (R-12-COLL-2, R-12-VIS-PRIVATE, R-12-VIS-INTERNAL): an importer
	// sees them only when the type is public (finding #2321).
	if d, ok := n.(*parse.TypeDecl); ok && vis != Public {
		var names []string
		switch body := d.Body.(type) {
		case *parse.EnumType:
			for _, v := range body.Variants {
				names = append(names, v.Name)
			}
		case *parse.UnionTypeBody:
			if body.VariantList {
				for _, m := range body.Members {
					names = append(names, m.Name.Name)
				}
			}
		}
		for _, name := range names {
			for _, sym := range scope.Symbols[name] {
				if sym != nil && sym.Decl == d && sym.Kind == SymConstant {
					sym.Visibility = vis
				}
			}
		}
	}
}

// ----------------------------------------------------------------------
// Pass 4 — Resolve
// ----------------------------------------------------------------------

// resolve descends into a declaration, linking type references and
// name references to their symbols.
func (r *resolver) resolve(n parse.Node, scope *Scope) {
	saved := r.scope
	r.scope = scope
	defer func() { r.scope = saved }()

	switch n.(type) {
	case *parse.TypeDecl, *parse.SubtypeDecl, *parse.GroupDecl:
		// A type declaration resolves once: on demand from a type
		// reference written ahead of it (resolveTypeDeclEarly), or here
		// in declaration order, whichever comes first (finding #500).
		if r.typeDeclStarted[n] {
			return
		}
		if r.typeDeclStarted == nil {
			r.typeDeclStarted = make(map[parse.Node]bool)
		}
		r.typeDeclStarted[n] = true
	}

	switch d := n.(type) {
	case *parse.UseDecl:
		r.resolveUseDecl(d, scope)
	case *parse.UnitDecl:
		r.checkUnitDecl(d)
	case *parse.ScaleDecl:
		r.checkScaleDecl(d)
	case *parse.TypeDecl:
		r.checkVariantNamesNew(d, scope)
		if d.Measure != nil {
			defer func() {
				var ti *TypeInfo
				if sym := r.cr.Symbols[d]; sym != nil {
					ti = sym.Type
				}
				saved := r.scope
				r.scope = scope
				r.checkTypeMeasure(d, ti) // R-02-UNIT-4, R-02-SCALE-2
				r.scope = saved
			}()
		}
		if sym := r.cr.Symbols[d]; sym != nil {
			_, isEnum := d.Body.(*parse.EnumType)
			if !(isEnum && sym.Type != nil && sym.Type.Kind == TkEnum && !sym.Type.EnumSubset) {
				// An enumeration already resolved early by a subset
				// declared ahead of it (resolveEnumSubset) keeps its
				// TypeInfo so the subset's EnumNames stay shared.
				sym.Type = r.resolveTypeExpr(d.Body)
				if ub, ok := d.Body.(*parse.UnionTypeBody); ok && ub.VariantList && sym.Type != nil && len(sym.Type.Cases) == len(ub.Members) {
					for _, uc := range sym.Type.Cases {
						bad := false
						for _, f := range uc.Fields {
							bad = bad || mentionsBadType(f.Type, 0)
						}
						if bad {
							// a payload naming the union itself (Json's
							// JsonObject(members: Map(String, JsonValue))):
							// typed again once every declaration is
							r.unionFields = append(r.unionFields, pendingUnionFields{body: ub, ti: sym.Type, scope: r.scope})
							break
						}
					}
				}
			}
			if _, isRange := d.Body.(*parse.RangeType); isRange &&
				sym.Type != nil && sym.Type.Kind == TkRange {
				sym.Type.Named = true // R-02-COUNT-8: nominal
			}
			// Bind enum variant symbols to the same TypeInfo so the
			// lowerer can locate the declaring TypeDecl via the
			// variant Symbol's Decl field.
			if et, ok := d.Body.(*parse.EnumType); ok && sym.Type != nil {
				for _, v := range et.Variants {
					// The variant symbol declared by THIS enumeration: a
					// same-named literal of another one keeps its own type
					// (R-02-ENUM-6, finding #431).
					bound := false
					for _, vs := range r.scope.Symbols[v.Name] {
						if vs != nil && vs.Decl == d {
							vs.Type = sym.Type
							bound = true
						}
					}
					if !bound {
						if vs := r.scope.Lookup(v.Name); vs != nil && (vs.Decl == d || !isEnumVariantSym(vs)) {
							vs.Type = sym.Type
						}
					}
				}
			}
		}
	case *parse.SubtypeDecl:
		if d.Measure != nil {
			r.checkSubtypeMeasure(d) // R-02-UNIT-4
		}
		if sym := r.cr.Symbols[d]; sym != nil {
			base := r.resolveTypeExpr(d.Parent)
			// A subtype of a delta or digits type narrows its bounds and
			// keeps its kind, scale and precision (§2.3.1: narrower to
			// wider assignment within a delta or digits chain): it was a
			// TkRange, an integer range read on the word, so
			// `PennyAmount(0.25)` truncated to 0 (r7v-b).
			if d.Low != nil && d.High != nil && base != nil && (base.Kind == TkDecimal || base.Kind == TkReal) {
				nt := *base
				nt.Named = true
				nt.Parent = base
				lo, lok := evalRealBound(d.Low)
				hi, hok := evalRealBound(d.High)
				if lok && hok {
					nt.RealLow, nt.RealHigh, nt.HasRealBounds = lo, hi, true
					nt.ExactLow, _ = evalExactBound(d.Low)
					nt.ExactHigh, _ = evalExactBound(d.High)
				}
				sym.Type = &nt
			} else if d.Low != nil && d.High != nil {
				// If the subtype has explicit range bounds, create a TkRange type.
				ti := &TypeInfo{Kind: TkRange, Named: true}
				if base != nil && base.Kind != TkBad {
					ti.Parent = base
					ti.Unit, ti.Scale = base.Unit, base.Scale // R-02-UNIT-4: a subtype has its base's
				}
				blo, blok := r.resolveRangeBoundBig(d.Low)
				bhi, bhok := r.resolveRangeBoundBig(d.High)
				lv, lok := r.resolveRangeBound(d.Low)
				hv, hok := r.resolveRangeBound(d.High)
				ti.Low, ti.High = lv, hv
				ti.BoundsExact = lok && hok
				sym.Type = ti
				if !r.checkIntRangeBounds(d.Low, d.High, blo, bhi, blok, bhok) {
					sym.Type = BadType
				}
			} else {
				sym.Type = base
			}
		}
	case *parse.GroupDecl:
		group := &TypeInfo{Kind: TkGroup}
		// The group's symbol has its type before its fields resolve, so a
		// field that refers back to the group (`left: @Node`, a recursive
		// group, R-04-NEST-3) is typed as a reference to the group itself:
		// the TypeInfo is cyclic, as the built-in PanicInfo's is (finding
		// #992). The fields are filled in below.
		if sym := r.cr.Symbols[d]; sym != nil {
			sym.Type = group
		}
		// If the group has type parameters, push a temporary scope
		// so field types referencing those parameters resolve to
		// TkTypeParam instead of TkBad.
		// If the group has type parameters, push a temporary scope
		// so field types referencing those parameters resolve to
		// TkTypeParam instead of TkBad.
		origScope := r.scope
		// A group declared inside a generic class (`group Node is value:
		// T`) names the class's type parameters in its fields: they
		// resolve as for the class's own fields (TkTypeParam, not TkBad;
		// finding #977: the lowering instantiates every generic, so a
		// function over such a type is generic in the class's parameters).
		if len(d.Params) == 0 {
			for sc := r.scope; sc != nil; sc = sc.Parent {
				cd, ok := sc.Owner.(*parse.ClassDecl)
				if !ok || sc.Kind != ScopeClass {
					continue
				}
				if len(cd.Params) > 0 {
					tp := NewScope(ScopeBlock, r.scope, d)
					for _, p := range cd.Params {
						pt := &TypeInfo{Kind: TkTypeParam, ParamName: p.Name.Name}
						tp.Define(&Symbol{
							Name: p.Name.Name, Kind: SymTypeParam,
							Decl: cd,
							Type: pt,
						})
						// the nested group is the implicit instance
						// Node(T) over the class's parameters, so every
						// walker of type parameters sees its T (finding
						// #998, R-11-SHADOW-2)
						group.Params = append(group.Params, pt)
					}
					r.scope = tp
				}
				break
			}
		}
		if len(d.Params) > 0 {
			r.rejectTypeListUnits(d.Params, "group "+d.Name.Name)
			tp := NewScope(ScopeBlock, r.scope, d)
			for _, p := range d.Params {
				tp.Define(&Symbol{
					Name: p.Name.Name, Kind: SymTypeParam,
					Decl: d,
					Type: &TypeInfo{Kind: TkTypeParam, ParamName: p.Name.Name},
				})
			}
			r.scope = tp
		}
		for _, f := range d.Fields {
			group.Fields = append(group.Fields, Field{
				Name: f.Name.Name,
				Type: r.resolveTypeExpr(f.Typ),
			})
		}
		r.scope = origScope
		if sym := r.cr.Symbols[d]; sym != nil {
			sym.Type = group
		}
	case *parse.ClassDecl:
		r.resolveClassType(d, scope)
		inner := r.cr.Scopes[d]
		for _, m := range d.Private {
			r.resolve(m, inner)
		}
		for _, m := range d.Public {
			r.resolve(m, inner)
		}
	case *parse.ContractDecl:
		ct := &TypeInfo{Kind: TkContract}
		if sym := r.cr.Symbols[d]; sym != nil {
			sym.Type = ct
		}
		for _, fn := range d.Funcs {
			r.resolve(fn, scope)
		}
	case *parse.PackageDecl:
		inner := r.cr.Scopes[d]
		if inner == nil {
			inner = NewScope(ScopePackage, scope, d)
			r.cr.Scopes[d] = inner
		}
		for _, m := range d.Decls {
			r.resolveMember(m, inner)
		}
	case *parse.GatewayDecl:
		if inner := r.cr.Scopes[d]; inner != nil {
			// The gateway's own `use` clauses first, so its signatures,
			// types and bodies see the imports; `use Hardware` is legal
			// here (R-12-PRELUDE-5).
			r.inGateway++
			for _, m := range d.Decls {
				if u, ok := m.(*parse.UseDecl); ok {
					r.resolveUseDecl(u, inner)
				}
			}
			r.inGateway--
			for _, m := range d.Decls {
				switch td := m.(type) {
				case *parse.TypeDecl, *parse.GroupDecl, *parse.ClassDecl:
					r.resolve(td, inner)
				}
			}
			for _, m := range d.Decls {
				if cb, ok := m.(*parse.CallbackDecl); ok {
					r.resolveCallbackDecl(cb, inner)
				}
			}
			for _, m := range d.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					saved := r.scope
					r.scope = inner
					r.resolve(cd, inner)
					r.scope = saved
				}
			}
		}
		// Finding #421: give every external function a resolved TkFunc
		// signature. Nothing set one for an ordinary gateway, so the
		// lowerer fell back to an AST-only mapping that turned dotted
		// names such as Hardware.Int64 into `ptr`.
		sigScope := scope
		if inner := r.cr.Scopes[d]; inner != nil {
			sigScope = inner
		}
		for _, fn := range d.Funcs {
			sym := r.cr.Symbols[fn]
			if sym == nil || sym.Type != nil {
				continue
			}
			saved := r.scope
			r.scope = sigScope
			ft := &TypeInfo{Kind: TkFunc}
			for _, p := range fn.Params {
				ft.Params = append(ft.Params, r.resolveTypeExpr(p.Typ))
			}
			for _, rt := range fn.Returns {
				ft.Returns = append(ft.Returns, r.resolveTypeExpr(rt))
			}
			r.scope = saved
			sym.Type = ft
		}
		// External funcs have resolved signatures in collect (Step 14).
		// Bodied gateway funcs (provider gateway / §16.8 C-export bodies,
		// finding #210) resolve their bodies in the gateway's inner scope.
		// The gateway's own `use` clauses were bound above, so an imported
		// consumer's types (e.g. `use Sysclock` for the Stamp return type)
		// are in scope for the bodies.
		// Ordinary gateways' bodied functions (§16.2) resolve the same way
		// (finding #497), so their Hardware operations lower.
		if inner := r.cr.Scopes[d]; inner != nil {
			for _, m := range d.Decls {
				if fd, ok := m.(*parse.FunctionDecl); ok && gatewaySourceFunction(fd) {
					r.resolveFunctionDecl(fd, inner)
				}
			}
		}
	case *parse.FunctionDecl:
		r.resolveFunctionDecl(d, scope)
	case *parse.CallbackDecl:
		// Outside a gateway a callback is E_V21_GATEWAY (R-16-DISC-1);
		// typed all the same so later passes see a channel.
		r.resolveCallbackDecl(d, scope)
	case *parse.YieldFunctionDecl:
		// Minimal: resolve parameter and return types.
		for _, p := range d.Params {
			_ = r.resolveTypeExpr(p.Typ)
		}
		if d.YieldTyp != nil {
			_ = r.resolveTypeExpr(d.YieldTyp)
		}
	case *parse.ConstDecl:
		if d.Init != nil {
			r.resolveExpr(d.Init)
		}
		if d.Typ != nil {
			t := r.resolveTypeExpr(d.Typ)
			if sym := r.cr.Symbols[d]; sym != nil {
				sym.Type = t
			}
		}
		// Named number (finding #232, d.Typ == nil): the carrier type is
		// the initialiser's CHECKED type, set during the check pass (where
		// TypeOf is populated) — not here. Leaving sym.Type unset at
		// resolve is correct; uses fold the initialiser via the const
		// folder and commit to the context type.
	case *parse.TypedVarDecl:
		t := r.resolveTypeExpr(d.Typ)
		sym := r.cr.Symbols[d]
		if sym == nil {
			// Function-local: not collected, define now.
			sym = &Symbol{Name: d.Name.Name, Kind: SymVariable, Type: t, Decl: d}
			scope.Define(sym)
			r.cr.Symbols[d] = sym
		} else {
			sym.Type = t
		}
		if d.Init != nil {
			r.resolveExpr(d.Init)
		}
	case *parse.MutableVarDecl:
		t := r.resolveTypeExpr(d.Typ)
		sym := r.cr.Symbols[d]
		if sym == nil {
			// Function-local: not collected, define now.
			sym = &Symbol{Name: d.Name.Name, Kind: SymVariable, Type: t, Mutable: true, Decl: d}
			scope.Define(sym)
			r.cr.Symbols[d] = sym
		} else {
			sym.Type = t
			sym.Mutable = true
		}
		if d.Init != nil {
			r.resolveExpr(d.Init)
		}
	}
}

// resolveUseDecl links a use-clause to its target package scope.
// Three paths in priority order:
//
//  1. Same-file package — symbol was registered in Pass 3 (collect)
//     and its inner scope stored in cr.Scopes; bind it as an import.
//  2. Stdlib package via loader — when a PackageLoader is configured
//     and the use path does not resolve to an in-file symbol, invoke
//     the loader to compile the stdlib file on demand and bind its
//     public symbols.
//  3. Fall through — no loader and no in-file match: silently skip
//     (matches pre-08 single-file behaviour, used by every check_test
//     that constructs a Resolve without a driver loader).
func (r *resolver) resolveUseDecl(u *parse.UseDecl, scope *Scope) {
	if len(u.Path) == 0 {
		return
	}
	// The compiler-built packages have no source. `use Core` is
	// redundant: Core is the implicit prelude (R-12-USE-5). Memory and
	// Panic need their `use` (R-12-PRELUDE-3); Hardware only in a
	// gateway (R-12-PRELUDE-5). String is a Core type, not a package.
	if len(u.Path) == 1 {
		switch name := u.Path[0].Name; name {
		case "Core":
			r.errorf(parse.NodeSpan(u), "E_USE_REDUNDANT",
				"`use Core` is redundant: Core is the implicit prelude (R-12-USE-5)")
			return
		case "String":
			r.errorf(parse.NodeSpan(u), "E_USE_NOT_FOUND",
				"no package `String`: `String` is a Core type, available without a `use` (R-12-USE-5)")
			return
		case "Hardware", "Memory", "Panic":
			if name == "Hardware" && r.inGateway == 0 {
				r.errorf(parse.NodeSpan(u), "E_USE_HARDWARE_OUTSIDE_GATEWAY",
					"`use Hardware` is allowed only in a gateway (R-12-PRELUDE-5)")
				return
			}
			if r.universe != nil {
				if pkg := r.universe.Packages[name]; pkg != nil {
					bindBuiltinPackage(scope, pkg)
					return
				}
			}
		}
	}
	// Path (1) — same-file package walk.
	if sym := scope.Lookup(u.Path[0].Name); sym != nil {
		for _, seg := range u.Path[1:] {
			if sym.Decl == nil {
				sym = nil
				break
			}
			inner := r.cr.Scopes[sym.Decl]
			if inner == nil {
				sym = nil
				break
			}
			sym = inner.Lookup(seg.Name)
			if sym == nil {
				break
			}
		}
		// A package that declares a dotted name (`package Gpu.Tensor`) is
		// bound under its leaf; a `use` names it only by its full name.
		// Package paths are never relative (R-12-HIER-5): `use Tensor`
		// inside Gpu.Tensor is the root package Tensor, not Gpu.Tensor
		// itself, so it falls through to the loader.
		if sym != nil && sym.Kind == SymPackage {
			if pd, ok := sym.Decl.(*parse.PackageDecl); ok && len(pd.Name) > 1 {
				full := make([]string, len(pd.Name))
				for i, id := range pd.Name {
					full[i] = id.Name
				}
				use := make([]string, len(u.Path))
				for i, id := range u.Path {
					use[i] = id.Name
				}
				if strings.Join(full, ".") != strings.Join(use, ".") {
					sym = nil
				}
			}
		}
		// Nor does a `use` name the package it sits in: a merged
		// directory package (Gpu.Tensor) is bound under its leaf
		// (Tensor), and `use Tensor` inside it must reach the root
		// package Tensor, never itself.
		if sym != nil && sym.Kind == SymPackage {
			if own := r.cr.Scopes[sym.Decl]; own != nil {
				for cur := scope; cur != nil; cur = cur.Parent {
					if cur == own {
						sym = nil
						break
					}
				}
			}
		}
		if sym != nil && sym.Kind == SymPackage {
			if pkgScope := r.cr.Scopes[sym.Decl]; pkgScope != nil {
				scope.Imports = append(scope.Imports, pkgScope)
				return
			}
		}
	}
	// Path (2) — driver-provided stdlib loader.
	if r.loader == nil {
		return
	}
	path := make([]string, len(u.Path))
	for i, seg := range u.Path {
		path[i] = seg.Name
	}
	syms, err := r.loader.LoadPackage(path)
	if err != nil {
		var le *LoadError
		if errors.As(err, &le) {
			if le.Warning {
				r.warnf(parse.NodeSpan(u), le.Code, "%s", le.Message)
				return
			}
			r.errorf(parse.NodeSpan(u), le.Code, "%s", le.Message)
		} else {
			r.errorf(parse.NodeSpan(u), "E_USE_FAILED",
				"loading package %q failed: %v", joinPath(path), err)
		}
		return
	}
	// Bind the loaded package as a namespace symbol. Its inner scope
	// holds the package's public top-level symbols; both the package
	// name and dotted access (`Pkg.member`) resolve through it. Each
	// name may carry multiple overloads — re-clone each entry so the
	// importer's overload-resolution sees the full set.
	pkgScope := NewScope(ScopePackage, scope, nil)
	// A compiler-provided export (R-12-PROVIDED-1) is the universe binding
	// of its name: the qualified form finds it among the members, and the
	// bare name, absent from the imported names, resolves to the universe
	// binding itself.
	bare := pkgScope
	for name, ss := range syms {
		clones := make([]*Symbol, 0, len(ss))
		for _, s := range ss {
			if s == nil {
				continue
			}
			clone := *s
			clone.Scope = pkgScope
			clones = append(clones, &clone)
		}
		if len(clones) > 0 {
			pkgScope.Symbols[name] = clones
			if clones[0].Provided && bare == pkgScope {
				bare = NewScope(ScopePackage, scope, nil)
			}
		}
	}
	if bare != pkgScope {
		for name, ss := range pkgScope.Symbols {
			if !ss[0].Provided {
				bare.Symbols[name] = ss
			}
		}
	}
	scope.Imports = append(scope.Imports, bare)
	// Also bind a SymPackage entry in the user's scope so that
	// `Pkg.member` qualified access resolves structurally via
	// Symbol.Members (brief 18 stage 2). The flat-import path above
	// still provides bare-name resolution.
	pkgName := u.Path[len(u.Path)-1].Name
	scope.Define(&Symbol{
		Name: pkgName, Kind: SymPackage,
		Visibility: Public, Members: pkgScope, Imported: true,
	})
}

// resolveMember walks one top-level package-zone member with
// currentFile tagged to its source file. The save/restore pattern
// keeps the resolver re-entrant: nested top-level decls (none exist
// today, but the recursion shape would tolerate them) leave
// currentFile correct for their enclosing member when control returns.
func (r *resolver) resolveMember(m parse.Node, scope *Scope) {
	prev := r.currentFile
	if f := r.declFile[m]; f != nil {
		r.currentFile = f
	}
	r.resolve(m, scope)
	r.currentFile = prev
}

// checkCrossFilePrivate fires E_VISIBILITY_PRIVATE_CROSS_FILE when the
// just-resolved symbol is a `private` declaration in a sibling file of
// the same package (R-12-VIS-PRIVATE-CROSS-FILE, §12.11.4). Lookup
// already filtered imported scopes to Public, so any Private symbol
// returned by Lookup came from this package's pkgScope; comparing
// sym.File against r.currentFile decides whether the access crosses
// the file boundary.
func (r *resolver) checkCrossFilePrivate(sym *Symbol, span diag.Span) {
	if sym == nil || sym.Visibility != Private {
		return
	}
	if sym.File == nil || r.currentFile == nil {
		return
	}
	if sym.File == r.currentFile {
		return
	}
	r.errorf(span, "E_VISIBILITY_PRIVATE_CROSS_FILE",
		"%q is private to %s and is not visible from %s",
		sym.Name, sym.File.Name, r.currentFile.Name)
}

// ownFile returns the declaration a reference from the current file
// means when sym, found first, is private to a sibling file: the
// namesake in the same declaring scope that this file sees, one private
// to this file or not private at all (R-12-MULTIFILE-11: each file's
// references resolve to its own private declaration). Otherwise sym.
func (r *resolver) ownFile(sym *Symbol) *Symbol {
	if sym == nil || sym.Visibility != Private || sym.File == nil || r.currentFile == nil || sym.File == r.currentFile {
		return sym
	}
	for cur := r.scope; cur != nil; cur = cur.Parent {
		syms := cur.Symbols[sym.Name]
		if len(syms) == 0 {
			continue
		}
		return ownFileIn(syms, sym, r.currentFile)
	}
	return sym
}

// noteRefFile records the file of a reference to a function whose
// overload family, in the scope that declares it, holds a private function
// of some file, so overload resolution can leave out the private functions
// of the other files (R-12-MULTIFILE-11, finding #2595).
func (r *resolver) noteRefFile(x *parse.IdentExpr, sym *Symbol) {
	if sym.Kind != SymFunction || sym.Scope == nil || r.currentFile == nil {
		return
	}
	for _, other := range sym.Scope.Symbols[sym.Name] {
		if other != nil && other.Visibility == Private && other.File != nil {
			if r.cr.RefFile == nil {
				r.cr.RefFile = make(map[*parse.IdentExpr]*parse.File)
			}
			r.cr.RefFile[x] = r.currentFile
			return
		}
	}
}

// ownFileIn picks, from the symbols one scope declares under sym's name,
// the first one file sees; sym when there is none.
func ownFileIn(syms []*Symbol, sym *Symbol, file *parse.File) *Symbol {
	for _, other := range syms {
		if other != nil && other != sym && (other.Visibility != Private || other.File == file) {
			return other
		}
	}
	return sym
}

// checkHiddenImport converts a "name unresolved" outcome into a typed
// visibility diagnostic when the name matches an Internal or Private
// symbol on an imported package. Called from resolveExpr on both
// unqualified (IdentExpr) and qualified-member (MemberExpr.Member)
// references so the diagnostic fires whether the user writes `helper()`
// or `Pkg.helper()` after `use Pkg` (BRIEF 11.B.1).
//
// The name resolves to nil through Lookup because Scope.Lookup filters
// imports to Public visibility; the hidden symbol is recoverable via
// Scope.LookupHiddenInImports.
// Returns true if a visibility diagnostic was emitted (the name was
// hidden in an imported package). Callers use this to suppress a
// follow-on E_UNRESOLVED_IDENTIFIER when the visibility error has
// already pinned the real cause.
func (r *resolver) checkHiddenImport(name string, span diag.Span) bool {
	if sym := r.scope.LookupHiddenInImports(name); sym != nil {
		switch sym.Visibility {
		case Internal:
			r.errorf(span, "E_VISIBILITY_INTERNAL",
				"%q is in the internal zone of its package and is not visible to importers",
				name)
			return true
		case Private:
			r.errorf(span, "E_VISIBILITY_PRIVATE",
				"%q is in the private zone of its package and is not visible to importers",
				name)
			return true
		}
	}
	return false
}

func joinPath(path []string) string {
	out := ""
	for i, s := range path {
		if i > 0 {
			out += "."
		}
		out += s
	}
	return out
}

// bindImplicitTypeParams walks the function's parameter, return, and
// yield type expressions and binds every implicit type-parameter name
// it finds into fnScope as a SymTypeParam. A name counts as implicit
// if it appears as a bare-slot parameter (`Row` in
// `function q(c: Connection, Row, sql: String)`), as the name of a
// ConstrainedType (`T: Numeric`), or as a type-position reference that
// the surrounding scope does not bind and whose source-text shape
// matches the type-parameter convention.
func bindImplicitTypeParams(fd *parse.FunctionDecl, fnScope, parent *Scope) {
	define := func(name string) {
		if name == "" {
			return
		}
		if existing := fnScope.Symbols[name]; len(existing) > 0 {
			return
		}
		fnScope.Define(&Symbol{
			Name: name, Kind: SymTypeParam, Decl: fd,
			Type: &TypeInfo{Kind: TkTypeParam, ParamName: name},
		})
	}
	considerName := func(name string) {
		if !looksLikeTypeParam(name) {
			return
		}
		if parent.Lookup(name) != nil {
			return
		}
		define(name)
	}
	var visit func(t parse.TypeExpr)
	visit = func(t parse.TypeExpr) {
		switch tt := t.(type) {
		case *parse.NamedType:
			if len(tt.Name) == 1 {
				considerName(tt.Name[0].Name)
			}
		case *parse.RefType:
			visit(tt.Elem)
		case *parse.ParamType:
			visit(tt.Base)
			for _, a := range tt.Args {
				visit(a)
			}
		case *parse.FuncType:
			for _, p := range tt.Params {
				visit(p)
			}
			for _, r := range tt.Returns {
				visit(r)
			}
		case *parse.ConstrainedType:
			define(tt.Name.Name)
			visit(tt.Constraint)
		}
	}
	for i := range fd.Params {
		p := &fd.Params[i]
		if p.Typ == nil {
			// Bare slot — the parameter's name is the type-param name;
			// a `name: type T` parameter names its letter (R-11-TYPEPARAM-1).
			define(p.TypeParamName())
			continue
		}
		visit(p.Typ)
	}
	for _, rt := range fd.Returns {
		visit(rt)
	}
}

// resolveFuncTypePanics records a function type's `panics` clause on ft
// (R-11-FNTYPE-1). The clause lists catchable panic types, as for an
// `is separate` slot (R-11-SEPARATE-3): a logic- or fatal-class group,
// or a name that is no type in scope, is E_PANICS_CLAUSE. `panics any`
// is legal here (and only here).
func (r *resolver) resolveFuncTypePanics(t *parse.FuncType, ft *TypeInfo) {
	r.resolveEffectClause(t.Panics, ft)
}

// iterEffectBase reports whether the type base names Core's Iterable or
// Iterator contract, the only types that state effects besides a function
// type.
func (r *resolver) iterEffectBase(te parse.TypeExpr, base *TypeInfo) bool {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	leaf := nt.Name[len(nt.Name)-1].Name
	return (leaf == "Iterable" || leaf == "Iterator") && base != nil && base.Kind == TkContract
}

// resolveEffectClause resolves a `panics` clause into the effect fields of
// ft, a function type or an effect-carrying Iterable/Iterator.
func (r *resolver) resolveEffectClause(pc *parse.PanicsClause, ft *TypeInfo) {
	if pc == nil || pc.None {
		return
	}
	if pc.Any {
		ft.FnPanicsAny = true
		return
	}
	for _, te := range pc.Types {
		nt, ok := te.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			r.errorf(parse.NodeSpan(te), "E_PANICS_CLAUSE",
				"a `panics` clause lists panic types by name (R-11-FNTYPE-1, R-11-SEPARATE-3)")
			continue
		}
		leaf := nt.Name[len(nt.Name)-1].Name
		switch {
		case logicPanicGroups[leaf]:
			r.errorf(parse.NodeSpan(te), "E_PANICS_CLAUSE",
				"`panics` lists %s, a logic-class panic: logic panics are proven absent and are never catchable (R-11-FNTYPE-1, R-15-CAT-6)", leaf)
			continue
		case fatalPanicGroups[leaf]:
			r.errorf(parse.NodeSpan(te), "E_PANICS_CLAUSE",
				"`panics` lists %s, a fatal-class panic: fatal faults are never catchable (R-11-FNTYPE-1, R-15-CAT-6)", leaf)
			continue
		case isResourceGroup(leaf):
			ft.FnPanics = append(ft.FnPanics, leaf)
			continue
		}
		if len(nt.Name) == 1 && r.scope.Lookup(leaf) == nil {
			r.errorf(parse.NodeSpan(te), "E_PANICS_CLAUSE",
				"`panics` lists %q, which names no panic type in scope (R-11-FNTYPE-1)", leaf)
			continue
		}
		ft.FnPanics = append(ft.FnPanics, leaf)
		if ti := r.resolveTypeExpr(te); ti != nil && ti.Kind != TkBad {
			ft.FnPanicTypes = append(ft.FnPanicTypes, ti)
		}
	}
}

// checkTypeParamShadow enforces R-11-SHADOW-2: inside a generic class, a
// `type` parameter (R-11-TYPEPARAM-1) may not re-introduce a letter the
// enclosing declaration lists — that letter already denotes the class's
// parameter in every function declared there.
func (r *resolver) checkTypeParamShadow(fd *parse.FunctionDecl, parent *Scope) {
	listed := map[string]bool{}
	for sc := parent; sc != nil; sc = sc.Parent {
		if cd, ok := sc.Owner.(*parse.ClassDecl); ok && sc.Kind == ScopeClass {
			for _, p := range cd.Params {
				listed[p.Name.Name] = true
			}
		}
	}
	if len(listed) == 0 {
		return
	}
	for i := range fd.Params {
		tp := fd.Params[i].TypeParam
		if tp == nil || !listed[tp.Name.Name] {
			continue
		}
		r.errorf(tp.Name.Span, "E_SHADOW",
			"`type` parameter %s of %q re-introduces %s, a type parameter of the enclosing declaration; "+
				"inside it %s already denotes that parameter (R-11-SHADOW-2)",
			tp.Name.Name, fd.Name.Name, tp.Name.Name, tp.Name.Name)
	}
}

// looksLikeTypeParam reports whether name matches the Brava
// type-parameter shape: a single uppercase letter (T, N, K, V, …) or
// two letters with both uppercase. Conservative on purpose — false
// positives cost real-name shadows; false negatives just leave a name
// unresolved.
func looksLikeTypeParam(name string) bool {
	if len(name) == 0 || len(name) > 2 {
		return false
	}
	for i := 0; i < len(name); i++ {
		c := name[i]
		if c < 'A' || c > 'Z' {
			return false
		}
	}
	return true
}

// resolveFunctionDecl creates a scope for the function, registers its
// parameters and locals, and recursively resolves the body.
func (r *resolver) resolveFunctionDecl(fd *parse.FunctionDecl, parent *Scope) {
	if fd.Ctor != nil {
		saved := r.inCtor
		r.inCtor = true
		defer func() { r.inCtor = saved }()
	}
	fnScope := NewScope(ScopeFunction, parent, fd)
	r.cr.Scopes[fd] = fnScope

	// Pre-pass: bind implicit type parameters appearing inside
	// parameter / return types. A "type parameter" name is any
	// identifier that (a) is the name of a ConstrainedType
	// (`T: Numeric`), (b) is the name of a bare-slot parameter
	// (Parameter.Typ == nil), or (c) appears as a type-position
	// reference that the surrounding scope does not bind and whose
	// single-letter Initial-cap shape matches the type-parameter
	// convention (T, N, K, V, …).
	bindImplicitTypeParams(fd, fnScope, parent)
	r.checkTypeParamShadow(fd, parent)

	// Return types are resolved in parent scope.
	returns := make([]*TypeInfo, 0, len(fd.Returns))
	r.scope = fnScope
	for _, rt := range fd.Returns {
		returns = append(returns, r.resolveTypeExpr(rt))
	}
	r.scope = parent

	// Parameters become symbols in the function scope.
	params := make([]*TypeInfo, 0, len(fd.Params))
	r.scope = fnScope
	for i := range fd.Params {
		p := &fd.Params[i]
		pt := BadType
		if p.Typ != nil {
			pt = r.resolveTypeExpr(p.Typ)
		}
		if p.TypeParam != nil && p.TypeParam.Unit != nil {
			// R-11-TYPEPARAM-5 (`to: type E: Approximate unit M * V ** 2`):
			// its names here; its unit in the body and at each call is the
			// checker's (unit_generic.go).
			r.checkUnitExprNames(p.TypeParam.Unit, true,
				fmt.Sprintf("the unit of type parameter %s", p.TypeParam.Name.Name))
		}
		params = append(params, pt)
		// Skip the bare-type-param slot — it has no value-side name
		// to bind (its identifier was already added as a TypeParam by
		// bindImplicitTypeParams).
		if p.Typ == nil {
			continue
		}
		fnScope.Define(&Symbol{
			Name: p.Name.Name, Kind: SymParameter,
			Type: pt, Mutable: p.Mutable, Decl: fd,
		})
	}
	// The invariant clauses of the groups this unit imports (R-04-INV-5).
	if fd.Ctor == nil && fd.InvariantOf == "" {
		parse.AddInvariantClauses(fd, importedInvariantFinder(fnScope))
	}
	// Resolve precondition (`require`) expressions in the function scope
	// so their identifiers link to parameters (cr.Refs). Without this
	// the lowerer's runtime enforcement (finding #194) reads an
	// unresolved parameter as the zero value, and the R-11-REQUIRE-4
	// purity/reference check has nothing to inspect. `require none` /
	// `ensure none` are NoneLit and resolve harmlessly.
	for _, req := range fd.Requires {
		r.resolveExpr(req)
	}
	for _, ens := range fd.Ensures { // finding #426
		r.resolveExpr(ens)
	}
	// An `Integral` parameter is carried at the width its `require`
	// bounds need (integral_courier.go, finding #563).
	// A nested function (§11.6) is its own closure record, called through
	// its function type, whose `Integral` is the 128-bit word (finding
	// #721): its `Integral` parameters and results are that word.
	if nestedFn := parent != nil && (parent.Kind == ScopeBlock || parent.Kind == ScopeFunction); fd.Body != nil && nestedFn && !fd.Yields {
		for i := range fd.Params {
			if p := &fd.Params[i]; p.Typ != nil && params[i] == typeIntegral {
				params[i] = wideIntegral
				if syms := fnScope.Symbols[p.Name.Name]; len(syms) > 0 && syms[0].Kind == SymParameter {
					syms[0].Type = wideIntegral
				}
			}
		}
		for i, rt := range returns {
			if rt == typeIntegral {
				returns[i] = wideIntegral
			}
		}
	}
	if fd.Body != nil && parent != nil && parent.Kind != ScopeBlock && parent.Kind != ScopeFunction {
		bounded := map[string]bool{}
		for i := range fd.Params {
			p := &fd.Params[i]
			if p.Typ == nil {
				continue
			}
			pt := params[i]
			if pt != typeIntegral {
				bounded[p.Name.Name] = pt != nil && (pt.Kind == TkRange || pt.Kind == TkByte)
				continue
			}
			st := r.integralParamStorage(fd, p.Name.Name, bounded)
			bounded[p.Name.Name] = st == typeIntegral
			if st != pt {
				params[i] = st
				if syms := fnScope.Symbols[p.Name.Name]; len(syms) > 0 && syms[0].Kind == SymParameter {
					syms[0].Type = st
				}
			}
		}
		// An `Integral` result is carried the same way, from the
		// `ensure` bounds on f'result (finding #660).
		for i, rt := range returns {
			// An iterator's yield slots and main's exit status keep the
			// 64-bit word.
			if rt == typeIntegral && !fd.Yields && fd.Name.Name != "main" {
				returns[i] = r.integralResultStorage(fd, i+1, len(returns), bounded)
			}
		}
	}
	r.scope = parent

	// Publish the function's type info if this was its declaration.
	if sym := r.cr.Symbols[fd]; sym != nil {
		sym.Type = &TypeInfo{Kind: TkFunc, Params: params, Returns: returns}
	}

	// Local declarations.
	for _, local := range fd.Locals {
		r.resolve(local, fnScope)
	}
	// Body.
	if fd.Body != nil {
		r.resolveBlock(fd.Body, fnScope)
	}
}

// resolveBlock resolves a block of statements in a fresh block scope.
func (r *resolver) resolveBlock(b *parse.Block, parent *Scope) {
	if b == nil {
		return
	}
	bs := NewScope(ScopeBlock, parent, b)
	r.cr.Scopes[b] = bs
	saved := r.scope
	r.scope = bs
	defer func() { r.scope = saved }()
	for _, s := range b.Stmts {
		r.resolveStmt(s, bs)
	}
}

// resolveStmt walks a statement. The resolver is concerned with name
// references inside expressions and with introducing new names from
// typed and mutable var decls.
func (r *resolver) resolveStmt(s parse.Stmt, scope *Scope) {
	switch st := s.(type) {
	case *parse.NestedFuncStmt:
		// §11.6 (R-11-NEST-1): the nested function is visible in the
		// enclosing block; its own scope's parent is that block, so its
		// body sees the enclosing parameters and locals.
		if st.Decl != nil {
			r.collectNamed(scope, st.Decl.Name.Name, SymFunction, st.Decl)
			r.cr.Symbols[st.Decl].File = r.currentFile
			saved := r.scope
			r.resolveFunctionDecl(st.Decl, scope)
			r.scope = saved
		}
	case *parse.NameBindStmt:
		// NameBindStmt covers both fresh-binding (`x = expr` with
		// undeclared `x`) and assignment-to-existing (`x = expr`
		// with prior `mutable x`). The type checker decides at use
		// time which it is. The resolver must therefore look the
		// name up first and, on miss, define a fresh SymVariable in
		// the surrounding scope so subsequent reads of `x` resolve
		// instead of firing the brief 21 stage 6 predicate. `_` LHS
		// is the §1 discard sink and stays silent regardless.
		// MemberExpr / IndexExpr LHS resolve fully — the base must
		// exist.
		if id, ok := st.LHS.(*parse.IdentExpr); ok {
			if id.Name.Name != "_" {
				if sym := r.ownFile(r.scope.Lookup(id.Name.Name)); sym != nil {
					r.cr.Refs[id] = sym
					r.checkCrossFilePrivate(sym, parse.NodeSpan(id))
				} else {
					// R-04-ANNOT-1 / R-11-ANNOT-2 (finding #435): every
					// declaration is annotated, so a statement without `:`
					// assigns an existing variable; an unknown name is an
					// error, not a new variable. (The symbol is still
					// defined so later reads do not cascade.)
					r.errorf(id.Name.Span, "E_UNRESOLVED_IDENTIFIER",
						"assignment to undeclared %q: a declaration carries its type (`%s: T = ...`); a statement without `:` assigns an existing variable (R-04-ANNOT-1)",
						id.Name.Name, id.Name.Name)
					sym := &Symbol{Name: id.Name.Name, Kind: SymVariable, Decl: st}
					scope.Define(sym)
					r.cr.Refs[id] = sym
				}
			}
		} else {
			r.resolveExpr(st.LHS)
		}
		r.resolveExpr(st.RHS)
	case *parse.CompoundAssignStmt:
		r.resolveExpr(st.LHS)
		r.resolveExpr(st.RHS)
	case *parse.DestructureStmt:
		// Multi-value destructure binds each LHS name into the
		// enclosing scope. Follows the NameBindStmt convention:
		// look up first (so `mutable q = 0; q, r = pair()` reuses
		// the existing mutable slot), define fresh SymVariable on
		// miss, leave `_` discard silent (finding #55).
		for i := range st.Names {
			name := &st.Names[i]
			if name.Name == "_" {
				// a discarded target binds nothing; its written type is
				// recorded (the OIR emitter types the value it drops by it,
				// a discarded channel end included)
				if i < len(st.Types) && st.Types[i] != nil && r.cr.TypeOf != nil {
					if t := r.resolveTypeExpr(st.Types[i]); t != nil && t.Kind != TkBad {
						r.cr.TypeOf[st.Types[i]] = t
					}
				}
				continue
			}
			// A typed target declares a fresh local of that type
			// (finding #455), like `name: T = …`.
			if i < len(st.Types) && st.Types[i] != nil {
				sym := &Symbol{Name: name.Name, Kind: SymVariable, Decl: st,
					Type: r.resolveTypeExpr(st.Types[i])}
				scope.Define(sym)
				// The lowerer binds the target in this type; an imported
				// type name (`r: UnitReal, g: Generator = next_real(g)`)
				// is not among the program's own symbols (finding #673).
				if sym.Type != nil && r.cr.TypeOf != nil {
					r.cr.TypeOf[st.Types[i]] = sym.Type
				}
				continue
			}
			if sym := r.scope.Lookup(name.Name); sym != nil {
				// Destructuring into an existing local is a reassignment
				// (finding #241): mark its declaration so the lowerer
				// stack-slots it. Without this the destructure store
				// targets a name with no slot — under the α model where
				// plain locals reassign, `x: T = 0; x, y = f()` would
				// drop the store / emit dominance-invalid IR. Mirrors the
				// NameBindStmt / CompoundAssignStmt marking in
				// ruleImmutableTarget.
				if sym.Kind == SymVariable && sym.Decl != nil {
					if r.cr.ReassignedLocals == nil {
						r.cr.ReassignedLocals = make(map[parse.Node]bool)
					}
					r.cr.ReassignedLocals[sym.Decl] = true
				}
				continue
			}
			// R-11-RET-4: a bare target assigns an existing variable; a
			// new one is declared with its type (`q: T, r = f()`).
			r.errorf(name.Span, "E_TYPE",
				"destructuring target %q is not a declared variable: declare it with its type (`%s: T, ... = ...`, R-11-RET-4)",
				name.Name, name.Name)
			sym := &Symbol{Name: name.Name, Kind: SymVariable, Decl: st}
			scope.Define(sym)
		}
		r.resolveExpr(st.RHS)
	case *parse.IfStmt:
		r.resolveExpr(st.Cond)
		r.resolveBlock(st.Then, scope)
		for _, e := range st.Elsifs {
			r.resolveExpr(e.Cond)
			r.resolveBlock(e.Body, scope)
		}
		r.resolveBlock(st.Else, scope)
	case *parse.CaseStmt:
		r.resolveExpr(st.Subject)
		for _, w := range st.Whens {
			for _, v := range w.Pattern.Values {
				r.resolveExpr(v)
			}
			r.resolveBlock(w.Body, scope)
		}
	case *parse.LoopStmt:
		r.resolveBlock(st.Body, scope)
	case *parse.WhileStmt:
		r.resolveExpr(st.Cond)
		for _, inv := range st.Invariants {
			r.resolveExpr(inv)
		}
		r.resolveBlock(st.Body, scope)
	case *parse.ForStmt:
		// Introduce the loop variable(s) in a fresh block scope.
		bs := NewScope(ScopeBlock, scope, st)
		r.cr.Scopes[st] = bs
		bs.Define(&Symbol{Name: st.Var.Name, Kind: SymVariable, Decl: st})
		if st.Var2.Name != "" {
			bs.Define(&Symbol{Name: st.Var2.Name, Kind: SymVariable, Decl: st})
		}
		for _, v := range st.More {
			bs.Define(&Symbol{Name: v.Name, Kind: SymVariable, Decl: st})
		}
		r.resolveExpr(st.Iter)
		if st.Step != nil {
			r.resolveExpr(st.Step)
		}
		for _, inv := range st.Invariants {
			r.resolveExpr(inv) // the header's scope: the loop variable is not in it
		}
		r.resolveBlock(st.Body, bs)
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			r.resolveExpr(v)
		}
	case *parse.YieldStmt:
		r.resolveExpr(st.Value)
		for _, v := range st.More {
			r.resolveExpr(v)
		}
	case *parse.YieldFromStmt:
		r.resolveExpr(st.Iter)
	case *parse.PanicStmt:
		r.resolveExpr(st.Value)
	case *parse.AssertStmt:
		r.resolveExpr(st.Cond)
		if st.Message != nil {
			r.resolveExpr(st.Message)
		}
	case *parse.ExitWhenStmt:
		if st.Cond != nil {
			r.resolveExpr(st.Cond)
		}
	case *parse.NextWhenStmt:
		if st.Cond != nil {
			r.resolveExpr(st.Cond)
		}
	case *parse.TryStmt:
		// Body sees the surrounding scope only — the panic / info
		// bindings exist only in the handler.
		r.resolveBlock(st.Body, scope)
		// Handler scope binds the panic-value variable (`e` in
		// `when panic(e)`) and the optional info variable (`info` in
		// `when panic(e, info)`) so they resolve inside the handler
		// block or its dispatch case. Without this, references fire
		// E_UNRESOLVED_IDENTIFIER under the activated predicate.
		handlerScope := NewScope(ScopeBlock, scope, st)
		r.cr.Scopes[st] = handlerScope
		if st.PanicVar.Name != "" && st.PanicVar.Name != "_" {
			handlerScope.Define(&Symbol{
				Name: st.PanicVar.Name, Kind: SymVariable, Decl: st,
			})
		}
		if st.InfoVar.Name != "" && st.InfoVar.Name != "_" {
			// Finding #75 M1 — type the handler's `info` binding as
			// PanicInfo so member access (`info.suppressed`, etc.)
			// type-checks against the §15.2 Fields populated on the
			// universe-scope typePanicInfo in universe.go. Without
			// this, the symbol has nil Type, MemberExpr returns BadType,
			// and the lowerer falls through to the runtime field_get
			// path which mismatches brava_rt_panic_info_new's flat
			// layout.
			// The handler's info is Panic.PanicInfo whether or not
			// the unit imports Panic: the binding names no package.
			infoT := typePanicInfo
			handlerScope.Define(&Symbol{
				Name: st.InfoVar.Name, Kind: SymVariable,
				Decl: st, Type: infoT,
			})
		}
		if st.Handler != nil {
			r.resolveBlock(st.Handler, handlerScope)
		}
		if st.HandlerCase != nil {
			saved := r.scope
			r.scope = handlerScope
			r.resolveStmt(st.HandlerCase, handlerScope)
			r.scope = saved
		}
	case *parse.WithStmt:
		bs := NewScope(ScopeBlock, scope, st)
		r.cr.Scopes[st] = bs
		for _, b := range st.Bindings {
			// The initialiser is resolved before its binding is in
			// scope; an annotated binding (R-15-WITH-23) carries its
			// declared type, and `with mutable` marks it Mutable.
			r.resolveExpr(b.Init)
			var t *TypeInfo
			if b.Typ != nil {
				t = r.resolveTypeExpr(b.Typ)
			}
			bs.Define(&Symbol{Name: b.Name.Name, Kind: SymVariable, Type: t,
				Mutable: b.Mutable, Decl: st})
			if b.Pack != nil {
				// A binding of several results (R-15-WITH-31): the first
				// target is defined above, the rest follow in result order.
				if t != nil && r.cr.TypeOf != nil {
					r.cr.TypeOf[b.Typ] = t
				}
				for i := 1; i < len(b.Pack.Names); i++ {
					var ti *TypeInfo
					if b.Pack.Types[i] != nil {
						ti = r.resolveTypeExpr(b.Pack.Types[i])
						if ti != nil && r.cr.TypeOf != nil {
							r.cr.TypeOf[b.Pack.Types[i]] = ti
						}
					}
					bs.Define(&Symbol{Name: b.Pack.Names[i].Name, Kind: SymVariable, Type: ti,
						Mutable: b.PackMutable[i], Decl: st})
				}
			}
		}
		r.resolveBlock(st.Body, bs)
		if st.Fail != nil {
			// the failure arm (R-15-WITH-33) runs instead of the body: the
			// binding does not exist there, so its scope hangs off the
			// enclosing one; `when Err(name)` binds the error, typed by the
			// checker from the initialiser's Result.
			fs := NewScope(ScopeBlock, scope, st.Fail)
			r.cr.Scopes[st.Fail] = fs
			if !st.Fail.None && st.Fail.Var.Name != "" && st.Fail.Var.Name != "_" {
				fs.Define(&Symbol{Name: st.Fail.Var.Name, Kind: SymVariable, Decl: st.Fail})
			}
			r.resolveBlock(st.Fail.Body, fs)
		}
		if st.Handler != nil {
			// `when panic` handler runs after the body unwinds: body
			// locals are out of scope, but the with's resource bindings
			// remain live (release runs after the handler returns).
			hs := NewScope(ScopeBlock, bs, st)
			if st.PanicVar.Name != "" && st.PanicVar.Name != "_" {
				hs.Define(&Symbol{
					Name: st.PanicVar.Name, Kind: SymVariable, Decl: st,
				})
			}
			r.resolveBlock(st.Handler, hs)
		}
	case *parse.SpawnStmt:
		r.resolveBlock(st.Body, scope)
	case *parse.SelectStmt:
		// §13.3: each receive branch binds its annotated variable for its
		// own body (R-13-SELECT-6); a timeout branch binds nothing.
		for i := range st.Branches {
			br := &st.Branches[i]
			bs := NewScope(ScopeBlock, scope, st)
			switch {
			case br.Recv != nil:
				r.resolveExpr(br.Recv)
				var t *TypeInfo
				if br.Typ != nil {
					t = r.resolveTypeExpr(br.Typ)
				}
				bs.Define(&Symbol{Name: br.Var.Name, Kind: SymVariable, Type: t, Decl: st})
			case br.Channel != nil:
				r.resolveExpr(br.Channel)
			}
			if br.Value != nil {
				r.resolveExpr(br.Value)
			}
			if br.Timeout != nil {
				r.resolveExpr(br.Timeout)
			}
			r.resolveBlock(br.Body, bs)
		}
	case *parse.RespondStmt:
		r.resolveExpr(st.Request)
		r.resolveExpr(st.Value)
	case *parse.ExprStmt:
		r.resolveExpr(st.Expr)
	case *parse.TypedVarDecl:
		t := r.resolveTypeExpr(st.Typ)
		if st.CtorField {
			// §7.4: a constructor's field assignment. The value is
			// resolved before the field comes into scope (a field is
			// readable only after the statement that assigns it), and
			// the parser has already reported a parameter or local named
			// like a field (E_SHADOW).
			if st.Init != nil {
				r.resolveExpr(st.Init)
			}
			sym := &Symbol{Name: st.Name.Name, Kind: SymVariable, Type: t, Decl: st}
			scope.Define(sym)
			r.cr.Symbols[st] = sym
			return
		}
		r.checkShadow(scope, st.Name.Name, parse.NodeSpan(st))
		sym := &Symbol{Name: st.Name.Name, Kind: SymVariable, Type: t, Decl: st}
		scope.Define(sym)
		if r.cr.LocalTypes == nil {
			r.cr.LocalTypes = map[parse.Node]*TypeInfo{}
		}
		r.cr.LocalTypes[st] = t
		if t != nil && t != BadType && st.Typ != nil && r.cr.TypeOf != nil {
			// The declared type, for the lowering of a body-level local
			// whose type name it cannot resolve by name alone (an
			// `@Range(Small)`, an imported `@Word64`; FX14).
			if _, seen := r.cr.TypeOf[st.Typ]; !seen {
				r.cr.TypeOf[st.Typ] = t
			}
		}
		if st.Init != nil {
			r.resolveExpr(st.Init)
		}
	case *parse.MutableVarDecl:
		t := r.resolveTypeExpr(st.Typ)
		r.checkShadow(scope, st.Name.Name, parse.NodeSpan(st))
		sym := &Symbol{Name: st.Name.Name, Kind: SymVariable, Type: t, Mutable: true, Decl: st}
		scope.Define(sym)
		r.cr.Symbols[st] = sym // needed by lowerer to determine slot type
		if st.Init != nil {
			r.resolveExpr(st.Init)
		}
	}
}

// resolveExpr walks an expression tree linking name references.
func (r *resolver) resolveExpr(e parse.Expr) {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym := r.ownFile(r.scope.Lookup(x.Name.Name)); sym != nil && r.ctorFieldRead(x, sym) {
			// R-07-CTOR-8: reported; the field is not yet assigned.
		} else if sym != nil && sym.Kind == SymUnit {
			// R-02-UNIT-5, R-02-SCALE-2: a unit or scale name, erased by eraseUnits
			r.noteUnitRef(x, sym)
			r.checkCrossFilePrivate(sym, parse.NodeSpan(x))
			r.checkNameAmbiguous(x.Name.Name, parse.NodeSpan(x)) // R-12-COLL-2: a unit is a name like any other
		} else if sym != nil {
			r.cr.Refs[x] = sym
			r.noteRefFile(x, sym)
			r.checkCrossFilePrivate(sym, parse.NodeSpan(x))
			r.checkNameAmbiguous(x.Name.Name, parse.NodeSpan(x))
		} else if x.Name.Name == "_" {
			// §1 discard sink in a read position. The type checker's
			// ruleDiscardRead emits the targeted E_LEX_RESERVED
			// diagnostic; the resolver stays silent to avoid a
			// duplicate / wrong-code emission. LHS-discard sites
			// never reach this arm (brief 21 stage 3.6 D2b).
		} else if !r.checkHiddenImport(x.Name.Name, parse.NodeSpan(x)) {
			// Brief 21 stage 6: activated the intrinsic-handled
			// predicate at the IdentExpr fall-through arm. The
			// lowerer dispatches a small privileged family
			// (method_address etc.) without a Symbol; everything
			// else is a real unresolved name.
			//
			// Stage 2-3 cleanup is the prerequisite — stdlib
			// `use` repairs (math.brava → use Bits) and corpus
			// `use Math` / `use Bits` / `use StringOps` additions
			// drained the silent-tolerance backlog so this
			// activation lands without B-bucket regression.
			if ioConsoleNames[x.Name.Name] && r.dslPermissive == 0 {
				// Console output is the Io package's (§17.10): name
				// the package and the qualified call.
				r.errorf(parse.NodeSpan(x), "E_UNRESOLVED_IDENTIFIER",
					"unresolved identifier %q: console input and output are in package Io — add `use Io` and call `Io.%s` (§17.10)",
					x.Name.Name, x.Name.Name)
			} else if !isIntrinsicallyResolvedIdent(x.Name.Name) && r.dslPermissive == 0 &&
				!r.unresolvedBuiltinName(x.Name.Name, parse.NodeSpan(x)) {
				r.errorf(parse.NodeSpan(x), "E_UNRESOLVED_IDENTIFIER",
					"unresolved identifier %q", x.Name.Name)
			}
		}
	case *parse.BinaryExpr:
		r.resolveExpr(x.Left)
		r.resolveExpr(x.Right)
	case *parse.UnaryExpr:
		r.resolveExpr(x.X)
	case *parse.ToExpr:
		r.resolveExpr(x.X)
		r.noteToExpr(x) // R-02-UNIT-9: erased by eraseUnits
	case *parse.ConcatExpr:
		r.resolveExpr(x.Left)
		r.resolveExpr(x.Right)
	case *parse.RangeExpr:
		r.resolveExpr(x.Low)
		r.resolveExpr(x.High)
	case *parse.CallExpr:
		r.bindCtorCall(x)             // §7.4: a class-name call selects a constructor
		r.rejectClassQualifiedCall(x) // R-07-STRUCT-8: no `Class.function`
		r.qualifyBareMathCall(x)      // R-12-USE-1: bare `quotient` after `use Math`
		if mem, ok := x.Func.(*parse.MemberExpr); ok {
			if r.calleeMembers == nil {
				r.calleeMembers = map[*parse.MemberExpr]bool{}
			}
			r.calleeMembers[mem] = true
		}
		r.resolveExpr(x.Func)
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			// `use Time` binds `Time` as the package, which shadows the
			// imported group `Time`; a package is not callable, so a call
			// of the name constructs the type the package declares under
			// its own name, as the name means that type in a type
			// position (namesakeType, finding #882)
			if s := r.cr.Refs[id]; s != nil && s.Kind == SymPackage {
				if ty := namesakeType(s); ty != s {
					r.cr.Refs[id] = ty
				}
			}
			// A local, parameter or field that holds no function value is
			// not callable, so a call of its name calls the function of
			// that name (`count: Amount` beside `count(items)`, findings
			// #2253 / #2254): the callee is the innermost function symbol,
			// and every later pass reads it from Refs.
			if s := r.cr.Refs[id]; s != nil && !holdsCallable(s) {
				for _, f := range r.scope.LookupAll(id.Name.Name) {
					if f != nil && (f.Kind == SymFunction || f.Kind == SymBuiltin) {
						r.cr.Refs[id] = f
						break
					}
				}
			}
		}
		if mem, ok := x.Func.(*parse.MemberExpr); ok && mem.Member.Name == "from" {
			// §9.6.3 query element binder. Its arguments are binding
			// occurrences (fresh element names), not value expressions,
			// so they are NOT resolved as identifiers — that would emit
			// E_UNRESOLVED_IDENTIFIER on the freshly-introduced name. The
			// downstream chain resolves element references through the
			// dslPermissive path (and the lowerer binds them against the
			// element). Source-shape arity and chain position are checked
			// in ruleQueryFrom (type pass). Here we enforce that each
			// argument is a bare lc_id and does not shadow a visible name.
			r.resolveQueryFromBinder(x)
			return
		}
		dsl := false
		var dslRecv *Symbol
		if mem, ok := x.Func.(*parse.MemberExpr); ok && isQueryDSLMethod(mem.Member.Name) {
			dsl = true
			// Capture the chain's source-collection symbol when the
			// receiver is a plain identifier, so an arg that accesses a
			// member of that same collection is rejected (#294). x.Func
			// was resolved above, so the receiver ident is bound now.
			if recvID, ok := mem.Object.(*parse.IdentExpr); ok {
				dslRecv = r.cr.Refs[recvID]
			}
		}
		if dsl {
			r.dslPermissive++
			r.dslReceivers = append(r.dslReceivers, dslRecv)
			r.queryBinders = append(r.queryBinders, chainBinder(x))
		}
		for _, a := range x.Args {
			if a.KeyExpr != nil {
				// Finding #192 — a Map-literal composite key
				// (Map(Priority(1) = "x")) must be resolved so its
				// identifiers (the key constructor / type) link; the
				// lowerer otherwise reads an unresolved key as 0.
				r.resolveExpr(a.KeyExpr)
			}
			r.resolveExpr(a.Value)
		}
		if dsl {
			r.dslPermissive--
			r.dslReceivers = r.dslReceivers[:len(r.dslReceivers)-1]
			r.queryBinders = r.queryBinders[:len(r.queryBinders)-1]
		}
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr && p.Expr != nil {
				r.resolveExpr(p.Expr)
			}
		}
	case *parse.MemberExpr:
		r.resolveExpr(x.Object)
		// #294 — inside a Query DSL argument, a member access whose base
		// is the chain's own source collection (`students.where(students.score …)`)
		// is malformed: the element is named by a bare field or an alias,
		// never by the source-collection identifier. Without this it
		// resolves (the base binds to the collection, the missing member is
		// tolerated under dslPermissive) and crashes at runtime. A
		// legitimate nested-collection reference (`enrollments.any(…)`)
		// binds to a different symbol or is a DSL method, so it is exempt.
		if r.dslPermissive > 0 && !isQueryDSLMethod(x.Member.Name) &&
			len(r.dslReceivers) > 0 {
			if recv := r.dslReceivers[len(r.dslReceivers)-1]; recv != nil {
				if objID, ok := x.Object.(*parse.IdentExpr); ok &&
					r.cr.Refs[objID] == recv {
					// A read of a member the collection does not declare
					// (R-04-PROP-1's E_TYPE, as for any undeclared field;
					// finding #625 retired the spec-less
					// E_QUERY_RECEIVER_MEMBER).
					r.errorf(x.Member.Span, "E_TYPE",
						"the query's source collection %q has no field %q; "+
							"inside a query argument name the element by the bare field, `it`, or an alias",
						objID.Name.Name, x.Member.Name)
					return
				}
			}
		}
		// Package-member resolution (brief 18 stage 2). When the
		// object is an IdentExpr resolving to a SymPackage with a
		// populated Members scope, look the member up there. The
		// resolver walks Members structurally rather than relying on
		// the flat-import path; downstream consumers re-derive the
		// binding from the object's SymPackage symbol (cr.Refs maps
		// IdentExpr only, so the per-member binding is not cached
		// here). Distinguishes package-member access from
		// group/class/value member access by the object's Kind.
		//
		// Brief 21 stage 5 activated the intrinsic-handled predicate at
		// the member-not-found arm: when the lowerer recognises the
		// qualified call (Math.quotient, Math.remainder) without a
		// declared Symbol, no diagnostic; otherwise E_UNRESOLVED_-
		// QUALIFIED_NAME fires. Stage 1-3 of brief 21 cleaned the
		// corpus and stdlib so this activation lands without B-bucket
		// regression. Source of truth for the whitelist:
		// isIntrinsicallyResolved in intrinsic_predicate.go.
		if objId, ok := x.Object.(*parse.IdentExpr); ok && x.Member.Name != "" {
			if pkgSym, ok2 := r.cr.Refs[objId]; ok2 && pkgSym != nil &&
				pkgSym.Members != nil {
				if memSyms := pkgSym.Members.Symbols[x.Member.Name]; len(memSyms) > 0 && memSyms[0] != nil {
					mem := memSyms[0]
					if mem.Kind == SymUnit && mem.Visibility == Public {
						r.noteUnitRef(x, mem) // R-02-UNIT-5, R-02-SCALE-2: erased by eraseUnits
						return
					}
					// Hidden-visibility member of a loader-bound
					// package: emit a typed visibility diagnostic
					// (BRIEF 11.B.1). Same-file packages route their
					// hidden checks through checkCrossFilePrivate;
					// loader-bound packages need this explicit check
					// because the resolver no longer falls into the
					// Imports-flattening path for these names.
					switch mem.Visibility {
					case Internal:
						r.errorf(parse.NodeSpan(x), "E_VISIBILITY_INTERNAL",
							"%q is in the internal zone of its package and is not visible to importers",
							mem.Name)
					case Private:
						r.errorf(parse.NodeSpan(x), "E_VISIBILITY_PRIVATE",
							"%q is in the private zone of its package and is not visible to importers",
							mem.Name)
					default:
						r.checkCrossFilePrivate(mem, parse.NodeSpan(x))
					}
					return
				}
				// Member not found — consult the intrinsic-handled
				// predicate. The lowerer dispatches a small fixed
				// family of qualified calls (Math.quotient,
				// Math.remainder) without consulting a Symbol; emit
				// no diagnostic for those. Everything else is a real
				// unresolved-name error.
				if !isIntrinsicallyResolved(objId.Name.Name, x.Member.Name) {
					r.errorf(parse.NodeSpan(x), "E_UNRESOLVED_QUALIFIED_NAME",
						"unresolved qualified name %q on package %q",
						x.Member.Name, objId.Name.Name)
				}
				return
			}
		}
		// Qualified-access visibility check: if the member name names
		// a hidden symbol on an imported package, emit a typed
		// diagnostic (BRIEF 11.B.1). Members of in-scope values
		// (object.field, enum_case access) still flow through the
		// type checker without misfire because hidden imports are
		// only checked when the name is otherwise undefined, and only
		// for a call's callee: a field read names no function (#533).
		if x.Member.Name != "" && r.calleeMembers[x] {
			if sym := r.ownFile(r.scope.Lookup(x.Member.Name)); sym != nil {
				r.checkCrossFilePrivate(sym, parse.NodeSpan(x))
			} else {
				r.checkHiddenImport(x.Member.Name, parse.NodeSpan(x))
			}
		}
	case *parse.IndexExpr:
		r.resolveExpr(x.Array)
		r.resolveExpr(x.Index)
	case *parse.SafeNavExpr:
		r.resolveExpr(x.Object)
	case *parse.ExistenceExpr:
		r.resolveExpr(x.X)
	case *parse.AttrExpr:
		r.resolveAttr(x)
	}
}

// resolveAttr resolves an attribute expression. `Position(xs)'try(n)`:
// Position is a type form, not a function; only its list argument
// resolves (finding #466). `U'unit` is a unit operand (R-02-UNIT-12).
func (r *resolver) resolveAttr(x *parse.AttrExpr) {
	if pc := PositionTypeCall(x.X); pc != nil {
		r.resolveExpr(pc.Args[0].Value)
		return
	}
	r.resolveExpr(x.X)
	r.noteParamUnit(x)
}

// resolveTypeExpr maps a parse.TypeExpr onto a TypeInfo. Unresolved
// references return BadType and emit a diagnostic.
func (r *resolver) resolveTypeExpr(te parse.TypeExpr) *TypeInfo {
	if te == nil {
		return BadType
	}
	switch t := te.(type) {
	case *parse.NamedType:
		if len(t.Name) == 0 {
			return BadType
		}
		first := t.Name[0].Name
		sym := r.scope.Lookup(first)
		if sym == nil {
			// Unknown type names stay tolerated (BadType), except the
			// types and package names of Memory and Panic, which need
			// their `use` (R-12-PRELUDE-3).
			if !r.unresolvedBuiltinName(first, parse.NodeSpan(t)) {
				r.unresolvedTypeName(t, first)
			}
			return BadType
		}
		if len(t.Name) == 1 {
			r.checkNameAmbiguous(first, parse.NodeSpan(t))
		}
		// Dotted form (e.g. `Hardware.Int8`): walk through
		// SymPackage.Members so qualified access binds structurally.
		// Each intermediate segment must resolve to another SymPackage
		// (Brava packages can nest hierarchically); the final segment
		// resolves to a type-bearing symbol whose Type is returned.
		// Brief 18 stage 2.
		//
		// A lookup miss falls through to BadType silently — matching
		// the resolver-tolerance behaviour of the unqualified path at
		// the bottom of this function. Tightening this is brief 20
		// territory (resolver-tolerance audit).
		for i := 1; i < len(t.Name); i++ {
			if sym.Members == nil {
				return BadType
			}
			next := sym.Members.Symbols[t.Name[i].Name]
			if len(next) == 0 || next[0] == nil {
				return BadType
			}
			sym = next[0]
		}
		if r.notATypeName(sym, t) { // a unit (R-02-UNIT-4) or a named number (#2927)
			return BadType
		}
		sym = namesakeType(sym)
		if r.cr != nil && r.cr.TypeRefs != nil {
			r.cr.TypeRefs[t] = sym
		}
		if sym.Type == nil {
			r.resolveTypeDeclEarly(sym)
		}
		if sym.Type != nil {
			return sym.Type
		}
		// Unknown types are common (many built-ins live in stdlib
		// stubs we don't have). Return the bad-type singleton.
		return BadType
	case *parse.RefType:
		elem := r.resolveTypeExpr(t.Elem)
		// A compiler-private unit's `@Byte` is a raw address (finding #1005),
		// and so is its `@R` of a group R: a runtime record (R-16-INTR-17).
		raw := elem != nil && (elem.Kind == TkByte || elem.Kind == TkGroup) && r.cr != nil && r.cr.RuntimeUnit
		if elem != nil && elem.Kind == TkRef {
			// `@@T`, written or through a type name that is already
			// optional: Brava does not support nested optionality
			// (R-08-MAP_OPT-1).
			r.errorf(t.Span, "E_TYPE", "an optional of an optional type: Brava has no nested optionality, `@T` of an optional T is written T (R-08-MAP_OPT-3)")
			return elem
		}
		return &TypeInfo{Kind: TkRef, Elem: elem, RawAddress: raw}
	case *parse.ParamType:
		// §2.13 (R51): `Position(xs)` holds a valid position of xs, an
		// integer in 1..count(xs) that widens to Integral. Its value is an
		// Integral; the relation to xs is checked over the AST
		// (rule_position.go). Resolving it to Integral (it was BadType)
		// gives `@Position(xs)` the ordinary scalar optional shape.
		if nt, ok := t.Base.(*parse.NamedType); ok && len(nt.Name) == 1 &&
			nt.Name[0].Name == "Position" && len(t.Args) == 1 && r.scope.Lookup("Position") == nil {
			return typeIntegral
		}
		if mt := r.resolveSpecBuiltinType(t); mt != nil {
			return mt
		}
		if bt := r.resolveBoundedType(t); bt != nil {
			return bt // R-17-BOUNDED-1 (finding #530)
		}
		base := r.resolveTypeExpr(t.Base)
		args := make([]*TypeInfo, 0, len(t.Args))
		for _, a := range t.Args {
			args = append(args, r.resolveTypeExpr(a))
		}
		inst := instantiateNames(r.cr, base, args, r.genericParamNames(t.Base, base))
		if nt, ok := t.Base.(*parse.NamedType); ok && len(nt.Name) > 0 && inst != base && inst != nil {
			inst.GenericName = nt.Name[len(nt.Name)-1].Name
			switch inst.GenericName {
			case "Link", "RemoteSender", "RemoteReceiver":
				r.cr.TypeOf[t] = inst
			}
		}
		if (t.Impure || t.Panics != nil) && inst != nil && inst != base {
			// An effect-carrying Iterable/Iterator (R-06-ITER-EFFECT-1):
			// its own instance, so the shared pure one stays the
			// strictest type.
			eff := cloneTypeInfo(inst)
			eff.FnImpure = t.Impure
			r.resolveEffectClause(t.Panics, eff)
			if r.iterEffectBase(t.Base, base) {
				return eff
			}
			r.errorf(parse.NodeSpan(t), "E_TYPE",
				"only an Iterable(T) or Iterator(T) type states effects (R-06-ITER-EFFECT-1)")
		}
		return inst
	case *parse.FuncType:
		params := make([]*TypeInfo, 0, len(t.Params))
		for _, p := range t.Params {
			params = append(params, r.resolveTypeExpr(p))
		}
		returns := make([]*TypeInfo, 0, len(t.Returns))
		for _, rt := range t.Returns {
			returns = append(returns, r.resolveTypeExpr(rt))
		}
		// A function type carries `Integral` as the 128-bit word, exactly
		// (R-02-COUNT-1, finding #721).
		for i, p := range params {
			if p == typeIntegral {
				params[i] = wideIntegral
			}
		}
		for i, rt := range returns {
			if rt == typeIntegral {
				returns[i] = wideIntegral
			}
		}
		ft := &TypeInfo{Kind: TkFunc, Params: params, Returns: returns, FnImpure: t.Impure}
		r.resolveFuncTypePanics(t, ft)
		return ft
	case *parse.ConstrainedType:
		if t.Unit != nil {
			// R-11-TYPEPARAM-5: its names here; its unit in the body and
			// at each call is the checker's (unit_generic.go).
			r.checkUnitExprNames(t.Unit, true, fmt.Sprintf("the unit of type parameter %s", t.Name.Name))
		}
		return &TypeInfo{Kind: TkTypeParam, ParamName: t.Name.Name}
	case *parse.RangeType:
		if sub := r.resolveEnumSubset(t); sub != nil {
			return sub
		}
		if sub := resolveGlyphSubset(t); sub != nil {
			return sub
		}
		// Bounds are evaluated exactly (finding #506): a bound past int64
		// used to wrap or fold to 0 silently.
		blo, lok := r.resolveRangeBoundBig(t.Low)
		bhi, hok := r.resolveRangeBoundBig(t.High)
		if !r.checkIntRangeBounds(t.Low, t.High, blo, bhi, lok, hok) {
			return BadType
		}
		if lok && hok && (!blo.IsInt64() || !bhi.IsInt64()) {
			if blo.Sign() >= 0 && bhi.IsUint64() && blo.Cmp(bhi) <= 0 {
				// `0 .. 2 ** 64 - 1` (Bits.Word64, R-17-BITS-3) and any
				// other range inside the unsigned 64-bit word: stored as
				// that word, the representation Hardware.Uint64 has
				// (TypeInfo.WordLow).
				return &TypeInfo{Kind: TkIntegral, HwBits: 64, HwSigned: false,
					WordLow: blo.Uint64(), WordHigh: bhi.Uint64()}
			}
			if fitsI128(blo) && fitsI128(bhi) {
				// A range needing more than 64 bits of storage, inside the
				// signed 128-bit word (R-02-INT_RANGE-3: storage of 16, 32,
				// 64 or 128 bits): stored as i128 (finding #514).
				return &TypeInfo{Kind: TkIntegral, HwBits: 128, HwSigned: true,
					WideLow: blo, WideHigh: bhi}
			}
			if blo.Sign() >= 0 && bhi.BitLen() <= 128 && blo.Cmp(bhi) <= 0 {
				// A range inside the unsigned 128-bit word past the
				// signed one (`0 .. 2 ** 128 - 1`, finding #722): stored
				// as i128 read unsigned (IsWideUnsigned).
				return &TypeInfo{Kind: TkIntegral, HwBits: 128, HwSigned: false,
					WideLow: blo, WideHigh: bhi}
			}
			r.errorf(parse.NodeSpan(t), "E_RANGE",
				"range %s..%s needs more than 128 bits of storage; an integer range type is stored in at most 128 bits: inside -2 ** 127 .. 2 ** 127 - 1, or 0 .. 2 ** 128 - 1 (R-02-INT_RANGE-3)",
				blo.String(), bhi.String())
			return BadType
		}
		ti := &TypeInfo{Kind: TkRange}
		lv, lok := r.resolveRangeBound(t.Low)
		hv, hok := r.resolveRangeBound(t.High)
		ti.Low, ti.High = lv, hv
		ti.BoundsExact = lok && hok
		return ti
	case *parse.ExactType:
		// Post-2026-05 TkExact→TkDecimal coherence sweep (finding #68):
		// delta types resolve to TkDecimal; the kind alone carries the
		// rep choice (i128 scaled). M5 also stores the declared bounds
		// as float64 (RealLow/RealHigh) so the arithmetic-result range
		// narrowing has the spec'd domain to check against.
		ti := &TypeInfo{Kind: TkDecimal}
		if d, ok := t.Digits.(*parse.IntLiteral); ok {
			ti.DecScale = int(parseIntLit(d.Text))
		}
		lo, loOK := evalRealBound(t.Low)
		hi, hiOK := evalRealBound(t.High)
		if loOK && hiOK {
			ti.RealLow = lo
			ti.RealHigh = hi
			ti.HasRealBounds = true
			ti.ExactLow, _ = evalExactBound(t.Low)
			ti.ExactHigh, _ = evalExactBound(t.High)
		}
		return ti
	case *parse.ApproxType:
		ti := &TypeInfo{Kind: TkReal}
		if d, ok := t.Digits.(*parse.IntLiteral); ok {
			ti.FloatDigits = int(parseIntLit(d.Text))
		}
		lo, loOK := evalRealBound(t.Low)
		hi, hiOK := evalRealBound(t.High)
		if loOK && hiOK {
			ti.RealLow = lo
			ti.RealHigh = hi
			ti.HasRealBounds = true
		}
		return ti
	case *parse.EnumType:
		names := make([]string, 0, len(t.Variants))
		for _, v := range t.Variants {
			names = append(names, v.Name)
		}
		ti := &TypeInfo{Kind: TkEnum, EnumNames: names, EnumComparable: t.Comparable, EnumCyclic: t.Cyclic}
		for _, g := range t.Glyphs {
			if g != "" {
				ti.EnumGlyphs = t.Glyphs
				break
			}
		}
		if t.Code {
			ti.EnumCodes = t.Codes
			if ti.EnumCodes == nil {
				ti.EnumCodes = []int64{}
			}
		}
		return ti
	case *parse.UnionTypeBody:
		ut := &TypeInfo{Kind: TkUnion}
		if !t.VariantList {
			// A union of existing types: each member is the type it
			// names (R-05-SYNTAX-1). A member declared later in the
			// file is bound by finishUnions.
			for _, m := range t.Members {
				uc := UnionCase{Name: m.Name.Name, Member: true}
				if m.Type != nil {
					if ti := r.resolveUnionMemberNow(m.Type); ti != nil {
						uc.Type = ti
					}
				}
				ut.Cases = append(ut.Cases, uc)
			}
			r.unions = append(r.unions, pendingUnion{ti: ut, body: t, scope: r.scope})
			return ut
		}
		for _, m := range t.Members {
			uc := UnionCase{Name: m.Name.Name}
			for _, f := range m.Fields {
				uc.Fields = append(uc.Fields, Field{
					Name: f.Name.Name, Type: r.resolveTypeExpr(f.Typ),
				})
			}
			ut.Cases = append(ut.Cases, uc)
		}
		return ut
	}
	return BadType
}

// resolveEnumSubset resolves `type Weekday is Monday..Friday` — a range
// whose bounds are both variants of one enumeration — to an enumeration
// subset (R-02-SUBSET-2, finding #417). Bounds may be bare (`Monday`) or
// qualified (`Day.Monday`). Returns nil when the bounds are not two
// variants of the same enumeration, leaving the integer-range path.
func (r *resolver) resolveEnumSubset(t *parse.RangeType) *TypeInfo {
	loDecl, lo, okLo := r.enumVariantOrdinal(t.Low)
	hiDecl, hi, okHi := r.enumVariantOrdinal(t.High)
	// A subset of a glyph enumeration qualifies one bound,
	// `Base("A").."G"` (R-02-SUBSET-1, R-02-CONV-9): the other, bare glyph
	// literal is a member of the same enumeration.
	switch {
	case okLo && !okHi && isGlyphCall(t.Low):
		hiDecl, hi = loDecl, glyphVariantOrdinal(loDecl, t.High)
		okHi = hi >= 0
	case okHi && !okLo && isGlyphCall(t.High):
		loDecl, lo = hiDecl, glyphVariantOrdinal(hiDecl, t.Low)
		okLo = lo >= 0
	}
	if !okLo || !okHi || hiDecl != loDecl {
		return nil
	}
	parent := r.cr.Symbols[loDecl]
	var names []string
	if parent != nil && (parent.Type == nil || parent.Type.Kind != TkEnum) {
		// Subset declared before its parent: resolve the parent now so
		// both share one EnumNames backing array (sameEnumFamily); the
		// TypeDecl pass keeps this TypeInfo when it reaches the parent.
		parent.Type = r.resolveTypeExpr(loDecl.Body)
	}
	if parent != nil && parent.Type != nil {
		names = parent.Type.EnumNames
	}
	sub := &TypeInfo{Kind: TkEnum, EnumNames: names, EnumSubset: true, Low: lo, High: hi}
	if parent != nil && parent.Type != nil {
		sub.EnumComparable = parent.Type.EnumComparable
		sub.EnumCyclic = parent.Type.EnumCyclic
		sub.EnumGlyphs = parent.Type.EnumGlyphs
		sub.EnumCodes = parent.Type.EnumCodes
	}
	return sub
}

// enumVariantOrdinal maps a subset bound expression to the declaring
// enumeration TypeDecl and the variant's 0-based ordinal.
func (r *resolver) enumVariantOrdinal(e parse.Expr) (*parse.TypeDecl, int64, bool) {
	if r.scope == nil {
		return nil, 0, false
	}
	var name string
	var decl *parse.TypeDecl
	switch x := e.(type) {
	case *parse.IdentExpr:
		name = x.Name.Name
		sym := r.scope.Lookup(name)
		if sym == nil || sym.Kind != SymConstant {
			return nil, 0, false
		}
		decl, _ = sym.Decl.(*parse.TypeDecl)
	case *parse.MemberExpr:
		obj, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			return nil, 0, false
		}
		sym := r.scope.Lookup(obj.Name.Name)
		if sym == nil || sym.Kind != SymType {
			return nil, 0, false
		}
		decl, _ = sym.Decl.(*parse.TypeDecl)
		name = x.Member.Name
	case *parse.CallExpr:
		// `Base("A")`: the member of glyph enumeration Base whose glyph
		// is "A" (R-02-CONV-9), a qualified subset bound (R-02-SUBSET-1).
		if !isGlyphCall(x) {
			return nil, 0, false
		}
		sym := r.scope.Lookup(x.Func.(*parse.IdentExpr).Name.Name)
		if sym == nil || sym.Kind != SymType {
			return nil, 0, false
		}
		decl, _ = sym.Decl.(*parse.TypeDecl)
		if decl == nil {
			return nil, 0, false
		}
		if i := glyphVariantOrdinal(decl, x.Args[0].Value); i >= 0 {
			return decl, i, true
		}
		return nil, 0, false
	default:
		return nil, 0, false
	}
	if decl == nil {
		return nil, 0, false
	}
	et, ok := decl.Body.(*parse.EnumType)
	if !ok {
		return nil, 0, false
	}
	for i, v := range et.Variants {
		if v.Name == name {
			return decl, int64(i), true
		}
	}
	return nil, 0, false
}

// genericParamNames returns the declared type-parameter names of the
// generic group or class a ParamType base names, read from the
// declaring symbol in scope. A generic imported from another package
// (`KeyValue(K, V)` from Collections, R-17-MAP-9) has its declaration
// in that package's CheckResult, where paramNames(r.cr, base) cannot
// reach it. Returns nil when base's declaration is in r.cr (paramNames
// finds it) or the base is not a named generic group or class.
func (r *resolver) genericParamNames(e parse.TypeExpr, base *TypeInfo) []string {
	nt, ok := e.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 || r.cr.DeclForType(base) != nil {
		return nil
	}
	sym := r.scope.Lookup(nt.Name[0].Name)
	for i := 1; sym != nil && i < len(nt.Name); i++ {
		if sym.Members == nil {
			return nil
		}
		next := sym.Members.Symbols[nt.Name[i].Name]
		if len(next) == 0 {
			return nil
		}
		sym = next[0]
	}
	if sym != nil {
		sym = namesakeType(sym)
	}
	if sym == nil || sym.Type != base {
		return nil
	}
	var params []parse.TypeParam
	switch d := sym.Decl.(type) {
	case *parse.GroupDecl:
		params = d.Params
	case *parse.ClassDecl:
		params = d.Params
	default:
		return nil
	}
	out := make([]string, len(params))
	for i, p := range params {
		out[i] = p.Name.Name
	}
	return out
}

// resolveSpecBuiltinType models the parameterised types the specification
// declares without a Brava declaration (finding #500's carve-out, now
// removed):
//
//   - `Range(T)` (§9.5, R-09-RANGE-1/-2/-6): a range value over the
//     discrete type T. It is the unnamed TkRange a range expression
//     `a..b` has, with T as its element (Elem), so a declared `Range(T)`
//     binds the values range expressions and `T'range` produce.
//   - `ListIterator(T)`, `SetIterator(T)` (R-17-LIST-10, R-17-SET-*) and
//     `CollectionIterator(K, V)` (R-17-MAP-9): opaque iterators that
//     satisfy `Iterator` and expose nothing beyond it; they are typed as
//     the Iterator contract over their element(s).
//
// A user or library declaration of the same name takes precedence.
// Returns nil for any other type.
func (r *resolver) resolveSpecBuiltinType(t *parse.ParamType) *TypeInfo {
	nt, ok := t.Base.(*parse.NamedType)
	if !ok || len(nt.Name) != 1 {
		return nil
	}
	name := nt.Name[0].Name
	arity := map[string]int{"Range": 1, "ListIterator": 1, "SetIterator": 1, "CollectionIterator": 2}[name]
	if arity == 0 || r.scope.Lookup(name) != nil {
		return nil
	}
	if len(t.Args) != arity {
		r.errorf(parse.NodeSpan(t), "E_TYPE", "%s takes %d type argument(s), got %d", name, arity, len(t.Args))
		return BadType
	}
	args := make([]*TypeInfo, 0, len(t.Args))
	for _, a := range t.Args {
		args = append(args, r.resolveTypeExpr(a))
	}
	if name == "Range" {
		return &TypeInfo{Kind: TkRange, Elem: args[0], Params: args}
	}
	if sym := r.scope.Lookup("Iterator"); sym != nil && sym.Type != nil && sym.Type.Kind == TkContract {
		return instantiate(r.cr, sym.Type, args)
	}
	return &TypeInfo{Kind: TkContract, Params: args}
}

// isGlyphCall reports whether e is `T("g")`: a type-name call on one
// positional one-glyph literal.
func isGlyphCall(e parse.Expr) bool {
	x, ok := e.(*parse.CallExpr)
	if !ok || len(x.Args) != 1 || x.Args[0].Name.Name != "" {
		return false
	}
	if _, ok := x.Func.(*parse.IdentExpr); !ok {
		return false
	}
	_, ok = parse.SingleGlyph(x.Args[0].Value)
	return ok
}

// glyphVariantOrdinal returns the 0-based ordinal of the member of the
// enumeration decl whose glyph is the one-glyph literal e, or -1.
func glyphVariantOrdinal(decl *parse.TypeDecl, e parse.Expr) int64 {
	if decl == nil {
		return -1
	}
	et, ok := decl.Body.(*parse.EnumType)
	if !ok {
		return -1
	}
	g, ok := parse.SingleGlyph(e)
	if !ok {
		return -1
	}
	for i, eg := range et.Glyphs {
		if eg == string(g) {
			return int64(i)
		}
	}
	return -1
}

// evalRealBound evaluates a declared `digits N L..H` (IEEE-float) bound
// expression to a float64. Accepts RealLiteral, IntLiteral, and a unary
// MINUS over either. Returns (0, false) for any other shape — the caller
// then leaves HasRealBounds=false so emitApproxResultChecks falls back
// to the IEEE ±∞-only check. R-02-APPROX-INF / finding #67 M2.
func evalRealBound(e parse.Expr) (float64, bool) {
	if e == nil {
		return 0, false
	}
	switch x := e.(type) {
	case *parse.RealLiteral:
		v, err := strconv.ParseFloat(strings.ReplaceAll(x.Text, "_", ""), 64)
		if err != nil {
			return 0, false
		}
		return v, true
	case *parse.IntLiteral:
		n := parseIntLit(x.Text)
		return float64(n), true
	case *parse.UnaryExpr:
		if x.Op != scan.MINUS {
			return 0, false
		}
		v, ok := evalRealBound(x.X)
		if !ok {
			return 0, false
		}
		return -v, true
	}
	return 0, false
}

// evalExactBound is evalRealBound with the value kept as an exact
// rational: a real literal is read digit for digit (`1.7e35`), not
// through binary64 (finding #1910).
func evalExactBound(e parse.Expr) (*big.Rat, bool) {
	switch x := e.(type) {
	case *parse.RealLiteral:
		r, ok := new(big.Rat).SetString(strings.ReplaceAll(x.Text, "_", ""))
		return r, ok
	case *parse.IntLiteral:
		n, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
		if !ok {
			return nil, false
		}
		return new(big.Rat).SetInt(n), true
	case *parse.UnaryExpr:
		if x.Op != scan.MINUS {
			return nil, false
		}
		v, ok := evalExactBound(x.X)
		if !ok {
			return nil, false
		}
		return new(big.Rat).Neg(v), true
	}
	return nil, false
}

// parseIntLit extracts an int64 from an integer literal token text,
// handling underscores and 0x/0b prefixes.
func parseIntLit(text string) int64 {
	clean := strings.ReplaceAll(text, "_", "")
	base := 10
	switch {
	case strings.HasPrefix(clean, "0x") || strings.HasPrefix(clean, "0X"):
		base = 16
		clean = clean[2:]
	case strings.HasPrefix(clean, "0b") || strings.HasPrefix(clean, "0B"):
		base = 2
		clean = clean[2:]
	case strings.HasPrefix(clean, "0o") || strings.HasPrefix(clean, "0O"):
		base = 8
		clean = clean[2:]
	}
	n, _ := strconv.ParseInt(clean, base, 64)
	return n
}

// resolveRangeBound evaluates a range-bound expression to its int64
// value. It handles a bare integer literal and a unary-minus applied to
// one — the form a negative bound like `-100` takes, since the parser
// keeps it as UnaryExpr(MINUS, IntLiteral), NOT a signed IntLiteral —
// plus the non-literal bound forms a type declaration may use: a
// module-scope named number (`NUM = 5; type T is 1..NUM`), a composition
// of named numbers (`MB = KB*KB`), and an attribute-derived bound
// (`type GroupSize is 1..Title'last`). Returns (value, true) on success;
// (0, false) when the bound is not a statically-foldable integer, so
// callers leave the field at its current value.
//
// Finding #230: previously the type assertion `bound.(*parse.IntLiteral)`
// silently failed on a negative bound and left ti.Low at 0, so
// `Signed(-5)` for `type Signed is -100..100` range-checked against 0..100
// and panicked ConversionOverflow on an in-range value.
//
// Finding #254: the literal-only form left a named-number- or
// attribute-bounded subtype's extent degenerate (`'last` read as 0), so
// `T(NUM)` panicked ConversionOverflow and `T'range` was empty.
// Resolution is against r.scope, which the collect pass populates and the
// resolve pass fills in declaration order; a named number or a type named
// in a bound must precede that bound's type (declare-before-use), so it is
// already resolved by the time we read it.
func (r *resolver) resolveRangeBound(e parse.Expr) (int64, bool) {
	v, ok := r.resolveRangeBoundBig(e)
	if !ok || !v.IsInt64() {
		return 0, false
	}
	return v.Int64(), true
}

// rangeBoundCapBits bounds the static values resolveRangeBoundBig builds,
// so `2 ** 100000` in a bound cannot build an astronomically large
// integer; such a bound is past every storage width anyway.
const rangeBoundCapBits = 1024

// isUnitOperandExpr reports whether e is a unit operand as written: a unit
// name (bare or qualified), or a product or quotient of unit operands, or a
// unit operand to an integer literal power (R-02-UNIT-5).
func (r *resolver) isUnitOperandExpr(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return r.scope != nil && isUnitSym(r.scope.Lookup(x.Name.Name))
	case *parse.MemberExpr:
		var path []parse.Ident
		var walk func(parse.Expr) bool
		walk = func(o parse.Expr) bool {
			switch y := o.(type) {
			case *parse.IdentExpr:
				path = append(path, y.Name)
				return true
			case *parse.MemberExpr:
				if !walk(y.Object) {
					return false
				}
				path = append(path, y.Member)
				return true
			}
			return false
		}
		return walk(x) && r.scope != nil && isUnitSym(lookupUnitPath(r.scope, path))
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.STAR, scan.SLASH:
			return r.isUnitOperandExpr(x.Left) && r.isUnitOperandExpr(x.Right)
		case scan.STARSTAR:
			_, lit := x.Right.(*parse.IntLiteral)
			return lit && r.isUnitOperandExpr(x.Left)
		}
	}
	return false
}

// resolveRangeBoundBig evaluates a range bound exactly (finding #506): a
// bound past int64 — `2 ** 64 - 1`, `18_446_744_073_709_551_615` — used
// to wrap or fold to 0. It covers the forms resolveRangeBound documents,
// plus `**` with a non-negative exponent.
func (r *resolver) resolveRangeBoundBig(e parse.Expr) (*big.Int, bool) {
	switch b := e.(type) {
	case *parse.IntLiteral:
		v, ok := new(big.Int).SetString(strings.ReplaceAll(b.Text, "_", ""), 0)
		return v, ok
	case *parse.UnaryExpr:
		if b.Op == scan.MINUS {
			if v, ok := r.resolveRangeBoundBig(b.X); ok {
				return v.Neg(v), true
			}
		}
	case *parse.BinaryExpr:
		// A named quantity is a number and a unit (R-02-NAMEDNUM-6): a unit
		// operand leaves the number as it is (R-02-UNIT-5), so a bound
		// `65_536 * Octet` is 65536, as it is once the file's unit operands
		// are erased.
		if (b.Op == scan.STAR || b.Op == scan.SLASH) && r.isUnitOperandExpr(b.Right) {
			return r.resolveRangeBoundBig(b.Left)
		}
		if b.Op == scan.STAR && r.isUnitOperandExpr(b.Left) {
			return r.resolveRangeBoundBig(b.Right)
		}
		// Named numbers compose (§2.12): MB = KB * KB.
		lo, lok := r.resolveRangeBoundBig(b.Left)
		hi, hok := r.resolveRangeBoundBig(b.Right)
		if lok && hok {
			switch b.Op {
			case scan.PLUS:
				return lo.Add(lo, hi), true
			case scan.MINUS:
				return lo.Sub(lo, hi), true
			case scan.STAR:
				return lo.Mul(lo, hi), true
			case scan.STARSTAR:
				if hi.Sign() >= 0 && hi.IsInt64() &&
					int64(lo.BitLen())*hi.Int64() <= rangeBoundCapBits {
					return lo.Exp(lo, hi, nil), true
				}
			}
		}
	case *parse.IdentExpr:
		// Named-number bound: fold the referenced constant's initialiser.
		if r.scope != nil {
			if sym := r.scope.Lookup(b.Name.Name); sym != nil {
				if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
					return r.resolveRangeBoundBig(cd.Init)
				}
			}
		}
	case *parse.MemberExpr:
		// A qualified named number, `Image.MAX_SIDE`: the constant's
		// initialiser, folded in its own package's scope. (It used to
		// fold to an unexact 0, so `1..Image.MAX_SIDE` read as 1..0.)
		obj, ok := b.Object.(*parse.IdentExpr)
		if !ok || r.scope == nil {
			return nil, false
		}
		pkg := r.scope.Lookup(obj.Name.Name)
		if pkg == nil || pkg.Kind != SymPackage {
			return nil, false
		}
		members := pkg.Members
		if members == nil {
			members = r.cr.Scopes[pkg.Decl]
		}
		if members == nil {
			return nil, false
		}
		for _, sym := range members.Symbols[b.Member.Name] {
			if sym == nil || sym.Kind != SymConstant || sym.Visibility != Public {
				continue
			}
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
				saved := r.scope
				r.scope = members
				v, ok := r.resolveRangeBoundBig(cd.Init)
				r.scope = saved
				return v, ok
			}
		}
	case *parse.AttrExpr:
		// Attribute-derived bound: Title'first / 'last / 'count on a
		// resolved range type (a word type included).
		if id, ok := b.X.(*parse.IdentExpr); ok && r.scope != nil {
			if sym := r.scope.Lookup(id.Name.Name); sym != nil &&
				sym.Kind == SymType && sym.Type != nil {
				var lo, hi *big.Int
				switch ti := sym.Type; {
				case ti == typeCountable || ti == typeIntegral:
					// Finding #827 (R-02-COUNT-9): Count / Integral has no
					// bounds, so `0..Count'last` is the same compile error
					// as `Count'last` in an expression. It used to fold to
					// 0 silently (`'bits` 1 for Math's BitPattern).
					if r.countAttrBounds == nil {
						r.countAttrBounds = map[*parse.AttrExpr]bool{}
					}
					if !r.countAttrBounds[b] {
						r.countAttrBounds[b] = true
						r.errorf(b.Span, "E_ATTR",
							"'%s is not defined on %s, so it cannot bound a range; name the bound with a named number, e.g. 0..MAX_LENGTH (R-02-COUNT-9)",
							b.Attr.Name, id.Name.Name)
					}
					return nil, false
				case ti.Kind == TkRange:
					if !ti.BoundsExact {
						return nil, false // an unfolded bound is not 0 (finding #827)
					}
					lo, hi = big.NewInt(ti.Low), big.NewInt(ti.High)
				case IsWord(ti) || IsWide(ti):
					lo, hi, _ = ExactBounds(ti)
				default:
					return nil, false
				}
				switch b.Attr.Name {
				case "first":
					return lo, true
				case "last":
					return hi, true
				case "count":
					return hi.Add(hi.Sub(hi, lo), big.NewInt(1)), true
				}
			}
		}
	}
	return nil, false
}

// qualifyBareMathCall rewrites a bare `quotient(a, b)` / `remainder(a, b)`
// to `Math.quotient(a, b)` when no other declaration of the name is
// visible and `use Math` is in force. Both are functions of package Math
// (§17.4, R-01-OP-*); a `use` makes a package's public names visible
// unqualified (R-12-USE-1), but these two have no source declaration —
// the lowerer synthesises them for the qualified form only
// (isIntrinsicallyResolved) — so the bare spelling was unresolved.
func (r *resolver) qualifyBareMathCall(x *parse.CallExpr) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || (id.Name.Name != "quotient" && id.Name.Name != "remainder") {
		return
	}
	if r.scope.Lookup(id.Name.Name) != nil {
		return
	}
	pkg := r.scope.Lookup("Math")
	if pkg == nil || pkg.Kind != SymPackage {
		return
	}
	x.Func = &parse.MemberExpr{
		Span:   id.Span,
		Object: &parse.IdentExpr{Span: id.Span, Name: parse.Ident{Name: "Math", Span: id.Name.Span}},
		Member: id.Name,
	}
}

// fitsI128 reports whether v lies in the signed 128-bit word.
func fitsI128(v *big.Int) bool {
	return v.BitLen() <= 127 || (v.Sign() < 0 && new(big.Int).Add(v, big.NewInt(1)).BitLen() <= 127)
}

// notATypeName reports a unit, or a named number or quantity, written where a
// type goes (a value is no type: finding #2927).
func (r *resolver) notATypeName(sym *Symbol, t *parse.NamedType) bool {
	if sym.Kind == SymUnit {
		r.unitIsNotAType(sym, parse.NodeSpan(t))
		return true
	}
	if sym.Kind != SymConstant {
		return false
	}
	if _, isConst := sym.Decl.(*parse.ConstDecl); !isConst {
		return false
	}
	r.errorf(parse.NodeSpan(t), "E_TYPE",
		"%s is a named number, not a type: a slot's type is a type name (R-04-ANNOT-1)", sym.Name)
	return true
}
