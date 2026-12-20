package check

import "bravac/parse"

// checkConstructorArgs enforces R-04-DEF-3 (existing) extended with
// type-validation on supplied constructor arguments, R-21-CONF-1
// (chapter 21 robust rule: constructor conformance), and the spec-
// general rule that a group / union-variant constructor argument
// must conform to the declared field's type. Finding #39 documents
// the gap this pass closes.
//
// The pass walks every CallExpr in the file (via a generic visitor
// over Decl bodies) and, when the callee resolves to a group or to
// a union-variant constructor, validates each named argument's type
// against the declared field's type and rejects unknown field names.
// Positional arguments bind by index against the declared field
// order. Required-field omissions remain the responsibility of the
// existing ruleGroupCtor / ruleClassInternalCtor passes
// (E_GROUP_MISSING_FIELD); this pass adds only the type-check and
// unknown-field check on top.
//
// Carve-outs:
//   - Universe-supplied collection constructors (List, Set, Map,
//     Range) — those are not bound to a GroupDecl / TypeDecl in
//     the resolver, so the lookup naturally falls through to "skip"
//     without explicit handling.
//   - Class constructors — handled by ruleClassInternalCtor and
//     factory functions; class field types are already validated
//     by the class-internal-ctor pass when applicable.
//   - Generic parametric instantiation where field types reference
//     unresolved TkTypeParam: the assignable predicate treats
//     TkTypeParam as any-compatible (via TkBad-style leniency by
//     having the kind not match), which can cause false positives.
//     Skip when the field's declared type is TkTypeParam.
//   - Subtypes whose underlying form is a numeric range
//     (TkRange / TkIntegral / TkCountable / TkByte): the existing
//     `assignable` predicate (check.go) treats every numeric kind
//     as compatible with every other numeric kind, which keeps
//     bounded-subtype call sites (e.g. Quanta = 0, ByteCount
//     defaults) from regressing.
//
// Brief 50 sub-task B: closes finding #39's constructor-conformance
// leg. The CTE-purity recursive walk is brief 50 sub-task C, kept
// in rule_const_purity.go.
func (c *checker) checkConstructorArgs() {
	for _, d := range c.file.Decls {
		c.walkDeclForCtorArgs(d)
	}
}

// walkDeclForCtorArgs recurses into a declaration's expression-bearing
// children and applies checkOneConstructorCall to every CallExpr.
// Stops at FunctionDecl boundaries only at the body level (function
// bodies are walked because their statements may contain
// constructor calls).
func (c *checker) walkDeclForCtorArgs(n parse.Node) {
	switch d := n.(type) {
	case *parse.PackageDecl:
		for _, m := range d.Decls {
			c.walkDeclForCtorArgs(m)
		}
	case *parse.ClassDecl:
		for _, m := range d.Private {
			c.walkDeclForCtorArgs(m)
		}
		for _, m := range d.Public {
			c.walkDeclForCtorArgs(m)
		}
	case *parse.FunctionDecl:
		for _, l := range d.Locals {
			c.walkDeclForCtorArgs(l)
		}
		c.walkBlockForCtorArgs(d.Body)
	case *parse.ConstDecl:
		c.walkExprForCtorArgs(d.Init)
	case *parse.TypedVarDecl:
		c.walkExprForCtorArgs(d.Init)
	case *parse.MutableVarDecl:
		c.walkExprForCtorArgs(d.Init)
	}
}

// walkBlockForCtorArgs walks statements for nested CallExprs.
func (c *checker) walkBlockForCtorArgs(b *parse.Block) {
	if b == nil {
		return
	}
	for _, s := range b.Stmts {
		c.walkStmtForCtorArgs(s)
	}
}

// walkStmtForCtorArgs descends into a statement's expressions.
func (c *checker) walkStmtForCtorArgs(s parse.Stmt) {
	switch st := s.(type) {
	case *parse.NameBindStmt:
		c.walkExprForCtorArgs(st.LHS)
		c.walkExprForCtorArgs(st.RHS)
	case *parse.CompoundAssignStmt:
		c.walkExprForCtorArgs(st.LHS)
		c.walkExprForCtorArgs(st.RHS)
	case *parse.DestructureStmt:
		c.walkExprForCtorArgs(st.RHS)
	case *parse.IfStmt:
		c.walkExprForCtorArgs(st.Cond)
		c.walkBlockForCtorArgs(st.Then)
		for _, e := range st.Elsifs {
			c.walkExprForCtorArgs(e.Cond)
			c.walkBlockForCtorArgs(e.Body)
		}
		c.walkBlockForCtorArgs(st.Else)
	case *parse.CaseStmt:
		c.walkExprForCtorArgs(st.Subject)
		for _, w := range st.Whens {
			for _, v := range w.Pattern.Values {
				c.walkExprForCtorArgs(v)
			}
			c.walkBlockForCtorArgs(w.Body)
		}
	case *parse.LoopStmt:
		c.walkBlockForCtorArgs(st.Body)
	case *parse.WhileStmt:
		c.walkExprForCtorArgs(st.Cond)
		c.walkBlockForCtorArgs(st.Body)
	case *parse.ForStmt:
		c.walkExprForCtorArgs(st.Iter)
		if st.Step != nil {
			c.walkExprForCtorArgs(st.Step)
		}
		c.walkBlockForCtorArgs(st.Body)
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			c.walkExprForCtorArgs(v)
		}
	case *parse.YieldStmt:
		c.walkExprForCtorArgs(st.Value)
	case *parse.YieldFromStmt:
		c.walkExprForCtorArgs(st.Iter)
	case *parse.PanicStmt:
		c.walkExprForCtorArgs(st.Value)
	case *parse.AssertStmt:
		c.walkExprForCtorArgs(st.Cond)
		if st.Message != nil {
			c.walkExprForCtorArgs(st.Message)
		}
	case *parse.ExitWhenStmt:
		if st.Cond != nil {
			c.walkExprForCtorArgs(st.Cond)
		}
	case *parse.NextWhenStmt:
		if st.Cond != nil {
			c.walkExprForCtorArgs(st.Cond)
		}
	case *parse.TryStmt:
		c.walkBlockForCtorArgs(st.Body)
		c.walkBlockForCtorArgs(st.Handler)
	case *parse.WithStmt:
		for _, b := range st.Bindings {
			c.walkExprForCtorArgs(b.Init)
		}
		c.walkBlockForCtorArgs(st.Body)
		if st.Fail != nil {
			c.walkBlockForCtorArgs(st.Fail.Body)
		}
		if st.Handler != nil {
			c.walkBlockForCtorArgs(st.Handler)
		}
	case *parse.SpawnStmt:
		c.walkBlockForCtorArgs(st.Body)
	case *parse.SelectStmt:
		for _, br := range st.Branches {
			if br.Channel != nil {
				c.walkExprForCtorArgs(br.Channel)
			}
			if br.Value != nil {
				c.walkExprForCtorArgs(br.Value)
			}
			c.walkBlockForCtorArgs(br.Body)
		}
	case *parse.ExprStmt:
		c.walkExprForCtorArgs(st.Expr)
	case *parse.TypedVarDecl:
		c.walkExprForCtorArgs(st.Init)
	case *parse.MutableVarDecl:
		c.walkExprForCtorArgs(st.Init)
	}
}

// walkExprForCtorArgs walks an expression tree, applying
// checkOneConstructorCall to every CallExpr encountered (including
// nested constructor calls passed as arguments to outer constructors).
func (c *checker) walkExprForCtorArgs(e parse.Expr) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *parse.CallExpr:
		c.checkOneConstructorCall(x)
		c.walkExprForCtorArgs(x.Func)
		for _, a := range x.Args {
			c.walkExprForCtorArgs(a.Value)
		}
	case *parse.BinaryExpr:
		c.walkExprForCtorArgs(x.Left)
		c.walkExprForCtorArgs(x.Right)
	case *parse.UnaryExpr:
		c.walkExprForCtorArgs(x.X)
	case *parse.ConcatExpr:
		c.walkExprForCtorArgs(x.Left)
		c.walkExprForCtorArgs(x.Right)
	case *parse.RangeExpr:
		c.walkExprForCtorArgs(x.Low)
		c.walkExprForCtorArgs(x.High)
	case *parse.MemberExpr:
		c.walkExprForCtorArgs(x.Object)
	case *parse.IndexExpr:
		c.walkExprForCtorArgs(x.Array)
		c.walkExprForCtorArgs(x.Index)
	case *parse.SafeNavExpr:
		c.walkExprForCtorArgs(x.Object)
	case *parse.ExistenceExpr:
		c.walkExprForCtorArgs(x.X)
	case *parse.AttrExpr:
		c.walkExprForCtorArgs(x.X)
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr {
				c.walkExprForCtorArgs(p.Expr)
			}
		}
	}
}

// checkOneConstructorCall inspects one CallExpr. If the callee
// resolves to a group constructor, a union-variant constructor, or
// a type-decl alias for a UnionTypeBody, validates each argument
// against the declared field layout.
func (c *checker) checkOneConstructorCall(call *parse.CallExpr) {
	if call == nil {
		return
	}
	c.ruleJsonNumber(call) // R-20-JSON-8
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return
	}
	if sym.Decl == nil {
		c.checkUniverseGroupCtorArgs(call, sym)
		return
	}
	// Three constructor shapes:
	//   1. Group: `Manifest(entries=...)` — sym.Decl is *parse.GroupDecl.
	//   2. Union type alias: `ServiceEntry(definition=...)` — sym.Decl
	//      is *parse.TypeDecl whose Body is UnionTypeBody; the variant
	//      is identified by the IdentExpr name matching one of the
	//      UnionMember names. The resolver registers each variant as
	//      a SymConstant pointing at the parent TypeDecl.
	//   3. Type alias whose Body is NamedType pointing at a Group:
	//      not common in practice; not handled here.
	switch d := sym.Decl.(type) {
	case *parse.GroupDecl:
		// Template form: first positional arg is the source group
		// value, remaining args are field overrides. Skip type-check
		// on the template positional itself.
		if len(call.Args) > 0 && call.Args[0].Name.Name == "" &&
			!isPlausibleFirstFieldValue(d.Fields, call.Args[0].Value, c.cr) {
			// Heuristic: when the first positional is not assignable to
			// the first declared field's type, treat as template form
			// and skip. The existing ruleGroupTemplate handles this
			// shape's type-check.
			return
		}
		c.checkGroupCtorArgs(call, d)
	case *parse.TypeDecl:
		ub, ok := d.Body.(*parse.UnionTypeBody)
		if !ok {
			return
		}
		// Find the variant member whose name matches the call's
		// identifier.
		for _, m := range ub.Members {
			if m.Name.Name == id.Name.Name {
				c.checkVariantCtorArgs(call, &m, d.Name.Name)
				return
			}
		}
	}
}

// isPlausibleFirstFieldValue returns true when the first positional
// argument is structurally consistent with assigning to the first
// declared field. Used as a heuristic to distinguish a positional
// field value from a template-form first argument: the template
// form's first argument is a group value (TkGroup) of the same
// declaration, which is not assignable to a per-field type.
func isPlausibleFirstFieldValue(fields []parse.FieldDef, e parse.Expr, cr *CheckResult) bool {
	if len(fields) == 0 || e == nil {
		return true
	}
	at, ok := cr.TypeOf[e]
	if !ok || at == nil {
		return true
	}
	// Template form's first positional is a TkGroup. If the first
	// declared field is also TkGroup with the same Fields shape, we
	// can't disambiguate cheaply — treat as not-a-field-value.
	if at.Kind == TkGroup {
		return false
	}
	return true
}

// checkGroupCtorArgs validates each argument of a group constructor.
func (c *checker) checkGroupCtorArgs(call *parse.CallExpr, gd *parse.GroupDecl) {
	// Map field name -> declared FieldDef.
	byName := make(map[string]*parse.FieldDef, len(gd.Fields))
	for i := range gd.Fields {
		byName[gd.Fields[i].Name.Name] = &gd.Fields[i]
	}
	for i, a := range call.Args {
		var fd *parse.FieldDef
		if a.Name.Name != "" {
			fd = byName[a.Name.Name]
			if fd == nil {
				c.errorf(a.Span, "E_TYPE",
					"constructor field %q not declared in type %q",
					a.Name.Name, gd.Name.Name)
				continue
			}
		} else {
			if i >= len(gd.Fields) {
				continue
			}
			fd = &gd.Fields[i]
		}
		c.validateCtorArgTypeIn(a, fd, gd.Name.Name, c.groupFieldType(gd, fd.Name.Name))
	}
}

// checkUniverseGroupCtorArgs validates the arguments of a construction of
// a group the compiler declares itself (SinkResult, SinkOptions, the
// catalogue's value forms; check/universe.go), which has no GroupDecl:
// each argument names a declared member and binds to its type. A group
// without members (the shared catalogue singleton) is not checked.
// SinkOptions.budget is the Time package's Duration (R-15-SINK-15), which
// the universe cannot name, so it is matched against Time's own symbol.
func (c *checker) checkUniverseGroupCtorArgs(call *parse.CallExpr, sym *Symbol) {
	ti := sym.Type
	if sym.Kind != SymType || ti == nil || ti.Kind != TkGroup || len(ti.Fields) == 0 {
		return
	}
	for i, a := range call.Args {
		var f *Field
		if a.Name.Name != "" {
			for j := range ti.Fields {
				if ti.Fields[j].Name == a.Name.Name {
					f = &ti.Fields[j]
				}
			}
			if f == nil {
				c.errorf(a.Span, "E_TYPE",
					"constructor field %q not declared in type %q", a.Name.Name, sym.Name)
				continue
			}
		} else {
			if i >= len(ti.Fields) {
				continue
			}
			f = &ti.Fields[i]
		}
		if f.Type == typeSinkBudget {
			c.checkSinkBudgetArg(a)
			continue
		}
		fd := &parse.FieldDef{Name: parse.Ident{Name: f.Name}}
		c.validateCtorArgTypeIn(a, fd, sym.Name, f.Type)
	}
}

// checkSinkBudgetArg requires SinkOptions.budget to be a Time Duration
// (R-15-SINK-15, R-15-REG-2).
func (c *checker) checkSinkBudgetArg(a parse.Argument) {
	argTI, ok := c.cr.TypeOf[a.Value]
	if !ok || argTI == nil || argTI.Kind == TkBad {
		return
	}
	if c.isDurationType(argTI) {
		return
	}
	c.errorf(a.Span, "E_TYPE",
		"SinkOptions.budget is a Time Duration, got %s: write e.g. `budget = milliseconds(250)` with `use Time` (R-15-SINK-15)",
		c.typeName(argTI))
}

// groupFieldType returns the resolver's type for field name of gd. The
// resolver typed the field in the group's own scope, where a package's
// type shadows a universe one of the same name (Utf8's `CodePoint`
// range); a fresh lookup from the checker's scope can miss the package
// declaration and find the universe type. nil when unavailable.
func (c *checker) groupFieldType(gd *parse.GroupDecl, name string) *TypeInfo {
	sym := c.cr.Symbols[gd]
	if sym == nil || sym.Type == nil {
		return nil
	}
	for _, f := range sym.Type.Fields {
		if f.Name == name && f.Type != nil && f.Type.Kind != TkBad {
			return f.Type
		}
	}
	return nil
}

// checkVariantCtorArgs validates each argument of a union-variant
// constructor.
func (c *checker) checkVariantCtorArgs(call *parse.CallExpr, m *parse.UnionMember, parentName string) {
	byName := make(map[string]*parse.FieldDef, len(m.Fields))
	for i := range m.Fields {
		byName[m.Fields[i].Name.Name] = &m.Fields[i]
	}
	for i, a := range call.Args {
		var fd *parse.FieldDef
		if a.Name.Name != "" {
			fd = byName[a.Name.Name]
			if fd == nil {
				c.errorf(a.Span, "E_TYPE",
					"constructor field %q not declared in variant %q of %q",
					a.Name.Name, m.Name.Name, parentName)
				continue
			}
		} else {
			if i >= len(m.Fields) {
				continue
			}
			fd = &m.Fields[i]
		}
		c.validateCtorArgType(a, fd, m.Name.Name)
	}
}

// validateCtorArgType emits E_TYPE when the argument's type is
// incompatible with the declared field's type. Lenient on
// unresolved or generic types.
func (c *checker) validateCtorArgType(a parse.Argument, fd *parse.FieldDef, ctorName string) {
	c.validateCtorArgTypeIn(a, fd, ctorName, nil)
}

// validateCtorArgTypeIn is validateCtorArgType with the field's resolved
// type when the caller has it (resolved, nil to look it up).
func (c *checker) validateCtorArgTypeIn(a parse.Argument, fd *parse.FieldDef, ctorName string, resolved *TypeInfo) {
	declTI := resolved
	if declTI == nil {
		declTI = c.resolveFieldType(fd)
	}
	c.recordLiteralColl(a.Value, declTI) // phase P3: the literal's descriptor
	if declTI == nil || declTI.Kind == TkBad || declTI.Kind == TkTypeParam {
		return
	}
	if declTI.Kind == TkSequence || declTI.Kind == TkSet || declTI.Kind == TkCollection || IsIterableContract(c.cr, declTI) {
		// A collection or Iterable field binds its value as a declaration
		// does — the bounded rules, a collected range or Iterable object,
		// an Iterable(T)'s sources (R-04-GROUP-3: a construction binds each
		// field; finding #1232's survey: a range or an Iterable object was
		// refused here and a bounded value accepted into its counterpart).
		c.checkBinding(a.Value, declTI, "constructor "+ctorName+" field "+fd.Name.Name)
		return
	}
	if c.checkUnitBinding(a.Value, declTI) { // R-02-UNIT-8: a field is a slot
		return
	}
	c.checkStaticRange(a.Value, declTI, "constructor field "+ctorName+"."+fd.Name.Name) // #785
	// A Query step in method form binds by its element type (R-02-VAR-1,
	// finding #1217).
	if fits, handled := c.pipelineBinds(a.Value, declTI); handled {
		if !fits {
			c.errorf(a.Span, "E_TYPE",
				"constructor %q field %q expects %s, got %s; a collection's element type is invariant: convert the elements explicitly (R-02-VAR-1)",
				ctorName, fd.Name.Name, c.bindTypeName(declTI), c.pipelineDisplay(a.Value))
		}
		return
	}
	argTI, ok := c.cr.TypeOf[a.Value]
	if !ok || argTI == nil || argTI.Kind == TkBad {
		return
	}
	// A generic call's result is instantiated at the argument site.
	argTI = c.instantiatedCallResult(a.Value, argTI)
	// A placeholder bound by a type argument (`Discrete.val(Flag, 2)`)
	// is not substituted here; its call is checked on its own.
	if argTI.Kind == TkTypeParam {
		return
	}
	// §4.1.1: a member of type @T may be initialised either with an
	// @T value (e.g. another reference) or with a bare T value that
	// the compiler implicitly takes the address of, or omitted to
	// default to NONE. Unwrap one @ on the declared side so the
	// compatibility check operates on the underlying element kind.
	if declTI.Kind == TkRef && declTI.Elem != nil {
		declTI = declTI.Elem
	}
	// The field binds a present value to its (unwrapped) type: a bounded
	// field type range-checks it (R-02-ARITH-4, finding #771).
	if argTI.Kind != TkRef {
		if _, none := a.Value.(*parse.NoneLit); !none {
			c.notePromoteCheck(a.Value, argTI, declTI)
			c.recordRangeBind(a.Value, declTI) // finding #1075
		}
	}
	if argTI.Kind == TkRef && argTI.Elem != nil {
		argTI = argTI.Elem
	}
	// Finding #486: a field binding is nominal too (R-02-COUNT-8).
	if assignable(argTI, declTI) && c.bindCompatible(a.Value, argTI, declTI) {
		return
	}
	// R-01-NUMLIT_TYPE-6 (finding #125): a bare integer literal
	// flowing into a real-typed field is a specific, frequently-
	// made mistake that warrants its own diagnostic code so the
	// fix ("write 0.0" / "wrap in conversion") can be surfaced.
	if isRealKind(declTI) && isBareIntLit(a.Value) {
		c.emitIntLitInRealContext(a.Value, declTI,
			"constructor field "+ctorName+"."+fd.Name.Name)
		return
	}
	c.errorf(a.Span, "E_TYPE",
		"constructor %q field %q expects %s, got %s",
		ctorName, fd.Name.Name, c.typeName(declTI), c.typeName(argTI))
}

// resolveFieldType returns the TypeInfo for a field's declared
// TypeExpr. Goes through the same resolver helper used at group-
// resolution time; for forms the resolver does not recognise it
// returns BadType (which the caller treats as "skip").
func (c *checker) resolveFieldType(fd *parse.FieldDef) *TypeInfo {
	if fd == nil || fd.Typ == nil {
		return BadType
	}
	return c.lookupTypeExprName(fd.Typ)
}

// lookupTypeExprName resolves a TypeExpr to a TypeInfo using only
// the scope lookup (no recursive synthesis). Suffices for the
// validation cases brief 50 covers: NamedType, RefType, ParamType
// (List(T) etc.).
func (c *checker) lookupTypeExprName(t parse.TypeExpr) *TypeInfo {
	switch x := t.(type) {
	case *parse.NamedType:
		if len(x.Name) == 0 {
			return BadType
		}
		// Dotted path: walk via package members. For the
		// constructor-arg check we tolerate a partial walk and fall
		// through to BadType when a step does not resolve — the
		// caller skips on BadType.
		head := x.Name[0].Name
		sym := c.scope.Lookup(head)
		if sym == nil {
			return BadType
		}
		for i := 1; i < len(x.Name); i++ {
			if sym.Members == nil {
				return BadType
			}
			next, ok := sym.Members.Symbols[x.Name[i].Name]
			if !ok || len(next) == 0 {
				return BadType
			}
			sym = next[0]
		}
		if sym == nil || sym.Type == nil {
			return BadType
		}
		return sym.Type
	case *parse.RefType:
		inner := c.lookupTypeExprName(x.Elem)
		raw := inner != nil && inner.Kind == TkByte && c.inRuntimeUnit() // finding #1005
		if inner != nil && inner.Kind == TkRef {
			return inner // no nested optionality (R-08-MAP_OPT-1)
		}
		return &TypeInfo{Kind: TkRef, Elem: inner, RawAddress: raw}
	case *parse.ParamType:
		// For parametric types like List(Byte), look up the base
		// and tolerate the args: the resulting Kind is what
		// assignable cares about (TkSequence, TkSet, etc.).
		if simpleTypeName(x.Base) == "Range" && len(x.Args) == 1 && c.scope.Lookup("Range") == nil {
			// A Range(T) field holds a range value (§9.5, finding #1075):
			// an integer is no value of it.
			el := c.lookupTypeExprName(x.Args[0])
			return &TypeInfo{Kind: TkRange, Elem: el, Params: []*TypeInfo{el}}
		}
		return c.lookupTypeExprName(x.Base)
	}
	return BadType
}
