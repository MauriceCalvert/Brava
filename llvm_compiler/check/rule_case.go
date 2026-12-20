package check

import "bravac/parse"

// ruleCaseStmt enforces the case-dispatch rules on discrete and union
// subjects (§2.5, §5.4, §10.2):
//
//   - a value dispatch over a discrete subject (integer range,
//     enumeration, CodePoint, their subsets) is checked by value in
//     ruleCaseValues (rule_case_values.go);
//   - `when others` is rejected on union case dispatch
//     (R-05-DISPATCH-4 / E_CASE_OTHERS_FORBIDDEN);
//   - every variant of the union must be covered by a `when`, once
//     (R-05-DISPATCH-2 / R-10-CASE-1 / E_CASE_NONEXHAUSTIVE, R-10-CASE-6).
//
// A String subject is not discrete and is not checked here.
func (c *checker) ruleCaseStmt(s *parse.CaseStmt) {
	// Recurse first so nested case statements still get checked even
	// when the outer case fails the discrete predicate below.
	c.ruleExpr(s.Subject)
	subjectSym := c.subjectSymbol(s.Subject)
	for _, w := range s.Whens {
		for _, v := range w.Pattern.Values {
			c.ruleExpr(v)
		}
		restoreArm := c.pushVariantArm(subjectSym, w.Pattern)
		narrowed := c.narrowSubjectForWhen(subjectSym, w.Pattern)
		if narrowed {
			c.ruleBlock(w.Body)
			c.popNarrowLayer()
		} else {
			c.ruleBlock(w.Body)
		}
		restoreArm()
	}
	// A value dispatch over a discrete subject — an integer range, an
	// enumeration, CodePoint and their subsets — is checked by value
	// (R-10-CASE-1, -5, -6; finding #921).
	if c.ruleCaseValues(s) {
		return
	}
	variants := c.unionVariants(s.Subject)
	kind := "union"
	// Finding #43 M4: when the subject is the panic-bound variable of
	// an enclosing try / with-when-panic handler, the inferred panic
	// union from the protected body is the case's type. §15 R-15-TRY-4
	// permits `when others` on this dispatch form (unlike enum/union
	// dispatch where it is forbidden). The union holds the user payloads
	// (call graph included, finding #271) and the resource-class
	// catalogue panics the body can raise (finding #487).
	panicSubject := false
	if variants == nil {
		variants, panicSubject = c.panicSubjectVariants(s.Subject)
		if panicSubject {
			kind = "panic-union"
		}
	}
	if variants == nil && !panicSubject {
		return
	}
	covered := map[string]bool{}
	variantSet := map[string]bool{}
	for _, v := range variants {
		variantSet[v] = true
	}
	// Every member a `when` names must be a member of the subject's
	// type: an arm naming anything else can never match (R-10-CASE-5).
	// For the try union this rejects a logic- or fatal-class group,
	// never in the union (R-15-TRY-4), and a payload the body cannot
	// raise (R-15-TRY-3).
	// A try union that holds payloads no `when` can name (a String, a
	// number, a joined task's panic, a `panics any` call) is open for
	// user payload types: only catalogue groups are judged there.
	open := panicSubject && variantSet[panicOtherVariant]
	notMember := false
	member := func(span parse.Span, name string) {
		if (variantSet[name] || open && !isCatalogueGroup(name)) && covered[name] {
			// Each member is covered by one choice (R-10-CASE-6).
			c.errorf(span, "E_CASE_CHOICE_OVERLAP",
				"`when %s` covers %s, which an earlier choice already covers: each member is covered by one choice (R-10-CASE-6)",
				name, name)
			return
		}
		if variantSet[name] {
			covered[name] = true
			return
		}
		if open && !isCatalogueGroup(name) {
			covered[name] = true
			return
		}
		notMember = true
		c.errorf(span, "E_CASE_CHOICE_NOT_MEMBER",
			"`when %s` can never match: %s is not a member of the %s (R-10-CASE-5)",
			name, name, c.caseSubjectDescription(s.Subject, kind))
	}
	others := false
	for _, w := range s.Whens {
		if w.Pattern.Others {
			if panicSubject {
				// §15 R-15-TRY-4: `when others` covers any uncaught
				// panic type. Treat it as exhaustive.
				others = true
				continue
			}
			c.errorf(w.Span, "E_CASE_OTHERS_FORBIDDEN", // the `when others` arm (#620)
				"`when others` is forbidden on %s case dispatch; cover every variant explicitly",
				kind)
			return
		}
		for _, v := range w.Pattern.Values {
			switch x := v.(type) {
			case *parse.MemberExpr:
				switch {
				case panicSubject:
					// `when Panic.StackExhausted` names the group qualified.
					member(x.Span, x.Member.Name)
				case kind == "union" && c.qualifierNamesUnion(x.Object, s.Subject):
					// A qualified choice `when Xml.Node.CdataNode` names the
					// variant of the subject's union (R-12-COLL-2: the bare
					// name may be ambiguous across packages, finding #535).
					member(x.Span, x.Member.Name)
				case kind == "union":
					// The qualifier names another type: not a member.
					member(x.Span, exprText(x))
				}
			case *parse.IdentExpr:
				member(x.Span, x.Name.Name)
			}
		}
		if w.Pattern.TypeName != nil {
			if nt, ok := w.Pattern.TypeName.(*parse.NamedType); ok && len(nt.Name) > 0 {
				member(nt.Span, nt.Name[len(nt.Name)-1].Name)
			}
		}
	}
	if notMember || others {
		return
	}
	for _, v := range variants {
		if v == panicOtherVariant && panicSubject {
			c.errorf(s.Span, "E_CASE_NONEXHAUSTIVE",
				"case is not exhaustive: the try body can raise a payload that is not a record (a String such as `panic \"msg\"`, a number, ...), or calls through a function value typed `panics any`, so no `when` can name every member; add `when others` (R-15-TRY-4, R-15-TRY-8)")
			return
		}
		if !covered[v] {
			c.errorf(s.Span, "E_CASE_NONEXHAUSTIVE",
				"case is not exhaustive: %s variant %q not covered", kind, v)
			return
		}
	}
}

// caseSubjectDescription names the type a case dispatches on, for the
// E_CASE_CHOICE_NOT_MEMBER message.
func (c *checker) caseSubjectDescription(subject parse.Expr, kind string) string {
	if kind == "panic-union" {
		return "try union (the panics the protected body can raise; a logic- or fatal-class group is never one, R-15-TRY-4)"
	}
	word := "union"
	if ti := c.cr.TypeOf[subject]; ti != nil {
		return word + " " + DisplayName(c.cr, ti)
	}
	return word
}

// subjectSymbol returns the symbol referenced by a case subject when
// the subject is a simple identifier; nil otherwise. Narrowing layers
// key on Symbol, so non-ident subjects (`case x.field is …`) are not
// narrowed.
func (c *checker) subjectSymbol(subject parse.Expr) *Symbol {
	id, ok := subject.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, _ := c.cr.Refs[id]
	return sym
}

// narrowSubjectForWhen pushes a narrowing layer that re-types the
// case subject to the variant introduced by `when X`. Returns true
// when a layer was pushed and the caller must pop it after walking
// the body. The narrowing is best-effort: complex patterns (value
// lists, `others`, qualified type names) leave the subject unchanged.
func (c *checker) narrowSubjectForWhen(sym *Symbol, pattern parse.WhenPattern) bool {
	if sym == nil || pattern.Others {
		return false
	}
	name := ""
	if pattern.TypeName != nil {
		if nt, ok := pattern.TypeName.(*parse.NamedType); ok && len(nt.Name) > 0 {
			name = nt.Name[len(nt.Name)-1].Name
		}
	}
	if name == "" && len(pattern.Values) == 1 {
		if id, ok := pattern.Values[0].(*parse.IdentExpr); ok {
			name = id.Name.Name
		}
	}
	if name == "" {
		return false
	}
	variantSym := c.scope.Lookup(name)
	if variantSym == nil || variantSym.Type == nil {
		return false
	}
	c.pushNarrowLayer()
	c.narrowSym(sym, variantSym.Type)
	return true
}

// unionVariants returns the variant names of the union type the
// subject's resolved type wraps, or nil if subject is not a union.
func (c *checker) unionVariants(subject parse.Expr) []string {
	ti, ok := c.cr.TypeOf[subject]
	if !ok || ti == nil || ti.Kind != TkUnion {
		return nil
	}
	if len(ti.Cases) == 0 {
		// Some union TypeInfos carry their variants only via the
		// declaring TypeDecl, reachable through the bound symbol.
		td, ok := c.cr.DeclForType(ti).(*parse.TypeDecl)
		if ok {
			if ub, ok := td.Body.(*parse.UnionTypeBody); ok {
				out := make([]string, len(ub.Members))
				for i, m := range ub.Members {
					out[i] = m.Name.Name
				}
				return out
			}
		}
		return nil
	}
	out := make([]string, len(ti.Cases))
	for i, uc := range ti.Cases {
		out[i] = uc.Name
	}
	return out
}

// panicSubjectVariants — finding #43 M4. When the case subject is
// the panic-bound variable of an enclosing try / with-when-panic
// handler, returns the inferred panic-union and TRUE: the named static types
// of every panic the protected body can raise — both direct
// `panic <expr>` statements and, transitively, panics raised by
// functions the body calls (finding #271). Returns nil when the
// subject is not a panic variable (FALSE), or no named panic types are
// reachable (TRUE: the union is empty).
//
// The call-graph half (R-15-TRY-3, "the type of `e` is inferred from
// the call graph") is served by computePanic's per-function PanicOf
// summary, which runs before the rule pass; panicTypesInBlock unions
// a callee's PanicOf entry at each call site in the body.
func (c *checker) panicSubjectVariants(subject parse.Expr) ([]string, bool) {
	id, ok := subject.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return nil, false
	}
	switch decl := sym.Decl.(type) {
	case *parse.TryStmt:
		if sym.Name != decl.PanicVar.Name {
			return nil, false
		}
		return append(c.panicTypesInBlock(decl.Body, nil),
			c.resourcePanicsInBlock(decl.Body, nil)...), true
	case *parse.WithStmt:
		if sym.Name != decl.PanicVar.Name {
			return nil, false
		}
		return append(c.panicTypesInBlock(decl.Body, decl),
			c.resourcePanicsInBlock(decl.Body, decl)...), true
	}
	return nil, false
}

// panicTypesInBlock collects, in source order without duplicates, the
// named static types of every panic the protected block b can raise:
//
//   - direct `panic <expr>` statements in b, and
//   - panics raised transitively by functions b calls — looked up in
//     cr.PanicOf, the per-function call-graph panic summary computed by
//     computePanic before the rule pass (finding #271).
//
// Recurses into if / while / for / case bodies and into the bodies of
// nested with statements (their release-time panics propagate up into
// the enclosing handler). Stops at nested try frames — those swallow
// their own body's panics under the inner handler — but DOES recurse
// into the nested try's handler block (and its case dispatch) so
// re-panics from there register. Calls inside a nested try body are
// likewise excluded by virtue of not descending into it.
//
// self, when non-nil, is the `with` whose own handler is being typed:
// the payloads its bindings' user `release` methods raise at its end are
// members too (R-15-WITH-13), as are those of every nested with.
// The resource-class half of the union is resourcePanicsInBlock's.
//
// A string-form or otherwise unnamed panic (TkBad / TkString) is not a
// named variant — the case must use `when others` to catch it — so it
// contributes nothing to the inferred union here.
func (c *checker) panicTypesInBlock(b *parse.Block, self *parse.WithStmt) []string {
	if b == nil {
		return nil
	}
	seen := map[string]bool{}
	var names []string
	other := false
	var binders []string
	add := func(ti *TypeInfo) {
		if ti == nil {
			return
		}
		// A payload that is not a record — a String (`panic "boom"`,
		// the TkBad sentinel PanicOf records for it), a number, an
		// enumeration — has no group a `when` can name: only `when
		// others` catches it (R-15-TRY-4, finding #503; the Lean core's
		// PanicSet.other).
		if ti.Kind != TkGroup && ti.Kind != TkClass {
			other = true
			return
		}
		name := DisplayName(c.cr, ti)
		if name == "" || name == "<bad>" {
			other = true
			return
		}
		if seen[name] {
			return
		}
		seen[name] = true
		names = append(names, name)
	}
	// addCalleePanics unions the transitive panic types of every
	// function called within expression e (a call site in the protected
	// body) into the inferred union. The PanicOf entry already folds the
	// callee's own callees, so a single lookup per call site suffices.
	addCalleePanics := func(e parse.Expr) {
		w := astWalker{
			skipTryBody: true,
			exprPred: func(x parse.Expr) bool {
				call, ok := x.(*parse.CallExpr)
				if !ok {
					return false
				}
				for _, it := range c.advancedIterTypes(call) {
					for _, ti := range declaredPanicSet(c.cr, it).types {
						add(ti)
					}
				}
				if op := c.taskOp(call); op == "join" || op == "join_all" {
					// `join` re-raises the joined task's panic
					// (R-13-JOIN-1), of a type not tracked here.
					other = true
					return false
				}
				// R-15-TRY-8, R-11-FNTYPE-3: a call through a function
				// value contributes the panic set its type declares
				// (`panics any` opens the union); a call through a
				// parameter of the enclosing function, its parameter
				// type's. (This replaced finding #503's stand-in.)
				if vt := c.valueCallType(call); vt != nil {
					for _, ti := range declaredPanicSet(c.cr, vt).types {
						add(ti)
					}
					return false
				}
				fd := c.siteCallee(call)
				if fd == nil {
					id, ok := call.Func.(*parse.IdentExpr)
					if !ok {
						return false
					}
					sym, ok := c.cr.Refs[id]
					if !ok || sym == nil {
						return false
					}
					if fd, ok = sym.Decl.(*parse.FunctionDecl); !ok {
						return false
					}
				}
				// A call substitutes, for each parameter the callee
				// calls, the argument passed (R-00-PURITY-5 item 1).
				for _, ti := range c.sitePanicTypes(call, fd) {
					add(ti)
				}
				return false // keep walking for nested calls
			},
		}
		w.walkExpr(e)
	}
	// addReleasePanics unions the payloads a nested with's user
	// `release` methods raise at its end (R-15-WITH-13).
	addReleasePanics := func(ws *parse.WithStmt) {
		for _, fd := range c.withReleaseDecls(ws) {
			for _, ti := range c.cr.PanicOf[fd] {
				add(ti)
			}
		}
	}
	if self != nil {
		addReleasePanics(self)
	}
	var walk func(stmt parse.Stmt)
	walkBlock := func(b *parse.Block) {
		if b == nil {
			return
		}
		for _, s := range b.Stmts {
			walk(s)
		}
	}
	walk = func(stmt parse.Stmt) {
		if reraiseOfAny(stmt, binders) {
			// re-raises what a nested try body raised: walked at that try
			return
		}
		for _, fd := range c.iterAdvanceDecls(stmt) {
			for _, ti := range c.cr.PanicOf[fd] {
				add(ti)
			}
		}
		for _, it := range c.advancedIterTypes(stmt) {
			for _, ti := range declaredPanicSet(c.cr, it).types {
				add(ti)
			}
		}
		// Every statement may host call expressions whose callees panic;
		// scan them for transitive panic types. The statement-shape
		// switch below owns block recursion and try-frame exclusion.
		switch st := stmt.(type) {
		case *parse.PanicStmt:
			add(c.panicValueType(st.Value))
			addCalleePanics(st.Value)
		case *parse.IfStmt:
			addCalleePanics(st.Cond)
			walkBlock(st.Then)
			for _, ei := range st.Elsifs {
				addCalleePanics(ei.Cond)
				walkBlock(ei.Body)
			}
			walkBlock(st.Else)
		case *parse.WhileStmt:
			addCalleePanics(st.Cond)
			walkBlock(st.Body)
		case *parse.LoopStmt:
			walkBlock(st.Body)
		case *parse.ForStmt:
			addCalleePanics(st.Iter)
			walkBlock(st.Body)
		case *parse.YieldFromStmt:
			addCalleePanics(st.Iter)
		case *parse.CaseStmt:
			addCalleePanics(st.Subject)
			for _, w := range st.Whens {
				walkBlock(w.Body)
			}
		case *parse.TryStmt:
			// Body's panics are caught by the inner try frame — they
			// do not surface in our enclosing handler's union — unless
			// the handler re-raises its binder (R-15-TRY-10). Recurse
			// into the handler in case the handler re-panics.
			if ReraisesBinder(st) {
				walkBlock(st.Body)
			}
			binders = append(binders, st.PanicVar.Name)
			walkBlock(st.Handler)
			if st.HandlerCase != nil {
				walk(st.HandlerCase)
			}
			binders = binders[:len(binders)-1]
		case *parse.WithStmt:
			for _, bnd := range st.Bindings {
				addCalleePanics(bnd.Init)
			}
			addReleasePanics(st)
			walkBlock(st.Body)
			walkBlock(st.FailBody())
			walkBlock(st.Handler)
		case *parse.NameBindStmt:
			addCalleePanics(st.RHS)
		case *parse.CompoundAssignStmt:
			addCalleePanics(st.RHS)
		case *parse.DestructureStmt:
			addCalleePanics(st.RHS)
		case *parse.ReturnStmt:
			for _, v := range st.Values {
				addCalleePanics(v)
			}
		case *parse.ExprStmt:
			addCalleePanics(st.Expr)
		case *parse.TypedVarDecl:
			addCalleePanics(st.Init)
		case *parse.MutableVarDecl:
			addCalleePanics(st.Init)
		}
	}
	walkBlock(b)
	if other {
		names = append(names, panicOtherVariant)
	}
	return names
}

// panicOtherVariant stands in the inferred union for the payloads no
// `when` can name (R-15-TRY-4); only `when others` covers it.
const panicOtherVariant = "<other payload>"

// panicValueType returns the static type of a `panic <expr>` payload.
// Prefers the recorded TypeOf; when that is TkBad (the typechecker
// leaves a group / class constructor call's TypeOf as TkBad, since
// typeExpr only types TkFunc callees) it recovers the group / class
// type from the call's Func ident and its bound SymType symbol. Used
// by the try-block panic-union inference and by computePanic's
// per-function direct-panic collection.
func (c *checker) panicValueType(value parse.Expr) *TypeInfo {
	return PanicPayloadType(c.cr, value)
}

// PanicPayloadType is panicValueType for consumers outside the checker:
// the lowerer tags a typed panic with its payload's type name so a
// handler `case` can dispatch on it at run time (R-15-TRY-2).
func PanicPayloadType(cr *CheckResult, value parse.Expr) *TypeInfo {
	if ti, ok := cr.TypeOf[value]; ok && ti != nil && ti.Kind != TkBad {
		return ti
	}
	ce, ok := value.(*parse.CallExpr)
	if !ok {
		return nil
	}
	id, ok := ce.Func.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, ok := cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymType {
		return nil
	}
	return sym.Type
}

// qualifierNamesUnion reports whether q, the qualifier of a `when U.V`
// choice (`Node`, `Xml.Node`), denotes the union the case subject has.
// A qualifier the checker cannot resolve to a type is not judged here.
func (c *checker) qualifierNamesUnion(q parse.Expr, subject parse.Expr) bool {
	st := c.cr.TypeOf[subject]
	var sym *Symbol
	switch x := q.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				sym = pkg.Members.Lookup(x.Member.Name)
			}
		}
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return true
	}
	return sym.Type == st
}

// isCatalogueGroup reports a group of the §15.6 panic catalogue: a
// resource-, logic- or fatal-class group.
func isCatalogueGroup(name string) bool {
	return isResourceGroup(name) || logicPanicGroups[name] || fatalPanicGroups[name] ||
		name == "SinkTimeout"
}
