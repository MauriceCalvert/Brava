package lower

import (
	"fmt"
	"os"
	"sort"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Monomorphisation of generic functions (finding #400; §2 "Because Brava
// uses monomorphisation", §12.14 "monomorphisation needs a body per
// instantiation").
//
// A user function whose parameters mention a type parameter (`a: T:
// Comparable`) used to lower to one type-erased body: every T value was a
// boxed i64 bit pattern, and an operator on two T operands compared the
// patterns — wrong for two negative reals, allocation order for String.
//
// Each call whose type arguments are all concrete now calls an instance
// of the function specialised to those arguments. The instance is lowered
// after the current function (the builder has one open function at a
// time) by temporarily overwriting the function's type-parameter
// TypeInfo nodes with the concrete types: every lowering path that reads
// a type (cr.TypeOf, symbol types, the signature) then sees the concrete
// type and emits the concrete operation. The nodes are restored after the
// body. A call whose type arguments are not all known keeps calling the
// erased body, which is still emitted.

// genericInstance is one pending (function, type arguments) body.
type genericInstance struct {
	fd      *parse.FunctionDecl
	pkg     string
	mangled string
	subst   map[string]*check.TypeInfo
	names   map[string]string // type-parameter name -> type-argument name
	// cr is the consumed package's CheckResult when fd belongs to an
	// extern package (finding #544); the instance is then internal to
	// this module.
	cr *check.CheckResult
	// sole: a sole variant's owned parameters (sole.go, finding #2285);
	// nil for an ordinary instance
	sole []bool
	// bor: a projection's borrowing variant (borrow_result.go)
	bor bool
}

// externCRFor returns the CheckResult of the extern package declaring
// fd, or nil when fd is not a consumed package's function.
func (l *lowerer) externCRFor(fd *parse.FunctionDecl) *check.CheckResult {
	for _, ext := range l.externs {
		if ext.CR == nil {
			continue
		}
		if _, ok := ext.CR.Symbols[fd]; ok {
			return ext.CR
		}
	}
	return nil
}

// symOf returns fd's symbol from this unit's CheckResult or, for a
// consumed package's function, from that package's.
func (l *lowerer) symOf(fd *parse.FunctionDecl) *check.Symbol {
	if sym := l.cr.Symbols[fd]; sym != nil {
		return sym
	}
	if cr := l.externCRFor(fd); cr != nil {
		return cr.Symbols[fd]
	}
	return nil
}

// orig names the type-parameter nodes an enclosing instance has overwritten
// with its type arguments (lowerGenericInstance): a sibling function of a
// consumed generic class shares them, and stays generic (finding #857).
func genericParamNamesIn(cr *check.CheckResult, fd *parse.FunctionDecl, orig map[*check.TypeInfo]string) []string {
	sym := cr.Symbols[fd]
	if sym == nil || sym.Type == nil {
		return nil
	}
	seen := map[string]bool{}
	inFields := map[*check.TypeInfo]bool{}
	var walk func(ti *check.TypeInfo, depth int)
	walk = func(ti *check.TypeInfo, depth int) {
		if ti == nil || depth > 8 {
			return
		}
		if name, ok := orig[ti]; ok {
			seen[name] = true
			return
		}
		if ti.Kind == check.TkTypeParam {
			if ti.ParamName != "" {
				seen[ti.ParamName] = true
			}
			return
		}
		walk(ti.Elem, depth+1)
		walk(ti.Key, depth+1)
		walk(ti.Value, depth+1)
		if ti.Kind == check.TkFunc {
			// a type parameter only a function-typed parameter names
			// (Kernel's run_input: `shade: function(PixelPoint, K) return
			// Pixel`) is bound by the function value's type
			// (unifyTypeParams); its erased body is never emitted, which
			// the OIR refuses ("generic")
			for _, p := range ti.Params {
				walk(p, depth+1)
			}
			for _, r := range ti.Returns {
				walk(r, depth+1)
			}
			return
		}
		switch ti.Kind {
		case check.TkSequence, check.TkSet, check.TkCollection,
			// An instance of a generic group / class / union (`b: Box(T)`,
			// finding #526) carries its type arguments in Params; so does
			// a contract type (`xs: Iterable(T)`)
			check.TkGroup, check.TkClass, check.TkUnion, check.TkContract:
			for _, p := range ti.Params {
				walk(p, depth+1)
			}
			if len(ti.Params) == 0 && (ti.Kind == check.TkGroup || ti.Kind == check.TkClass) && !inFields[ti] {
				// a type declared inside a generic class (BinaryTree's
				// `group Node is value: T ...`) is generic in the class's
				// type parameters through its fields
				inFields[ti] = true
				for _, f := range ti.Fields {
					walk(f.Type, depth+1)
				}
			}
		}
	}
	for _, p := range sym.Type.Params {
		walk(p, 0)
	}
	// a type parameter only the result names (`priority_queue() return
	// PriorityQueue(T)`, Parse's `as_typed`) is bound by the call's
	// destination (instantiateCall)
	for _, r := range sym.Type.Returns {
		walk(r, 0)
	}
	if len(seen) == 0 {
		return nil
	}
	names := make([]string, 0, len(seen))
	for n := range seen {
		names = append(names, n)
	}
	sort.Strings(names)
	return names
}

// funcTypeParamNames returns the type-parameter names that ft's
// function-typed parameters name in their own parameters or results.
func funcTypeParamNames(ft *check.TypeInfo, orig map[*check.TypeInfo]string) []string {
	if ft == nil {
		return nil
	}
	var out []string
	seen := map[string]bool{}
	var walk func(ti *check.TypeInfo, depth int)
	walk = func(ti *check.TypeInfo, depth int) {
		if ti == nil || depth > 8 {
			return
		}
		if name, ok := orig[ti]; ok {
			if !seen[name] {
				seen[name] = true
				out = append(out, name)
			}
			return
		}
		if ti.Kind == check.TkTypeParam {
			if ti.ParamName != "" && !seen[ti.ParamName] {
				seen[ti.ParamName] = true
				out = append(out, ti.ParamName)
			}
			return
		}
		walk(ti.Elem, depth+1)
		walk(ti.Key, depth+1)
		walk(ti.Value, depth+1)
		for _, p := range ti.Params {
			walk(p, depth+1)
		}
		for _, r := range ti.Returns {
			walk(r, depth+1)
		}
	}
	for _, p := range ft.Params {
		if p != nil && p.Kind == check.TkFunc {
			walk(p, 0)
		}
	}
	return out
}

// unifyTypeParams binds the type parameters in declared against the
// concrete type actual, recording each binding in subst. A mismatch or a
// second, different binding is ignored here; concreteness is checked by
// the caller.
func unifyTypeParams(declared, actual *check.TypeInfo, subst map[string]*check.TypeInfo, depth int, orig map[*check.TypeInfo]string) {
	if declared == nil || actual == nil || depth > 8 {
		return
	}
	// a parameter declared in Collections with the library's `class
	// List(T)` (List's own functions) is the built-in List
	if declared.Kind == check.TkClass {
		declared = check.LibraryCollectionView(declared)
	}
	if actual.Kind == check.TkClass {
		actual = check.LibraryCollectionView(actual)
	}
	name, overwritten := orig[declared]
	if declared.Kind == check.TkTypeParam || overwritten {
		if !overwritten {
			name = declared.ParamName
		}
		if name == "" {
			return
		}
		// A binding to a type still open (the empty `priority_queue()`'s
		// PriorityQueue(T), finding #594) yields to a later concrete one.
		if prev, ok := subst[name]; !ok || (!concreteType(prev, 0) && concreteType(actual, 0)) {
			subst[name] = actual
		}
		return
	}
	if declared.Kind == check.TkSequence && actual.Kind == check.TkSet {
		// A Set is a Query source: the List of its elements, ascending
		// (§17.2, R-17-SET-3; FX8), and its seq is that List.
		unifyTypeParams(setElemType(declared), setElemType(actual), subst, depth+1, orig)
		return
	}
	if declared.Kind != actual.Kind {
		return
	}
	switch declared.Kind {
	case check.TkSequence, check.TkSet:
		// The element type lives on Elem or Params[0] depending on how
		// the type was built.
		unifyTypeParams(setElemType(declared), setElemType(actual), subst, depth+1, orig)
		return
	case check.TkCollection:
		unifyTypeParams(collOrderKeyType(declared), collOrderKeyType(actual), subst, depth+1, orig)
		unifyTypeParams(mapValueType(declared), mapValueType(actual), subst, depth+1, orig)
		return
	}
	unifyTypeParams(declared.Elem, actual.Elem, subst, depth+1, orig)
	unifyTypeParams(declared.Key, actual.Key, subst, depth+1, orig)
	unifyTypeParams(declared.Value, actual.Value, subst, depth+1, orig)
	for i := 0; i < len(declared.Params) && i < len(actual.Params); i++ {
		unifyTypeParams(declared.Params[i], actual.Params[i], subst, depth+1, orig)
	}
	if len(declared.Params) == 0 && (declared.Kind == check.TkGroup || declared.Kind == check.TkClass) && len(declared.Fields) == len(actual.Fields) {
		// a type declared inside a generic class: its fields carry the
		// class's type parameters (genericParamNamesIn)
		for i := range declared.Fields {
			unifyTypeParams(declared.Fields[i].Type, actual.Fields[i].Type, subst, depth+1, orig)
		}
	}
	// a function-typed parameter's result (`field: function(T) return N`,
	// Query.average) binds N from the function value's (finding #289)
	for i := 0; i < len(declared.Returns) && i < len(actual.Returns); i++ {
		unifyTypeParams(declared.Returns[i], actual.Returns[i], subst, depth+1, orig)
	}
}

// concreteType reports whether ti carries no type parameter and no
// unresolved type, i.e. it is usable as a type argument.
func concreteType(ti *check.TypeInfo, depth int) bool {
	if ti == nil || depth > 8 {
		return ti != nil
	}
	switch ti.Kind {
	case check.TkTypeParam, check.TkBad:
		return false
	}
	for _, sub := range []*check.TypeInfo{ti.Elem, ti.Key, ti.Value} {
		if sub != nil && !concreteType(sub, depth+1) {
			return false
		}
	}
	return true
}

// instantiateCall returns the mangled name and the substitution of the
// instance a call to the generic fd with these argument expressions
// needs, queueing the instance the first time. ok is false when fd is
// not generic, has no body, or a type argument is not concrete.
func (l *lowerer) instantiateCall(fd *parse.FunctionDecl, base string, argExprs []parse.Expr, call parse.Expr) (string, map[string]*check.TypeInfo, bool) {
	return l.instantiateTypes(fd, base, l.instArgTypes(argExprs), l.callDestType(call))
}

// instArgTypes is the type each argument expression offers unification.
func (l *lowerer) instArgTypes(argExprs []parse.Expr) []*check.TypeInfo {
	argTypes := make([]*check.TypeInfo, len(argExprs))
	for i, a := range argExprs {
		if a != nil {
			if l.isTypeRangeAttr(a) {
				// `T'range` collected into a List or Set parameter: the List
				// of T's members (FX13 #1232)
				if ax, ok := a.(*parse.AttrExpr); ok {
					if id, ok := ax.X.(*parse.IdentExpr); ok {
						if sym := l.cr.Refs[id]; sym != nil && sym.Type != nil {
							argTypes[i] = &check.TypeInfo{Kind: check.TkSequence, Elem: sym.Type, Params: []*check.TypeInfo{sym.Type}}
							continue
						}
					}
				}
			}
			argTypes[i] = l.argTypeForUnify(a)
			if argTypes[i] == nil {
				// an operand the checker left untyped (an identifier in an
				// f-string's interpolation): its binding's type
				argTypes[i] = l.exprTypeInfo(a)
			}
		}
	}
	return argTypes
}

// instantiateTypes is instantiateCall over the arguments' types and the
// result's destination type (nil when unknown): a call the lowerer makes on
// the program's behalf (Parse's prebuilt) instantiates by it too.
func (l *lowerer) instantiateTypes(fd *parse.FunctionDecl, base string, argTypes []*check.TypeInfo, dest *check.TypeInfo) (string, map[string]*check.TypeInfo, bool) {
	names, subst, foreignCR, ok := l.instancePlan(fd, argTypes, dest)
	if !ok {
		return "", nil, false
	}
	return l.queueInstance(fd, base, names, subst, foreignCR)
}

// callGetsInstance reports whether the call of the generic fd with these
// argument expressions calls an instance (every concrete call does,
// finding #977; FX9's criterion for a consumed package's erased body is
// moot on this line).
func (l *lowerer) callGetsInstance(fd *parse.FunctionDecl, argExprs []parse.Expr, call parse.Expr) bool {
	_, _, _, ok := l.instancePlan(fd, l.instArgTypes(argExprs), l.callDestType(call))
	return ok
}

// instancePlan decides instantiateTypes's instance without queueing it:
// the type-parameter names, the substitution and the consumed package's
// CheckResult (nil for this module's own function).
func (l *lowerer) instancePlan(fd *parse.FunctionDecl, argTypes []*check.TypeInfo, dest *check.TypeInfo) ([]string, map[string]*check.TypeInfo, *check.CheckResult, bool) {
	if fd == nil || fd.Body == nil || fd.IntrinsicName != "" {
		return nil, nil, nil, false
	}
	// Every call of a generic function with concrete type arguments calls
	// its instance, in its own unit and in a consumer, the constructors
	// and the functions of a generic class included (finding #977,
	// docs/implement/rc_migration_plan.md 1.4): an instance owns its T values as a
	// monomorphic function does, so no T travels as a machine word nobody
	// counts. A consumed package's instance is lowered here against the
	// package's CheckResult (foreignCR).
	cr := l.cr
	var foreignCR *check.CheckResult
	if cr.Symbols[fd] == nil {
		if foreignCR = l.externCRFor(fd); foreignCR == nil {
			return nil, nil, nil, false
		}
		cr = foreignCR
	} else if l.foreignInstCR != nil && l.foreignInstCR == cr {
		// Inside a consumed package's instance (l.cr is that package's
		// CheckResult) its own functions are still foreign to this module.
		foreignCR = cr
	}
	names := genericParamNamesIn(cr, fd, l.instOrigParam)
	if len(names) == 0 {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: instancePlan %s no names\n", fd.Name.Name)
		}
		return nil, nil, nil, false
	}
	sym := cr.Symbols[fd]
	subst := map[string]*check.TypeInfo{}
	for i, actual := range argTypes {
		if i >= len(sym.Type.Params) {
			break
		}
		if actual == nil {
			continue
		}
		actual = check.AsList(actual) // a String is a List(CodePoint): CodePoint binds T
		if pt := sym.Type.Params[i]; pt != nil && (pt.Kind == check.TkSequence || pt.Kind == check.TkSet || l.isIterableSlot(pt)) {
			// a range value its List, Set or Iterable(T)
			// parameter collects (FX13 #1232, R-09-RANGE-2,
			// R-02-SUBSET-3): the List of its elements binds T
			// (an Iterable class object, its iterator's element; a List
			// stream given a Set parameter, its element — the Set it is
			// collected into)
			var el *check.TypeInfo
			switch {
			case check.IsRangeValue(actual) && actual.Elem != nil:
				el = actual.Elem
			case actual.Kind == check.TkClass:
				el = l.iterableClassElem(actual)
			case l.isIterableSlot(actual) && len(actual.Params) == 1:
				el = actual.Params[0] // an Iterable(T) value: the List it holds
			case (actual.Kind == check.TkSequence || actual.Kind == check.TkSet) && actual.Kind != pt.Kind && pt.Kind != check.TkContract:
				el = setElemType(actual)
			}
			if el != nil {
				k := check.TkSequence
				if pt.Kind == check.TkSet {
					k = check.TkSet
				}
				actual = &check.TypeInfo{Kind: k, Elem: el, Params: []*check.TypeInfo{el}}
			}
			if l.isIterableSlot(pt) && len(pt.Params) == 1 && (actual.Kind == check.TkSequence || actual.Kind == check.TkSet) && setElemType(actual) != nil {
				// an `Iterable(T)` parameter given a List, a Set or a
				// stream (its List): T is its element (as oir_range's
				// generic range calls bind it)
				unifyTypeParams(pt.Params[0], setElemType(actual), subst, 0, l.instOrigParam)
				continue
			}
		}
		unifyTypeParams(sym.Type.Params[i], actual, subst, 0, l.instOrigParam)
	}
	if len(sym.Type.Returns) == 1 && dest != nil {
		// what the arguments leave open, the call's destination binds
		// (the checker's recordGenericDest, or the call's own concrete
		// type)
		unifyTypeParams(sym.Type.Returns[0], dest, subst, 0, l.instOrigParam)
	}
	if l.instSubst != nil && l.curInstFd != nil {
		// a sibling function of the class whose instance is being lowered
		// (BinaryTree's rotate_right(n: Node) inside insert_at's instance):
		// the class's type parameters it leaves open are the instance's
		// (one class instance, one T)
		if cd := l.classDeclOf(cr, fd); cd != nil && cd == l.classDeclOf(l.cr, l.curInstFd) {
			for _, n := range names {
				if prev, ok := subst[n]; (!ok || !concreteType(prev, 0)) && l.instSubst[n] != nil {
					subst[n] = l.instSubst[n]
				}
			}
		}
	}
	// A type parameter named only by a function-typed parameter (`R` of
	// `select(s, projection: function(T) return R)`) is the instance's
	// too when the function argument binds it: its body builds values of
	// it (a yield stream of R), whose storage must know the type (FX9,
	// #1209: the stream's elements were never dropped).
	have := map[string]bool{}
	for _, n := range names {
		have[n] = true
	}
	for _, n := range funcTypeParamNames(sym.Type, l.instOrigParam) {
		if ti, ok := subst[n]; ok && !have[n] && concreteType(ti, 0) {
			names = append(names, n)
			have[n] = true
		}
	}
	sort.Strings(names)
	for _, n := range names {
		ti, ok := subst[n]
		if !ok || !concreteType(ti, 0) {
			if os.Getenv("OIR_WHY") != "" {
				fmt.Fprintf(os.Stderr, "oir-why: instancePlan %s names %v param %s open (%v)\n", fd.Name.Name, names, n, ti)
			}
			return nil, nil, nil, false
		}
	}
	return names, subst, foreignCR, true
}

// queueInstance names the instance of fd under subst and queues it the
// first time (instantiateCall).
func (l *lowerer) queueInstance(fd *parse.FunctionDecl, base string, names []string, subst map[string]*check.TypeInfo, foreignCR *check.CheckResult) (string, map[string]*check.TypeInfo, bool) {
	var key strings.Builder
	key.WriteString(base)
	typeNames := map[string]string{}
	for _, n := range names {
		ti, ok := subst[n]
		if !ok || !concreteType(ti, 0) {
			return "", nil, false
		}
		tn := sanitizeTypeName(l.instanceTypeName(ti))
		typeNames[n] = tn
		key.WriteString("__")
		key.WriteString(n)
		key.WriteString("_")
		key.WriteString(tn)
	}
	mangled := key.String()
	if l.genericInstances == nil {
		l.genericInstances = map[string]bool{}
	}
	// Snapshot the type arguments: inside a generic instance they can be
	// nodes that are only temporarily concrete (restored after the body).
	if l.instCopyNames == nil {
		l.instCopyNames = map[*check.TypeInfo]string{}
	}
	for n, ti := range subst {
		c := *ti
		subst[n] = &c
		l.instCopyNames[&c] = typeNames[n]
	}
	if !l.genericInstances[mangled] {
		l.genericInstances[mangled] = true
		l.genericQueue = append(l.genericQueue, genericInstance{
			fd: fd, pkg: l.pkg, mangled: mangled, subst: subst, names: typeNames,
			cr: foreignCR,
		})
	}
	return mangled, subst, true
}

// callDestType is the concrete type of a generic call's result: the
// instance its destination fixes (ExprTypes, recordGenericDest) or the
// call's own type when it is concrete; nil otherwise.
func (l *lowerer) callDestType(call parse.Expr) *check.TypeInfo {
	if call == nil {
		return nil
	}
	if t := l.argDests[call]; t != nil {
		return t
	}
	for _, t := range []*check.TypeInfo{l.cr.ExprTypes[call], l.cr.TypeOf[call]} {
		if t != nil && l.instSubst != nil && hasTypeParam(t) {
			t = l.substInstance(t, l.instSubst, 0)
		}
		if t != nil && t.Kind != check.TkBad && !hasTypeParam(t) && concreteType(t, 0) {
			return t
		}
	}
	return nil
}

// instanceTypeName names a type argument for the instance's mangled name.
func (l *lowerer) instanceTypeName(ti *check.TypeInfo) string {
	if name, ok := l.instTypeNames[ti]; ok {
		return name
	}
	if name, ok := l.instCopyNames[ti]; ok {
		return name
	}
	name := l.instanceBaseName(ti)
	aggregate := ti.Kind == check.TkGroup || ti.Kind == check.TkClass || ti.Kind == check.TkUnion
	if aggregate && len(ti.Params) == 0 {
		// a type this unit does not name itself (a consumed package's
		// group reached through another's signature): its declaring
		// package's name (baseTypeName scans the consumed packages)
		if bn := l.baseTypeName(ti); bn != "" && bn != "group" && bn != "class" {
			name = bn
		}
	}
	if aggregate && len(ti.Params) > 0 && !l.declaredTypeName(ti) {
		// An instance of a generic group, class or union is named by its
		// generic base and its type arguments. Its own TypeInfo has no
		// Symbol, so DisplayName answers the kind word ("class"), and every
		// generic class instance used as a type argument shared one
		// instance: Som's at_put(Vector(T)) for T = Vector(DfsNumber) and
		// T = IdentitySet(DfsNumber) were one function whose element
		// release freed an IdentitySet as a Vector, corrupting the heap
		// (finding #2263).
		name = l.genericBaseName(ti)
		for _, p := range ti.Params {
			name += "_" + l.instanceTypeName(p)
		}
	}
	if name == "" {
		name = ir.LLVMType(ti)
	}
	if ti.Elem != nil {
		name += "_" + l.instanceTypeName(ti.Elem)
	}
	if ti.Key != nil {
		name += "_" + l.instanceTypeName(ti.Key)
	}
	if ti.Value != nil {
		name += "_" + l.instanceTypeName(ti.Value)
	}
	if ti.Elem == nil && ti.Key == nil && ti.Value == nil &&
		(ti.Kind == check.TkSequence || ti.Kind == check.TkSet || ti.Kind == check.TkCollection) {
		// a List, Set or Map carrying its type arguments in Params: they
		// name the instance, or List(List(X)) and List(List(List(X)))
		// would share one instance (a priority queue of nested Lists
		// ordered its elements by the shallower comparison; finding #1620)
		for _, p := range ti.Params {
			name += "_" + l.instanceTypeName(p)
		}
	}
	return name
}

// instanceBaseName is the name instanceTypeName starts from: DisplayName's,
// except that a variable, parameter, field or constant declared with ti's
// TypeInfo does not name it. Every use of List(Index) in a unit shares one
// TypeInfo, so one `mutable gathered: List(Index)` made every instance over
// it `gathered_Index` where the same type another unit spells is `List_Index`
// (finding #3261). A type this unit only holds is named by the package that
// declares it.
func (l *lowerer) instanceBaseName(ti *check.TypeInfo) string {
	name, bound := check.DisplayNameDeclared(l.cr, ti)
	if bound {
		if declared := l.externDeclaredName(ti); declared != "" {
			return declared
		}
	}
	return name
}

// declaredTypeName reports whether a type declaration of this unit names
// ti itself (`type Queue is PriorityQueue(Score)`): that name is unique
// to the instance. Any other name DisplayName finds for an instance is a
// kind word or a binding's name, which two instances can share.
func (l *lowerer) declaredTypeName(ti *check.TypeInfo) bool {
	sym := l.cr.DeclaringSymbolForType(ti)
	return sym != nil && sym.Kind == check.SymType && sym.Name != "" && sym.Type == ti
}

// declaredGenericBase is the declared name of the generic group, class or
// union ti was instantiated from (`Vector` for `Vector(DfsNumber)`); ok is
// false when no declared name is found.
func (l *lowerer) declaredGenericBase(ti *check.TypeInfo) (string, bool) {
	isName := func(s string) bool { return s != "" && s != "group" && s != "class" && s != "union" }
	if ti.ClassName != "" {
		return ti.ClassName, true
	}
	if base := l.cr.GenericBase(ti); base != nil && base != ti {
		if bn := l.baseTypeName(base); isName(bn) {
			return bn, true
		}
		if base.ClassName != "" {
			return base.ClassName, true
		}
	}
	if bn := l.baseTypeName(ti); isName(bn) {
		return bn, true
	}
	return "", false
}

// genericBaseName is the declared name of the generic group, class or
// union a type-argument instance ti was instantiated from (`Vector` for
// `Vector(DfsNumber)`). When no name is found it answers the kind word
// with ti's field and case names, so two different generic bases over
// the same arguments still name different instances.
func (l *lowerer) genericBaseName(ti *check.TypeInfo) string {
	if bn, ok := l.declaredGenericBase(ti); ok {
		return bn
	}
	name := check.DisplayName(l.cr, ti)
	for _, f := range ti.Fields {
		name += "_" + f.Name
	}
	for _, c := range ti.Cases {
		name += "_" + c.Name
	}
	return name
}

func sanitizeTypeName(s string) string {
	var b strings.Builder
	for _, r := range s {
		switch {
		case r >= 'a' && r <= 'z', r >= 'A' && r <= 'Z', r >= '0' && r <= '9', r == '_':
			b.WriteRune(r)
		default:
			b.WriteRune('_')
		}
	}
	return b.String()
}

// drainGenericInstances lowers every queued instance; lowering one may
// queue more (a generic body calling another generic).
func (l *lowerer) drainGenericInstances() {
	for len(l.genericQueue) > 0 {
		inst := l.genericQueue[0]
		l.genericQueue = l.genericQueue[1:]
		if inst.sole != nil {
			l.lowerSoleVariant(inst) // finding #2285
			continue
		}
		if inst.bor {
			l.lowerBorVariant(inst)
			continue
		}
		l.lowerGenericInstance(inst)
	}
}

// lowerGenericInstance lowers inst.fd's body under inst.subst.
func (l *lowerer) lowerGenericInstance(inst genericInstance) {
	if l.instByName == nil {
		l.instByName = map[string]genericInstance{}
	}
	l.instByName[inst.mangled] = inst // (a sole variant's base, sole.go)
	l.lowerGenericInstanceBody(inst, inst.mangled)
}

// lowerGenericInstanceBody is lowerGenericInstance emitting the body under
// the symbol name.
func (l *lowerer) lowerGenericInstanceBody(inst genericInstance, name string) {
	if inst.cr != nil {
		savedCR, savedForeign, savedHome := l.cr, l.foreignInstCR, l.homeCR
		if l.homeCR == nil {
			l.homeCR = l.cr
		}
		l.cr, l.foreignInstCR = inst.cr, inst.cr
		defer func() { l.cr, l.foreignInstCR, l.homeCR = savedCR, savedForeign, savedHome }()
	}
	nodes := l.typeParamNodesOf(inst.fd, inst.subst)
	saved := make([]check.TypeInfo, len(nodes))
	if l.instTypeNames == nil {
		l.instTypeNames = map[*check.TypeInfo]string{}
	}
	if l.instOrigParam == nil {
		l.instOrigParam = map[*check.TypeInfo]string{}
	}
	for i, n := range nodes {
		saved[i] = *n
		param := n.ParamName
		*n = *inst.subst[param]
		// The overwritten node has no declaration of its own; keep the
		// type argument's name for the instances it reaches.
		l.instTypeNames[n] = inst.names[param]
		l.instOrigParam[n] = param
	}
	defer func() {
		for i, n := range nodes {
			*n = saved[i]
			delete(l.instTypeNames, n)
			delete(l.instOrigParam, n)
		}
	}()
	savedPkg, savedSubst, savedInstFd := l.pkg, l.instSubst, l.curInstFd
	l.pkg, l.instSubst, l.curInstFd = inst.pkg, inst.subst, inst.fd
	defer func() { l.curInstFd = savedInstFd }()
	l.lowerFunctionNamed(inst.fd, inst.pkg, name)
	if name == inst.mangled && !l.curReuse && l.curSole == nil && !l.curBor && l.reuseEligibleInst(inst.fd) {
		// a generic template constructor's instance: its in-place variant
		// beside it (rebind.go, rebindsTemplate's instCall)
		l.lowerReuseVariant(inst.fd, inst.pkg, inst.mangled)
	}
	if inst.cr != nil {
		// Each consuming module holds its own copy.
		for _, f := range l.b.Mod.Funcs {
			if (f.Name == name || f.Name == reuseName(name) || f.Name == ownName(name)) && !f.Sig.Internal() {
				f.Sig.SetInternal(true)
			}
		}
	}
	l.pkg, l.instSubst = savedPkg, savedSubst
}

// typeParamNodesOf collects the distinct TkTypeParam TypeInfo nodes named
// in subst that fd's signature, its declared symbols and the types of its
// expressions reach.
func (l *lowerer) typeParamNodesOf(fd *parse.FunctionDecl, subst map[string]*check.TypeInfo) []*check.TypeInfo {
	seen := map[*check.TypeInfo]bool{}
	var out []*check.TypeInfo
	visited := map[*check.TypeInfo]bool{}
	// The signatures of the other functions are theirs: a call in fd's
	// body reaches the callee's parameter / result nodes (through the
	// callee identifier and the call's type), and overwriting them would
	// make a generic callee look concrete while fd's instance is lowered.
	foreign := map[*check.TypeInfo]bool{}
	var mark func(ti *check.TypeInfo, depth int)
	mark = func(ti *check.TypeInfo, depth int) {
		if ti == nil || depth > 10 || foreign[ti] {
			return
		}
		foreign[ti] = true
		mark(ti.Elem, depth+1)
		mark(ti.Key, depth+1)
		mark(ti.Value, depth+1)
		for _, p := range ti.Params {
			mark(p, depth+1)
		}
		for _, r := range ti.Returns {
			mark(r, depth+1)
		}
	}
	for decl, sym := range l.cr.Symbols {
		if other, ok := decl.(*parse.FunctionDecl); ok && other != fd && sym != nil {
			mark(sym.Type, 0)
		}
	}
	forEachNode(fd, func(node parse.Node) {
		call, ok := node.(*parse.CallExpr)
		if !ok {
			return
		}
		if sym := l.calleeSymOf(call); sym != nil {
			if callee, ok := sym.Decl.(*parse.FunctionDecl); ok && callee != fd && l.cr.Symbols[callee] == nil {
				mark(sym.Type, 0)
			}
		}
	})
	// A consumed generic class's type parameter is named by every one of
	// its functions' signatures, through several nodes (and the List(T) &
	// co. built over them); in an instance of one of them (lowered here,
	// l.foreignInstCR) every such node is the instance's own, so none is
	// protected (PriorityQueue(T)'s heap compare, finding #580).
	if l.foreignClassParams(fd) == nil {
		for k := range foreign {
			visited[k] = true
		}
	}
	var collect func(ti *check.TypeInfo, depth int)
	collect = func(ti *check.TypeInfo, depth int) {
		if ti == nil || depth > 10 || visited[ti] {
			return
		}
		visited[ti] = true
		if ti.Kind == check.TkTypeParam {
			if _, ok := subst[ti.ParamName]; ok && !seen[ti] {
				seen[ti] = true
				out = append(out, ti)
			}
			return
		}
		collect(ti.Elem, depth+1)
		collect(ti.Key, depth+1)
		collect(ti.Value, depth+1)
		for _, p := range ti.Params {
			collect(p, depth+1)
		}
		for _, r := range ti.Returns {
			collect(r, depth+1)
		}
	}
	if sym := l.cr.Symbols[fd]; sym != nil {
		collect(sym.Type, 0)
	}
	forEachNode(fd, func(n parse.Node) {
		if ti, ok := l.cr.TypeOf[n]; ok {
			collect(ti, 0)
		}
		if sym, ok := l.cr.Symbols[n]; ok && sym != nil {
			collect(sym.Type, 0)
		}
		if id, ok := n.(*parse.IdentExpr); ok {
			if sym := l.cr.Refs[id]; sym != nil {
				collect(sym.Type, 0)
			}
		}
	})
	return out
}

// forEachNode calls fn for every AST node reachable from root.
func forEachNode(root parse.Node, fn func(parse.Node)) { parse.Walk(root, fn) }

// substTypeParams returns ti with the type parameters in subst replaced
// (a shallow copy where anything changed).
func substTypeParams(ti *check.TypeInfo, subst map[string]*check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Kind == check.TkTypeParam {
		if c, ok := subst[ti.ParamName]; ok {
			return c
		}
		return ti
	}
	elem := substTypeParams(ti.Elem, subst)
	if ti.Kind == check.TkRef && elem != nil && elem.Kind == check.TkRef {
		return elem // `@T` with T optional is T (R-08-MAP_OPT-1)
	}
	key := substTypeParams(ti.Key, subst)
	val := substTypeParams(ti.Value, subst)
	if elem == ti.Elem && key == ti.Key && val == ti.Value {
		return ti
	}
	c := *ti
	c.Elem, c.Key, c.Value = elem, key, val
	return &c
}

// argTypeForUnify is the type of a generic call's argument. An inline
// collection literal (`largest(List(Coord(-8.0), ...))`) carries the
// unparameterised universe type; its element type is then the first
// element's type.
func (l *lowerer) argTypeForUnify(a parse.Expr) *check.TypeInfo {
	if l.cr.ParserBuilds[a] {
		// a compile-time Parser converted to its BuiltParser slot
		// (prebuildParser): the slot's instance, or a BuiltParser over the
		// parser's own type argument
		if bt := l.cr.ParserBuildTypes[a]; bt != nil {
			return bt
		}
		if pt := l.parserTypeOf(a); pt != nil && len(pt.Params) == 1 {
			return &check.TypeInfo{Kind: check.TkClass, Params: []*check.TypeInfo{pt.Params[0]}}
		}
	}
	actual := l.cr.TypeOf[a]
	if l.cr.CollectBinds[a] != nil {
		// a value its parameter collects (a range's members, a String's
		// code points, an Iterable object's elements; FX13 #1232): the
		// List of its elements binds the type parameters
		if el := l.nonSeqElem(a); el != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
		}
		if kv := l.cr.MapEntries[a]; kv != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: kv, Params: []*check.TypeInfo{kv}}
		}
	}
	if call, ok := a.(*parse.CallExpr); ok && len(call.Args) > 0 && call.Args[0].KeyExpr == nil {
		if id, ok := call.Func.(*parse.IdentExpr); ok && (id.Name.Name == "List" || id.Name.Name == "Set") {
			if actual == nil || !concreteType(setElemType(actual), 0) {
				if et := l.cr.TypeOf[call.Args[0].Value]; et != nil && concreteType(et, 0) {
					kind := check.TkSequence
					if id.Name.Name == "Set" {
						kind = check.TkSet
					}
					return &check.TypeInfo{Kind: kind, Elem: et}
				}
			}
		}
	}
	if actual != nil && actual.Kind != check.TkBad && isYieldCall(l.cr, a) {
		// A yield-function call types as its element (finding #410);
		// its value is the List of the yielded elements.
		return &check.TypeInfo{Kind: check.TkSequence, Elem: actual}
	}
	if actual == nil || actual.Kind == check.TkBad {
		if et := l.queryChainElem(a); et != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: et}
		}
	}
	return actual
}

// queryChainElem returns the element type of a query chain that keeps
// its source's elements (`xs.from(x).where(p).order_by(k)`), read from
// the chain's source List, or nil (finding #706: the checker leaves the
// chain untyped, so `….first_or()` fell back to the erased body).
func (l *lowerer) queryChainElem(e parse.Expr) *check.TypeInfo {
	for {
		call, ok := e.(*parse.CallExpr)
		if !ok {
			break
		}
		me, ok := call.Func.(*parse.MemberExpr)
		if !ok {
			return nil
		}
		switch me.Member.Name {
		case "from", "where", "order_by", "order_by_descending", "then_by",
			"then_by_descending", "take", "skip", "take_while", "skip_while":
		default:
			return nil
		}
		e = me.Object
	}
	ti := l.cr.TypeOf[e]
	if ti != nil && ti.Kind != check.TkBad && isYieldCall(l.cr, e) {
		// a yield function's call types as its element (finding #410)
		if concreteType(ti, 0) {
			return ti
		}
		return nil
	}
	if ti != nil && ti.Kind == check.TkContract && len(ti.Params) == 1 && ti.Params[0] != nil {
		// an Iterable(T) source (finding #977: the chain's element)
		if concreteType(ti.Params[0], 0) && !hasTypeParam(ti.Params[0]) {
			return ti.Params[0]
		}
		return nil
	}
	if ti == nil || ti.Kind != check.TkSequence {
		return nil
	}
	et := ti.Elem
	if et == nil && len(ti.Params) > 0 {
		et = ti.Params[0]
	}
	if et == nil || !concreteType(et, 0) {
		return nil
	}
	return et
}

// mapValueType returns a Map's value type (Value or Params[1]).
func mapValueType(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Value != nil {
		return ti.Value
	}
	if len(ti.Params) >= 2 {
		return ti.Params[1]
	}
	return nil
}

// foreignClassParams returns the type-parameter names of the generic
// class of the consumed package whose instance of fd is being lowered
// here, or nil when fd is not such a class's function.
func (l *lowerer) foreignClassParams(fd *parse.FunctionDecl) map[string]bool {
	if l.foreignInstCR == nil {
		return nil
	}
	return l.externClassParams(fd, l.foreignInstCR)
}

// externClassParams returns the type-parameter names of the generic class
// declaring fd in the consumed package whose CheckResult is cr, or nil.
func (l *lowerer) externClassParams(fd *parse.FunctionDecl, cr *check.CheckResult) map[string]bool {
	cd := l.externClassOf(fd, cr)
	if cd == nil {
		return nil
	}
	names := map[string]bool{}
	for _, p := range cd.Params {
		names[p.Name.Name] = true
	}
	return names
}

// externClassOf returns the generic class declaring fd in the consumed
// package whose CheckResult is cr, or nil.
func (l *lowerer) externClassOf(fd *parse.FunctionDecl, cr *check.CheckResult) *parse.ClassDecl {
	for _, ext := range l.externs {
		if ext.CR != cr || ext.Pkg == nil {
			continue
		}
		for _, zone := range [][]parse.PackageEntry{ext.Pkg.Public, ext.Pkg.Internal, ext.Pkg.Private} {
			for _, e := range zone {
				cd, ok := e.Decl.(*parse.ClassDecl)
				if !ok || len(cd.Params) == 0 {
					continue
				}
				for _, m := range append(append([]parse.Node{}, cd.Public...), cd.Private...) {
					if m == parse.Node(fd) {
						return cd
					}
				}
			}
		}
	}
	return nil
}

// erasedBodyUnused reports a generic function whose calls all call an
// instance: instantiateCall instantiates every call with concrete type
// arguments, in the function's own unit and in a consumer, a class's
// functions and constructors included (finding #977). So no erased body is
// emitted, in any unit: no T travels as a word nobody owns, and a call
// that reached one would fail at link time, loudly.
func (l *lowerer) erasedBodyUnused(fd *parse.FunctionDecl) bool {
	if fd.Body == nil || fd.IntrinsicName != "" || fd.IsExternal || fd.IsSeparate {
		return false
	}
	sym := l.cr.Symbols[fd]
	return sym != nil && sym.Type != nil && len(genericParamNamesIn(l.cr, fd, nil)) > 0
}

// noteGenericArgDests walks fd's body outer call first: a call of a
// generic function whose argument is itself a call of a generic with an
// open type (`enqueue(priority_queue(), Small(8))`, the empty queue's T)
// records, for that argument, the parameter's type over the type
// arguments the outer call's other arguments and destination bind
// (argDests, read by callDestType). Every generic call instantiates
// (finding #977): the argument's instance comes from its destination as a
// bound call's does (the checker's recordGenericDest).
func (l *lowerer) noteGenericArgDests(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil {
		return
	}
	visit := func(n parse.Node) {
		x, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		open := false
		for _, a := range x.Args {
			if ac, ok := a.Value.(*parse.CallExpr); ok && l.callDestType(ac) == nil {
				// (an open call: no destination yet)
				if t := l.cr.TypeOf[ac]; t == nil || hasTypeParam(t) || t.Kind == check.TkTypeParam {
					open = true
				}
			}
		}
		if !open {
			return
		}
		sym := l.cr.Overload[x]
		if sym == nil {
			if id, ok := x.Func.(*parse.IdentExpr); ok {
				sym = l.cr.Refs[id]
			}
		}
		var cfd *parse.FunctionDecl
		if sym != nil {
			cfd, _ = sym.Decl.(*parse.FunctionDecl)
		}
		if id, isID := x.Func.(*parse.IdentExpr); cfd == nil && isID && len(x.Args) > 0 {
			// a consumed class's function called bare (its symbol in this
			// unit's scope carries no declaration): the class's
			// registration, picked by the first argument
			if key := l.externClassFuncForArg(id.Name.Name, x.Args[0].Value, len(x.Args)); key != "" {
				cfd = l.knownFuncs[key].overloadDecl
			}
		}
		if cfd == nil {
			return
		}
		csym := l.symOf(cfd)
		if csym == nil || csym.Type == nil {
			if ecr := l.externCRFor(cfd); ecr != nil {
				csym = ecr.Symbols[cfd]
			}
		}
		if csym == nil || csym.Type == nil || len(csym.Type.Params) != len(x.Args) {
			return
		}
		subst := map[string]*check.TypeInfo{}
		for i, a := range x.Args {
			if a.Name.Name != "" {
				return
			}
			if at := l.argTypeForUnify(a.Value); at != nil && concreteType(at, 0) && !hasTypeParam(at) && at.Kind != check.TkTypeParam {
				unifyTypeParams(csym.Type.Params[i], at, subst, 0, l.instOrigParam)
			}
		}
		if len(csym.Type.Returns) == 1 {
			if dt := l.callDestType(x); dt != nil {
				unifyTypeParams(csym.Type.Returns[0], dt, subst, 0, l.instOrigParam)
			}
		}
		if len(subst) == 0 {
			return
		}
		for i, a := range x.Args {
			ac, ok := a.Value.(*parse.CallExpr)
			if !ok || l.callDestType(ac) != nil {
				continue
			}
			want := substTypeParams(csym.Type.Params[i], subst)
			if mentionsTypeParam(want) {
				want = l.substInstance(want, subst, 0)
			}
			if want == nil || mentionsTypeParam(want) || hasTypeParam(want) || !concreteType(want, 0) {
				continue
			}
			if l.argDests == nil {
				l.argDests = map[parse.Expr]*check.TypeInfo{}
			}
			l.argDests[ac] = want
		}
	}
	for _, r := range fd.Requires {
		parse.Walk(r, func(n parse.Node) { visit(n) })
	}
	parse.Walk(fd.Body, func(n parse.Node) { visit(n) })
}

// classDeclOf is the class of cr's units that declares fd, or nil.
func (l *lowerer) classDeclOf(cr *check.CheckResult, fd *parse.FunctionDecl) *parse.ClassDecl {
	if l.fnClass == nil {
		l.fnClass = map[*parse.FunctionDecl]*parse.ClassDecl{}
	}
	if cd, ok := l.fnClass[fd]; ok {
		return cd
	}
	var found *parse.ClassDecl
	for decl := range cr.Symbols {
		cd, ok := decl.(*parse.ClassDecl)
		if !ok {
			continue
		}
		for _, list := range [][]parse.Node{cd.Public, cd.Private} {
			for _, m := range list {
				if f, ok := m.(*parse.FunctionDecl); ok {
					l.fnClass[f] = cd
					if f == fd {
						found = cd
					}
				}
			}
		}
	}
	if found == nil {
		l.fnClass[fd] = nil
	}
	return found
}
