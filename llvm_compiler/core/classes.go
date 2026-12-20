package core

import (
	"fmt"
	"slices"
	"sort"

	"bravac/check"
	"bravac/parse"
)

// classes.go — classes in the core translation (#520 stage 3, finding #807).
//
// A class is a core record of its fields (private ones included). A class
// with a structural key uses that key's field order. Its functions are
// ordinary core functions, and a
// constructor (desugared by the parser into a function ending in a synthetic
// construction, parse_ctor.go) is one too. A class declared `Releasable`
// (R-15-WITH-1) gets one more field, `rel__h : handle C`, which carries the
// release obligation: each construction takes a fresh handle from the
// generated gateway `C'acquire` (the run oracle answers it with a new handle),
// so ownership, transit, exactly-once release and T2 are the core's own. The
// class's declared `release(x: C)` (R-15-WITH-7) is the record's release
// function (`Fn.releases`): its parameters are the record's fields, `x.f`
// reads the parameter `f`, `release(x.f)` releases it, and the body ends by
// releasing `rel__h`. Covered positions of a `Releasable` value: a `with`
// initialiser (a construction, or a call of a function returning the class),
// and a `return` of a construction, of such a call or of a `with` binding
// (a move, R-15-WITH-4). Every other position is E_CORE_UNSUPPORTED.

// relField is the hidden handle field of a translated Releasable class.
const relField = "rel__h"

// acquireGw is the generated gateway that gives a construction of class c
// its handle. `'` is never in a Brava identifier, so the name is never a
// user gateway's.
func acquireGw(c string) string { return c + "'acquire" }

// classInfo is what the translation knows about one user class.
type classInfo struct {
	decl       *parse.ClassDecl
	checked    *check.CheckResult
	releasable bool
	release    *parse.FunctionDecl // the declared `release(x: C)`, or nil
	// extRelease: the declared `release` is `is external` / `is separate` (a handle the host owns,
	// `Task.TaskScope`, `Channel.Sender`): its release is the gateway step `C.release` (extReleaseFn)
	extRelease bool
}

// scanClasses records every non-external class the unit declares.
func (t *translator) scanClasses(file *parse.File) {
	t.classes = map[*check.TypeInfo]*classInfo{}
	t.relFn = map[*parse.FunctionDecl]*check.TypeInfo{}
	t.registerClasses(t.cr, false)
}

// scanOtherClasses records the classes of the other units the program loads (a package's
// classes, `Clock.Timestamp`): the functions of such a class are the functions of the program
// (importName), its record is the class's fields.
func (t *translator) scanOtherClasses() {
	seen := map[*check.CheckResult]bool{t.cr: true}
	var crs []*check.CheckResult
	t.gdeclCR = map[*parse.GroupDecl]*check.CheckResult{}
	for _, cr := range t.others {
		if cr != nil && !seen[cr] {
			seen[cr] = true
			crs = append(crs, cr)
		}
	}
	pkg := map[*check.CheckResult]string{}
	for fd, cr := range t.others {
		if p := t.libPkg[fd]; p != "" && (pkg[cr] == "" || p < pkg[cr]) {
			pkg[cr] = p
		}
	}
	sort.SliceStable(crs, func(i, j int) bool { return pkg[crs[i]] < pkg[crs[j]] })
	t.otherCRs = crs
	for _, cr := range crs {
		t.registerClasses(cr, true)
		t.registerGroups(cr)
	}
}

// registerGroups names the groups a unit other than the program's declares (R-04-GROUP-1),
// apart from the names already taken, so that a record type of a package's group is declared.
func (t *translator) registerGroups(cr *check.CheckResult) {
	taken := map[string]bool{}
	for _, n := range t.typeName {
		taken[n] = true
	}
	var syms []*check.Symbol
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Kind == check.TkGroup && sym.Name != "" {
			syms = append(syms, sym)
		}
	}
	sort.SliceStable(syms, func(i, j int) bool { return syms[i].Name < syms[j].Name })
	for _, sym := range syms {
		if _, ok := t.typeName[sym.Type]; ok || t.declared[sym.Type] {
			continue
		}
		name := sym.Name
		for k := 2; taken[name]; k++ {
			name = fmt.Sprintf("%s__%d", sym.Name, k)
		}
		taken[name] = true
		t.typeName[sym.Type] = name
		t.declared[sym.Type] = true
	}
}

// registerClasses records every non-external class of the unit cr; a class of another unit
// is named apart from the ones already taken.
func (t *translator) registerClasses(cr *check.CheckResult, other bool) {
	taken := map[string]bool{}
	for _, n := range t.typeName {
		taken[n] = true
	}
	var syms []*check.Symbol
	for _, sym := range cr.Symbols {
		syms = append(syms, sym)
	}
	sort.SliceStable(syms, func(i, j int) bool {
		a, b := syms[i], syms[j]
		if a == nil || b == nil {
			return a != nil
		}
		return a.Name < b.Name
	})
	for _, sym := range syms {
		if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkClass {
			continue
		}
		cd, ok := sym.Decl.(*parse.ClassDecl)
		if !ok || cd == nil || cd.External {
			continue
		}
		if t.classes[sym.Type] != nil {
			continue
		}
		ci := &classInfo{decl: cd, checked: cr, releasable: check.TypeImplementsReleasable(cr, sym.Type)}
		if len(cd.Params) > 0 {
			// a generic class: its instances (`PriorityQueue(Node)`) are records of their own,
			// named by their type arguments; the class itself has no core type
			if ci.releasable && !t.proof {
				// a host-owned generic class (`Channel.Sender(T)`): each instance releases through its
				// own gateway step `C(Args).release`
				for _, n := range append(append([]parse.Node(nil), cd.Public...), cd.Private...) {
					if fd, ok := n.(*parse.FunctionDecl); ok && fd.Name.Name == "release" && fd.Ctor == nil &&
						len(fd.Params) == 1 && fd.Body == nil && (fd.IsExternal || fd.IsSeparate) {
						ci.extRelease = true
					}
				}
			}
			t.classes[sym.Type] = ci
			continue
		}
		name := cd.Name.Name
		for k := 2; other && taken[name]; k++ {
			name = fmt.Sprintf("%s__%d", cd.Name.Name, k)
		}
		taken[name] = true
		t.typeName[sym.Type] = name
		t.declared[sym.Type] = true
		if ci.releasable {
			for _, n := range append(append([]parse.Node(nil), cd.Public...), cd.Private...) {
				fd, ok := n.(*parse.FunctionDecl)
				if !ok || fd.Name.Name != "release" || fd.Ctor != nil || len(fd.Params) != 1 {
					continue
				}
				if fd.Body == nil {
					if (fd.IsExternal || fd.IsSeparate) && !t.proof {
						ci.extRelease = true
					}
					continue
				}
				if fs := cr.Symbols[fd]; fs != nil && fs.Type != nil && len(fs.Type.Params) == 1 && fs.Type.Params[0] == sym.Type {
					ci.release = fd
					t.relFn[fd] = sym.Type
				}
			}
		}
		t.classes[sym.Type] = ci
	}
}

// classFunctions are the functions with a body of the unit's classes, in
// source order (named with the top-level ones, nameFunctions).
func classFunctions(d parse.Node) []*parse.FunctionDecl {
	cd, ok := d.(*parse.ClassDecl)
	if !ok || cd.External {
		return nil
	}
	var out []*parse.FunctionDecl
	for _, n := range append(append([]parse.Node(nil), cd.Public...), cd.Private...) {
		if fd, ok := n.(*parse.FunctionDecl); ok && fd.Body != nil {
			out = append(out, fd)
		}
	}
	return out
}

// classTy translates a class type (ty0).
func (t *translator) classTy(ti *check.TypeInfo, at parse.Node) T {
	if t.isParsedValue(ti) {
		return t.pvTy()
	}
	ci := t.classOf(ti)
	if ci == nil {
		t.unsupported(at, "a class type with no declaration in the unit (external, or not loaded): %s", check.DisplayName(t.cr, ti))
		return bad
	}
	if len(ci.decl.Params) > 0 && ti.InstanceOf == nil {
		if !ci.releasable && len(ti.Fields) == 0 && len(ti.Params) == 0 {
			// `Task()`: the generic class written with no argument is its instance at the unit type
			// (a handle class with no field): one record of its own
			return tyRecord(ci.decl.Name.Name+"(Unit)", nil, nil)
		}
		t.unsupported(at, "the generic class %s itself (only its instances have a core type)", ci.decl.Name.Name)
		return bad
	}
	name := t.nameOf(ti)
	if t.recBusy == nil {
		t.recBusy, t.recHit = map[string]bool{}, map[string]bool{}
	}
	if t.recBusy[name] {
		if ci.releasable {
			t.unsupported(at, "a recursive Releasable class type (%s)", ci.decl.Name.Name)
			return bad
		}
		// a reference back to a class whose `named` type is being built: the open reference
		// (as a recursive group's, #897)
		t.recHit[name] = true
		return ctor("named", map[string]T{"name": name, "group": list(nil)})
	}
	if !ci.releasable {
		// a class is a member of a recursive group as a group or union is (recBuild)
		return t.recBuild(name, ti, func() T {
			names := make([]string, 0, len(ti.Fields))
			tys := make([]T, 0, len(ti.Fields))
			fields := t.classFields(ti)
			if layout := t.runClassKeyLayout(ti); layout != nil {
				fields = layout
			}
			for _, f := range fields {
				names = append(names, f.Name)
				tys = append(tys, t.ty(f.Type, at))
			}
			return tyRecord(name, names, tys)
		})
	}
	t.recBusy[name] = true
	defer delete(t.recBusy, name)
	delete(t.recHit, name)
	names := make([]string, 0, len(ti.Fields)+1)
	tys := make([]T, 0, len(ti.Fields)+1)
	for _, f := range t.classFields(ti) {
		names = append(names, f.Name)
		tys = append(tys, t.ty(f.Type, at))
	}
	if ci.releasable && len(ci.decl.Params) > 0 && !ci.extRelease {
		t.unsupported(at, "a generic Releasable class %s", ci.decl.Name.Name)
		return bad
	}
	if ci.releasable {
		if ci.release == nil && !ci.extRelease {
			t.unsupported(at, "a Releasable class %s with no declared `release`", name)
			return bad
		}
		names = append(names, relField)
		tys = append(tys, tyHandle(name))
		if !t.acquired[name] {
			t.acquired[name] = true
			t.acquiredOrder = append(t.acquiredOrder, name)
			if ci.release != nil {
				t.done[ci.release] = true
				t.queue = append(t.queue, ci.release)
			} else {
				t.extReleaseFn(name, names[:len(names)-1], tys[:len(tys)-1])
			}
		}
	}
	return tyRecord(name, names, tys)
}

// releasable: ti is a translated Releasable class.
func (t *translator) releasable(ti *check.TypeInfo) bool {
	ci := t.classOf(ti)
	return ci != nil && ci.releasable
}

// classOf: the declaration of the class ti, or of the generic class ti instantiates.
func (t *translator) classOf(ti *check.TypeInfo) *classInfo {
	if ti == nil {
		return nil
	}
	if ci := t.classes[ti]; ci != nil {
		return ci
	}
	if ti.InstanceOf != nil {
		return t.classes[ti.InstanceOf]
	}
	return nil
}

// classFields: the fields of the class type ti with the type arguments of an instance put in
// place of the class's type parameters.
func (t *translator) classFields(ti *check.TypeInfo) []check.Field {
	ci := t.classOf(ti)
	if ci == nil || ti.InstanceOf == nil || len(ci.decl.Params) == 0 {
		return ti.Fields
	}
	subst := map[string]*check.TypeInfo{}
	for i, p := range ci.decl.Params {
		if i < len(ti.Params) && ti.Params[i] != nil {
			subst[p.Name.Name] = ti.Params[i]
		}
	}
	out := make([]check.Field, len(ti.Fields))
	for i, f := range ti.Fields {
		out[i] = check.Field{Name: f.Name, Type: t.substGroupArgs(check.SubstituteInstance(t.cr, f.Type, subst), subst, 0)}
	}
	return out
}

// runClassKeyLayout keeps proof-mode class representation unchanged.
func (t *translator) runClassKeyLayout(ti *check.TypeInfo) []check.Field {
	if t.proof {
		return nil
	}
	return t.classKeyLayout(ti)
}

// classHere: the class type ct as the instance being translated reads it. Inside the instance of a
// generic function or class, the construction `PriorityQueue(heap, issued)` at the end of its
// constructor is typed by the generic class itself; its instance is the one the type arguments of
// the translated instance name (`PriorityQueue(Score)`).
func (t *translator) classHere(ct *check.TypeInfo) *check.TypeInfo {
	if t.proof || t.subst == nil || ct == nil {
		return ct
	}
	ci := t.classOf(ct)
	if ci == nil || len(ci.decl.Params) == 0 {
		return ct
	}
	base := ct
	if ct.InstanceOf != nil {
		base = ct.InstanceOf
	}
	args := make([]*check.TypeInfo, len(ci.decl.Params))
	open := false
	for i, p := range ci.decl.Params {
		switch {
		case ct.InstanceOf != nil && i < len(ct.Params) && ct.Params[i] != nil:
			args[i] = t.substGroupArgs(ct.Params[i], t.subst, 0)
		default:
			args[i] = t.subst[p.Name.Name]
		}
		if args[i] == nil {
			return ct
		}
		if hasTypeParam(args[i], map[*check.TypeInfo]bool{}) {
			open = true
		}
	}
	if open || (ct.InstanceOf != nil && !hasTypeParam(ct, map[*check.TypeInfo]bool{})) {
		return ct
	}
	cp := *ct
	cp.Params, cp.InstanceOf = args, base
	return &cp
}

// substGroupArgs: ti with the type parameters of subst replaced inside the type arguments of the
// generic group instances it mentions (`List(KeyValue(T, Ticket))` of a class instance at T = Score),
// which the checker's substitution leaves alone when the group is declared in another package.
func (t *translator) substGroupArgs(ti *check.TypeInfo, subst map[string]*check.TypeInfo, depth int) *check.TypeInfo {
	if ti == nil || depth > 8 || !hasTypeParam(ti, map[*check.TypeInfo]bool{}) {
		return ti
	}
	switch ti.Kind {
	case check.TkTypeParam:
		if r, ok := subst[ti.ParamName]; ok {
			return r
		}
	case check.TkSequence, check.TkSet, check.TkRef:
		el := typeArg(ti, ti.Elem, 0)
		ne := t.substGroupArgs(el, subst, depth+1)
		if ne != el {
			cp := *ti
			cp.Elem = ne
			if len(ti.Params) > 0 {
				cp.Params = append([]*check.TypeInfo{ne}, ti.Params[1:]...)
			}
			return &cp
		}
	case check.TkGroup:
		if ti.InstanceOf != nil && len(ti.Params) > 0 {
			cp := *ti
			cp.Params = make([]*check.TypeInfo, len(ti.Params))
			changed := false
			for i, p := range ti.Params {
				cp.Params[i] = t.substGroupArgs(p, subst, depth+1)
				changed = changed || cp.Params[i] != p
			}
			if changed {
				return &cp
			}
		}
	}
	return ti
}

// classCtor recognises the construction of a class (the synthetic one a
// desugared constructor ends with, or the default `C()`): a call naming the
// class type itself.
func (t *translator) classCtor(e parse.Expr) (*parse.CallExpr, *check.TypeInfo, bool) {
	c, ok := e.(*parse.CallExpr)
	if !ok {
		return nil, nil, false
	}
	sym, _ := t.calleeSym(c)
	rt := t.typeOf(c)
	if sym == nil || sym.Kind != check.SymType || rt == nil || rt.Kind != check.TkClass {
		return nil, nil, false
	}
	if _, isFn := sym.Decl.(*parse.FunctionDecl); isFn {
		return nil, nil, false
	}
	return c, rt, true
}

// classRecord is the record a class construction builds; h names the
// handle owner for a Releasable class ("" otherwise).
func (t *translator) classRecord(c *parse.CallExpr, ct *check.TypeInfo, h string) T {
	ct = t.classHere(ct)
	vals := map[string]parse.Expr{}
	var template parse.Expr // `C(old, f = v)`: the fields not named take the template's values (R-07-TEMPLATE-1)
	for i, a := range c.Args {
		switch {
		case a.Mutable || a.KeyExpr != nil:
			t.unsupported(c, "a `mutable` or keyed constructor argument")
			return bad
		case a.Name.Name != "":
			vals[a.Name.Name] = a.Value
		case i < len(ct.Fields):
			if i == 0 {
				if at := t.typeOf(a.Value); at == ct && !t.proof {
					template = a.Value
					continue
				} else if at == ct {
					t.unsupported(c, "a class template construction")
					return bad
				}
			}
			vals[ct.Fields[i].Name] = a.Value
		}
	}
	names := make([]string, 0, len(ct.Fields)+1)
	es := make([]T, 0, len(ct.Fields)+1)
	for _, f := range t.classFields(ct) {
		v, ok := vals[f.Name]
		if !ok && template != nil {
			// the field the constructor leaves unassigned keeps the template's value
			names = append(names, f.Name)
			es = append(es, eField(t.expr(template), f.Name))
			continue
		}
		if !ok {
			t.unsupported(c, "field %s left to its default", f.Name)
			return bad
		}
		if f.Type != nil && f.Type.Kind == check.TkClass && t.releasable(f.Type) {
			t.unsupported(c, "a Releasable field %s (moved in from a parameter)", f.Name)
			return bad
		}
		names = append(names, f.Name)
		if f.Type != nil && ct.InstanceOf != nil {
			es = append(es, t.exprAs(v, f.Type))
		} else {
			es = append(es, t.expr(v))
		}
	}
	if h != "" {
		names = append(names, relField)
		es = append(es, eVar(h))
	}
	name := t.nameOf(ct)
	layout := t.runClassKeyLayout(ct)
	if layout == nil || slices.EqualFunc(layout, ct.Fields, func(a, b check.Field) bool { return a.Name == b.Name }) {
		return eRecord(name, names, es)
	}
	// Evaluate the existing constructor arguments before arranging the result.
	ctor := name + "'key_record"
	if !t.genDone[ctor] {
		t.genDone[ctor] = true
		params := make([]T, 0, len(ct.Fields))
		for _, field := range ct.Fields {
			params = append(params, param(field.Name, t.ty(field.Type, c), false))
		}
		orderedNames, orderedValues := make([]string, 0, len(layout)), make([]T, 0, len(layout))
		for _, field := range layout {
			orderedNames = append(orderedNames, field.Name)
			orderedValues = append(orderedValues, eVar(field.Name))
		}
		record := eRecord(name, orderedNames, orderedValues)
		t.gen = append(t.gen, fn(ctor, params, t.ty(ct, c), nil, nil, []T{sRet(record)}))
	}
	return eCall(ctor, es)
}

// ownerInit translates the initialiser of an owner x of the Releasable class
// type ct and wraps body in the owning `with`: a construction takes its
// handle from `C'acquire` in an enclosing `with` that the construction moves
// in (R-15-WITH-3); a call of a user function returning the class is the
// `with`'s own initialiser.
func (t *translator) ownerInit(x string, ct *check.TypeInfo, init parse.Expr, at parse.Node, body func() []T) []T {
	ty := t.ty(ct, at)
	if c, cct, ok := t.classCtor(init); ok && cct == ct {
		t.fresh++
		h := fmt.Sprintf("h__%d", t.fresh)
		rec := t.classRecord(c, ct, h)
		return []T{sWith(h, tyHandle(t.nameOf(ct)), eGateway(acquireGw(t.nameOf(ct))), []T{sWith(x, ty, rec, body())})}
	}
	if c, ok := init.(*parse.CallExpr); ok {
		if sym, _ := t.calleeSym(c); sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Ctor != nil && t.relArgs(fd) {
				return t.inlineCtor(x, ct, c, fd, at, body)
			}
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && t.relFn[fd] == nil && t.typeOf(c) == ct {
				if _, ok := t.callee(fd); ok {
					t.ownerCall = true
					return []T{sWith(x, ty, t.expr(c), body())}
				}
			}
		}
	}
	if c, ok := init.(*parse.CallExpr); ok && !t.proof {
		if body, ok := t.slotOwner(x, ct, c, ty, body); ok {
			return body
		}
	}
	t.unsupported(at, "a Releasable value from anything but a construction or a call of a user function")
	return nil
}

// extReleaseFn generates the release function of a Releasable class whose declared `release` is
// external: the record's own handle is released first, then the host's part of the release is
// one gateway step `C.release` over the fields (an opaque class has none), its answer unused.
func (t *translator) extReleaseFn(name string, fnames []string, ftys []T) {
	fname := "release'" + name
	if t.genDone[fname] {
		return
	}
	t.genDone[fname] = true
	gw := name + ".release"
	var ps, es []T
	for i, f := range fnames {
		ps = append(ps, param(f, ftys[i], false))
		es = append(es, eVar(f))
	}
	params := append(append([]T{}, ps...), param(relField, tyHandle(name), false))
	answer := "release__answer"
	for slices.Contains(fnames, answer) {
		answer += "_"
	}
	body := []T{sRelease(relField), sDecl(answer, tyBoolean, eGateway(gw, es...))}
	f := fn(fname, params, nil, nil, nil, body).(map[string]T)
	f["releases"] = name
	t.gen = append(t.gen, f)
	t.userGws = append(t.userGws, gateway(gw, ftys, "boolean"))
}

// slotOwner: the owner x of the Releasable class ct is bound to a call of a slot
// (`is external` / `is separate` function with no body) that returns it: the host makes the
// resource, so the call is one gateway step, whose answer is unused, and the handle of the record
// comes from `C'acquire` as a construction's does. An opaque class only (no fields).
func (t *translator) slotOwner(x string, ct *check.TypeInfo, c *parse.CallExpr, ty T, body func() []T) ([]T, bool) {
	sym, _ := t.calleeSym(c)
	fd := declFn(sym)
	if fd == nil || fd.Body != nil || !(fd.IsExternal || fd.IsSeparate) || len(ct.Fields) > 0 || t.typeOf(c) != ct {
		return nil, false
	}
	t.fresh++
	h := fmt.Sprintf("h__%d", t.fresh)
	// the step is the slot with a boolean answer: the class is not an answer's type
	v, ok := t.slotCallAs(c, sym, "boolean")
	if !ok {
		return nil, false
	}
	rec := eRecord(t.nameOf(ct), []string{relField}, []T{eVar(h)})
	return []T{sWith(h, tyHandle(t.nameOf(ct)), eGateway(acquireGw(t.nameOf(ct))), []T{
		sDecl(fmt.Sprintf("slot__%d", t.fresh), "boolean", v),
		sWith(x, ty, rec, body()),
	})}, true
}

// withStmt translates `with x: C = e … end with` (R-15-WITH-1) over a
// Releasable class: the core's `with`, nested for several bindings.
func (t *translator) withStmt(x *parse.WithStmt) []T {
	if x.Handler != nil || x.PanicVar.Name != "" {
		t.unsupported(x, "a `with` panic handler")
		return nil
	}
	if x.Fail != nil {
		return t.withFail(x)
	}
	var nest func(i int) []T
	nest = func(i int) []T {
		if i == len(x.Bindings) {
			return t.body(x.Body)
		}
		// A `with mutable` binding is the core's `with` owner: the core
		// lends a live owner nobody borrows from to a `mutable` parameter
		// of its exact type (R-15-WITH-16, #811).
		b := x.Bindings[i]
		if b.Pack != nil {
			return t.packOwner(x, b.Pack, b.PackMutable, func() []T { return nest(i + 1) })
		}
		ct := t.typeOf(b.Init)
		if a, o, f, ok := t.mergeInit(b.Init); ok {
			// `with r: Map = merge(a, o, resolve = f)` moves both maps into the
			// result (R-15-WITH-29): the core merges o into a, and r takes a
			name := local(b.Name.Name)
			t.owners[name]++
			defer func() { t.owners[name]-- }()
			return []T{sMapMerge(a, o, f), sWith(name, t.ty(ct, x), eVar(a), nest(i+1))}
		}
		if t.releasableMap(ct) {
			name := local(b.Name.Name)
			t.owners[name]++
			defer func() { t.owners[name]-- }()
			return t.mapOwner(name, ct, b.Init, x, func() []T { return nest(i + 1) })
		}
		if key, src, ok := t.takeInit(b.Init); ok {
			// `with t: @V = take(mutable m, k)`: the taken value, or NONE, is owned
			// by t for the body (R-15-WITH-30, R-17-MAP-10)
			name := local(b.Name.Name)
			t.owners[name]++
			defer func() { t.owners[name]-- }()
			return []T{sMapTake(name, src, t.expr(key), nest(i+1))}
		}
		if ct != nil && ct.Kind == check.TkSequence && t.releasable(typeArg(ct, ct.Elem, 0)) {
			name := local(b.Name.Name)
			t.owners[name]++
			defer func() { t.owners[name]-- }()
			return t.listOwner(name, ct, b.Init, x, func() []T { return nest(i + 1) })
		}
		if !t.proof && ct != nil && !t.releasable(ct) && !check.TypeImplementsReleasable(t.cr, ct) && !t.holdsReleasable(ct) {
			// a `with` of a value that owns no resource is a scoped binding (R-15-WITH-1 asks
			// for Releasable; the reference-counted values of D-RC-12 are bound the same
			// way): the local lives for the body, which runs in a block of its own
			name := local(b.Name.Name)
			inner := nest(i + 1)
			return []T{sCond(eVal(valBool(true)),
				append([]T{sDecl(name, t.ty(ct, x), t.exprAs(b.Init, ct))}, inner...), nil)}
		}
		if ct == nil || !t.releasable(ct) {
			t.unsupported(x, "a `with` binding of anything but a Releasable class")
			return nil
		}
		name := local(b.Name.Name)
		t.owners[name]++
		defer func() { t.owners[name]-- }()
		return t.ownerInit(name, ct, b.Init, x, func() []T { return nest(i + 1) })
	}
	return nest(0)
}

// withFail acquires a fallible value once and transfers the successful payload
// into the source binding. Result factories and map take use the same
// consuming match, over a hidden owner of the transit wrapper.
func (t *translator) withFail(x *parse.WithStmt) []T {
	if len(x.Bindings) != 1 || x.Bindings[0].Pack != nil {
		t.unsupported(x, "a failure arm on several `with` bindings")
		return nil
	}
	b := x.Bindings[0]
	t.fresh++
	src := fmt.Sprintf("transit__%d", t.fresh)
	name := local(b.Name.Name)
	t.owners[name]++
	success := t.body(x.Body)
	t.owners[name]--
	failure := t.body(x.Fail.Body)
	var errorName T
	if !x.Fail.None {
		errorName = local(x.Fail.Var.Name)
	}
	body := []T{sWithMatch(src, name, success, errorName, failure)}
	if key, m, ok := t.takeInit(b.Init); ok {
		return []T{sMapTake(src, m, t.expr(key), body)}
	}
	ct := t.typeOf(b.Init)
	if ct == nil || (ct.Kind != check.TkRef && len(ct.Cases) == 0) {
		t.unsupported(x, "the type of a fallible `with` initialiser")
		return nil
	}
	if t.proof && ct.Kind == check.TkContract && len(ct.Cases) > 0 && !hasTypeParam(ct, map[*check.TypeInfo]bool{}) {
		// proof mode holds a `Result(T, E)` value opaque; the consuming match splits the
		// owner by its union of `Ok` and `Err` (Core.lean fallibleOwner), so the owner is
		// that union and its value any of it, the initialiser's own obligations checked
		ut := t.unionTy(ct, x)
		init := eOpaque(ut, []T{t.exprAs(b.Init, ct)}, "a fallible owner's Result, which proof mode does not model", "", true)
		return []T{sWith(src, ut, init, body)}
	}
	return []T{sWith(src, t.ty(ct, x), t.exprAs(b.Init, ct), body)}
}

// returnOwner moves a Releasable class or a fallible owner to the caller
// (R-15-WITH-4, R-15-WITH-26) as `move r o; return r`.
func (t *translator) returnOwner(e parse.Expr, at parse.Node) []T {
	t.fresh++
	r := fmt.Sprintf("ret__%d", t.fresh)
	o := fmt.Sprintf("own__%d", t.fresh)
	body := []T{sMove(r, o), sRet(eVar(r))}
	if t.retTy.Kind == check.TkRef {
		wrap := func(v T) []T { return []T{sWith(o, t.ty(t.retTy, at), v, body)} }
		// NONE and an acquisition already of the optional type can be installed
		// directly in an owner. A present payload transfers from a live
		// owner through an owning with initialized by some.
		switch v := e.(type) {
		case *parse.NoneLit:
			return wrap(eVal(valNone))
		case *parse.IdentExpr:
			if name := local(v.Name.Name); t.owners[name] > 0 && t.typeOf(v) == t.retTy.Elem {
				return wrap(ePrim("some", eVar(name)))
			}
			if sym := t.cr.Refs[v]; sym != nil && sym.Name == "NONE" &&
				sym.Kind != check.SymVariable && sym.Kind != check.SymParameter {
				return wrap(eVal(valNone))
			}
		case *parse.CallExpr:
			actual := t.typeOf(v)
			if actual != nil && actual == t.retTy.Elem && t.releasable(actual) {
				payload := fmt.Sprintf("payload__%d", t.fresh)
				return t.ownerInit(payload, actual, v, at, func() []T {
					return wrap(ePrim("some", eVar(payload)))
				})
			}
			if actual != nil && actual.Kind == check.TkRef && !actual.RawAddress &&
				actual.Elem != nil && actual.Elem == t.retTy.Elem {
				return wrap(t.exprAs(v, t.retTy))
			}
		}
		t.unsupported(at, "an owning optional return that constructs a present value")
		return nil
	}
	if id, ok := e.(*parse.IdentExpr); ok && t.owners[local(id.Name.Name)] > 0 {
		return []T{sMove(r, local(id.Name.Name)), sRet(eVar(r))}
	}
	if len(t.retTy.Cases) > 0 {
		ty := t.ty(t.retTy, at)
		wrap := func(v T) []T { return []T{sWith(o, ty, v, body)} }
		if tag := check.ResultCtorTag(t.cr, e); tag >= 0 && tag < len(t.retTy.Cases) {
			variant := t.retTy.Cases[tag]
			arg := e.(*parse.CallExpr).Args[0].Value
			ct := t.typeOf(arg)
			if call, ok := arg.(*parse.CallExpr); ok && len(variant.Fields) == 1 && t.releasable(ct) {
				// Give an acquisition inside Ok a temporary owner before injecting it.
				payload := fmt.Sprintf("payload__%d", t.fresh)
				return t.ownerInit(payload, ct, call, at, func() []T {
					record := eRecord(variant.Name, []string{variant.Fields[0].Name}, []T{eVar(payload)})
					return wrap(eInject(variant.Name, record))
				})
			}
		}
		return wrap(t.exprAs(e, t.retTy))
	}
	return t.ownerInit(o, t.retTy, e, at, func() []T { return body })
}

// relFunction translates the declared `release(x: C)` of a Releasable class
// as its record's release function: one parameter per record field.
func (t *translator) relFunction(fd *parse.FunctionDecl, ct *check.TypeInfo) T {
	saved := t.relSelf
	defer func() { t.relSelf = saved }()
	t.relSelf = fd
	t.fixedParams = map[string]bool{}
	t.retTy, t.narrow, t.unionNarrow = nil, nil, nil
	var params []T
	for _, f := range ct.Fields {
		params = append(params, param(local(f.Name), t.ty(f.Type, fd), false))
		t.fixedParams[local(f.Name)] = true
	}
	params = append(params, param(relField, tyHandle(t.nameOf(ct)), false))
	for _, r := range fd.Requires {
		if _, isNone := r.(*parse.NoneLit); !isNone {
			t.unsupported(fd, "a `require` on a `release` function")
		}
	}
	for _, e := range fd.Ensures {
		if _, isNone := e.(*parse.NoneLit); !isNone {
			t.unsupported(fd, "an `ensure` on a `release` function")
		}
	}
	if len(fd.Locals) > 0 {
		t.unsupported(fd, "local declarations in a `release` function")
	}
	// the hidden handle goes first: its release step has no action of its
	// own, and first it is released on every path the body takes
	body := append([]T{sRelease(relField)}, t.block(fd.Body.Stmts)...)
	f := fn(t.fnName[fd], params, nil, nil, nil, body).(map[string]T)
	f["releases"] = t.nameOf(ct)
	return f
}

// isFunctionParam checks the resolved binding, including when a nested block
// shadows the parameter name.
func isFunctionParam(cr *check.CheckResult, e parse.Expr, fn *parse.FunctionDecl) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok || fn == nil {
		return false
	}
	ref := cr.Refs[id]
	return ref != nil && ref.Kind == check.SymParameter && ref.Decl == fn
}

// selfField: inside a `release` function, `x.f` of its parameter x reads the
// release function's parameter f.
func (t *translator) selfField(x *parse.MemberExpr) (string, bool) {
	if !isFunctionParam(t.cr, x.Object, t.relSelf) {
		return "", false
	}
	return local(x.Member.Name), true
}

// releaseAccessor reads a release parameter through a direct field accessor.
// The release frame holds the individual fields, so it can read the projected
// value without rebuilding an owner record.
func (t *translator) releaseAccessor(c *parse.CallExpr, sym *check.Symbol, fd *parse.FunctionDecl) (T, bool) {
	if fd.Body == nil || len(fd.Params) != 1 || len(fd.Locals) != 0 || len(fd.Body.Stmts) != 1 ||
		fd.Yields || fd.Params[0].Mutable || hasContract(fd.Requires) || hasContract(fd.Ensures) {
		return nil, false
	}
	arg := c.Args[0]
	if arg.Mutable || arg.From || arg.KeyExpr != nil || (arg.Name.Name != "" && arg.Name.Name != fd.Params[0].Name.Name) ||
		sym.Type == nil || len(sym.Type.Params) != 1 || len(sym.Type.Returns) != 1 ||
		t.typeOf(arg.Value) != sym.Type.Params[0] {
		return nil, false
	}
	ret, ok := fd.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return nil, false
	}
	member, ok := ret.Values[0].(*parse.MemberExpr)
	cr := t.crOf(fd)
	if !ok || !isFunctionParam(cr, member.Object, fd) {
		return nil, false
	}
	for _, field := range sym.Type.Params[0].Fields {
		if field.Name == member.Member.Name && field.Type == sym.Type.Returns[0] &&
			field.Type == t.typeOf(c) && !t.holdsReleasable(field.Type) {
			return eVar(local(field.Name)), true
		}
	}
	return nil, false
}

// releaseCall translates the statement `release(v)`: a `with` binding
// (R-15-WITH-9) or, in a `release` function, a Releasable field `x.f`.
func (t *translator) releaseCall(c *parse.CallExpr) ([]T, bool) {
	id, ok := c.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "release" || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil || !t.releasable(at) {
		return nil, false
	}
	switch v := c.Args[0].Value.(type) {
	case *parse.IdentExpr:
		if t.owners[local(v.Name.Name)] > 0 {
			return []T{sRelease(local(v.Name.Name))}, true
		}
	case *parse.MemberExpr:
		if f, ok := t.selfField(v); ok {
			return []T{sRelease(f)}, true
		}
	}
	t.unsupported(c, "a release of anything but a `with` binding or a field of the released value")
	return nil, true
}

// relArgs: a constructor with a Releasable parameter. The core has no
// consuming parameter outside a release function, so such a constructor is
// inlined at its call (inlineCtor).
func (t *translator) relArgs(fd *parse.FunctionDecl) bool {
	fs := t.cr.Symbols[fd]
	if fs == nil || fs.Type == nil {
		return false
	}
	for _, p := range fs.Type.Params {
		if t.releasable(p) {
			return true
		}
	}
	return false
}

// inlineCtor translates the call c of the constructor fd of the Releasable
// class ct, owned as x: each Releasable argument becomes an owner (a `with`
// binding passed as it is, anything else owned by a hidden `with`) that the
// construction moves in (R-15-WITH-3, R-07-TEMPLATE-3); every other argument
// and every field the body computes is a hidden declaration. The body must
// be field assignments only (R-07-CTOR-2), a Releasable field assigned a
// parameter.
func (t *translator) inlineCtor(x string, ct *check.TypeInfo, c *parse.CallExpr, fd *parse.FunctionDecl, at parse.Node, body func() []T) []T {
	fty := t.cr.Symbols[fd].Type
	args, ok := t.orderArgs(c, fd.Params)
	if !ok || len(args) != len(fd.Params) || len(fty.Params) != len(fd.Params) || fd.Ctor.Template {
		t.unsupported(c, "a constructor call with defaulted arguments or a template")
		return nil
	}
	for _, r := range fd.Requires {
		if _, isNone := r.(*parse.NoneLit); !isNone {
			t.unsupported(c, "an inlined constructor with a `require`")
			return nil
		}
	}
	if len(fd.Locals) > 0 {
		t.unsupported(c, "an inlined constructor with local declarations")
		return nil
	}
	stmts := fd.Body.Stmts
	if n := len(stmts); n == 0 {
		t.unsupported(c, "a constructor with no body")
		return nil
	}
	ret, ok := stmts[len(stmts)-1].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		t.unsupported(c, "a constructor body that does not end in its construction")
		return nil
	}
	_, rct, ok := t.classCtor(ret.Values[0])
	if !ok || rct != ct {
		t.unsupported(c, "a constructor body that does not end in its construction")
		return nil
	}
	// rename: the core name of each parameter and field local of the body
	rename := map[string]string{}
	owners := map[string]string{}
	// steps, in evaluation order (arguments left to right, then the
	// fields): each wraps the rest of the translation
	var steps []func(rest func() []T) []T
	decl := func(d T) {
		steps = append(steps, func(rest func() []T) []T { return append([]T{d}, rest()...) })
	}
	for i, p := range fd.Params {
		a := args[i]
		if a.Mutable {
			t.unsupported(c, "a `mutable` constructor argument")
			return nil
		}
		pt := fty.Params[i]
		if t.releasable(pt) {
			if id, ok := a.Value.(*parse.IdentExpr); ok && t.owners[local(id.Name.Name)] > 0 {
				owners[p.Name.Name] = local(id.Name.Name)
				continue
			}
			t.fresh++
			o := fmt.Sprintf("arg__%d", t.fresh)
			owners[p.Name.Name] = o
			e := a.Value
			steps = append(steps, func(rest func() []T) []T { return t.ownerInit(o, pt, e, at, rest) })
			continue
		}
		t.fresh++
		v := fmt.Sprintf("arg__%d", t.fresh)
		decl(sDecl(v, t.ty(pt, c), t.argExpr(fd, i, a.Value)))
		rename[p.Name.Name] = v
	}
	fields := map[string]T{}
	saved := t.rename
	defer func() { t.rename = saved }()
	t.rename = rename
	for _, s := range stmts[:len(stmts)-1] {
		d, ok := s.(*parse.TypedVarDecl)
		if !ok || !d.CtorField || d.Init == nil {
			t.unsupported(s, "a constructor statement that is not a field assignment")
			return nil
		}
		sym := t.symFor(d, d.Name.Name)
		if sym == nil || sym.Type == nil {
			t.unsupported(d, "a field assignment with no resolved type")
			return nil
		}
		if t.releasable(sym.Type) {
			id, ok := d.Init.(*parse.IdentExpr)
			if !ok || owners[id.Name.Name] == "" {
				t.unsupported(d, "a Releasable field assigned anything but a parameter")
				return nil
			}
			fields[d.Name.Name] = eVar(owners[id.Name.Name])
			delete(owners, id.Name.Name)
			continue
		}
		t.fresh++
		v := fmt.Sprintf("fld__%d", t.fresh)
		decl(sDecl(v, t.ty(sym.Type, d), t.expr(d.Init)))
		rename[d.Name.Name] = v
		fields[d.Name.Name] = eVar(v)
	}
	if len(owners) > 0 {
		t.unsupported(c, "a Releasable constructor parameter no field takes")
		return nil
	}
	t.fresh++
	h := fmt.Sprintf("h__%d", t.fresh)
	names := []string{}
	es := []T{}
	for _, f := range ct.Fields {
		e, ok := fields[f.Name]
		if !ok {
			t.unsupported(c, "field %s left to its default", f.Name)
			return nil
		}
		names = append(names, f.Name)
		es = append(es, e)
	}
	names = append(names, relField)
	es = append(es, eVar(h))
	t.rename = saved
	rec := eRecord(t.nameOf(ct), names, es)
	inner := func() []T {
		return []T{sWith(h, tyHandle(t.nameOf(ct)), eGateway(acquireGw(t.nameOf(ct))), []T{sWith(x, t.ty(ct, at), rec, body())})}
	}
	var wrap func(k int) []T
	wrap = func(k int) []T {
		if k == len(steps) {
			return inner()
		}
		return steps[k](func() []T { return wrap(k + 1) })
	}
	return wrap(0)
}

// listOwner translates `with x: List(C) = List(a, b, …)` of a Releasable
// class C (R-15-WITH-10: the list is Releasable, its elements released in
// element order): each element is an owner (a `with` binding, or a hidden
// `with` of a construction or call) that an append in transit moves into the
// list, built up by hidden owners from the empty list.
func (t *translator) listOwner(x string, lt *check.TypeInfo, init parse.Expr, at parse.Node, body func() []T) []T {
	c, ok := init.(*parse.CallExpr)
	var sym *check.Symbol
	if ok {
		sym, _ = t.calleeSym(c)
	}
	if !ok || sym == nil || sym.Kind != check.SymType {
		t.unsupported(at, "a List of Releasable values from anything but a List literal")
		return nil
	}
	et := typeArg(lt, lt.Elem, 0)
	ty := t.ty(lt, at)
	elems := make([]string, len(c.Args))
	var steps []func(rest func() []T) []T
	for i, a := range c.Args {
		if a.Name.Name != "" || a.KeyExpr != nil || a.Mutable {
			t.unsupported(c, "a keyed or named collection element")
			return nil
		}
		if id, ok := a.Value.(*parse.IdentExpr); ok && t.owners[local(id.Name.Name)] > 0 {
			elems[i] = local(id.Name.Name)
			continue
		}
		t.fresh++
		o := fmt.Sprintf("elem__%d", t.fresh)
		elems[i] = o
		e := a.Value
		steps = append(steps, func(rest func() []T) []T { return t.ownerInit(o, et, e, at, rest) })
	}
	// the list: l0 = [], l(k+1) = append(lk, element k), the last one is x
	t.fresh++
	base := t.fresh
	acc := func(k int) string {
		if k == len(elems) {
			return x
		}
		return fmt.Sprintf("list__%d_%d", base, k)
	}
	var build func(k int) []T
	build = func(k int) []T {
		if k == len(elems) {
			return body()
		}
		return []T{sWith(acc(k+1), ty, ePrim("append", eVar(acc(k)), eVar(elems[k])), build(k+1))}
	}
	start := func() []T {
		if len(elems) == 0 {
			return []T{sWith(x, ty, eVal(valList(nil)), body())}
		}
		return []T{sWith(acc(0), ty, eVal(valList(nil)), build(0))}
	}
	var wrap func(k int) []T
	wrap = func(k int) []T {
		if k == len(steps) {
			return start()
		}
		return steps[k](func() []T { return wrap(k + 1) })
	}
	return wrap(0)
}

// releasableMap: a Map whose values are Releasable (R-15-WITH-8, #447).
func (t *translator) releasableMap(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkCollection {
		return false
	}
	v := typeArg(ti, ti.Value, 1)
	return t.releasable(v)
}

// mapOwner translates `with [mutable] m: Map(K, C) = Map()` of a Releasable
// value type: the core's `with` owner of the empty map (a map owner's entries
// are changed by the map steps and released with it, R-15-WITH-12).
func (t *translator) mapOwner(x string, mt *check.TypeInfo, init parse.Expr, at parse.Node, body func() []T) []T {
	c, ok := init.(*parse.CallExpr)
	if ok {
		if sym, _ := t.calleeSym(c); sym != nil && sym.Kind == check.SymType && len(c.Args) == 0 && t.typeOf(c) == mt {
			return []T{sWith(x, t.ty(mt, at), eVal(valMap(nil)), body())}
		}
	}
	t.unsupported(at, "a Map of Releasable values from anything but an empty Map()")
	return nil
}

// takeInit recognises `take(mutable m, k)` of a map owner m (R-17-MAP-10): the
// key expression and the map owner's core name.
func (t *translator) takeInit(init parse.Expr) (key parse.Expr, src string, ok bool) {
	c, isCall := init.(*parse.CallExpr)
	if !isCall || len(c.Args) != 2 || !c.Args[0].Mutable || c.Args[1].Mutable || c.Args[1].Name.Name != "" {
		return nil, "", false
	}
	id, isId := c.Func.(*parse.IdentExpr)
	if !isId || id.Name.Name != "take" {
		return nil, "", false
	}
	mid, isM := c.Args[0].Value.(*parse.IdentExpr)
	if !isM || t.owners[local(mid.Name.Name)] == 0 || !t.releasableMap(t.typeOf(mid)) {
		return nil, "", false
	}
	return c.Args[1].Value, local(mid.Name.Name), true
}

// mapOwnerBind translates the statements that change a map owner m in place
// (R-15-WITH-8, R-15-WITH-10): `m = put(m, k, h)`, `m[k] = h` with an owner h
// (the core's `mapPut`, h moves in), `m = remove(m, k)` (`mapRelease`) and
// `m = clear(m)` (`mapClear`).
func (t *translator) mapOwnerBind(x *parse.NameBindStmt) ([]T, bool) {
	var m *parse.IdentExpr
	switch l := x.LHS.(type) {
	case *parse.IdentExpr:
		m = l
	case *parse.IndexExpr:
		id, ok := l.Array.(*parse.IdentExpr)
		if !ok || t.owners[local(id.Name.Name)] == 0 || !t.releasableMap(t.typeOf(id)) {
			return nil, false
		}
		if v, ok := x.RHS.(*parse.IdentExpr); ok && t.owners[local(v.Name.Name)] > 0 {
			return []T{sMapPut(local(id.Name.Name), t.expr(l.Index), local(v.Name.Name))}, true
		}
		return nil, false
	default:
		return nil, false
	}
	if m.Name.Name == "_" || t.owners[local(m.Name.Name)] == 0 || !t.releasableMap(t.typeOf(m)) {
		return nil, false
	}
	c, ok := x.RHS.(*parse.CallExpr)
	if !ok {
		return nil, false
	}
	fid, ok := c.Func.(*parse.IdentExpr)
	if !ok || len(c.Args) == 0 {
		return nil, false
	}
	first, ok := c.Args[0].Value.(*parse.IdentExpr)
	if !ok || first.Name.Name != m.Name.Name || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	for _, a := range c.Args[1:] {
		if a.Name.Name != "" || a.Mutable {
			return nil, false
		}
	}
	switch {
	case fid.Name.Name == "put" && len(c.Args) == 3:
		if v, ok := c.Args[2].Value.(*parse.IdentExpr); ok && t.owners[local(v.Name.Name)] > 0 {
			return []T{sMapPut(local(m.Name.Name), t.expr(c.Args[1].Value), local(v.Name.Name))}, true
		}
	case fid.Name.Name == "clear" && len(c.Args) == 1:
		return []T{sMapClear(local(m.Name.Name))}, true
	case fid.Name.Name == "remove" && len(c.Args) == 2:
		return []T{sMapRelease(local(m.Name.Name), t.expr(c.Args[1].Value))}, true
	}
	return nil, false
}

// mergeInit recognises `merge(a, b, resolve = f)` of two map owners and a user
// function f (R-17-MAP-4): the core names of a, b and f.
func (t *translator) mergeInit(init parse.Expr) (a, b, f string, ok bool) {
	c, isCall := init.(*parse.CallExpr)
	if !isCall || len(c.Args) != 3 {
		return "", "", "", false
	}
	id, isId := c.Func.(*parse.IdentExpr)
	if !isId || id.Name.Name != "merge" {
		return "", "", "", false
	}
	var names [2]string
	for i := 0; i < 2; i++ {
		v, isV := c.Args[i].Value.(*parse.IdentExpr)
		if !isV || c.Args[i].Name.Name != "" || c.Args[i].Mutable || t.owners[local(v.Name.Name)] == 0 || !t.releasableMap(t.typeOf(v)) {
			return "", "", "", false
		}
		names[i] = local(v.Name.Name)
	}
	if c.Args[2].Name.Name != "resolve" || c.Args[2].Mutable {
		return "", "", "", false
	}
	fid, isF := c.Args[2].Value.(*parse.IdentExpr)
	if !isF {
		return "", "", "", false
	}
	sym := t.cr.Refs[fid]
	if sym == nil {
		return "", "", "", false
	}
	fd, isFn := sym.Decl.(*parse.FunctionDecl)
	if !isFn {
		return "", "", "", false
	}
	core, isCore := t.callee(fd)
	if !isCore {
		return "", "", "", false
	}
	return names[0], names[1], core, true
}

// holdsReleasable: a value of type ti may hold a Releasable resource (a collection of
// Releasable elements or values, a group with such a field): the `with` of it needs the
// owner machinery, not a plain binding.
func (t *translator) holdsReleasable(ti *check.TypeInfo) bool {
	seen := map[*check.TypeInfo]bool{}
	var walk func(x *check.TypeInfo) bool
	walk = func(x *check.TypeInfo) bool {
		if x == nil || seen[x] {
			return false
		}
		seen[x] = true
		if x.Kind == check.TkClass && check.TypeImplementsReleasable(t.cr, x) {
			return true
		}
		if walk(x.Elem) || walk(x.Key) || walk(x.Value) {
			return true
		}
		for _, f := range x.Fields {
			if walk(f.Type) {
				return true
			}
		}
		for _, c := range x.Cases {
			if walk(c.Type) {
				return true
			}
		}
		return false
	}
	return walk(ti)
}

// packOwner translates `with a: A, b: B = f()` (R-15-WITH-31): a slot (`is external` function with
// no body) that returns several opaque Releasable classes, such as `channel()`. The call is one
// gateway step, whose answer is unused, and each owner's handle comes from its class's
// `C'acquire`, as a slot-built owner's does (slotOwner). The owners are released in reverse order
// at the end of the block (R-15-WITH-31).
func (t *translator) packOwner(x *parse.WithStmt, p *parse.DestructureStmt, mut []bool, body func() []T) []T {
	c, ok := p.RHS.(*parse.CallExpr)
	if !ok || t.proof {
		t.unsupported(x, "a `with` binding of several results that is not a call")
		return nil
	}
	sym, _ := t.calleeSym(c)
	fd := declFn(sym)
	if fd == nil || fd.Body != nil || !(fd.IsExternal || fd.IsSeparate) {
		t.unsupported(x, "a `with` binding of several results of anything but a slot")
		return nil
	}
	cts := make([]*check.TypeInfo, len(p.Names))
	for i := range p.Names {
		if i >= len(p.Types) || p.Types[i] == nil {
			t.unsupported(x, "a `with` binding of several results with an untyped target")
			return nil
		}
		ct := t.cr.TypeOf[p.Types[i]]
		if ct == nil || !t.releasable(ct) || len(ct.Fields) > 0 {
			t.unsupported(x, "a `with` binding of several results of anything but opaque Releasable classes")
			return nil
		}
		cts[i] = ct
	}
	if len(mut) > 0 {
		for _, m := range mut {
			if m {
				t.unsupported(x, "a `with mutable` binding of several results")
				return nil
			}
		}
	}
	// the type parameters of the slot's results are the targets' type arguments
	rets := fs0(t, fd)
	sub := map[string]*check.TypeInfo{}
	if len(rets) == len(cts) {
		for i, r := range rets {
			if s, ok := check.CallTypeArgsResult(nil, []*check.TypeInfo{r}, nil, cts[i]); ok {
				for k, v := range s {
					sub[k] = v
				}
			}
		}
	}
	t.slotSubst = sub
	v, ok := t.slotCallAs(c, sym, "boolean")
	t.slotSubst = nil
	if !ok {
		return nil
	}
	t.fresh++
	ack := fmt.Sprintf("slot__%d", t.fresh)
	var hs []string
	for i := range cts {
		t.fresh++
		hs = append(hs, fmt.Sprintf("h__%d", t.fresh))
		_ = i
	}
	var owners func(i int) []T
	owners = func(i int) []T {
		if i == len(cts) {
			return body()
		}
		name := local(p.Names[i].Name)
		t.owners[name]++
		defer func() { t.owners[name]-- }()
		rec := eRecord(t.nameOf(cts[i]), []string{relField}, []T{eVar(hs[i])})
		return []T{sWith(name, t.ty(cts[i], x), rec, owners(i+1))}
	}
	var handles func(i int) []T
	handles = func(i int) []T {
		if i == len(cts) {
			return append([]T{sDecl(ack, "boolean", v)}, owners(0)...)
		}
		return []T{sWith(hs[i], tyHandle(t.nameOf(cts[i])), eGateway(acquireGw(t.nameOf(cts[i]))), handles(i+1))}
	}
	return handles(0)
}

// fs0: the declared result types of the slot fd.
func fs0(t *translator, fd *parse.FunctionDecl) []*check.TypeInfo {
	if fs := t.crOf(fd).Symbols[fd]; fs != nil && fs.Type != nil {
		return fs.Type.Returns
	}
	return nil
}
