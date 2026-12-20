package check

import (
	"encoding/hex"
	"fmt"
	"maps"
	"strconv"

	"bravac/diag"
	"bravac/parse"
)

// DebugAssignment describes a source-checked assignment. Its value plan
// contains reads only. The caller would still need to check dynamic bounds
// and perform the assignment using the target program's representation.
type DebugAssignment struct {
	Target *DebugPlan         `json:"target"`
	Value  *DebugPlan         `json:"value"`
	Source string             `json:"source"`
	Bounds *DebugScalarBounds `json:"bounds,omitempty"`
}

type DebugScalarBounds struct {
	Low       string             `json:"low"`
	High      string             `json:"high"`
	Payload   bool               `json:"payload,omitempty"`
	Element   bool               `json:"element,omitempty"`
	Append    bool               `json:"append,omitempty"`
	Remove    bool               `json:"remove,omitempty"`
	ListOwned bool               `json:"listOwned,omitempty"`
	SetChange string             `json:"setChange,omitempty"`
	RecordSet bool               `json:"recordSet,omitempty"`
	RecordKey bool               `json:"recordKey,omitempty"`
	MapChange string             `json:"mapChange,omitempty"`
	KeyBounds *DebugScalarBounds `json:"keyBounds,omitempty"`
	Pointer   bool               `json:"pointer,omitempty"`
	Copy      string             `json:"copy,omitempty"`
	Owner     string             `json:"owner,omitempty"`
	Record    string             `json:"record,omitempty"`
	Member    int                `json:"member,omitempty"`
	Owned     bool               `json:"owned,omitempty"`
	Variant   string             `json:"variant,omitempty"`
	Capacity  int64              `json:"capacity,omitempty"`
	Char      bool               `json:"char,omitempty"`
	Holes     []int64            `json:"holes,omitempty"`
	Real      string             `json:"real,omitempty"`
	Scale     int                `json:"scale,omitempty"`
	Queue     string             `json:"queue,omitempty"`
}

func CheckDebugAssignment(file *parse.File, offset int, stmt parse.Stmt, cr *CheckResult) (*DebugAssignment, error) {
	assign, ok := stmt.(*parse.NameBindStmt)
	if !ok {
		return nil, fmt.Errorf("E_DEBUG_ASSIGNMENT: enter one Brava assignment")
	}
	c, err := debugCheckerAt(file, offset, cr)
	if err != nil {
		return nil, err
	}
	// An assignment at a stop can only address a binding already in scope.
	lhs := assign.LHS
	for {
		switch part := lhs.(type) {
		case *parse.MemberExpr:
			lhs = part.Object
		case *parse.IndexExpr:
			lhs = part.Array
		default:
			goto root
		}
	}
root:
	id, ok := lhs.(*parse.IdentExpr)
	if !ok || c.scope.Lookup(id.Name.Name) == nil {
		return nil, fmt.Errorf("E_DEBUG_ASSIGNMENT: the target must refer to an existing binding at the stop")
	}
	if c.currentFn != nil && DebugPredicateHelpers(cr, file)[c.currentFn] {
		return nil, fmt.Errorf("E_DEBUG_PREDICATE: a group invariant predicate reads the value under test; " +
			"edit that value at a stop in the function that holds it")
	}
	original := assign
	sym := c.scope.Lookup(id.Name.Name)
	if reason := c.debugRuntimeIdentity(sym.Type, map[*TypeInfo]bool{}); reason != "" {
		return nil, fmt.Errorf("%s", reason)
	}
	assign, fieldIndex, fieldType := debugMemberAssignment(cr, sym, id, assign)
	fieldWriter := debugRecordEditName(cr, sym)
	if fieldType == nil {
		assign, fieldIndex, fieldType, fieldWriter = c.debugVariantFieldAssignment(sym, id, assign)
	}
	r := &resolver{cr: cr, scope: c.scope, file: c.file, currentFile: file}
	r.resolveStmt(assign, c.scope)
	if diag.HasErrors(r.diags) {
		return nil, fmt.Errorf("%s", diag.Report(r.diags, nil))
	}
	c.checkStmt(assign)
	if diag.HasErrors(c.diags) {
		return nil, fmt.Errorf("%s", diag.Report(c.diags, nil))
	}
	// The rule walk records source reassignments for lowering. A debugger
	// probe must not turn its candidate assignment into a source fact.
	sourceReassignments := cr.ReassignedLocals
	cr.ReassignedLocals = maps.Clone(sourceReassignments)
	defer func() { cr.ReassignedLocals = sourceReassignments }()
	c.debugVariantFacts(c.currentFn, offset)
	c.ruleStmt(assign)
	if diag.HasErrors(c.diags) {
		return nil, fmt.Errorf("%s", diag.Report(c.diags, nil))
	}
	target, err := debugPlan(assign.LHS, cr)
	if err != nil {
		if indexed, ok := assign.LHS.(*parse.IndexExpr); ok && indexed.Array == id && indexed.Via == "" &&
			DebugMapRecordKey(sym.Type) != nil && SameStaticType(cr.TypeOf[indexed.Index], DebugMapRecordKey(sym.Type)) {
			target, err = debugRecordMapTarget(indexed, cr)
		}
		if err != nil {
			return nil, err
		}
	}
	var value *DebugPlan
	collectionBounds, collectionOperand := debugCollectionChange(cr, id, assign)
	removalBounds, removalQueue := debugQueueRemoval(cr, id, assign)
	if removalBounds != nil {
		collectionBounds, collectionOperand = removalBounds, removalQueue
	}
	recordBounds, member := debugRecordChange(cr, id, assign)
	if fieldType != nil {
		recordBounds = debugFieldBounds(cr, fieldWriter, fieldIndex, fieldType, original.RHS)
		member = original.RHS
	}
	variantBounds, payload := debugVariantChange(cr, id, assign)
	if variantBounds != nil && payload == nil {
		value = &DebugPlan{Op: "integer", Kind: "signed", Type: "Integral", Value: "0"}
	} else if isNoneLit(assign.RHS) {
		value = &DebugPlan{Op: "none", Kind: "none", Type: "NONE"}
	} else {
		rhs := assign.RHS
		if collectionOperand != nil {
			rhs = collectionOperand
		}
		if member != nil {
			rhs = member
		}
		if payload != nil {
			rhs = payload
		}
		value, err = debugPlan(rhs, cr)
		if err != nil {
			return nil, err
		}
	}
	digest := file.SourceDigest()
	plan := &DebugAssignment{Target: target, Value: value, Source: hex.EncodeToString(digest[:])}
	if ident, ok := assign.LHS.(*parse.IdentExpr); ok {
		if sym := cr.Refs[ident]; sym != nil && sym.File == nil &&
			(sym.Kind == SymVariable || sym.Kind == SymParameter && sym.Mutable) {
			plan.Bounds = debugScalarBounds(sym.Type)
			if sym.Type != nil && sym.Type.Kind == TkEnum && len(sym.Type.EnumNames) > 0 {
				plan.Bounds = &DebugScalarBounds{Low: "0", High: strconv.Itoa(len(sym.Type.EnumNames) - 1)}
			}
			if plan.Bounds == nil {
				plan.Bounds = debugLocalScalarBounds(sym.Type)
			}
			if value.Op == "read" && debugOwnsType(cr, assign.RHS, sym.Type) {
				switch {
				case DebugRecordOwner(sym.Type):
					plan.Bounds = &DebugScalarBounds{Copy: "record"}
				case DebugUnionOwner(sym.Type):
					plan.Bounds = &DebugScalarBounds{Copy: "union"}
				case DebugCollectionOwner(sym.Type):
					plan.Bounds = &DebugScalarBounds{Copy: "collection"}
				case DebugQueueOwner(sym.Type):
					plan.Bounds = &DebugScalarBounds{Copy: "queue"}
				case DebugValueOwner(sym.Type) && sym.Type.Kind != TkUnion && sym.Type.Kind != TkContract:
					plan.Bounds = &DebugScalarBounds{Copy: "value"}
				}
			}
			if sym.Type != nil && sym.Type.Kind == TkRef {
				if DebugPointerOption(sym.Type) && (value.Kind == "none" ||
					value.Op == "read" && debugOwnsType(cr, assign.RHS, sym.Type.Elem)) {
					plan.Bounds = &DebugScalarBounds{Pointer: true}
					plan.Target.Op = "read"
				}
				if bounds := debugScalarBounds(sym.Type.Elem); bounds != nil &&
					(value.Kind == "signed" || value.Kind == "unsigned" || value.Kind == "boolean" || value.Kind == "none") {
					bounds.Payload = true
					plan.Bounds = bounds
					plan.Target.Op = "read"
					plan.Target.Type = debugTypeLabel(cr, sym.Type)
				}
			}
		}
	}
	if target.Op == "subscript" {
		if sym := cr.Refs[id]; sym != nil && sym.Kind == SymVariable && sym.File == nil {
			if bounds := debugListBounds(sym.Type); bounds != nil && target.Children[0].Op == "read" {
				bounds.Element = true
				plan.Bounds = bounds
			} else if elem := DebugListOwnedElement(sym.Type); elem != nil &&
				target.Children[0].Op == "read" && debugOwnsType(cr, assign.RHS, elem) {
				plan.Bounds = &DebugScalarBounds{Element: true, ListOwned: true, Owned: true, Capacity: AsList(sym.Type).BoundedCap}
			}
		}
	}
	if target.Op == "map-subscript" && target.Children[0].Op == "read" {
		if collection := cr.Refs[id]; collection != nil && collection.Kind == SymVariable && collection.File == nil {
			if key, elem := DebugMapSlots(collection.Type); key != nil {
				plan.Bounds = debugScalarBounds(elem)
				plan.Bounds.MapChange = "put"
				plan.Bounds.KeyBounds = debugScalarBounds(key)
				plan.Bounds.Capacity = collection.Type.BoundedCap
			} else if DebugMapRemovalKey(collection.Type) != nil {
				ix := assign.LHS.(*parse.IndexExpr)
				key, elem := mapKeyValue(collection.Type)
				keyBounds := debugMapOperand(cr, ix.Index, key)
				valueBounds := debugMapOperand(cr, assign.RHS, elem)
				if keyBounds != nil && valueBounds != nil {
					plan.Bounds = valueBounds
					plan.Bounds.MapChange = "put"
					plan.Bounds.KeyBounds = keyBounds
					plan.Bounds.RecordKey = DebugMapRecordKey(collection.Type) != nil
					plan.Bounds.Capacity = collection.Type.BoundedCap
				}
			}
		}
	}
	if collectionBounds != nil {
		plan.Bounds = collectionBounds
	}
	if recordBounds != nil {
		plan.Bounds = recordBounds
	}
	if variantBounds != nil {
		plan.Bounds = variantBounds
	}
	if bounds := plan.Bounds; bounds != nil && bounds.Queue == "dequeue" {
		// The writer belongs to the queue; the target is a scalar local.
		if _, ok := cr.Refs[id].Decl.(*parse.TypedVarDecl); !ok && !debugMutableLocal(cr.Refs[id].Decl) {
			plan.Bounds = nil
		}
	} else if bounds != nil && (bounds.Copy != "" || bounds.Pointer || bounds.Capacity > 0 || bounds.RecordSet || bounds.Queue != "") {
		sym := cr.Refs[id]
		if _, ok := sym.Decl.(*parse.TypedVarDecl); ok || bounds.Queue != "" && debugMutableLocal(sym.Decl) {
			bounds.Owner = DebugLocalEditKey(sym.Decl)
		} else {
			plan.Bounds = nil
		}
	}
	return plan, nil
}

// debugRuntimeIdentity states why a binding whose value graph reaches a
// runtime-owned identity takes no live edit, or "" for data. A live edit
// changes data: it builds a new value and publishes it in place of the
// old one. A Channel endpoint, a Task handle, a Releasable resource, an
// Iterable producer and a function reference are not values of that kind:
// each names state that the runtime or the compiled code owns, so the
// program keeps the identity it created.
func (c *checker) debugRuntimeIdentity(ti *TypeInfo, seen map[*TypeInfo]bool) string {
	if ti == nil || seen[ti] {
		return ""
	}
	seen[ti] = true
	switch {
	case ti.Kind == TkChannel:
		return "E_DEBUG_RUNTIME_IDENTITY: a Channel endpoint is the runtime's link between tasks; " +
			"a live edit cannot rebuild a link, so the endpoint stays as the program connected it"
	case ti.Kind == TkFunc:
		return "E_DEBUG_RUNTIME_IDENTITY: a function reference selects compiled code; " +
			"live edits change data, so every call keeps the callee the program chose"
	case IsIterableContract(c.cr, ti):
		return "E_DEBUG_RUNTIME_IDENTITY: an Iterable is a suspended producer whose position the runtime holds; " +
			"a live edit cannot rebuild a producer's state"
	case ti.Kind == TkClass && (ti.ClassName == "Task" || ti.ClassName == "TaskScope"):
		return "E_DEBUG_RUNTIME_IDENTITY: a Task handle names a task that the scheduler owns; " +
			"a live edit cannot create, join or cancel a task"
	case c.relTI(ti):
		return "E_DEBUG_RUNTIME_IDENTITY: a Releasable resource has exactly one owner that releases it; " +
			"a live edit would duplicate or drop that release"
	}
	parts := []*TypeInfo{ti.Elem, ti.Key, ti.Value}
	if ti.Kind != TkFunc && ti.Kind != TkTypeParam {
		parts = append(parts, ti.Params...)
	}
	for _, field := range ti.Fields {
		parts = append(parts, field.Type)
	}
	for _, variant := range ti.Cases {
		parts = append(parts, variant.Type)
		for _, field := range variant.Fields {
			parts = append(parts, field.Type)
		}
	}
	for _, part := range parts {
		if reason := c.debugRuntimeIdentity(part, seen); reason != "" {
			return reason
		}
	}
	return ""
}

func debugMutableLocal(decl parse.Node) bool {
	_, ok := decl.(*parse.MutableVarDecl)
	return ok
}

// debugQueueRemoval qualifies `target = dequeue(mutable queue)`: a scalar
// local receives the front element of an editable queue local. The plan's
// value reads the queue; the writer removes the element, which the debugger
// reads beforehand to check it against the target's bounds.
func debugQueueRemoval(cr *CheckResult, id *parse.IdentExpr, assign *parse.NameBindStmt) (*DebugScalarBounds, parse.Expr) {
	target := cr.Refs[id]
	call, ok := assign.RHS.(*parse.CallExpr)
	if assign.LHS != id || !ok || len(call.Args) != 1 || target == nil || target.Kind != SymVariable || target.File != nil {
		return nil, nil
	}
	fn, named := call.Func.(*parse.IdentExpr)
	source, local := call.Args[0].Value.(*parse.IdentExpr)
	if !named || !local || fn.Name.Name != "dequeue" || !DebugCoreCollectionsCall(call, fn, cr) {
		return nil, nil
	}
	queue := cr.Refs[source]
	if queue == nil || queue.Kind != SymVariable || queue.File != nil {
		return nil, nil
	}
	if _, ok := queue.Decl.(*parse.TypedVarDecl); !ok && !debugMutableLocal(queue.Decl) {
		return nil, nil
	}
	var element *TypeInfo
	switch {
	case DebugQueueOwner(queue.Type):
		element = queue.Type.Params[0]
	case DebugBoundedQueueElement(queue.Type) != nil:
		element = DebugBoundedQueueElement(queue.Type)
	default:
		return nil, nil
	}
	bounds := debugScalarBounds(target.Type)
	if target.Type != nil && target.Type.Kind == TkEnum && len(target.Type.EnumNames) > 0 {
		bounds = &DebugScalarBounds{Low: "0", High: strconv.Itoa(len(target.Type.EnumNames) - 1)}
	}
	if bounds == nil || debugScalarBounds(element) == nil {
		return nil, nil
	}
	bounds.Queue = "dequeue"
	bounds.KeyBounds = debugScalarBounds(element)
	bounds.Owner = DebugLocalEditKey(queue.Decl)
	if IsBounded(queue.Type) {
		bounds.Capacity = queue.Type.BoundedCap
	}
	return bounds, source
}

func debugRecordMapTarget(indexed *parse.IndexExpr, cr *CheckResult) (*DebugPlan, error) {
	base, err := debugPlan(indexed.Array, cr)
	if err != nil {
		return nil, err
	}
	key, err := debugPlan(indexed.Index, cr)
	if err != nil {
		return nil, err
	}
	_, elem := mapKeyValue(cr.TypeOf[indexed.Array])
	return &DebugPlan{Op: "map-subscript", Type: debugTypeLabel(cr, elem), Kind: debugKind(elem), Children: []*DebugPlan{base, key}}, nil
}

// A payload write rebuilds the statically active variant from its other
// fields, including any groups along the edited path.
func (c *checker) debugVariantFieldAssignment(sym *Symbol, id *parse.IdentExpr, assign *parse.NameBindStmt) (*parse.NameBindStmt, int, *TypeInfo, string) {
	path := debugFieldPath(assign.LHS, id)
	names := c.variantArm[sym]
	if len(path) == 0 || sym == nil || sym.Kind != SymVariable || sym.File != nil || len(names) != 1 ||
		!DebugUnionOwner(sym.Type) || sym.Type.Kind != TkUnion || len(sym.Type.Params) != 0 {
		return assign, 0, nil, ""
	}
	field := path[len(path)-1]
	for _, variant := range sym.Type.Cases {
		if variant.Name != names[0] || variant.Member || len(variant.Fields) == 0 || len(variant.Fields) > 255 {
			continue
		}
		var index int
		var fieldType *TypeInfo
		args := make([]parse.Argument, len(variant.Fields))
		for i, payload := range variant.Fields {
			ref := parse.Ident{Span: field.Member.Span, Name: payload.Name}
			var value parse.Expr = &parse.MemberExpr{
				Span: field.Span, Object: &parse.IdentExpr{Span: id.Span, Name: id.Name}, Member: ref,
			}
			if payload.Name == field.Member.Name {
				index, fieldType = i, payload.Type
				if len(path) == 1 {
					value = assign.RHS
				} else {
					var child int
					value, child, fieldType = debugGroupChange(c.cr, value, fieldType, path[:len(path)-1], assign.RHS, assign.Span)
					if fieldType == nil {
						return assign, 0, nil, ""
					}
					index |= (child + 1) << 8
				}
			}
			args[i] = parse.Argument{Span: field.Span, Name: ref, Value: value}
		}
		if fieldType != nil {
			ctor := &parse.IdentExpr{Span: id.Span, Name: parse.Ident{Span: id.Span, Name: variant.Name}}
			rhs := &parse.CallExpr{Span: assign.Span, Func: ctor, Args: args}
			name := DebugVariantFieldKey(debugTypeLabel(c.cr, sym.Type), variant.Name)
			return &parse.NameBindStmt{Span: assign.Span, LHS: id, RHS: rhs}, index, fieldType, name
		}
	}
	return assign, 0, nil, ""
}

func DebugVariantFieldKey(union, variant string) string {
	return "variant_" + union + "_" + variant
}

// debugMemberAssignment checks a field path as ordinary copy-with-changes
// expressions, rebuilding each group along the path before rebinding the root.
// The writer selector keeps the root field in the low byte. Each deeper
// selector is incremented before placing it above the preceding byte.
func debugMemberAssignment(cr *CheckResult, sym *Symbol, id *parse.IdentExpr, assign *parse.NameBindStmt) (*parse.NameBindStmt, int, *TypeInfo) {
	if debugRecordEditName(cr, sym) == "" {
		return assign, 0, nil
	}
	path := debugFieldPath(assign.LHS, id)
	if len(path) == 0 {
		return assign, 0, nil
	}
	rhs, index, ti := debugGroupChange(cr, &parse.IdentExpr{Span: id.Span, Name: id.Name}, sym.Type,
		path, assign.RHS, assign.Span)
	if ti == nil {
		return assign, 0, nil
	}
	return &parse.NameBindStmt{Span: assign.Span, LHS: id, RHS: rhs}, index, ti
}

// debugFieldPath lists member selections from the innermost edit back to
// the root binding, with room for every selector in the writer's index.
func debugFieldPath(root parse.Expr, id *parse.IdentExpr) []*parse.MemberExpr {
	var path []*parse.MemberExpr
	for {
		member, ok := root.(*parse.MemberExpr)
		if !ok {
			break
		}
		path = append(path, member)
		root = member.Object
	}
	if len(path) > 7 || root != id {
		return nil
	}
	return path
}

func debugGroupChange(cr *CheckResult, template parse.Expr, ti *TypeInfo, path []*parse.MemberExpr,
	rhs parse.Expr, span parse.Span) (parse.Expr, int, *TypeInfo) {
	calls := make([]*parse.CallExpr, len(path))
	indices := make([]int, len(path))
	for i := len(path) - 1; i >= 0; i-- {
		member := path[i].Member
		if !DebugRecordOwner(ti) || len(ti.Fields) > 255 {
			return nil, 0, nil
		}
		base := ti
		if generic := cr.GenericBase(base); generic != nil {
			base = generic
		}
		group, ok := cr.DeclForType(base).(*parse.GroupDecl)
		if !ok {
			return nil, 0, nil
		}
		var field *TypeInfo
		for j, candidate := range ti.Fields {
			if member.Name == candidate.Name {
				field, indices[i] = candidate.Type, j
				break
			}
		}
		if field == nil {
			return nil, 0, nil
		}
		calls[i] = &parse.CallExpr{
			Span: span, Func: &parse.IdentExpr{Span: member.Span, Name: parse.Ident{Name: group.Name.Name, Span: member.Span}},
			Args: []parse.Argument{{Span: member.Span, From: true, Value: template}, {Span: member.Span, Name: member}},
		}
		template = &parse.MemberExpr{Span: path[i].Span, Object: template, Member: member}
		ti = field
	}
	index := indices[0]
	for i, call := range calls {
		call.Args[1].Value = rhs
		rhs = call
		if i > 0 {
			index = indices[i] | ((index + 1) << 8)
		}
	}
	return rhs, index, ti
}

func debugVariantChange(cr *CheckResult, id *parse.IdentExpr, assign *parse.NameBindStmt) (*DebugScalarBounds, parse.Expr) {
	sym := cr.Refs[id]
	if assign.LHS != id || sym == nil || sym.Kind != SymVariable || sym.File != nil || !DebugScalarUnion(sym.Type) {
		return nil, nil
	}
	name := ""
	var arg parse.Expr
	switch x := assign.RHS.(type) {
	case *parse.IdentExpr:
		name = x.Name.Name
	case *parse.CallExpr:
		if fn, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) == 1 && !x.Args[0].From {
			name, arg = fn.Name.Name, x.Args[0].Value
		}
	}
	for _, variant := range sym.Type.Cases {
		if variant.Name != name {
			continue
		}
		var bounds *DebugScalarBounds
		if len(variant.Fields) == 0 && arg == nil {
			bounds = &DebugScalarBounds{Low: "0", High: "0"}
		} else if len(variant.Fields) == 1 && arg != nil {
			bounds = debugScalarBounds(variant.Fields[0].Type)
		}
		if bounds != nil {
			bounds.Record = debugTypeLabel(cr, sym.Type)
			bounds.Variant = name
			return bounds, arg
		}
	}
	return nil, nil
}

// DebugScalarUnion identifies concrete tagged variants with zero or one
// scalar payload. Member-type unions and generic boxes use other layouts.
func DebugScalarUnion(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkUnion || len(ti.Params) != 0 || len(ti.Cases) == 0 {
		return false
	}
	for _, c := range ti.Cases {
		if c.Name == "" || c.Type != nil || c.Member || len(c.Fields) > 1 ||
			len(c.Fields) == 1 && debugScalarBounds(c.Fields[0].Type) == nil {
			return false
		}
	}
	return true
}

func debugRecordChange(cr *CheckResult, id *parse.IdentExpr, assign *parse.NameBindStmt) (*DebugScalarBounds, parse.Expr) {
	sym := cr.Refs[id]
	call, ok := assign.RHS.(*parse.CallExpr)
	if assign.LHS != id || !ok || len(call.Args) != 2 || !call.Args[0].From {
		return nil, nil
	}
	record := debugRecordEditName(cr, sym)
	if record == "" {
		return nil, nil
	}
	template, ok := call.Args[0].Value.(*parse.IdentExpr)
	if !ok || cr.Refs[template] != sym {
		return nil, nil
	}
	for i, field := range sym.Type.Fields {
		if field.Name == call.Args[1].Name.Name {
			value := call.Args[1].Value
			if bounds := debugFieldBounds(cr, record, i, field.Type, value); bounds != nil {
				return bounds, value
			}
			return nil, nil
		}
	}
	return nil, nil
}

func debugRecordEditName(cr *CheckResult, sym *Symbol) string {
	if sym == nil || sym.File != nil || !DebugRecordOwner(sym.Type) ||
		sym.Kind != SymVariable && (sym.Kind != SymParameter || !sym.Mutable) {
		return ""
	}
	if len(sym.Type.Params) == 0 {
		return debugTypeLabel(cr, sym.Type)
	}
	if cr.GenericBase(sym.Type) == nil {
		return ""
	}
	switch decl := sym.Decl.(type) {
	case *parse.TypedVarDecl, *parse.MutableVarDecl:
		return DebugLocalEditKey(decl)
	case *parse.FunctionDecl:
		if sym.Kind == SymParameter {
			for i, param := range decl.Params {
				if param.Name.Name == sym.Name {
					return DebugLoanEditKey(decl, i)
				}
			}
		}
	}
	return ""
}

func debugFieldBounds(cr *CheckResult, record string, member int, field *TypeInfo, value parse.Expr) *DebugScalarBounds {
	bounds := debugScalarBounds(field)
	if bounds == nil && DebugOwnedField(field) && debugOwnsType(cr, value, field) {
		bounds = &DebugScalarBounds{Owned: true}
	}
	if bounds != nil {
		bounds.Record, bounds.Member = record, member
	}
	return bounds
}

// DebugPredicateHelpers lists the group invariant predicates of a source
// file and the functions they reach through direct calls. A debug build
// evaluates the predicate of each rebuilt record in the writer before it
// publishes an edit, so the predicate may use any form the language
// allows. The predicates read the value under test: a stop inside one
// takes no edit, and the edit program does not require their bodies.
func DebugPredicateHelpers(cr *CheckResult, file *parse.File) map[*parse.FunctionDecl]bool {
	helpers := map[*parse.FunctionDecl]bool{}
	own := map[*parse.FunctionDecl]bool{}
	var work []*parse.FunctionDecl
	for _, decl := range file.Decls {
		if fd, ok := decl.(*parse.FunctionDecl); ok {
			own[fd] = true
			if fd.InvariantOf != "" {
				helpers[fd] = true
				work = append(work, fd)
			}
		}
	}
	for len(work) > 0 {
		fd := work[len(work)-1]
		work = work[:len(work)-1]
		parse.Walk(fd, func(node parse.Node) {
			call, ok := node.(*parse.CallExpr)
			if !ok {
				return
			}
			sym := cr.Overload[call]
			if id, named := call.Func.(*parse.IdentExpr); sym == nil && named {
				sym = cr.Refs[id]
			}
			if sym == nil {
				return
			}
			if callee, ok := sym.Decl.(*parse.FunctionDecl); ok && own[callee] && !helpers[callee] {
				helpers[callee] = true
				work = append(work, callee)
			}
		})
	}
	return helpers
}

// DebugGroupInvariant returns the group declaration whose invariant a
// debug writer checks for a record of type ti, or nil.
func DebugGroupInvariant(cr *CheckResult, ti *TypeInfo) *parse.GroupDecl {
	group, ok := cr.DeclForType(ti).(*parse.GroupDecl)
	if !ok || len(group.Invariants) == 0 || len(group.Params) != 0 {
		return nil
	}
	return group
}

// DebugLocalEditKey identifies a writer specialised to the concrete type
// of a declaration in the fingerprinted source file.
func DebugLocalEditKey(decl parse.Node) string {
	return "local_" + strconv.Itoa(parse.NodeSpan(decl).Start)
}

// DebugLoanEditKey identifies a parameter by position in a source function.
func DebugLoanEditKey(fn *parse.FunctionDecl, index int) string {
	return "loan_" + strconv.Itoa(parse.NodeSpan(fn).Start) + "_" + strconv.Itoa(index)
}

// debugOwnsType compares the source slot's declared type. A union member
// narrowed by a case may have a different representation from that slot.
func debugOwnsType(cr *CheckResult, expr parse.Expr, want *TypeInfo) bool {
	id, ok := expr.(*parse.IdentExpr)
	if !ok {
		return false
	}
	src := cr.Refs[id]
	if src == nil || src.File != nil || src.Kind != SymVariable && src.Kind != SymParameter {
		return false
	}
	got := src.Type
	if SameStaticType(got, want) {
		return true
	}
	if DebugValueOwner(want) && debugSameType(got, want, 0) {
		return true
	}
	if !DebugCollectionOwner(got) || !DebugCollectionOwner(want) || got.Kind != want.Kind {
		return false
	}
	switch want.Kind {
	case TkSet:
		return SameStaticType(seqElementType(got), seqElementType(want))
	case TkCollection:
		gk, gv := mapKeyValue(got)
		wk, wv := mapKeyValue(want)
		return SameStaticType(gk, wk) && SameStaticType(gv, wv)
	default:
		return false
	}
}

// debugSameType compares the structure of two checked types: the source
// of a replacement must have the representation of the destination.
func debugSameType(a, b *TypeInfo, depth int) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || depth > 16 || SameStaticType(a, b) {
		return a != nil && b != nil && depth <= 16
	}
	a, b = AsList(a), AsList(b)
	if a.Kind != b.Kind || a.BoundedCap != b.BoundedCap {
		return false
	}
	switch a.Kind {
	case TkRef:
		return a.RawAddress == b.RawAddress && debugSameType(a.Elem, b.Elem, depth+1)
	case TkSequence, TkSet:
		return debugSameType(seqElementType(a), seqElementType(b), depth+1)
	case TkCollection:
		ak, av := mapKeyValue(a)
		bk, bv := mapKeyValue(b)
		return debugSameType(ak, bk, depth+1) && debugSameType(av, bv, depth+1)
	case TkGroup, TkUnion, TkClass, TkContract:
		if a.InstanceOf == nil || a.InstanceOf != b.InstanceOf || len(a.Params) != len(b.Params) {
			return false
		}
		for i := range a.Params {
			if !debugSameType(a.Params[i], b.Params[i], depth+1) {
				return false
			}
		}
		return true
	}
	return false
}

// DebugCollectionOwner qualifies whole-value swaps of ordinary collections.
func DebugCollectionOwner(ti *TypeInfo) bool {
	return debugCollectionOwner(ti, map[*TypeInfo]bool{})
}

func debugCollectionOwner(ti *TypeInfo, visiting map[*TypeInfo]bool) bool {
	if ti == nil || IsBounded(ti) && !DebugBoundedOwned(ti) {
		return false
	}
	switch ti.Kind {
	case TkSequence:
		return IsText(ti) || DebugListElement(ti) != nil || debugListOwnedElement(ti, visiting) != nil
	case TkSet:
		elem := seqElementType(ti)
		return debugScalarBounds(elem) != nil || debugOwnedString(elem) ||
			elem != nil && elem.Kind == TkGroup && debugOwnerShape(elem, visiting)
	case TkCollection:
		k, v := mapKeyValue(ti)
		return (debugScalarBounds(k) != nil || debugOwnedString(k) ||
			k != nil && k.Kind == TkGroup && debugOwnerShape(k, visiting)) &&
			(debugScalarBounds(v) != nil || debugOwnedCollectionSlot(v, visiting))
	}
	return false
}

// DebugValueOwner qualifies whole-value replacement of a binding whose
// value is one counted store: a String, an ordinary List, Set or Map of
// any data, a group, a boxed union or Result, or a PriorityQueue. The
// writer retains the new store, publishes it and releases the old one
// through the type's own release walk, so the shape of the parts does not
// matter. Runtime identities never reach this predicate (CheckDebugAssignment
// rejects them first).
func DebugValueOwner(ti *TypeInfo) bool {
	if ti == nil || IsBounded(ti) || debugHasTypeParam(ti, map[*TypeInfo]bool{}) {
		return false
	}
	switch AsList(ti).Kind {
	case TkSequence, TkSet, TkCollection, TkGroup:
		return true
	case TkClass:
		return ti.InstanceOf != nil && ti.InstanceOf.ClassName == "PriorityQueue"
	case TkUnion, TkContract:
		return debugBoxedUnion(ti) && (ti.Kind == TkUnion || debugResultOwner(ti))
	}
	return false
}

func debugHasTypeParam(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	seen[ti] = true
	if ti.Kind == TkTypeParam {
		return true
	}
	parts := append([]*TypeInfo{ti.Elem, ti.Key, ti.Value}, ti.Params...)
	for _, field := range ti.Fields {
		parts = append(parts, field.Type)
	}
	for _, variant := range ti.Cases {
		parts = append(parts, variant.Type)
		for _, field := range variant.Fields {
			parts = append(parts, field.Type)
		}
	}
	for _, part := range parts {
		if debugHasTypeParam(part, seen) {
			return true
		}
	}
	return false
}

func debugOwnedString(ti *TypeInfo) bool {
	return IsText(ti) && !IsBounded(ti)
}

// DebugOwnedField identifies the non-optional store pointers accepted
// as replacements of a field in a concrete group.
func DebugOwnedField(ti *TypeInfo) bool {
	return DebugCollectionOwner(ti) || DebugRecordOwner(ti) || DebugUnionOwner(ti)
}

// DebugOldField returns the old binding and the field path from a scalar
// or a scalar List leaf. Intermediate records require no refinement.
func DebugOldField(cr *CheckResult, field *parse.MemberExpr) (*parse.AttrExpr, []*parse.MemberExpr) {
	var path []*parse.MemberExpr
	var root parse.Expr = field
	for {
		member, ok := root.(*parse.MemberExpr)
		if !ok {
			break
		}
		path = append(path, member)
		root = member.Object
	}
	old, ok := root.(*parse.AttrExpr)
	if !ok || old.Attr.Name != "old" {
		return nil, nil
	}
	id, ok := old.X.(*parse.IdentExpr)
	if !ok {
		return nil, nil
	}
	sym := cr.Refs[id]
	if sym == nil || sym.Kind != SymParameter || !sym.Mutable {
		return nil, nil
	}
	ti := sym.Type
	for i := len(path) - 1; i >= 0; i-- {
		if !DebugRecordOwner(ti) {
			return nil, nil
		}
		var next *TypeInfo
		for _, f := range ti.Fields {
			if f.Name == path[i].Member.Name {
				next = f.Type
				break
			}
		}
		ti = next
	}
	if debugScalarBounds(ti) == nil && DebugListElement(ti) == nil && !DebugOldLeaf(ti) {
		return nil, nil
	}
	return old, path
}

// DebugOldLeaf qualifies a counted or optional field that an `'old`
// snapshot of a loaned record can hold: a String or ordinary collection
// (a separate copy, which a write through the loan cannot reach), an
// inline scalar Option (a copy of its cells) or a boxed union or
// pointer Option (a store a loan replaces but never changes in place).
func DebugOldLeaf(ti *TypeInfo) bool {
	if ti == nil || IsBounded(ti) {
		return false
	}
	switch AsList(ti).Kind {
	case TkSequence, TkSet, TkCollection:
		return DebugValueOwner(ti)
	}
	return DebugInlineOption(ti) || DebugUnionOwner(ti) || DebugPointerOption(ti) && !DebugCollectionOwner(ti.Elem)
}

// DebugRecordOwner and DebugUnionOwner qualify whole-value replacement.
// Retaining the outer store preserves all its owning fields and descriptors.
func DebugRecordOwner(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkGroup && debugOwnerShape(ti, map[*TypeInfo]bool{})
}

func DebugUnionOwner(ti *TypeInfo) bool {
	return debugBoxedUnion(ti) && debugOwnerShape(ti, map[*TypeInfo]bool{})
}

func debugBoxedUnion(ti *TypeInfo) bool {
	if ti == nil || (ti.Kind != TkUnion && !debugResultOwner(ti)) {
		return false
	}
	for _, variant := range ti.Cases {
		if variant.Member || len(variant.Fields) != 0 {
			return true
		}
	}
	return false // an all-nullary union can be represented by an ordinal
}

func debugResultOwner(ti *TypeInfo) bool {
	return ti.Kind == TkContract && ti.InstanceOf != nil && ti.GenericName == "Result" &&
		len(ti.Cases) == 2 && ti.Cases[0].Name == "Ok" && ti.Cases[1].Name == "Err"
}

func debugOwnerShape(ti *TypeInfo, visiting map[*TypeInfo]bool) bool {
	if ti == nil {
		return false
	}
	if visiting[ti] {
		// The checked graph can refer to itself through an optional
		// payload. Whole-value replacement retains its existing store.
		return true
	}
	if debugScalarBounds(ti) != nil || ti.Kind == TkEnum || debugCollectionOwner(ti, visiting) {
		return true
	}
	if ti.InstanceOf == nil && len(ti.Params) != 0 {
		return false
	}
	visiting[ti] = true
	defer delete(visiting, ti)
	switch ti.Kind {
	case TkRef:
		return !ti.RawAddress && debugOwnerShape(ti.Elem, visiting)
	case TkGroup:
		for _, field := range ti.Fields {
			if !debugOwnerShape(field.Type, visiting) {
				return false
			}
		}
		return len(ti.Fields) > 0
	case TkUnion, TkContract:
		if ti.Kind == TkContract && !debugResultOwner(ti) {
			return false
		}
		for _, c := range ti.Cases {
			if c.Name == "" {
				return false
			}
			if c.Member {
				if !debugOwnerShape(c.Type, visiting) {
					return false
				}
				continue
			}
			if c.Type != nil {
				return false
			}
			for _, field := range c.Fields {
				if !debugOwnerShape(field.Type, visiting) {
					return false
				}
			}
		}
		return len(ti.Cases) != 0
	}
	return false
}

func debugCollectionChange(cr *CheckResult, id *parse.IdentExpr, assign *parse.NameBindStmt) (*DebugScalarBounds, parse.Expr) {
	if assign.LHS != id {
		return nil, nil
	}
	sym := cr.Refs[id]
	call, ok := assign.RHS.(*parse.CallExpr)
	if !ok || len(call.Args) != 2 || sym == nil || sym.Kind != SymVariable || sym.File != nil {
		return nil, nil
	}
	fn, builtin := call.Func.(*parse.IdentExpr)
	src, local := call.Args[0].Value.(*parse.IdentExpr)
	if DebugQueueOwner(sym.Type) && builtin && local && cr.Refs[src] == sym && fn.Name.Name == "enqueue" &&
		DebugCoreCollectionsCall(call, fn, cr) {
		bounds := debugScalarBounds(sym.Type.Params[0])
		bounds.Queue = "enqueue"
		return bounds, call.Args[1].Value
	}
	if elem := DebugBoundedQueueElement(sym.Type); elem != nil && builtin && local && cr.Refs[src] == sym &&
		fn.Name.Name == "enqueue" && DebugCoreCollectionsCall(call, fn, cr) {
		bounds := debugScalarBounds(elem)
		bounds.Queue = "enqueue"
		bounds.Capacity = sym.Type.BoundedCap
		return bounds, call.Args[1].Value
	}
	if !builtin || cr.Refs[fn] == nil || cr.Refs[fn].Decl != nil || !local || cr.Refs[src] != sym {
		return nil, nil
	}
	if elem := DebugSetElement(sym.Type); elem != nil {
		switch fn.Name.Name {
		case "add", "remove":
			bounds := debugScalarBounds(elem)
			bounds.SetChange = fn.Name.Name
			bounds.Capacity = sym.Type.BoundedCap
			return bounds, call.Args[1].Value
		}
	}
	if elem := DebugSetStringElement(sym.Type); elem != nil && (fn.Name.Name == "add" || fn.Name.Name == "remove") {
		operand := call.Args[1].Value
		if debugOwnsType(cr, operand, elem) {
			return &DebugScalarBounds{SetChange: fn.Name.Name, Owned: true, Capacity: sym.Type.BoundedCap}, operand
		}
	}
	if elem := DebugSetRecordElement(sym.Type); elem != nil && (fn.Name.Name == "add" || fn.Name.Name == "remove") {
		operand := call.Args[1].Value
		if debugOwnsType(cr, operand, elem) {
			return &DebugScalarBounds{SetChange: fn.Name.Name, Owned: true, RecordSet: true, Capacity: sym.Type.BoundedCap}, operand
		}
	}
	if key, _ := DebugMapSlots(sym.Type); key != nil && IsBounded(sym.Type) && fn.Name.Name == "remove" {
		bounds := debugScalarBounds(key)
		bounds.MapChange = "remove"
		bounds.Capacity = sym.Type.BoundedCap
		return bounds, call.Args[1].Value
	}
	if key := DebugMapRemovalKey(sym.Type); key != nil && fn.Name.Name == "remove" {
		operand := call.Args[1].Value
		if bounds := debugScalarBounds(key); bounds != nil {
			bounds.MapChange = "remove"
			bounds.Capacity = sym.Type.BoundedCap
			return bounds, operand
		}
		if debugOwnsType(cr, operand, key) {
			return &DebugScalarBounds{MapChange: "remove", Owned: true, RecordKey: DebugMapRecordKey(sym.Type) != nil,
				Capacity: sym.Type.BoundedCap}, operand
		}
	}
	if elem := DebugListOwnedElement(sym.Type); elem != nil {
		operand := call.Args[1].Value
		switch fn.Name.Name {
		case "append":
			if debugOwnsType(cr, operand, elem) {
				return &DebugScalarBounds{Append: true, ListOwned: true, Owned: true, Capacity: AsList(sym.Type).BoundedCap}, operand
			}
		case "remove":
			return &DebugScalarBounds{Low: "-9223372036854775808", High: "9223372036854775807", Remove: true, ListOwned: true,
				Capacity: AsList(sym.Type).BoundedCap}, operand
		}
	}
	bounds := debugListBounds(sym.Type)
	if bounds == nil {
		return nil, nil
	}
	switch fn.Name.Name {
	case "append":
		bounds.Append = true
	case "remove":
		bounds.Low, bounds.High = "-9223372036854775808", "9223372036854775807"
		bounds.Remove = true
	default:
		return nil, nil
	}
	return bounds, call.Args[1].Value
}

func debugListBounds(ti *TypeInfo) *DebugScalarBounds {
	if elem := DebugBoundedListElement(ti); elem != nil {
		bounds := debugScalarBounds(elem)
		bounds.Capacity = AsList(ti).BoundedCap
		return bounds
	}
	return debugScalarBounds(DebugListElement(ti))
}

// DebugMapSlots qualifies word-sized scalar Map keys and values.
func DebugMapSlots(ti *TypeInfo) (key, elem *TypeInfo) {
	if ti == nil || ti.Kind != TkCollection {
		return nil, nil
	}
	key, elem = mapKeyValue(ti)
	if debugScalarBounds(key) == nil || debugScalarBounds(elem) == nil {
		return nil, nil
	}
	return key, elem
}

func debugMapOperand(cr *CheckResult, operand parse.Expr, ti *TypeInfo) *DebugScalarBounds {
	if debugOwnedCollectionSlot(ti, map[*TypeInfo]bool{}) && debugOwnsType(cr, operand, ti) {
		return &DebugScalarBounds{Owned: true}
	}
	return debugScalarBounds(ti)
}

// DebugMapRemovalKey qualifies a borrowed lookup key for an ordinary
// Map whose entries are supported by the checked writer.
func DebugMapRemovalKey(ti *TypeInfo) *TypeInfo {
	if ti == nil || ti.Kind != TkCollection || !DebugCollectionOwner(ti) {
		return nil
	}
	key, _ := mapKeyValue(ti)
	return key
}

func DebugMapRecordKey(ti *TypeInfo) *TypeInfo {
	key := DebugMapRemovalKey(ti)
	if key != nil && key.Kind == TkGroup {
		return key
	}
	return nil
}

// DebugSetElement qualifies ordered scalar Set storage.
func DebugSetElement(ti *TypeInfo) *TypeInfo {
	if ti == nil || ti.Kind != TkSet {
		return nil
	}
	elem := seqElementType(ti)
	if elem != nil && elem.Kind != TkBoolean && debugScalarBounds(elem) != nil {
		return elem
	}
	return nil
}

// DebugBoundedKeyed qualifies bounded scalar Set and Map layouts.
func DebugBoundedKeyed(ti *TypeInfo) bool {
	if !IsBounded(ti) {
		return false
	}
	key, _ := DebugMapSlots(ti)
	return key != nil || DebugSetElement(ti) != nil
}

// DebugCoreCollectionsCall reports a call that resolves to the
// Collections function of its name, not to a user overload.
func DebugCoreCollectionsCall(call *parse.CallExpr, fn *parse.IdentExpr, cr *CheckResult) bool {
	if cr.ForeignMethods[call] != nil {
		return false
	}
	for _, overload := range []*Symbol{cr.Overload[call], cr.MethodOverload[call], cr.CoreMethodOverload[call]} {
		if overload != nil && overload.Decl != nil && !InCorePackage(overload, "Collections") {
			return false
		}
	}
	sym := cr.Refs[fn]
	return sym != nil && (sym.Decl == nil || InCorePackage(sym, "Collections"))
}

// DebugQueueOwner qualifies an ordinary Collections PriorityQueue of
// scalar elements, whose local owns one counted queue instance. A
// BoundedPriorityQueue can live in a frame block and is excluded.
func DebugQueueOwner(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkClass || IsBounded(ti) || ti.InstanceOf == nil || ti.InstanceOf.ClassName != "PriorityQueue" ||
		len(ti.Params) != 1 || debugScalarBounds(ti.Params[0]) == nil || len(ti.Fields) != 2 ||
		ti.Fields[0].Name != "items" || ti.Fields[1].Name != "issued" {
		return false
	}
	return true
}

// DebugBoundedQueueElement qualifies the integer elements of a
// BoundedPriorityQueue that the frame form orders by signed comparison.
// The lowerer offers a writer only for a local that has the frame form.
func DebugBoundedQueueElement(ti *TypeInfo) *TypeInfo {
	if !IsBoundedPQ(ti) {
		return nil
	}
	elem := BoundedPQElem(ti)
	if !BoundedPQElemInline(elem) || elem.Kind == TkReal || elem.Kind == TkChar || debugScalarBounds(elem) == nil {
		return nil
	}
	return elem
}

// DebugHeapBoundedCollection qualifies the heap-backed scalar collection
// layouts which a debugger writer can replace at a source stop.
func DebugHeapBoundedCollection(ti *TypeInfo) bool {
	return BoundedAboveFrameStorage(ti) && (DebugBoundedListElement(ti) != nil || DebugBoundedKeyed(AsList(ti)))
}

// DebugBoundedOwned qualifies a bounded List, Set or Map that holds
// counted elements, keys or values. It lives on the heap like its
// counterpart and takes the same checked edits; each edit that can grow it
// checks the edited result against the capacity before publishing it.
func DebugBoundedOwned(ti *TypeInfo) bool {
	view := AsList(ti)
	if view == nil || !IsBounded(view) || IsText(view) || view.BoundedCap <= 0 {
		return false
	}
	switch view.Kind {
	case TkSequence, TkSet:
		return debugScalarBounds(seqElementType(view)) == nil
	case TkCollection:
		k, v := mapKeyValue(view)
		return debugScalarBounds(k) == nil || debugScalarBounds(v) == nil
	}
	return false
}

// DebugSetStringElement qualifies edits with a borrowed String.
func DebugSetStringElement(ti *TypeInfo) *TypeInfo {
	if ti == nil || ti.Kind != TkSet || IsBounded(ti) && !DebugBoundedOwned(ti) {
		return nil
	}
	elem := seqElementType(ti)
	if debugOwnedString(elem) {
		return elem
	}
	return nil
}

// DebugSetRecordElement qualifies ordinary Sets that hold record pointers.
func DebugSetRecordElement(ti *TypeInfo) *TypeInfo {
	if ti == nil || ti.Kind != TkSet || IsBounded(ti) && !DebugBoundedOwned(ti) {
		return nil
	}
	elem := seqElementType(ti)
	if DebugRecordOwner(elem) {
		return elem
	}
	return nil
}

func DebugGroupDerivesComparison(decl *parse.GroupDecl) bool {
	if decl.Derives == nil {
		return true
	}
	for _, item := range decl.Derives.Contracts {
		if name := derivedContractName(item); name != "Equatable" && name != "Comparable" {
			return false
		}
	}
	return true
}

// DebugPointerOption qualifies an optional pointer to an editable store.
func DebugPointerOption(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRef && !ti.RawAddress &&
		(DebugRecordOwner(ti.Elem) || DebugUnionOwner(ti.Elem) || DebugCollectionOwner(ti.Elem) ||
			DebugValueOwner(ti.Elem) && ti.Elem.Kind != TkUnion && ti.Elem.Kind != TkContract)
}

// DebugInlineOption reports whether the Option's presence and payload are
// separate inline fields of a supported scalar layout.
func DebugInlineOption(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRef && !ti.RawAddress && debugScalarBounds(ti.Elem) != nil
}

// DebugListElement identifies the store-backed scalar List layout supported
// by the debugger's checked element operation.
func DebugListElement(ti *TypeInfo) *TypeInfo {
	ti = AsList(ti)
	if ti == nil || IsBounded(ti) {
		return nil
	}
	return debugScalarListElement(ti)
}

// DebugBoundedListElement qualifies scalar elements for checked edits of
// a bounded List in a frame block or on the heap.
func DebugBoundedListElement(ti *TypeInfo) *TypeInfo {
	ti = AsList(ti)
	if ti == nil || ti.BoundedCap <= 0 || IsText(ti) {
		return nil
	}
	return debugScalarListElement(ti)
}

// DebugListOwnedElement qualifies pointer slots with a store descriptor.
func DebugListOwnedElement(ti *TypeInfo) *TypeInfo {
	return debugListOwnedElement(ti, map[*TypeInfo]bool{})
}

func debugListOwnedElement(ti *TypeInfo, visiting map[*TypeInfo]bool) *TypeInfo {
	ti = AsList(ti)
	if ti == nil || ti.Kind != TkSequence || IsBounded(ti) && !DebugBoundedOwned(ti) {
		return nil
	}
	elem := seqElementType(ti)
	if debugOwnedCollectionSlot(elem, visiting) {
		return elem
	}
	return nil
}

func debugOwnedCollectionSlot(ti *TypeInfo, visiting map[*TypeInfo]bool) bool {
	// A nested ordinary collection is one counted store like a String: the
	// collection's descriptor retains the copied entries.
	return debugOwnedString(ti) || debugCollectionOwner(ti, visiting) || ti != nil &&
		(ti.Kind == TkGroup || debugBoxedUnion(ti)) && debugOwnerShape(ti, visiting)
}

func debugScalarListElement(ti *TypeInfo) *TypeInfo {
	if ti.Kind != TkSequence {
		return nil
	}
	elem := ti.Elem
	if elem == nil && len(ti.Params) == 1 {
		elem = ti.Params[0]
	}
	if debugScalarBounds(elem) != nil {
		return elem
	}
	return nil
}

// debugLocalScalarBounds qualifies the scalar locals whose storage no
// collection writer shares: code points and glyph subsets (their holes
// and the surrogates are not members) and integer ranges stored as the
// unsigned 64-bit or the 128-bit word. The debugger writes the whole slot.
func debugLocalScalarBounds(ti *TypeInfo) *DebugScalarBounds {
	switch {
	case ti == nil:
		return nil
	case ti.Kind == TkChar:
		low, high := int64(0), int64(0x10_FFFF)
		if ti.CharSubset {
			low, high = ti.Low, ti.High
		}
		return &DebugScalarBounds{Low: strconv.FormatInt(low, 10), High: strconv.FormatInt(high, 10), Char: true,
			Holes: append([]int64(nil), ti.CharHoles...)}
	case ti.Kind == TkReal && ti.HasRealBounds && ti.FloatDigits > 0:
		// The binding check compares the rounded value with the declared
		// bounds read as binary64 (R-02-FLOAT-INF).
		format := "binary64"
		if ti.FloatDigits <= 6 {
			format = "binary32"
		}
		return &DebugScalarBounds{Low: strconv.FormatFloat(ti.RealLow, 'g', -1, 64),
			High: strconv.FormatFloat(ti.RealHigh, 'g', -1, 64), Real: format}
	case ti.Kind == TkDecimal && ti.ExactLow != nil && ti.ExactHigh != nil:
		return &DebugScalarBounds{Low: ti.ExactLow.RatString(), High: ti.ExactHigh.RatString(), Scale: ti.DecScale, Real: "decimal"}
	case IsWord(ti):
		return &DebugScalarBounds{Low: strconv.FormatUint(ti.WordLow, 10), High: strconv.FormatUint(ti.WordHigh, 10)}
	case IsWide(ti) && ti.WideLow != nil:
		return &DebugScalarBounds{Low: ti.WideLow.String(), High: ti.WideHigh.String()}
	}
	return nil
}

func debugScalarBounds(ti *TypeInfo) *DebugScalarBounds {
	if ti == nil {
		return nil
	}
	switch ti.Kind {
	case TkBoolean:
		return &DebugScalarBounds{Low: "0", High: "1"}
	case TkByte:
		return &DebugScalarBounds{Low: "0", High: "255"}
	case TkRange:
		if !IsRangeValue(ti) && !IsWide(ti) && !IsWord(ti) {
			return &DebugScalarBounds{Low: strconv.FormatInt(ti.Low, 10), High: strconv.FormatInt(ti.High, 10)}
		}
	}
	return nil
}
