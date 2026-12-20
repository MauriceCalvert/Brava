package check

import (
	"encoding/json"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"bravac/diag"
	"bravac/parse"
)

// A watch, breakpoint condition or logpoint is evaluated without running
// code in the stopped program. The debugger computes common forms itself
// from memory reads (debugPlanWith). Every other side-effect-free form is
// computed by the compiler's constant evaluator (§12.9, the evaluator that
// folds package constants with the program's semantics, R-12-CONST-6) over
// the values of the frame bindings the expression names: op "cte" lists
// those bindings, the debugger reads each one as JSON, and
// EvaluateDebugExpression evaluates the expression over them.

// DebugShape tells the debugger how to read a stored value as JSON.
type DebugShape struct {
	Kind   string            `json:"kind"`
	Enum   []string          `json:"enum,omitempty"`
	Bits   int               `json:"bits,omitempty"`
	Scale  int               `json:"scale,omitempty"`
	Bound  string            `json:"bound,omitempty"`
	Elem   *DebugShape       `json:"elem,omitempty"`
	Value  *DebugShape       `json:"value,omitempty"`
	Fields []DebugShapeField `json:"fields,omitempty"`
}

type DebugShapeField struct {
	Name  string      `json:"name"`
	Shape *DebugShape `json:"shape"`
}

// DebugResult is an evaluated expression: its type, its value as JSON
// for the kinds the debugger computes with, and its image as Brava's
// formatter prints it (R-17-FORMAT).
type DebugResult struct {
	Type  string `json:"type"`
	Kind  string `json:"kind"`
	Value any    `json:"value"`
	Image string `json:"image"`
}

// debugReadOnly rejects the forms that a read cannot evaluate: they would
// change the stopped program or act outside it.
func (c *checker) debugReadOnly(expr parse.Expr) error {
	var err error
	parse.Walk(expr, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok || err != nil {
			return
		}
		for _, arg := range call.Args {
			if arg.Mutable {
				err = fmt.Errorf("E_DEBUG_EXPRESSION: a `mutable` argument lends a value of the stopped frame for change; watches, conditions and logpoints only read the program")
				return
			}
		}
		name := renderCallTarget(call.Func)
		if c.callImpureLeaf(call) {
			err = fmt.Errorf("E_DEBUG_EXPRESSION: %s has effects outside the stopped frame (R-00-PURITY-1); watches, conditions and logpoints only read the program", name)
			return
		}
		if vt := c.valueCallType(call); vt != nil && vt.FnImpure {
			err = fmt.Errorf("E_DEBUG_EXPRESSION: the function value %s is impure (R-11-FNTYPE-1); watches, conditions and logpoints only read the program", name)
			return
		}
		if fd := c.siteCallee(call); fd != nil {
			if pure, known := c.cr.PurityOf[fd]; known && !pure || fd.IsSeparate {
				err = fmt.Errorf("E_DEBUG_EXPRESSION: %s is impure (R-00-PURITY-1); watches, conditions and logpoints only read the program", name)
			}
		}
	})
	return err
}

// debugEvaluationPlan lists the frame bindings expr reads, each with the
// shape the debugger reads it in, for the constant evaluator.
func (c *checker) debugEvaluationPlan(expr parse.Expr) (*DebugPlan, error) {
	ti := c.cr.TypeOf[expr]
	if ti == nil || ti.Kind == TkBad {
		ti = c.cr.ExprTypes[expr]
	}
	if ti == nil || ti.Kind == TkBad {
		return nil, errDebugReads
	}
	plan := &DebugPlan{Op: "cte", Type: debugDisplayName(c.cr, expr, ti), Kind: debugKind(ti)}
	if ti.Kind == TkEnum {
		plan.Enum = ti.EnumNames
	}
	seen := map[*Symbol]bool{}
	var err error
	parse.Walk(expr, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok || err != nil {
			return
		}
		sym := c.cr.Refs[id]
		if sym == nil || seen[sym] || sym.File != nil || sym.Kind != SymVariable && sym.Kind != SymParameter ||
			c.scope.Lookup(sym.Name) != sym {
			return
		}
		seen[sym] = true
		shape, reason := debugShape(c.cr, sym.Type, 0)
		if shape == nil {
			err = fmt.Errorf("E_DEBUG_EXPRESSION: %s has type %s, and %s", sym.Name, debugTypeLabel(c.cr, sym.Type), reason)
			return
		}
		plan.Children = append(plan.Children, &DebugPlan{
			Op: "read", Value: sym.Name, Type: debugTypeLabel(c.cr, sym.Type), Kind: debugKind(sym.Type), Shape: shape,
		})
	})
	if err != nil {
		return nil, err
	}
	return plan, nil
}

// debugShape is how the debugger reads a value of type ti, or nil and the
// reason the constant evaluator holds no such value.
func debugShape(cr *CheckResult, ti *TypeInfo, depth int) (*DebugShape, string) {
	if ti == nil || depth > 16 {
		return nil, "its value is not available to the debugger"
	}
	if ti.Kind == TkRef {
		if ti.RawAddress || ti.Elem == nil {
			return nil, "a raw address is not a value the evaluator holds"
		}
		elem, reason := debugShape(cr, ti.Elem, depth+1)
		if elem == nil {
			return nil, reason
		}
		return &DebugShape{Kind: "option", Elem: elem}, ""
	}
	if IsText(ti) {
		return &DebugShape{Kind: "string"}, ""
	}
	if IsRangeValue(ti) {
		elem, reason := debugShape(cr, ti.Elem, depth+1)
		if elem == nil {
			return nil, reason
		}
		return &DebugShape{Kind: "range", Elem: elem, Bound: debugRangeWordKind(ti.Elem)}, ""
	}
	switch ti.Kind {
	case TkBoolean:
		return &DebugShape{Kind: "boolean"}, ""
	case TkChar:
		return &DebugShape{Kind: "char"}, ""
	case TkEnum:
		return &DebugShape{Kind: "enum", Enum: ti.EnumNames}, ""
	case TkReal:
		bits := 64
		if IsSingle(ti) {
			bits = 32
		}
		return &DebugShape{Kind: "real", Bits: bits}, ""
	case TkDecimal:
		return &DebugShape{Kind: "delta", Scale: ti.DecScale}, ""
	case TkByte, TkIntegral, TkCountable, TkRange:
		return &DebugShape{Kind: debugKind(ti)}, ""
	case TkSequence, TkSet:
		elem, reason := debugShape(cr, debugElementType(ti), depth+1)
		if elem == nil {
			return nil, reason
		}
		kind := "list"
		if ti.Kind == TkSet {
			kind = "set"
		}
		return &DebugShape{Kind: kind, Elem: elem}, ""
	case TkCollection:
		key, value := mapKeyValue(ti)
		keyShape, reason := debugShape(cr, key, depth+1)
		if keyShape == nil {
			return nil, reason
		}
		valueShape, reason := debugShape(cr, value, depth+1)
		if valueShape == nil {
			return nil, reason
		}
		return &DebugShape{Kind: "map", Elem: keyShape, Value: valueShape}, ""
	case TkGroup:
		shape := &DebugShape{Kind: "group"}
		for _, field := range ti.Fields {
			fs, reason := debugShape(cr, field.Type, depth+1)
			if fs == nil {
				return nil, reason
			}
			shape.Fields = append(shape.Fields, DebugShapeField{Name: field.Name, Shape: fs})
		}
		return shape, ""
	case TkUnion:
		return nil, "the constant evaluator holds no union values; read a variant's fields inside its `when` arm"
	case TkClass:
		return nil, "a class object is an identity the constant evaluator does not copy; read its fields"
	}
	return nil, "the constant evaluator holds no values of that type"
}

// EvaluateDebugExpression evaluates expr at the stop over the JSON values
// the debugger read for its frame bindings.
func EvaluateDebugExpression(file *parse.File, offset int, expr parse.Expr, values map[string]json.RawMessage, cr *CheckResult) (*DebugResult, error) {
	c, err := debugCheckerAt(file, offset, cr)
	if err != nil {
		return nil, err
	}
	r := &resolver{cr: cr, scope: c.scope, file: c.file, currentFile: file}
	r.resolveExpr(expr)
	if diag.HasErrors(r.diags) {
		return nil, fmt.Errorf("%s", diag.Report(r.diags, nil))
	}
	debugRecordType(cr, expr, c.checkExpr(expr))
	c.ruleExpr(expr)
	if diag.HasErrors(c.diags) {
		return nil, fmt.Errorf("%s", diag.Report(c.diags, nil))
	}
	if err := c.debugReadOnly(expr); err != nil {
		return nil, err
	}
	plan, err := c.debugEvaluationPlan(expr)
	if err != nil {
		return nil, err
	}
	limit := defaultCTEStepLimit
	if cr.CTEStepLimit > 0 {
		limit = cr.CTEStepLimit
	}
	env := newCTEEnvWithLimit(cr, limit)
	env.state.allocLimit = defaultCTEAllocationLimit
	env.state.debugger = true
	for _, binding := range plan.Children {
		raw, ok := values[binding.Value]
		if !ok {
			return nil, fmt.Errorf("E_DEBUG_EXPRESSION: the debugger read no value for %s", binding.Value)
		}
		sym := c.scope.Lookup(binding.Value)
		v, err := debugDecode(cr, sym.Type, raw, 0)
		if err != nil {
			return nil, fmt.Errorf("E_DEBUG_EXPRESSION: the value read for %s: %v", binding.Value, err)
		}
		env.bind(binding.Value, v)
	}
	ti := cr.TypeOf[expr]
	if ti == nil || ti.Kind == TkBad {
		ti = cr.ExprTypes[expr]
	}
	env.hintCall(expr, ti)
	v, cerr := cteInterpret(env, expr)
	if cerr != nil {
		switch cerr.kind {
		case ctePanic:
			// The panic the program raises for the same operation.
			text := cerr.panicType
			if cerr.msg != "" {
				text += ": " + cerr.msg
			}
			return nil, fmt.Errorf("%s", text)
		case cteDivByZero:
			return nil, fmt.Errorf("DivisionByZero: %s", strings.TrimPrefix(cerr.msg, "cte: "))
		case cteStepLimit:
			return nil, fmt.Errorf("E_DEBUG_EXPRESSION: the evaluation exceeded %d steps (R-12-CONST-5)", limit)
		case cteAllocLimit:
			return nil, fmt.Errorf("E_DEBUG_EXPRESSION: the evaluation exceeded its allocation budget (R-12-CONST-10)")
		}
		return nil, fmt.Errorf("E_DEBUG_EXPRESSION: the constant evaluator does not compute this expression: %s",
			strings.TrimPrefix(cerr.msg, "cte: "))
	}
	image, ok := debugImage(cr, v, ti, 0)
	if !ok {
		return nil, fmt.Errorf("E_DEBUG_EXPRESSION: the debugger cannot show a value of type %s", plan.Type)
	}
	result := &DebugResult{Type: plan.Type, Kind: plan.Kind, Image: image}

	switch v.kind {
	case cvBool:
		result.Value = v.b
	case cvString:
		result.Value = v.s
	case cvInt:
		result.Value = v.bigVal().String()
	case cvEnum:
		result.Value = strconv.FormatInt(v.i, 10)
	case cvChar:
		result.Value = strconv.Itoa(int(v.c))
	case cvReal:
		result.Value = strconv.FormatFloat(v.f, 'g', -1, 64)
	}
	return result, nil
}

// debugDecode is the JSON the debugger read as a value of type ti.
func debugDecode(cr *CheckResult, ti *TypeInfo, raw json.RawMessage, depth int) (cteValue, error) {
	if ti == nil || depth > 16 {
		return cteValue{}, fmt.Errorf("no type")
	}
	text := func() (string, error) {
		var s string
		err := json.Unmarshal(raw, &s)
		return s, err
	}
	integer := func() (*big.Int, error) {
		s, err := text()
		if err != nil {
			return nil, err
		}
		n, ok := new(big.Int).SetString(s, 10)
		if !ok {
			return nil, fmt.Errorf("%q is not an integer", s)
		}
		return n, nil
	}
	if ti.Kind == TkRef {
		if string(raw) == "null" {
			return cteValue{kind: cvNone}, nil
		}
		return debugDecode(cr, ti.Elem, raw, depth+1)
	}
	if IsText(ti) {
		s, err := text()
		return cteString(s), err
	}
	if IsRangeValue(ti) {
		var bounds []string
		if err := json.Unmarshal(raw, &bounds); err != nil || len(bounds) != 2 {
			return cteValue{}, fmt.Errorf("a range needs two bounds")
		}
		lo, err := strconv.ParseInt(bounds[0], 10, 64)
		if err != nil {
			return cteValue{}, err
		}
		hi, err := strconv.ParseInt(bounds[1], 10, 64)
		return cteRange(lo, hi), err
	}
	switch ti.Kind {
	case TkBoolean:
		var b bool
		err := json.Unmarshal(raw, &b)
		return cteBool(b), err
	case TkChar:
		n, err := integer()
		if err != nil {
			return cteValue{}, err
		}
		return cteChar(rune(n.Int64())), nil
	case TkEnum:
		n, err := integer()
		if err != nil {
			return cteValue{}, err
		}
		i := n.Int64()
		if i < 0 || int(i) >= len(ti.EnumNames) {
			return cteValue{}, fmt.Errorf("ordinal %d outside %s", i, debugTypeLabel(cr, ti))
		}
		return cteEnum(debugTypeName(cr, ti), ti.EnumNames[i], i), nil
	case TkReal:
		s, err := text()
		if err != nil {
			return cteValue{}, err
		}
		f, err := strconv.ParseFloat(s, 64)
		return cteReal(f), err
	case TkDecimal:
		n, err := integer()
		if err != nil {
			return cteValue{}, err
		}
		return cteDec(n, ti.DecScale), nil
	case TkByte, TkIntegral, TkCountable, TkRange:
		n, err := integer()
		if err != nil {
			return cteValue{}, err
		}
		return cteBigInt(n), nil
	case TkSequence, TkSet:
		var items []json.RawMessage
		if err := json.Unmarshal(raw, &items); err != nil {
			return cteValue{}, err
		}
		elem := debugElementType(ti)
		values := make([]cteValue, len(items))
		for i, item := range items {
			v, err := debugDecode(cr, elem, item, depth+1)
			if err != nil {
				return cteValue{}, err
			}
			values[i] = v
		}
		if ti.Kind == TkSet {
			sort.SliceStable(values, func(i, j int) bool {
				c, _ := cteKeyCmp(values[i], values[j])
				return c < 0
			})
			return cteValue{kind: cvSet, items: values}, nil
		}
		return cteList(values), nil
	case TkCollection:
		var pairs [][2]json.RawMessage
		if err := json.Unmarshal(raw, &pairs); err != nil {
			return cteValue{}, err
		}
		keyType, valueType := mapKeyValue(ti)
		m := cteValue{kind: cvMap}
		for _, pair := range pairs {
			k, err := debugDecode(cr, keyType, pair[0], depth+1)
			if err != nil {
				return cteValue{}, err
			}
			v, err := debugDecode(cr, valueType, pair[1], depth+1)
			if err != nil {
				return cteValue{}, err
			}
			m.items, m.vals = append(m.items, k), append(m.vals, v)
		}
		order := make([]int, len(m.items))
		for i := range order {
			order[i] = i
		}
		sort.SliceStable(order, func(i, j int) bool {
			c, _ := cteKeyCmp(m.items[order[i]], m.items[order[j]])
			return c < 0
		})
		sorted := cteValue{kind: cvMap}
		for _, i := range order {
			sorted.items, sorted.vals = append(sorted.items, m.items[i]), append(sorted.vals, m.vals[i])
		}
		return sorted, nil
	case TkGroup:
		var fields map[string]json.RawMessage
		if err := json.Unmarshal(raw, &fields); err != nil {
			return cteValue{}, err
		}
		values := make(map[string]cteValue, len(ti.Fields))
		for _, field := range ti.Fields {
			item, ok := fields[field.Name]
			if !ok {
				return cteValue{}, fmt.Errorf("field %s was not read", field.Name)
			}
			v, err := debugDecode(cr, field.Type, item, depth+1)
			if err != nil {
				return cteValue{}, err
			}
			values[field.Name] = v
		}
		return cteGroup(debugTypeName(cr, ti), values), nil
	}
	return cteValue{}, fmt.Errorf("the evaluator holds no values of type %s", debugTypeLabel(cr, ti))
}

// debugDisplayName names the type of the watch: `@T` for `T'try(x)`,
// whose result type is the anonymous Option of T's range.
func debugDisplayName(cr *CheckResult, expr parse.Expr, ti *TypeInfo) string {
	if call, ok := expr.(*parse.CallExpr); ok && ti.Kind == TkRef {
		if a, ok := call.Func.(*parse.AttrExpr); ok && a.Attr.Name == "try" {
			if id, ok := a.X.(*parse.IdentExpr); ok {
				return "@" + id.Name.Name
			}
		}
	}
	return debugTypeLabel(cr, ti)
}

// debugRecordType keeps the checked type of the whole watch expression
// where the checker records none (a method-form call of a universe
// operation).
func debugRecordType(cr *CheckResult, expr parse.Expr, ti *TypeInfo) {
	if old := cr.TypeOf[expr]; (old == nil || old.Kind == TkBad) && ti != nil && ti.Kind != TkBad {
		if cr.ExprTypes == nil {
			cr.ExprTypes = map[parse.Expr]*TypeInfo{}
		}
		cr.ExprTypes[expr] = ti
	}
}

// debugElementType is the element type of a List or Set.
func debugElementType(ti *TypeInfo) *TypeInfo {
	if ti.Kind == TkSet {
		return seqElementType(ti)
	}
	return seqElementType(AsList(ti))
}

// debugTypeName is the source name the constant evaluator gives values of
// a declared type.
func debugTypeName(cr *CheckResult, ti *TypeInfo) string {
	switch decl := cr.DeclForType(ti).(type) {
	case *parse.TypeDecl:
		return decl.Name.Name
	case *parse.GroupDecl:
		return decl.Name.Name
	}
	return debugTypeLabel(cr, ti)
}

// debugImage is v as Brava's formatter prints it (R-17-FORMAT-2..5): a
// String in quotes, a collection or group in its constructor's form.
func debugImage(cr *CheckResult, v cteValue, ti *TypeInfo, depth int) (string, bool) {
	if depth > 16 {
		return "", false
	}
	if ti != nil && ti.Kind == TkRef {
		if v.kind == cvNone {
			return "NONE", true
		}
		ti = ti.Elem
	}
	switch v.kind {
	case cvNone:
		return "NONE", true
	case cvString:
		quoted, _ := json.Marshal(v.s)
		return string(quoted), true
	case cvChar:
		quoted, _ := json.Marshal(string(v.c))
		return string(quoted), true
	case cvEnum:
		return v.s, true
	case cvInt:
		return v.bigVal().String(), true
	case cvRange:
		lo, hi := strconv.FormatInt(v.lo, 10), strconv.FormatInt(v.hi, 10)
		if ti != nil && IsRangeValue(ti) && ti.Elem != nil && ti.Elem.Kind == TkEnum {
			names := ti.Elem.EnumNames
			if v.lo >= 0 && int(v.lo) < len(names) && v.hi >= 0 && int(v.hi) < len(names) {
				lo, hi = names[v.lo], names[v.hi]
			}
		}
		return lo + ".." + hi, true
	case cvList, cvSet:
		var elem *TypeInfo
		name := "List"
		if ti != nil {
			elem = debugElementType(ti)
		}
		if v.kind == cvSet {
			name = "Set"
		}
		parts := make([]string, len(v.items))
		for i, item := range v.items {
			text, ok := debugImage(cr, item, elem, depth+1)
			if !ok {
				return "", false
			}
			parts[i] = text
		}
		return name + "(" + strings.Join(parts, ", ") + ")", true
	case cvMap:
		var keyType, valueType *TypeInfo
		if ti != nil && ti.Kind == TkCollection {
			keyType, valueType = mapKeyValue(ti)
		}
		parts := make([]string, len(v.items))
		for i := range v.items {
			key, ok := debugImage(cr, v.items[i], keyType, depth+1)
			value, ok2 := debugImage(cr, v.vals[i], valueType, depth+1)
			if !ok || !ok2 {
				return "", false
			}
			parts[i] = key + " = " + value
		}
		return "Map(" + strings.Join(parts, ", ") + ")", true
	case cvGroup:
		var order []string
		types := map[string]*TypeInfo{}
		if ti != nil {
			for _, field := range ti.Fields {
				order = append(order, field.Name)
				types[field.Name] = field.Type
			}
		}
		if len(order) != len(v.fields) {
			order = order[:0]
			for name := range v.fields {
				order = append(order, name)
			}
			sort.Strings(order)
		}
		parts := make([]string, 0, len(order))
		for _, name := range order {
			text, ok := debugImage(cr, v.fields[name], types[name], depth+1)
			if !ok {
				return "", false
			}
			parts = append(parts, name+" = "+text)
		}
		return v.typeName + "(" + strings.Join(parts, ", ") + ")", true
	case cvTuple:
		parts := make([]string, len(v.items))
		for i, item := range v.items {
			text, ok := debugImage(cr, item, nil, depth+1)
			if !ok {
				return "", false
			}
			parts[i] = text
		}
		return strings.Join(parts, ", "), true
	}
	if text, ok := cteShow(v, ti); ok {
		return text, true
	}
	switch v.kind {
	case cvBool:
		if v.b {
			return "TRUE", true
		}
		return "FALSE", true
	case cvReal:
		return cteShowReal(v.f, IsSingle(ti)), true
	case cvDec:
		return cteShowDecimal(v), true
	}
	return "", false
}

// debugTypeLabel names a type for the debugger as its declaration writes
// it: a declared type by its name, any other by its constructor form.
// A binding or constant that shares an anonymous type never names it
// (SymbolForType falls back to such a symbol).
func debugTypeLabel(cr *CheckResult, ti *TypeInfo) string {
	return debugTypeLabelAt(cr, ti, 0)
}

func debugTypeLabelAt(cr *CheckResult, ti *TypeInfo, depth int) string {
	if ti == nil || cr == nil || depth > 16 {
		return DisplayName(cr, ti)
	}
	if name, ok := BuiltinTypeName(ti); ok {
		return name
	}
	if IsText(ti) || ti.Courier {
		return DisplayName(cr, ti)
	}
	if sym := cr.SymbolForType(ti); sym != nil && sym.Name != "" && isDeclaringKind(sym.Kind) {
		return sym.Name
	}
	label := func(t *TypeInfo) string { return debugTypeLabelAt(cr, t, depth+1) }
	if ti.Kind == TkRef && ti.Elem != nil {
		return "@" + label(ti.Elem)
	}
	if IsRangeValue(ti) {
		return "Range(" + label(ti.Elem) + ")"
	}
	view := AsList(ti)
	if view == nil {
		return DisplayName(cr, ti)
	}
	bounded, capacity := "", ""
	if view.BoundedCap > 0 {
		bounded, capacity = "Bounded", ", "+strconv.FormatInt(view.BoundedCap, 10)
	}
	switch view.Kind {
	case TkSequence:
		return bounded + "List(" + label(seqElementType(view)) + capacity + ")"
	case TkSet:
		return bounded + "Set(" + label(seqElementType(view)) + capacity + ")"
	case TkCollection:
		k, v := mapKeyValue(view)
		return bounded + "Map(" + label(k) + ", " + label(v) + capacity + ")"
	}
	return DisplayName(cr, ti)
}
