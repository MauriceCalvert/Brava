package check

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// DebugPlan contains reads and operations the debugger can evaluate without
// executing code in the stopped process.
type DebugPlan struct {
	Op        string          `json:"op"`
	Type      string          `json:"type"`
	Kind      string          `json:"kind"`
	Value     string          `json:"value,omitempty"`
	Enum      []string        `json:"enum,omitempty"`
	Scale     int             `json:"scale,omitempty"`
	Children  []*DebugPlan    `json:"children,omitempty"`
	KeyFields []DebugKeyField `json:"keyFields,omitempty"`
	// Shape describes how the debugger reads a stored value for the
	// constant evaluator (op "cte", debug_eval.go).
	Shape *DebugShape `json:"shape,omitempty"`
}

type DebugKeyField struct {
	Name   string          `json:"name"`
	Kind   string          `json:"kind"`
	Fields []DebugKeyField `json:"fields,omitempty"`
}

// CheckDebugExpression uses the resolved program scope and the same expression
// rules used for source. The caller has just checked this compilation unit.
func CheckDebugExpression(file *parse.File, offset int, expr parse.Expr, cr *CheckResult) (*DebugPlan, error) {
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
	plan, err := debugPlanWith(expr, cr, c.debugQueueWatch)
	if err == nil || err != errDebugReads {
		return plan, err
	}
	// Every other side-effect-free form is computed by the constant
	// evaluator over the values read from the frame.
	return c.debugEvaluationPlan(expr)
}

// errDebugReads marks a form the debugger's own evaluator does not
// compute from memory reads; the constant evaluator computes it.
var errDebugReads = fmt.Errorf("E_DEBUG_EXPRESSION: this expression cannot be evaluated from debugger reads")

func debugCheckerAt(file *parse.File, offset int, cr *CheckResult) (*checker, error) {
	var scope *Scope
	var fn *parse.FunctionDecl
	scopeWidth, functionWidth := int(^uint(0)>>1), int(^uint(0)>>1)
	parse.Walk(file, func(n parse.Node) {
		span := parse.NodeSpan(n)
		if offset < span.Start || offset >= span.End {
			return
		}
		width := span.End - span.Start
		switch n := n.(type) {
		case *parse.FunctionDecl:
			if width < functionWidth && n.Body != nil {
				fn, functionWidth = n, width
			}
			if s := cr.Scopes[n]; s != nil && width < scopeWidth {
				scope, scopeWidth = s, width
			}
		case *parse.Block:
			if s := cr.Scopes[n]; s != nil && width < scopeWidth {
				scope, scopeWidth = s, width
			}
		}
	})
	if scope == nil || fn == nil {
		return nil, fmt.Errorf("E_DEBUG_EXPRESSION: stop location is outside a Brava function")
	}
	scope = debugScopeAt(scope, offset)
	c := &checker{cr: cr, scope: scope, file: &parse.File{Name: "<debug input>"}, currentFn: fn, isStdlib: cr.StandardLibrary}
	c.debugVariantFacts(fn, offset)
	return c, nil
}

// A case arm gives the debugger the same variant facts for a binding that
// cannot have been rebound by an assignment or a mutable loan in the frame.
func (c *checker) debugVariantFacts(fn *parse.FunctionDecl, offset int) {
	loaned := map[*Symbol]bool{}
	var cases []*parse.CaseStmt
	parse.Walk(fn.Body, func(node parse.Node) {
		switch node := node.(type) {
		case *parse.CallExpr:
			for _, arg := range node.Args {
				if id, ok := arg.Value.(*parse.IdentExpr); ok && arg.Mutable {
					loaned[c.cr.Refs[id]] = true
				}
			}
		case *parse.CaseStmt:
			span := parse.NodeSpan(node)
			if span.Start <= offset && offset < span.End {
				cases = append(cases, node)
			}
		}
	})
	for _, stmt := range cases {
		sym := c.subjectSymbol(stmt.Subject)
		if sym == nil || sym.File != nil || sym.Mutable || loaned[sym] || c.cr.ReassignedLocals[sym.Decl] {
			continue
		}
		panicBinding := false
		switch handler := sym.Decl.(type) {
		case *parse.TryStmt:
			panicBinding = handler.PanicVar.Name == sym.Name
		case *parse.WithStmt:
			panicBinding = handler.PanicVar.Name == sym.Name
		}
		if ti := c.cr.TypeOf[stmt.Subject]; !panicBinding && (ti == nil || ti.Kind != TkUnion && !debugResultOwner(ti)) {
			continue
		}
		for _, arm := range stmt.Whens {
			if arm.Body == nil {
				continue
			}
			span := parse.NodeSpan(arm.Body)
			if span.Start <= offset && offset < span.End {
				if panicBinding {
					if c.narrowSubjectForWhen(sym, arm.Pattern) {
						ti, _ := c.narrowedTypeOf(sym)
						c.popNarrowLayer()
						if c.caseNarrow == nil {
							c.caseNarrow = map[*Symbol]*TypeInfo{}
						}
						c.caseNarrow[sym] = ti
					}
				} else {
					c.pushVariantArm(sym, arm.Pattern)
				}
				break
			}
		}
	}
}

func debugScopeAt(s *Scope, offset int) *Scope {
	if s == nil || s.Kind != ScopeBlock && s.Kind != ScopeFunction {
		return s
	}
	result := *s
	result.Parent = debugScopeAt(s.Parent, offset)
	result.Symbols = make(map[string][]*Symbol, len(s.Symbols))
	for name, decls := range s.Symbols {
		for _, sym := range decls {
			switch sym.Decl.(type) {
			case *parse.TypedVarDecl, *parse.MutableVarDecl, *parse.ConstDecl, *parse.DestructureStmt:
				if parse.NodeSpan(sym.Decl).End > offset {
					continue
				}
			}
			result.Symbols[name] = append(result.Symbols[name], sym)
		}
	}
	return &result
}

func debugKind(ti *TypeInfo) string {
	if IsText(ti) {
		return "string"
	}
	switch ti.Kind {
	case TkBoolean:
		return "boolean"
	case TkReal:
		return "real"
	case TkDecimal:
		return "delta"
	case TkIntegral, TkCountable:
		if IsWord(ti) || IsWideUnsigned(ti) {
			return "unsigned"
		}
		return "signed"
	case TkByte, TkChar, TkEnum:
		return "unsigned"
	case TkRange:
		if IsRangeValue(ti) {
			break
		}
		if ti.Low >= 0 || IsWord(ti) || IsWideUnsigned(ti) {
			return "unsigned"
		}
		return "signed"
	}
	return "value"
}

func debugPlan(expr parse.Expr, cr *CheckResult) (*DebugPlan, error) {
	return debugPlanWith(expr, cr, nil)
}

func debugPlanWith(expr parse.Expr, cr *CheckResult, rewrite func(parse.Expr) (*DebugPlan, error)) (*DebugPlan, error) {
	if rewrite != nil {
		if plan, err := rewrite(expr); plan != nil || err != nil {
			return plan, err
		}
	}
	unsupported := func() (*DebugPlan, error) {
		return nil, errDebugReads
	}
	ti := cr.TypeOf[expr]
	if ti == nil || ti.Kind == TkBad {
		ti = cr.ExprTypes[expr]
	}
	var operation string
	var source parse.Expr
	if call, ok := expr.(*parse.CallExpr); ok {
		operation, source = debugCollectionCall(call, cr)
		if source != nil && (ti == nil || ti.Kind == TkBad || ti.Kind == TkTypeParam) {
			switch operation {
			case "count":
				ti = typeIntegral
			case "is_empty":
				ti = typeBoolean
			case "first", "last":
				if base := AsList(cr.TypeOf[source]); base != nil && base.Kind == TkSequence {
					ti = seqElementType(base)
				}
			}
		}
	}
	if ti == nil || ti.Kind == TkBad {
		return unsupported()
	}
	p := &DebugPlan{Type: debugTypeLabel(cr, ti), Kind: debugKind(ti)}
	if ti.Kind == TkEnum {
		p.Enum = ti.EnumNames
	}
	if ti.Kind == TkDecimal {
		p.Scale = ti.DecScale
	}
	var children []parse.Expr
	switch n := expr.(type) {
	case *parse.IdentExpr:
		sym := cr.Refs[n]
		if sym == nil {
			return unsupported()
		}
		switch sym.Kind {
		case SymVariable, SymParameter:
			if sym.File != nil {
				return unsupported()
			}
			p.Op, p.Value = "read", n.Name.Name
			if sym.Type != nil && sym.Type.Kind == TkRef && ti.Kind != TkRef && debugScalarBounds(sym.Type.Elem) != nil {
				p.Op = "option-value"
			}
		case SymConstant:
			if ti.Kind == TkEnum {
				if literal := staticEnumLiteral(sym, ti); literal != nil {
					p.Op, p.Value = "integer", fmt.Sprint(literal.Word)
					break
				}
			}
			if sym.Decl == nil && sym.Type == typeBoolean && (sym.Name == "TRUE" || sym.Name == "FALSE") {
				p.Op, p.Value = "integer", "0"
				if sym.Name == "TRUE" {
					p.Value = "1"
				}
				return p, nil
			}
			decl, ok := sym.Decl.(*parse.ConstDecl)
			if !ok || p.Kind == "value" {
				return unsupported()
			}
			static := StaticConstOf(cr, decl)
			if static == nil || static.IsReal || static.IsWide {
				return unsupported()
			}
			if p.Kind == "string" {
				text, exact := static.Text, static.IsText
				if !exact && static.Lit != nil {
					text, exact = staticLitText(static.Lit)
				}
				if !exact {
					return unsupported()
				}
				p.Op, p.Value = "text", text
				return p, nil
			}
			p.Op = "integer"
			switch {
			case static.Big != nil:
				p.Value = static.Big.String()
			case p.Kind == "unsigned":
				p.Value = fmt.Sprint(uint64(static.Word))
			default:
				p.Value = fmt.Sprint(static.Word)
			}
		default:
			return unsupported()
		}
	case *parse.IntLiteral:
		text := strings.ReplaceAll(n.Text, "_", "")
		base := 10
		if strings.HasPrefix(text, "0x") || strings.HasPrefix(text, "0b") || strings.HasPrefix(text, "0o") {
			base = 0
		}
		value, ok := new(big.Int).SetString(text, base)
		if !ok {
			return unsupported()
		}
		p.Op, p.Value = "integer", value.String()
	case *parse.RealLiteral:
		// The exact decimal text; the debugger rounds it once to the
		// destination's format, as a binding does (R-02-NAMEDNUM-5).
		p.Op, p.Value, p.Kind = "real", strings.ReplaceAll(n.Text, "_", ""), "real"
	case *parse.BoolLit:
		p.Op, p.Value = "integer", "0"
		if n.Val {
			p.Value = "1"
		}
	case *parse.StringLiteral:
		if !n.IsFmt && !IsText(ti) {
			// A one-glyph literal typed as a member (R-02-GLYPH-4): a code
			// point, or the ordinal of a glyph enumeration's member.
			code := GlyphLiteralCode(n)
			if code < 0 {
				return unsupported()
			}
			p.Op, p.Value = "integer", fmt.Sprint(code)
			if ti.Kind == TkEnum {
				p.Value = ""
				for ordinal, glyph := range ti.EnumGlyphs {
					if glyph == string(rune(code)) {
						p.Value = fmt.Sprint(ordinal)
					}
				}
				if p.Value == "" {
					return unsupported()
				}
			}
			break
		}
		if !n.IsFmt {
			value, ok := staticLitText(n)
			if !ok {
				return unsupported()
			}
			p.Op, p.Value = "text", value
			break
		}
		p.Op = "format"
		for _, part := range n.Parts {
			if !part.IsExpr {
				p.Children = append(p.Children, &DebugPlan{Op: "text", Kind: "string", Type: "String", Value: part.Text})
				continue
			}
			arg, err := debugPlan(part.Expr, cr)
			if err != nil {
				return nil, err
			}
			switch cr.TypeOf[part.Expr].Kind {
			case TkBoolean, TkByte, TkIntegral, TkCountable:
			case TkRange:
				if IsRangeValue(cr.TypeOf[part.Expr]) {
					return unsupported()
				}
			default:
				if arg.Kind != "string" {
					return unsupported()
				}
			}
			p.Children = append(p.Children, arg)
		}
	case *parse.MemberExpr:
		if ti.Kind == TkEnum {
			if id, ok := n.Object.(*parse.IdentExpr); ok {
				if sym := cr.Refs[id]; sym != nil && sym.Kind == SymType && sym.Type == ti {
					for ordinal, name := range ti.EnumNames {
						if name == n.Member.Name {
							p.Op, p.Value = "integer", fmt.Sprint(ordinal)
							return p, nil
						}
					}
				}
			}
		}
		p.Op, p.Value = "field", n.Member.Name
		children = []parse.Expr{n.Object}
	case *parse.ExistenceExpr:
		if base := cr.TypeOf[n.X]; base == nil || base.Kind != TkRef {
			return unsupported()
		}
		p.Op = "present"
		children = []parse.Expr{n.X}
	case *parse.AttrExpr:
		base := cr.TypeOf[n.X]
		if !IsRangeValue(base) || !debugIntegerRange(base.Elem) ||
			(n.Attr.Name != "first" && n.Attr.Name != "last") {
			return unsupported()
		}
		p.Op, p.Value = "range-"+n.Attr.Name, debugRangeWordKind(base.Elem)
		children = []parse.Expr{n.X}
	case *parse.IndexExpr:
		base := cr.TypeOf[n.Array]
		if base == nil || n.Via != "" {
			return unsupported()
		}
		switch {
		case base.Kind == TkCollection:
			key, _ := mapKeyValue(base)
			index := cr.TypeOf[n.Index]
			if key == nil || index == nil || IsWide(key) || IsText(key) != IsText(index) {
				return unsupported()
			}
			if key.Kind == TkGroup && SameStaticType(key, index) {
				p.KeyFields = debugComparableFields(cr, key)
			}
			if len(p.KeyFields) == 0 && (debugKind(key) == "value" || debugKind(index) == "value") {
				return unsupported()
			}
			if _, slice := n.Index.(*parse.RangeExpr); slice {
				return unsupported()
			}
			p.Op, p.Value = "map-subscript", debugKind(key)
		case DebugListOwnedElement(base) != nil && (p.Kind == "string" || p.Kind == "value"):
			p.Op = "subscript"
		case (base.Kind == TkSequence || IsText(base)) && debugWordKind(p.Kind) && !IsWide(ti):
			p.Op = "subscript"
		default:
			return unsupported()
		}
		children = []parse.Expr{n.Array, n.Index}
	case *parse.CallExpr:
		if source == nil {
			return unsupported()
		}
		base := AsList(cr.TypeOf[source])
		if base == nil {
			return unsupported()
		}
		switch operation {
		case "count", "is_empty":
			switch base.Kind {
			case TkCollection:
				p.Op = operation + "-map"
			case TkSequence, TkSet:
				p.Op = operation
			default:
				return unsupported()
			}
		case "first", "last":
			if base.Kind != TkSequence || IsWide(ti) || IsBounded(base) && DebugBoundedListElement(base) == nil ||
				!debugWordKind(p.Kind) && DebugListOwnedElement(base) == nil {
				return unsupported()
			}
			p.Op = "list-" + operation
		default:
			return unsupported()
		}
		children = []parse.Expr{source}
	case *parse.UnaryExpr:
		switch n.Op {
		case scan.PLUS:
			p.Op = "positive"
		case scan.MINUS:
			p.Op = "negate"
		case scan.KW_NOT:
			p.Op = "not"
		default:
			return unsupported()
		}
		children = []parse.Expr{n.X}
	case *parse.BinaryExpr:
		children = []parse.Expr{n.Left, n.Right}
		switch n.Op {
		case scan.PLUS, scan.MINUS, scan.STAR, scan.EQEQ, scan.SLASHEQ,
			scan.LT, scan.LTEQ, scan.GT, scan.GTEQ, scan.KW_AND, scan.KW_OR, scan.KW_XOR:
			p.Op = n.Op.String()
		case scan.KW_IN:
			rng, ok := n.Right.(*parse.RangeExpr)
			if ok {
				p.Op = "in-range"
				children = []parse.Expr{n.Left, rng.Low, rng.High}
			} else {
				base := cr.TypeOf[n.Right]
				if !IsRangeValue(base) || !debugIntegerRange(base.Elem) {
					return unsupported()
				}
				p.Op, p.Value = "in-stored-range", debugRangeWordKind(base.Elem)
			}
		default:
			return unsupported()
		}
	default:
		return unsupported()
	}
	for _, child := range children {
		arg, err := debugPlanWith(child, cr, rewrite)
		if err != nil {
			return nil, err
		}
		p.Children = append(p.Children, arg)
		switch p.Op {
		case "field", "subscript", "map-subscript", "count", "count-map", "is_empty", "is_empty-map", "list-first", "list-last",
			"present", "range-first", "range-last", "in-stored-range":
		case "in-range":
			if arg.Kind != "signed" && arg.Kind != "unsigned" {
				return unsupported()
			}
		case "negate", "positive":
			// A signed real literal keeps its exact decimal value.
			if arg.Op == "real" {
				p.Kind = "real"
				break
			}
			if arg.Kind != "signed" && arg.Kind != "unsigned" && arg.Kind != "boolean" {
				return unsupported()
			}
		default:
			if arg.Kind != "signed" && arg.Kind != "unsigned" && arg.Kind != "boolean" {
				return unsupported()
			}
		}
	}
	return p, nil
}

// debugWordKind: a value the debugger reads as one integer word.
func debugWordKind(kind string) bool {
	return kind == "signed" || kind == "unsigned" || kind == "boolean"
}

// debugCollectionCall recognizes collection operations that need only a memory read.
func debugCollectionCall(call *parse.CallExpr, cr *CheckResult) (string, parse.Expr) {
	if cr.ForeignMethods[call] != nil {
		return "", nil
	}
	for _, overload := range []*Symbol{cr.Overload[call], cr.MethodOverload[call], cr.CoreMethodOverload[call]} {
		if overload != nil && overload.Decl != nil && !InCorePackage(overload, "Collections", "Query") {
			return "", nil
		}
	}
	switch callee := call.Func.(type) {
	case *parse.IdentExpr:
		if sym := cr.Refs[callee]; sym != nil && (sym.Decl == nil || InCorePackage(sym, "Collections", "Query")) &&
			len(call.Args) == 1 && call.Args[0].Name.Name == "" {
			return callee.Name.Name, call.Args[0].Value
		}
	case *parse.MemberExpr:
		if len(call.Args) == 0 {
			return callee.Member.Name, callee.Object
		}
	}
	return "", nil
}

func (c *checker) debugQueueWatch(expr parse.Expr) (*DebugPlan, error) {
	call, ok := expr.(*parse.CallExpr)
	if !ok {
		return nil, nil
	}
	operation, source := debugCollectionCall(call, c.cr)
	queue := c.cr.TypeOf[source]
	if !c.isPriorityQueueType(queue) || !IsBoundedPQ(queue) && !InCorePackage(c.scope.Lookup("PriorityQueue"), "Collections") {
		return nil, nil
	}
	var result *TypeInfo
	switch operation {
	case "count":
		result = typeIntegral
	case "is_empty":
		result = typeBoolean
	case "peek":
		if len(queue.Params) != 1 || debugScalarBounds(queue.Params[0]) == nil {
			return nil, nil
		}
		result = queue.Params[0]
	default:
		return nil, nil
	}
	child, err := debugPlanWith(source, c.cr, c.debugQueueWatch)
	if err != nil {
		return nil, err
	}
	return &DebugPlan{Op: "queue-" + operation, Type: debugTypeLabel(c.cr, result), Kind: debugKind(result), Children: []*DebugPlan{child}}, nil
}

func debugComparableFields(cr *CheckResult, ti *TypeInfo) []DebugKeyField {
	decl := groupDeclForType(cr, ti)
	if decl == nil || decl.Derives == nil {
		return nil
	}
	for _, derived := range decl.Derives.Contracts {
		if derivedContractName(derived) != "Comparable" {
			continue
		}
		order := derived.Fields
		if len(order) == 0 {
			for _, field := range ti.Fields {
				order = append(order, parse.Ident{Name: field.Name})
			}
		}
		fields := make([]DebugKeyField, 0, len(order))
		for _, name := range order {
			for _, field := range ti.Fields {
				if name.Name != field.Name || field.Type == nil || IsWide(field.Type) {
					continue
				}
				read := DebugKeyField{Name: field.Name, Kind: debugKind(field.Type)}
				if field.Type.Kind == TkGroup {
					read.Fields = debugComparableFields(cr, field.Type)
				}
				if read.Kind != "value" || len(read.Fields) != 0 {
					fields = append(fields, read)
				}
				break
			}
		}
		if len(fields) == len(order) {
			return fields
		}
		break
	}
	return nil
}

// Range values keep bounds in the range representation's signed word,
// except for unsigned Word types. An empty range may keep bounds that
// are outside the element subtype.
func debugRangeWordKind(elem *TypeInfo) string {
	if IsWord(elem) || IsWideUnsigned(elem) {
		return "unsigned"
	}
	return "signed"
}

func debugIntegerRange(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case TkByte, TkIntegral, TkCountable:
		return true
	case TkRange:
		return !IsRangeValue(ti)
	}
	return false
}
