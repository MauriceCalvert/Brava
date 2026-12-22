package lower

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// emitDebugEditSource certifies the source that this backend can edit live.
// List edits preserve element types and use the runtime's persistent
// operations for locally constructed scalar Lists.
func (l *lowerer) emitDebugEditSource(pkg *parse.Package) {
	if !l.debugMode || !pkg.IsProgramUnit || len(pkg.Files) != 1 || !declaresMain(pkg.Files[0]) {
		return // (a one-file gateway, Io, is a program unit too: not the program)
	}
	file := pkg.Files[0]
	safe, hasLists := l.debugEditProgram(file)
	if !safe {
		l.emitDebugEditRefusal(file)
		return
	}
	l.emitDebugInvariantChecks(file)
	sum := file.SourceDigest()
	if sum == [32]byte{} {
		return
	}
	const symbol = "brava_debug_scalar_source"
	bytes := make([]string, len(sum))
	for i, octet := range sum {
		bytes[i] = "i8 " + strconv.Itoa(int(octet))
	}
	d := l.debug
	octet := d.unique(`!DIBasicType(name: "Byte", size: 8, encoding: DW_ATE_unsigned)`)
	rangeNode := d.unique(fmt.Sprintf("!DISubrange(count: %d)", len(sum)))
	elements := d.unique("!{" + rangeNode + "}")
	array := d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_array_type, baseType: %s, size: %d, elements: %s)", octet, 8*len(sum), elements))
	expr := d.global(symbol, d.file(file.Name), array, 0, false, 0)
	l.b.Mod.AddGlobal(fmt.Sprintf("@%s = constant [%d x i8] [%s], align 1, !dbg %s", symbol, len(sum), strings.Join(bytes, ", "), expr))
	checkedRefinements := debugRefinementChecks(file)
	if checkedRefinements {
		const presence = "brava_debug_option_presence"
		expr := d.global(presence, d.file(file.Name), octet, 0, false, 0)
		l.b.Mod.AddGlobal("@" + presence + " = constant i8 1, align 1, !dbg " + expr)
	}
	heapBoundedLists := map[string]int64{}
	heapBoundedSets := map[string]int64{}
	heapBoundedMaps := map[string]int64{}
	for node, ti := range l.cr.LocalTypes {
		decl, local := node.(*parse.TypedVarDecl)
		if !local || !check.DebugHeapBoundedCollection(ti) {
			continue
		}
		name, view := check.DebugLocalEditKey(decl), check.AsList(ti)
		switch view.Kind {
		case check.TkSequence:
			heapBoundedLists[name] = view.BoundedCap
		case check.TkSet:
			heapBoundedSets[name] = view.BoundedCap
		case check.TkCollection:
			heapBoundedMaps[name] = view.BoundedCap
		}
	}
	if hasLists || len(heapBoundedLists) != 0 {
		l.emitDebugListWriter(d.file(file.Name))
		l.emitDebugHeapBoundedListWriters(d.file(file.Name), heapBoundedLists)
	}
	for node, ti := range l.cr.LocalTypes {
		if _, local := node.(*parse.TypedVarDecl); local && check.DebugListOwnedElement(ti) != nil {
			l.emitDebugCollectionWriters(d.file(file.Name), false, []debugCollectionEdit{
				{name: "list_owned", runtime: "@brava_rt_seq_edit_borrowed", hasValue: true, slotIndex: true},
			})
			break
		}
	}
	if len(l.debugBoundedSlots) > 0 {
		l.emitDebugBoundedListWriters(d.file(file.Name))
	}
	if len(l.debugBoundedKeyed) > 0 {
		l.emitDebugBoundedKeyedWriters(d.file(file.Name))
	}
	if len(l.debugRecordSetEdits) > 0 {
		l.emitDebugCollectionWriters(d.file(file.Name), false, l.debugRecordSetEdits)
	}
	ordinarySets := false
	for node, ti := range l.cr.LocalTypes {
		if _, local := node.(*parse.TypedVarDecl); local && !check.IsBounded(ti) && check.DebugSetElement(ti) != nil {
			ordinarySets = true
			break
		}
	}
	if ordinarySets || len(heapBoundedSets) > 0 {
		l.emitDebugSetWriter(d.file(file.Name), heapBoundedSets)
	}
	var maps, recordKeys bool
	for node, ti := range l.cr.LocalTypes {
		if _, local := node.(*parse.TypedVarDecl); local && check.DebugMapRemovalKey(ti) != nil {
			maps = true
			recordKeys = recordKeys || check.DebugMapRecordKey(ti) != nil && l.orderedMap(ti)
		}
	}
	if maps {
		l.emitDebugMapWriters(d.file(file.Name), recordKeys)
	}
	if len(heapBoundedMaps) > 0 {
		l.emitDebugHeapBoundedMapWriters(d.file(file.Name), heapBoundedMaps)
	}
	l.emitDebugQueueWriters(d.file(file.Name))
	l.emitDebugBoundedQueueWriters(d.file(file.Name))
	l.emitDebugBoundedOwnedWriters(d.file(file.Name))
	for node, ti := range l.cr.LocalTypes {
		if _, local := node.(*parse.TypedVarDecl); local && check.DebugSetStringElement(ti) != nil {
			l.emitDebugCollectionWriters(d.file(file.Name), false, []debugCollectionEdit{
				{name: "set_add_string", runtime: "@brava_rt_set_add_seq_borrowed"},
				{name: "set_remove_string", runtime: "@brava_rt_set_remove_seq"},
			})
			break
		}
	}
	for _, decl := range file.Decls {
		if td, ok := decl.(*parse.TypeDecl); ok && checkedRefinements {
			if sym := l.cr.Symbols[td]; sym != nil && check.DebugScalarUnion(sym.Type) {
				for _, variant := range sym.Type.Cases {
					if layout, found := l.unionVariantLayout(sym.Type, variant.Name); found && layout.counted {
						l.emitDebugVariantWriter(d.file(file.Name), td.Name.Name, layout)
					}
				}
			}
		}
	}
}

// Structured writers call the same type-specific release walks as ordinary
// code. Emit them before status ABI lowering so their calls are normalised
// with the walks they call.
func (l *lowerer) emitDebugStructuredWriters(pkg *parse.Package) {
	if !l.debugMode || !pkg.IsProgramUnit || len(pkg.Files) != 1 || !declaresMain(pkg.Files[0]) {
		return // (a one-file gateway, Io, is a program unit too: not the program)
	}
	file := pkg.Files[0]
	if safe, _ := l.debugEditProgram(file); !safe {
		return
	}
	dwarfFile := l.debug.file(file.Name)
	checkedRefinements := debugRefinementChecks(file)
	children := map[*check.TypeInfo]string{}
	parse.Walk(file, func(n parse.Node) {
		switch decl := n.(type) {
		case *parse.FunctionDecl:
			if sym := l.cr.Symbols[decl]; sym != nil && sym.Type != nil && len(sym.Type.Params) == len(decl.Params) {
				for i, param := range decl.Params {
					ti := sym.Type.Params[i]
					if param.Mutable && check.DebugRecordOwner(ti) && len(ti.Params) != 0 && l.cr.GenericBase(ti) != nil {
						l.emitDebugRecordWriter(dwarfFile, check.DebugLoanEditKey(decl, i), ti, children)
					}
				}
			}
		case *parse.GroupDecl:
			if sym := l.cr.Symbols[decl]; sym != nil && len(decl.Params) == 0 && check.DebugRecordOwner(sym.Type) {
				l.emitDebugRecordWriter(dwarfFile, decl.Name.Name, sym.Type, children)
			}
		case *parse.TypeDecl:
			sym := l.cr.Symbols[decl]
			if sym == nil || !checkedRefinements || !check.DebugUnionOwner(sym.Type) || sym.Type.Kind != check.TkUnion || len(sym.Type.Params) != 0 {
				return
			}
			for _, variant := range sym.Type.Cases {
				if variant.Member || len(variant.Fields) == 0 {
					continue
				}
				if vl, ok := l.unionVariantLayout(sym.Type, variant.Name); ok && vl.counted {
					layout := groupLayout{typeName: vl.typeName, fieldNames: vl.fieldNames, fieldTypes: vl.fieldTypes, inlineCaps: vl.inlineCaps,
						slots: make([]int, len(vl.fieldNames)), storeTypes: make([]string, len(vl.fieldNames)), storeSigned: make([]bool, len(vl.fieldNames)), storeNone: make([]uint64, len(vl.fieldNames))}
					for j := range vl.fieldNames {
						layout.slots[j], layout.storeTypes[j], layout.storeSigned[j], layout.storeNone[j] = vl.slot(j), vl.storeTy(j), vl.storeSign(j), vl.noneOf(j)
					}
					name := check.DebugVariantFieldKey(check.DisplayName(l.cr, sym.Type), variant.Name)
					l.emitDebugFieldWriter(dwarfFile, name, sym.Type, layout, vl.fieldTypeInfos, l.variantDescriptor(vl), &vl.tag, vl.tagType(), children)
				}
			}
		case *parse.TypedVarDecl, *parse.MutableVarDecl:
			ti := l.cr.LocalTypes[decl]
			_, typed := decl.(*parse.TypedVarDecl)
			if sym := l.cr.Symbols[decl]; !typed && sym != nil {
				ti = sym.Type
			}
			name := check.DebugLocalEditKey(decl)
			if elem := check.DebugSetRecordElement(ti); typed && elem != nil {
				l.prepareDebugRecordSetWriters(name, ti, elem)
			}
			if typed && (check.DebugRecordOwner(ti) || check.DebugCollectionOwner(ti) || check.DebugQueueOwner(ti) ||
				check.DebugValueOwner(ti) && ti.Kind != check.TkUnion && ti.Kind != check.TkContract || checkedRefinements &&
				(check.DebugPointerOption(ti) || check.DebugUnionOwner(ti))) {
				l.emitDebugOwnerWriter(dwarfFile, name, ti)
			}
			if check.DebugRecordOwner(ti) && len(ti.Params) != 0 && l.cr.GenericBase(ti) != nil {
				l.emitDebugRecordWriter(dwarfFile, name, ti, children)
			}
		}
	})
}

// Invariants over certified slots and projections use the ordinary checked
// OIR reads. debugEditProgram qualifies each member or index expression.
func debugRefinementChecks(file *parse.File) bool {
	checked := true
	checkInvariants := func(invariants []parse.Expr) {
		for _, inv := range invariants {
			parse.Walk(inv, func(node parse.Node) {
				switch node.(type) {
				case *parse.IdentExpr, *parse.BoolLit, *parse.IntLiteral, *parse.NoneLit,
					*parse.ExistenceExpr, *parse.UnaryExpr, *parse.BinaryExpr,
					*parse.MemberExpr, *parse.IndexExpr:
				default:
					checked = false
				}
			})
		}
	}
	for _, decl := range file.Decls {
		parse.Walk(decl, func(node parse.Node) {
			switch loop := node.(type) {
			case *parse.WhileStmt:
				checkInvariants(loop.Invariants)
			case *parse.ForStmt:
				checkInvariants(loop.Invariants)
			}
		})
	}
	return checked
}

func (l *lowerer) debugEditProgram(file *parse.File) (safe, hasLists bool) {
	var main *parse.FunctionDecl
	var functions []*parse.FunctionDecl
	loanHelpers := map[*parse.FunctionDecl]bool{}
	yieldCalls := map[parse.Expr]bool{}
	yieldHelpers := map[*parse.FunctionDecl]bool{}
	predicates := check.DebugPredicateHelpers(l.cr, file)
	refuse := func(node parse.Node, what string) (bool, bool) {
		if l.debugEditRefusal == "" {
			line, _ := l.sourcePosition(file.Name, parse.NodeSpan(node).Start)
			l.debugEditRefusal = fmt.Sprintf("line %d: %s", line, what)
		}
		return false, false
	}
	for loop, producer := range l.oirAuto.fusedYieldLoops {
		yieldCalls[loop.Iter] = true
		yieldHelpers[producer] = true
	}
	for _, decl := range file.Decls {
		switch decl := decl.(type) {
		case *parse.UseDecl:
			// A use brings names into scope; each call and expression that
			// reaches them is qualified on its own below.
			if len(decl.Path) != 1 {
				return refuse(decl, "a use of a nested package")
			}
		case *parse.FunctionDecl:
			if predicates[decl] {
				// The writer evaluates these; a stop inside one takes no edit.
				continue
			}
			if decl.Body == nil || len(decl.Locals) != 0 {
				return refuse(decl, "function "+decl.Name.Name+" has no body or declares nested functions")
			}
			if decl.Name.Name == "main" {
				if main != nil || len(decl.Params) != 0 || len(decl.Requires) != 0 || len(decl.Ensures) != 0 {
					return refuse(decl, "main takes parameters or states a contract")
				}
				main = decl
			} else if decl.Yields {
				if !yieldHelpers[decl] || !l.debugYieldContracts(decl) {
					return refuse(decl, "generator "+decl.Name.Name+" is not consumed by a fused for loop with checked contracts")
				}
			} else {
				if !l.debugLoanHelper(decl) {
					return refuse(decl, "function "+decl.Name.Name+" takes or returns a value outside scalars and mutable record loans, or states an unchecked contract")
				}
				loanHelpers[decl] = true
			}
			functions = append(functions, decl)
		case *parse.TypeDecl:
			if s := l.cr.Symbols[decl]; s == nil || s.Type == nil ||
				(s.Type.Kind != check.TkEnum && !debugEditScalar(s.Type) && !debugEditWholeScalar(s.Type) &&
					!check.DebugScalarUnion(s.Type) && !check.DebugUnionOwner(s.Type)) {
				return refuse(decl, "type "+decl.Name.Name+" has no checked debug layout")
			}
		case *parse.GroupDecl:
			if s := l.cr.Symbols[decl]; s == nil || (len(decl.Params) == 0 && !check.DebugRecordOwner(s.Type)) ||
				!check.DebugGroupDerivesComparison(decl) {
				return refuse(decl, "group "+decl.Name.Name+" has no checked debug layout")
			}
		default:
			return refuse(decl, fmt.Sprintf("a %s declaration", strings.TrimPrefix(fmt.Sprintf("%T", decl), "*parse.")))
		}
	}
	if main == nil {
		return refuse(file, "the program has no main function")
	}
	safe = true
	checkNode := func(node parse.Node) {
		if !safe {
			return
		}
		switch node := node.(type) {
		case *parse.IdentExpr, *parse.IntLiteral, *parse.BoolLit, *parse.NoneLit, *parse.ExistenceExpr, *parse.RealLiteral:
		case *parse.StringLiteral:
			ti := l.cr.TypeOf[node]
			safe = !node.IsFmt && (check.IsText(ti) || ti != nil && ti.Kind == check.TkChar)
		case *parse.UnaryExpr:
			_, literal := node.X.(*parse.IntLiteral)
			if _, real := node.X.(*parse.RealLiteral); real {
				literal = true
			}
			safe = node.Op == scan.KW_NOT || literal && (node.Op == scan.MINUS || node.Op == scan.PLUS)
		case *parse.BinaryExpr:
			switch node.Op {
			case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.LTEQ, scan.GT, scan.GTEQ, scan.KW_AND, scan.KW_OR, scan.KW_XOR:
			case scan.PLUS, scan.MINUS, scan.STAR:
				// The allowed operands are literals and scalar reads. Use
				// their full intervals, even after the debugger changes a read.
				iv, known := check.IntIntervalOf(l.cr, node)
				safe = known && iv.FitsI64()
			default:
				safe = false
			}
		case *parse.MutableVarDecl:
			ti := l.cr.LocalTypes[node]
			if sym := l.cr.Symbols[node]; sym != nil {
				ti = sym.Type
			}
			safe = node.Init != nil && debugEditScalar(ti)
			if queue, ok := l.debugQueueInit(ti, node.Init); queue {
				safe = ok
			}
			if check.DebugRecordOwner(ti) && (len(ti.Params) == 0 || l.cr.GenericBase(ti) != nil) {
				switch init := node.Init.(type) {
				case *parse.CallExpr:
					safe = l.debugRecordLiteral(init)
				case *parse.IdentExpr:
					safe = check.DebugRecordOwner(l.cr.TypeOf[init])
				}
			}
		case *parse.TypedVarDecl:
			ti := l.cr.LocalTypes[node]
			if check.DebugListElement(ti) != nil || check.DebugBoundedListElement(ti) != nil {
				switch init := node.Init.(type) {
				case *parse.CallExpr:
					// a literal, or the new List a checked insertion
					// returns
					id, named := init.Func.(*parse.IdentExpr)
					safe = debugListLiteral(init) || named && id.Name.Name == "insert" && l.debugListCall(init) &&
						check.DebugListElement(ti) != nil
				case *parse.IdentExpr:
					src := l.cr.TypeOf[init]
					safe = check.DebugListElement(src) != nil || check.DebugBoundedListElement(src) != nil
				default:
					safe = false
				}
				hasLists = hasLists || safe && check.DebugListElement(ti) != nil
			} else if check.DebugCollectionOwner(ti) || check.DebugBoundedKeyed(ti) {
				switch init := node.Init.(type) {
				case *parse.CallExpr:
					safe = l.debugCollectionLiteral(init)
				case *parse.StringLiteral:
					safe = check.IsText(ti) && !init.IsFmt
				case *parse.IdentExpr:
					src := l.cr.TypeOf[init]
					safe = check.DebugCollectionOwner(src) || check.DebugBoundedKeyed(src)
				default:
					safe = false
				}
			} else if queue, ok := l.debugQueueInit(ti, node.Init); queue {
				safe = ok
			} else if check.DebugRecordOwner(ti) || check.DebugUnionOwner(ti) {
				switch init := node.Init.(type) {
				case *parse.CallExpr:
					safe = l.debugRecordLiteral(init) || l.debugVariantLiteral(init)
				case *parse.IdentExpr, *parse.MemberExpr, *parse.IndexExpr:
					src := l.cr.TypeOf[node.Init]
					safe = check.DebugRecordOwner(src) || check.DebugUnionOwner(src)
				default:
					safe = false
				}
				safe = safe || len(l.cr.UnionInjections[node.Init]) > 0
			} else if check.DebugValueOwner(ti) {
				// Any counted value replaces whole through its own release walk.
				switch init := node.Init.(type) {
				case *parse.CallExpr:
					safe = l.debugCollectionLiteral(init) || l.debugRecordLiteral(init) || l.debugQueueCall(init)
				case *parse.StringLiteral:
					safe = check.IsText(ti) && !init.IsFmt
				case *parse.IdentExpr:
					safe = check.DebugValueOwner(l.cr.TypeOf[init])
				default:
					safe = false
				}
			} else {
				safe = node.Init != nil && debugEditSlot(ti)
			}
		case *parse.NameBindStmt:
			_, safe = node.LHS.(*parse.IdentExpr)
			ti := l.cr.TypeOf[node.LHS]
			safe = safe && !check.DebugCollectionOwner(ti) && !check.DebugQueueOwner(ti) && !check.DebugRecordOwner(ti) && !check.DebugValueOwner(ti) &&
				!check.DebugUnionOwner(ti) && !check.DebugPointerOption(ti)
		case *parse.MemberExpr:
			ti := l.cr.TypeOf[node.Object]
			safe = check.DebugRecordOwner(ti) || check.DebugUnionOwner(ti) || check.DebugPointerOption(ti)
			if id, ok := node.Object.(*parse.IdentExpr); ok {
				if sym := l.cr.Refs[id]; sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Kind == check.TkEnum {
					safe = sym.Type == l.cr.TypeOf[node]
				}
			}
		case *parse.CaseStmt:
			_, local := node.Subject.(*parse.IdentExpr)
			ti := l.cr.TypeOf[node.Subject]
			safe = local && (check.DebugScalarUnion(ti) || check.DebugUnionOwner(ti))
		case *parse.IndexExpr:
			_, literal := node.Index.(*parse.IntLiteral)
			base := l.cr.TypeOf[node.Array]
			_, stringKey := node.Index.(*parse.StringLiteral)
			_, localKey := node.Index.(*parse.IdentExpr)
			safe = node.Via == "" && (literal && (check.DebugListElement(base) != nil || check.DebugBoundedListElement(base) != nil ||
				check.DebugListOwnedElement(base) != nil || check.DebugValueOwner(base) && check.AsList(base).Kind == check.TkSequence) ||
				(literal || stringKey || localKey && check.DebugMapRecordKey(base) != nil) && base != nil && check.AsList(base).Kind == check.TkCollection &&
					(check.DebugCollectionOwner(base) || check.DebugBoundedKeyed(base) || check.DebugValueOwner(base)))
		case *parse.CallExpr:
			safe = yieldCalls[node] || l.debugCollectionLiteral(node) ||
				l.debugRecordLiteral(node) || l.debugVariantLiteral(node) || l.debugQueueCall(node) || l.debugListCall(node)
			if id, ok := node.Func.(*parse.IdentExpr); ok && (id.Name.Name == "count" || id.Name.Name == "is_empty") && len(node.Args) == 1 {
				// Core's length reads check nothing a debugger edit can change.
				target := l.cr.Overload[node]
				if target == nil {
					target = l.cr.Refs[id]
				}
				if sym := target; sym != nil && (sym.Decl == nil || check.InCorePackage(sym, "Collections", "Query")) {
					ti := l.cr.TypeOf[node.Args[0].Value]
					safe = check.DebugCollectionOwner(ti) || check.DebugValueOwner(ti) || check.DebugBoundedListElement(ti) != nil || check.DebugBoundedKeyed(ti) ||
						l.debugQueueCall(node)
				}
			}
			if target := l.calleeSymOf(node); target != nil {
				if fd, ok := target.Decl.(*parse.FunctionDecl); ok && loanHelpers[fd] {
					safe = true
				}
			}
		case *parse.ForStmt:
			safe = l.oirAuto.fusedYieldLoops[node] != nil
		case *parse.IfStmt, *parse.WhileStmt, *parse.ReturnStmt, *parse.AssertStmt, *parse.ExprStmt, *parse.YieldStmt:
		case parse.Stmt, parse.Expr:
			safe = false
		}
	}
	for _, fn := range functions {
		parse.Walk(fn.Body, func(node parse.Node) {
			if safe {
				checkNode(node)
				if !safe {
					refuse(node, debugConstructName(node))
				}
			}
		})
	}
	return safe, hasLists
}

// declaresMain reports a file whose top level declares `main`: the
// program's own source, whose certificate or refusal the debugger reads.
func declaresMain(file *parse.File) bool {
	for _, d := range file.Decls {
		if fd, ok := d.(*parse.FunctionDecl); ok && fd.Name.Name == "main" {
			return true
		}
	}
	return false
}

// emitDebugEditRefusal publishes why the program takes no live edits, so
// the debugger can name the construct instead of a generic refusal.
func (l *lowerer) emitDebugEditRefusal(file *parse.File) {
	reason := l.debugEditRefusal
	if reason == "" {
		return
	}
	const symbol = "brava_debug_edit_refusal"
	var text strings.Builder
	for _, octet := range []byte(reason) {
		if octet < 32 || octet == '"' || octet == '\\' || octet > 126 {
			fmt.Fprintf(&text, "\\%02X", octet)
		} else {
			text.WriteByte(octet)
		}
	}
	d := l.debug
	octet := d.unique(`!DIBasicType(name: "Byte", size: 8, encoding: DW_ATE_unsigned)`)
	rangeNode := d.unique(fmt.Sprintf("!DISubrange(count: %d)", len(reason)))
	elements := d.unique("!{" + rangeNode + "}")
	array := d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_array_type, baseType: %s, size: %d, elements: %s)", octet, 8*len(reason), elements))
	expr := d.global(symbol, d.file(file.Name), array, 0, false, 0)
	l.b.Mod.AddGlobal(fmt.Sprintf("@%s = constant [%d x i8] c\"%s\", align 1, !dbg %s", symbol, len(reason), text.String(), expr))
}

// debugConstructName describes a construct that the edit program refuses.
func debugConstructName(node parse.Node) string {
	what := strings.TrimPrefix(fmt.Sprintf("%T", node), "*parse.")
	if call, ok := node.(*parse.CallExpr); ok {
		switch callee := call.Func.(type) {
		case *parse.IdentExpr:
			return "a call of " + callee.Name.Name
		case *parse.MemberExpr:
			return "a call of " + callee.Member.Name
		}
	}
	return "a " + what
}

func (l *lowerer) debugYieldContracts(fn *parse.FunctionDecl) bool {
	for _, clause := range fn.Requires {
		if !l.debugLoanClause(clause) {
			return false
		}
	}
	return true
}

// debugLoanHelper qualifies a helper with scalar parameters, mutable scalar
// or record loans and scalar results. A debug build checks its require and
// ensure clauses at run time, so a caller edit cannot bypass them.
func (l *lowerer) debugLoanHelper(fn *parse.FunctionDecl) bool {
	sym := l.cr.Symbols[fn]
	if sym == nil || sym.Type == nil || len(sym.Type.Params) != len(fn.Params) {
		return false
	}
	for _, clauses := range [][]parse.Expr{fn.Requires, fn.Ensures} {
		for _, clause := range clauses {
			if _, none := clause.(*parse.NoneLit); none {
				continue
			}
			if !l.debugLoanClause(clause) {
				return false
			}
		}
	}
	for i, param := range fn.Params {
		ti := sym.Type.Params[i]
		if !debugEditScalar(ti) && !(param.Mutable && check.DebugRecordOwner(ti) &&
			(len(ti.Params) == 0 || l.cr.GenericBase(ti) != nil)) {
			return false
		}
	}
	for _, result := range sym.Type.Returns {
		if !debugEditScalar(result) {
			return false
		}
	}
	return true
}

func (l *lowerer) debugLoanClause(clause parse.Expr) bool {
	safe := true
	oldFields := map[*parse.AttrExpr]bool{}
	parse.Walk(clause, func(node parse.Node) {
		switch e := node.(type) {
		case *parse.NoneLit, *parse.BoolLit, *parse.IntLiteral, *parse.IdentExpr, *parse.ExistenceExpr:
		case *parse.StringLiteral:
			safe = safe && !e.IsFmt && check.IsText(l.cr.TypeOf[e])
		case *parse.AttrExpr:
			safe = safe && (e.Attr.Name == "result" || e.Attr.Name == "old" && (oldFields[e] || debugEditScalar(l.cr.TypeOf[e.X])))
		case *parse.MemberExpr:
			result := l.cr.TypeOf[e]
			if old, _ := check.DebugOldField(l.cr, e); old != nil {
				oldFields[old] = true
				return
			}
			safe = safe && check.DebugRecordOwner(l.cr.TypeOf[e.Object]) &&
				(debugEditScalar(result) || check.DebugRecordOwner(result) || check.DebugListElement(result) != nil ||
					check.DebugOldLeaf(result))
		case *parse.CallExpr:
			// Core's count and is_empty read a length; the clause stays a
			// run-time check in a debug build.
			id, ok := e.Func.(*parse.IdentExpr)
			target := l.cr.Overload[e]
			if ok && target == nil {
				target = l.cr.Refs[id]
			}
			safe = safe && ok && (id.Name.Name == "count" || id.Name.Name == "is_empty") && len(e.Args) == 1 &&
				target != nil && (target.Decl == nil || check.InCorePackage(target, "Collections", "Query")) &&
				(check.DebugListElement(l.cr.TypeOf[e.Args[0].Value]) != nil || check.DebugOldLeaf(l.cr.TypeOf[e.Args[0].Value]))
		case *parse.IndexExpr:
			_, literal := e.Index.(*parse.IntLiteral)
			safe = safe && e.Via == "" && literal && check.DebugListElement(l.cr.TypeOf[e.Array]) != nil
		case *parse.UnaryExpr:
			safe = safe && e.Op == scan.KW_NOT
		case *parse.BinaryExpr:
			switch e.Op {
			case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.LTEQ, scan.GT, scan.GTEQ, scan.KW_AND, scan.KW_OR, scan.KW_XOR:
				safe = safe && !check.DebugRecordOwner(l.cr.TypeOf[e.Left]) && !check.DebugRecordOwner(l.cr.TypeOf[e.Right])
			default:
				safe = false
			}
		case parse.Expr:
			safe = false
		}
	})
	return safe
}

// debugQueueCall qualifies a call of a Collections PriorityQueue function
// that builds, extends or reads an editable queue. Core keeps the run-time
// precondition of peek, so an edit that empties a queue still raises.
func (l *lowerer) debugQueueCall(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || !check.DebugCoreCollectionsCall(call, id, l.cr) {
		return false
	}
	switch id.Name.Name {
	case "priority_queue":
		// The empty queue takes its type from its destination, which the
		// declaration or the enclosing call qualifies.
		return len(call.Args) == 0
	case "enqueue":
		return len(call.Args) == 2 && debugQueue(l.cr.TypeOf[call.Args[0].Value])
	case "count", "is_empty", "peek", "dequeue":
		return len(call.Args) == 1 && debugQueue(l.cr.TypeOf[call.Args[0].Value])
	}
	return false
}

// debugQueueInit qualifies the initial value of an editable queue local:
// a queue built by Collections calls, or a copy of another queue of the
// same kind. A copied BoundedPriorityQueue keeps the heap form.
func (l *lowerer) debugQueueInit(ti *check.TypeInfo, init parse.Expr) (queue, safe bool) {
	if !debugQueue(ti) {
		return false, false
	}
	switch init := init.(type) {
	case *parse.CallExpr:
		if check.DebugBoundedQueueElement(ti) != nil && len(init.Args) != 0 {
			return true, false
		}
		return true, l.debugQueueCall(init)
	case *parse.IdentExpr:
		src := l.cr.TypeOf[init]
		if check.DebugBoundedQueueElement(ti) != nil {
			return true, check.DebugBoundedQueueElement(src) != nil && src.BoundedCap == ti.BoundedCap
		}
		return true, check.DebugQueueOwner(src)
	}
	return true, false
}

// debugListCall qualifies a Collections call on an editable scalar List
// whose precondition a debug build checks at run time: first and last
// test for an empty List (the runtime's seq_first and seq_last), and
// insert tests that its position is an existing one (the debug-mode check
// of the insertion). An edit that empties the List after a proven guard
// therefore raises the precondition.
func (l *lowerer) debugListCall(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || len(call.Args) == 0 || !check.DebugCoreCollectionsCall(call, id, l.cr) ||
		check.DebugListElement(l.cr.TypeOf[call.Args[0].Value]) == nil {
		return false
	}
	switch id.Name.Name {
	case "first", "last":
		return len(call.Args) == 1
	case "insert":
		return len(call.Args) == 3
	}
	return false
}

// debugQueue qualifies an editable ordinary or frame-form queue.
func debugQueue(ti *check.TypeInfo) bool {
	return check.DebugQueueOwner(ti) || check.DebugBoundedQueueElement(ti) != nil
}

func (l *lowerer) debugRecordLiteral(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := l.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil || sym.Type.Kind != check.TkGroup {
		return false
	}
	for _, t := range []*check.TypeInfo{l.cr.TypeOf[call], l.cr.ExprTypes[call], sym.Type} {
		if (check.DebugRecordOwner(t) || check.DebugValueOwner(t)) && t.Kind == check.TkGroup && len(call.Args) == len(t.Fields) {
			return true
		}
	}
	return false
}

func (l *lowerer) debugVariantLiteral(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if member, qualified := call.Func.(*parse.MemberExpr); qualified {
		// `Mode.Active(level = 3)` names the variant through its type.
		id, ok = &parse.IdentExpr{Span: member.Member.Span, Name: member.Member}, true
	}
	ti := l.cr.TypeOf[call]
	if !check.DebugUnionOwner(ti) {
		ti = l.cr.ExprTypes[call]
	}
	if !ok || !check.DebugUnionOwner(ti) {
		return false
	}
	for _, arg := range call.Args {
		if arg.From {
			return false
		}
	}
	for _, variant := range ti.Cases {
		if variant.Name == id.Name.Name && len(variant.Fields) == len(call.Args) {
			return true
		}
	}
	return false
}

func debugListLiteral(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	return ok && id.Name.Name == "List"
}

func (l *lowerer) debugCollectionLiteral(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	ti := l.cr.TypeOf[call]
	if id.Name.Name == "List" && check.DebugBoundedListElement(ti) != nil {
		return true
	}
	if !check.DebugCollectionOwner(ti) && !check.DebugBoundedKeyed(ti) && !(check.DebugValueOwner(ti) && check.AsList(ti).Kind != check.TkGroup) {
		return false
	}
	switch id.Name.Name {
	case "List", "Set", "Map":
		return true
	default:
		return false
	}
}

func (l *lowerer) emitDebugListWriter(file string) {
	// (the length read and the replacement's slot write, %offset checked
	// below %size: inline, rt_accessors.go)
	l.ensureSlotHelpers()
	// plain signatures (the runtime facts record): the status pass declares
	// their status forms, which the calls below use
	l.addExtern("ptr @brava_rt_seq_clone(ptr)")
	l.addExtern("ptr @brava_rt_seq_append_persistent(ptr, i64)")
	l.addExtern("i64 @brava_rt_seq_remove(ptr, i64)")
	l.addExtern("void @brava_rt_store_release.nr(ptr)")
	l.addExtern("void @brava_rt_panic_save_state.nr(ptr)")
	l.addExtern("void @brava_rt_panic_restore_state.nr(ptr)")
	l.addExtern("void @brava_rt_panic_discard_saved.nr(ptr, i1)")
	l.addExtern("void @brava_rt_panic_release_current.nr()")
	// Use the same persistent runtime operations as source. The owner
	// changes only after the replacement has been built and checked.
	body := `define internal i64 @brava_debug_edit_list_checked(ptr %slot, i64 %index, i64 %value, i64 %capacity) {
entry:
  %list = load volatile ptr, ptr %slot
  %live = icmp ne ptr %list, null
  br i1 %live, label %bounds, label %unavailable
unavailable:
  ret i64 2
bounds:
  %append = icmp eq i64 %index, 0
  %remove = icmp slt i64 %index, 0
  %positive = sub i64 0, %index
  %position = select i1 %remove, i64 %positive, i64 %index
  %offset = sub i64 %position, 1
  %size = load i64, ptr %list
  br i1 %append, label %capacityCheck, label %positionCheck
capacityCheck:
  %room = icmp ult i64 %size, %capacity
  br i1 %room, label %edit, label %full
full:
  ret i64 4
positionCheck:
  %inside = icmp ult i64 %offset, %size
  br i1 %inside, label %edit, label %outside
outside:
  ret i64 1
edit:
  %saved = alloca [PANIC_STATE_SIZE x i8], align 8
  %status = alloca i1
  call void @brava_rt_panic_save_state.nr(ptr %saved)
  br i1 %append, label %grow, label %copy
grow:
  %grown = call ptr @brava_rt_seq_append_persistent(ptr %status, ptr %list, i64 %value)
  %growFailed = load i1, ptr %status
  br i1 %growFailed, label %failed, label %commit
copy:
  %new = call ptr @brava_rt_seq_clone(ptr %status, ptr %list)
  %copyFailed = load i1, ptr %status
  br i1 %copyFailed, label %failed, label %change
change:
  br i1 %remove, label %shrink, label %replace
shrink:
  %removed = call i64 @brava_rt_seq_remove(ptr %status, ptr %new, i64 %offset)
  %removeFailed = load i1, ptr %status
  br i1 %removeFailed, label %failedWithCopy, label %commit
replace:
  %acc.set.dp = getelementptr i8, ptr %new, i64 16
  %acc.set.d = load ptr, ptr %acc.set.dp
  %acc.set.cp = getelementptr i8, ptr %new, i64 8
  %acc.set.c = load i64, ptr %acc.set.cp
  %acc.set.t = lshr i64 %acc.set.c, 56
  call void @brava_slot_store(ptr %acc.set.d, i64 %offset, i64 %acc.set.t, i64 %value)
  br label %commit
failedWithCopy:
  call void @brava_rt_store_release.nr(ptr %new)
  br label %failed
failed:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %saved)
  ret i64 3
commit:
  %replacement = phi ptr [ %grown, %grow ], [ %new, %replace ], [ %new, %shrink ]
  store volatile ptr %replacement, ptr %slot
  call void @brava_rt_store_release.nr(ptr %list)
  call void @brava_rt_panic_discard_saved.nr(ptr %saved, i1 false)
  ret i64 0
}`
	l.b.Mod.AddGlobal(strings.ReplaceAll(body, "PANIC_STATE_SIZE", strconv.Itoa(panicStateSize)))
	l.emitDebugCapacityWriter(file, "brava_debug_list_resize_writer", "brava_debug_edit_list", "brava_debug_edit_list_checked", -1)
}

func (l *lowerer) emitDebugHeapBoundedListWriters(file string, capacities map[string]int64) {
	names := make([]string, 0, len(capacities))
	for name := range capacities {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		l.emitDebugCapacityWriter(file, "brava_debug_heap_bounded_list_writer_"+name,
			"brava_debug_edit_heap_bounded_"+name, "brava_debug_edit_list_checked", capacities[name])
	}
}

func (l *lowerer) emitDebugCapacityWriter(file, symbol, fn, implementation string, capacity int64) {
	l.b.Mod.AddGlobal(fmt.Sprintf(`define internal i64 @%s(ptr %%slot, i64 %%index, i64 %%value) {
entry:
  %%status = call i64 @%s(ptr %%slot, i64 %%index, i64 %%value, i64 %d)
  ret i64 %%status
}`, fn, implementation, capacity))
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	expr := d.global(symbol, file, address, 0, false, 0)
	l.b.Mod.AddGlobal("@" + symbol + " = constant ptr @" + fn + ", align 8, !dbg " + expr)
}

func (l *lowerer) emitDebugOwnerWriter(file, name string, ti *check.TypeInfo) {
	if !l.holdsEnds(ti, 0) {
		return
	}
	l.ensureStoreHelpers()
	fn := "@brava_debug_replace_owner_" + name
	body := `define internal i64 WRITER(ptr %slot, i64 %optional, i64 %value) {
entry:
  %old = load volatile ptr, ptr %slot
  %live = icmp ne ptr %old, null
  %allows_none = icmp eq i64 %optional, 1
  br i1 %allows_none, label %lifetime, label %required
lifetime:
  %flag = getelementptr ` + pInb + ` ptr, ptr %slot, i64 1
  %active = load volatile i1, ptr %flag
  br i1 %active, label %prepare, label %unavailable
required:
  br i1 %live, label %prepare, label %unavailable
unavailable:
  ret i64 2
prepare:
  %new = inttoptr i64 %value to ptr
  %present = icmp ne ptr %new, null
  br i1 %present, label %retain, label %replace
retain:
INVARIANT  call void @brava_store_dup(ptr %new)
  br label %replace
replace:
  store volatile ptr %new, ptr %slot
  call void RELEASE(ptr %old)
  ret i64 0
}`
	invariant, payload := "", ti
	if ti.Kind == check.TkRef {
		payload = ti.Elem
	}
	if predicate := l.debugInvariantCheck(payload); predicate != "" {
		invariant = "  %holds = call i1 " + predicate + "(ptr %new)\n  br i1 %holds, label %keep, label %violated\n" +
			"violated:\n  ret i64 1\nkeep:\n"
	}
	l.b.Mod.AddGlobal(strings.NewReplacer("WRITER", fn, "RELEASE", l.partFn("release", ti), "INVARIANT", invariant).Replace(body))
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	symbol := "brava_debug_owner_writer_" + name
	expr := d.global(symbol, file, address, 0, false, 0)
	l.b.Mod.AddGlobal("@" + symbol + " = constant ptr " + fn + ", align 8, !dbg " + expr)
}

func (l *lowerer) emitDebugRecordWriter(file, name string, ti *check.TypeInfo, children map[*check.TypeInfo]string) bool {
	layout, ok := l.layoutForTypeInfo(ti)
	if !ok || layout.generic || !layout.counted || len(layout.fieldNames) != len(ti.Fields) {
		return false
	}
	fields := make([]*check.TypeInfo, len(ti.Fields))
	for i, field := range ti.Fields {
		if layout.fieldNames[i] != field.Name {
			return false
		}
		fields[i] = l.instFieldType(ti, field.Type)
	}
	return l.emitDebugFieldWriter(file, name, ti, layout, fields, l.storeDescs[layout.typeName], nil, "", children)
}

func (l *lowerer) emitDebugFieldWriter(file, name string, ti *check.TypeInfo, layout groupLayout, fields []*check.TypeInfo, desc string, tag *int64, tagTy string, children map[*check.TypeInfo]string) bool {
	if desc == "" || len(fields) != len(layout.fieldNames) {
		return false
	}
	release := make([]string, len(fields))
	writable := make([]bool, len(fields))
	nested := make([]string, len(fields))
	for i, fieldType := range fields {
		ft := layout.fieldTypes[i]
		if layout.inlineCap(i) != 0 || fieldType == nil || hasTypeParam(fieldType) {
			return false
		}
		if l.holdsEnds(fieldType, 0) {
			if ft != "ptr" {
				return false
			}
			release[i] = l.partFn("release", fieldType)
			writable[i] = check.DebugOwnedField(fieldType)
			if check.DebugRecordOwner(fieldType) {
				fn, seen := children[fieldType]
				if !seen {
					name := "child_" + strconv.Itoa(len(children))
					children[fieldType] = "" // a recursive field may refer back here
					if l.emitDebugRecordWriter("", name, fieldType, children) {
						fn = "@brava_debug_edit_record_" + name
						children[fieldType] = fn
					}
				}
				nested[i] = fn
			}
			continue
		}
		if l.boxedField(layout, i, fieldType) {
			release[i] = l.boxPartFn("release")
			continue
		}
		switch layout.storeTy(i) {
		case "i64", "i32", "i16", "i8", "i1":
			// a scalar (an optional held in a niche is no scalar: its
			// working type is `{i1, T}`)
			writable[i] = !strings.HasPrefix(layout.fieldTypes[i], "{")
		}
	}
	l.ensureStoreHelpers()
	l.addExtern("ptr @brava_rt_acquire_or_none(i64, i64, i1)")
	drop := l.partFn("release", ti)
	typ := "%" + layout.typeName
	size := "ptrtoint (ptr getelementptr (" + typ + ", ptr null, i32 1) to i64)"
	fn := "@brava_debug_edit_record_" + name
	next := "copy"
	if tag != nil {
		next = "check_tag"
	}
	var body strings.Builder
	fmt.Fprintf(&body, `define internal i64 %s(ptr %%slot, i64 %%member, i64 %%value) {
entry:
  %%old = load volatile ptr, ptr %%slot
  %%live = icmp ne ptr %%old, null
  %%index = and i64 %%member, 255
  %%field = icmp ult i64 %%index, %d
  %%allowed = and i1 %%live, %%field
  br i1 %%allowed, label %%%s, label %%invalid
invalid:
  ret i64 2
`, fn, len(layout.fieldNames), next)
	if tag != nil {
		fmt.Fprintf(&body, "check_tag:\n  %%tag.n = load %s, ptr %%old\n  %%tag = zext %s %%tag.n to i64\n  %%active = icmp eq i64 %%tag, %d\n  br i1 %%active, label %%copy, label %%invalid\n", tagTy, tagTy, *tag)
	}
	fmt.Fprintf(&body, `
copy:
  %%new = call ptr @brava_rt_acquire_or_none(i64 ptrtoint (ptr %s to i64), i64 %s, i1 false)
  %%acquired = icmp ne ptr %%new, null
  br i1 %%acquired, label %%replace, label %%failed
failed:
  ret i64 3
replace:
`, desc, size)
	if tag != nil {
		fmt.Fprintf(&body, "  store %s %d, ptr %%new\n", tagTy, *tag)
	}
	// Each reference copied into the new record needs its own retain so
	// the new record can be dropped independently of the old one.
	// (each field copied at its storage, in the cell's order: a variant's
	// payload after its tag, cell_layout.go)
	for i := range layout.fieldTypes {
		fmt.Fprintf(&body, "  %%original.addr.%[1]d = getelementptr "+pInb+" %[2]s, ptr %%old, i32 0, i32 %[4]d\n"+
			"  %%copied.addr.%[1]d = getelementptr "+pInb+" %[2]s, ptr %%new, i32 0, i32 %[4]d\n"+
			"  %%copied.%[1]d = load %[3]s, ptr %%original.addr.%[1]d\n"+
			"  store %[3]s %%copied.%[1]d, ptr %%copied.addr.%[1]d\n", i, typ, layout.storeTy(i), layout.slot(i))
		if release[i] != "" {
			fmt.Fprintf(&body, "  %%present.%[1]d = icmp ne ptr %%copied.%[1]d, null\n"+
				"  br i1 %%present.%[1]d, label %%retain.%[1]d, label %%retained.%[1]d\n"+
				"retain.%[1]d:\n  call void @brava_store_dup(ptr %%copied.%[1]d)\n"+
				"  br label %%retained.%[1]d\nretained.%[1]d:\n", i)
		}
	}
	body.WriteString("  %child = lshr i64 %member, 8\n  %direct = icmp eq i64 %child, 0\n" +
		"  switch i64 %index, label %discard [\n")
	for i, canWrite := range writable {
		if canWrite {
			fmt.Fprintf(&body, "    i64 %d, label %%field%d\n", i, i)
		}
	}
	fmt.Fprintf(&body, "  ]\ndiscard:\n  call void %s(ptr %%new)\n  ret i64 2\n", drop)
	for i := range layout.fieldTypes {
		if !writable[i] {
			continue
		}
		ft := layout.storeTy(i)
		fmt.Fprintf(&body, "field%[1]d:\n", i)
		if nested[i] != "" {
			fmt.Fprintf(&body, "  br i1 %%direct, label %%write.%[1]d, label %%nested.%[1]d\n"+
				"nested.%[1]d:\n  %%path.%[1]d = sub i64 %%child, 1\n"+
				"  %%status.%[1]d = call i64 %[2]s(ptr %%copied.addr.%[1]d, i64 %%path.%[1]d, i64 %%value)\n"+
				"  %%changed.%[1]d = icmp eq i64 %%status.%[1]d, 0\n"+
				"  br i1 %%changed.%[1]d, label %%commit, label %%nestedFailed.%[1]d\n"+
				"nestedFailed.%[1]d:\n  call void %[3]s(ptr %%new)\n  ret i64 %%status.%[1]d\n", i, nested[i], drop)
		} else {
			fmt.Fprintf(&body, "  br i1 %%direct, label %%write.%d, label %%discard\n", i)
		}
		fmt.Fprintf(&body, "write.%d:\n", i)
		if release[i] != "" {
			fmt.Fprintf(&body, "  %%replacement.%[1]d = inttoptr i64 %%value to ptr\n"+
				"  %%valid.%[1]d = icmp ne ptr %%replacement.%[1]d, null\n"+
				"  br i1 %%valid.%[1]d, label %%exchange.%[1]d, label %%discard\n"+
				"exchange.%[1]d:\n  call void @brava_store_dup(ptr %%replacement.%[1]d)\n"+
				"  store ptr %%replacement.%[1]d, ptr %%copied.addr.%[1]d\n"+
				"  call void %[2]s(ptr %%copied.%[1]d)\n  br label %%commit\n", i, release[i])
			continue
		}
		value := "%value"
		if ft != "i64" {
			value = "%cell" + strconv.Itoa(i)
			fmt.Fprintf(&body, "  %s = trunc i64 %%value to %s\n", value, ft)
		}
		fmt.Fprintf(&body, "  store %s %s, ptr %%copied.addr.%d\n  br label %%commit\n", ft, value, i)
	}
	body.WriteString("commit:\n")
	if tag == nil {
		// The record is published only if its group invariant holds, for
		// every predicate the language allows (status 1 otherwise).
		if predicate := l.debugInvariantCheck(ti); predicate != "" {
			fmt.Fprintf(&body, "  %%holds = call i1 %s(ptr %%new)\n  br i1 %%holds, label %%publish, label %%violated\n"+
				"violated:\n  call void %s(ptr %%new)\n  ret i64 1\npublish:\n", predicate, drop)
		}
	}
	fmt.Fprintf(&body, "  store volatile ptr %%new, ptr %%slot\n  call void %s(ptr %%old)\n  ret i64 0\n}", drop)
	l.b.Mod.AddGlobal(body.String())
	if file == "" {
		return true
	}
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	symbol := "brava_debug_record_writer_" + name
	expr := d.global(symbol, file, address, 0, false, 0)
	l.b.Mod.AddGlobal("@" + symbol + " = constant ptr " + fn + ", align 8, !dbg " + expr)
	return true
}

func (l *lowerer) registerDebugVariantDescriptors(pkg *parse.Package) {
	if !l.debugMode || !pkg.IsProgramUnit || len(pkg.Files) != 1 || !declaresMain(pkg.Files[0]) {
		return // (a one-file gateway, Io, is a program unit too: not the program)
	}
	file := pkg.Files[0]
	if ok, _ := l.debugEditProgram(file); !ok || !debugRefinementChecks(file) {
		return
	}
	for _, decl := range file.Decls {
		td, ok := decl.(*parse.TypeDecl)
		if !ok {
			continue
		}
		sym := l.cr.Symbols[td]
		if sym != nil && check.DebugScalarUnion(sym.Type) {
			for _, variant := range sym.Type.Cases {
				if layout, found := l.unionVariantLayout(sym.Type, variant.Name); found && layout.counted {
					l.variantDescriptor(layout)
				}
			}
		}
	}
}

func (l *lowerer) emitDebugVariantWriter(file, name string, layout variantLayout) {
	desc := l.storeDescs[layout.typeName]
	if desc == "" {
		return
	}
	l.addExtern("ptr @brava_rt_acquire_or_none.nr(i64, i64, i1)")
	l.addExtern("void @brava_rt_store_release.nr(ptr)")
	typ := "%" + layout.typeName
	size := "ptrtoint (ptr getelementptr (" + typ + ", ptr null, i32 1) to i64)"
	suffix := name + "_" + layout.variantName
	fn := "@brava_debug_edit_variant_" + suffix
	var body strings.Builder
	fmt.Fprintf(&body, `define internal i64 %s(ptr %%slot, i64 %%unused, i64 %%value) {
entry:
  %%old = load volatile ptr, ptr %%slot
  %%live = icmp ne ptr %%old, null
  br i1 %%live, label %%construct, label %%invalid
invalid:
  ret i64 2
construct:
  %%new = call ptr @brava_rt_acquire_or_none.nr(i64 ptrtoint (ptr %s to i64), i64 %s, i1 false)
  %%acquired = icmp ne ptr %%new, null
  br i1 %%acquired, label %%commit, label %%failed
failed:
  ret i64 3
commit:
  store %s %d, ptr %%new
`, fn, desc, size, layout.tagType(), layout.tag)
	if len(layout.fieldTypes) == 1 {
		ft := layout.storeTy(0)
		fmt.Fprintf(&body, "  %%addr = getelementptr "+pInb+" %s, ptr %%new, i32 0, i32 %d\n", typ, layout.slot(0))
		value := "%value"
		if ft != "i64" {
			value = "%cell"
			fmt.Fprintf(&body, "  %%cell = trunc i64 %%value to %s\n", ft)
		}
		fmt.Fprintf(&body, "  store %s %s, ptr %%addr\n", ft, value)
	}
	body.WriteString("  store volatile ptr %new, ptr %slot\n  call void @brava_rt_store_release.nr(ptr %old)\n  ret i64 0\n}")
	l.b.Mod.AddGlobal(body.String())
	d := l.debug
	address := d.unique("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)")
	symbol := "brava_debug_variant_writer_" + suffix
	expr := d.global(symbol, file, address, 0, false, 0)
	l.b.Mod.AddGlobal("@" + symbol + " = constant ptr " + fn + ", align 8, !dbg " + expr)
}

// debugInvariantCheck names the run-time check of the invariant of the
// group ti, or "" when the group states none. The name lies outside the
// `@brava_` prefix so the status pass, which runs before the definition
// exists, calls it plainly. emitDebugInvariantChecks
// defines it after the status pass, when the predicate's ABI is known.
func (l *lowerer) debugInvariantCheck(ti *check.TypeInfo) string {
	group := check.DebugGroupInvariant(l.cr, ti)
	if group == nil {
		return ""
	}
	if l.debugInvariantGroups == nil {
		l.debugInvariantGroups = map[string]*parse.GroupDecl{}
	}
	l.debugInvariantGroups[group.Name.Name] = group
	return "@brava.debug.invariant." + group.Name.Name
}

// emitDebugInvariantChecks wraps each group's compiled invariant predicate
// for the writers: true when the invariant holds. A predicate that raises
// counts as a violation; its panic is discarded and the state restored.
func (l *lowerer) emitDebugInvariantChecks(file *parse.File) {
	defined := map[string]bool{}
	for _, fn := range l.b.Mod.Funcs {
		defined[fn.Name] = true
	}
	for _, name := range sortedKeys(l.debugInvariantGroups) {
		var predicate *parse.FunctionDecl
		for _, decl := range file.Decls {
			if fd, ok := decl.(*parse.FunctionDecl); ok && fd.InvariantOf == name && fd.Name.Name == parse.GroupInvariantName(name) {
				predicate = fd
			}
		}
		entry, found := l.funcByDecl[predicate]
		if predicate == nil || !found {
			panic("lower: no compiled invariant predicate for the debug writers of group " + name)
		}
		var call string
		switch {
		case defined[entry.mangled+SuffixNR]:
			call = "  %holds = call i1 " + entry.mangled + ".nr(ptr %value)\n"
		case defined[entry.mangled]:
			call = "  %holds = call i1 " + entry.mangled + "(ptr %status, ptr %value)\n"
		default:
			panic("lower: invariant predicate " + entry.mangled + " was not emitted for the debug writers")
		}
		for _, decl := range []string{
			"void @brava_rt_panic_save_state.nr(ptr)",
			"void @brava_rt_panic_restore_state.nr(ptr)",
			"void @brava_rt_panic_discard_saved.nr(ptr, i1)",
			"void @brava_rt_panic_release_current.nr()",
		} {
			l.b.Mod.AddExtern(decl)
		}
		l.b.Mod.AddGlobal(fmt.Sprintf(`define internal i1 @brava.debug.invariant.%s(ptr %%value) {
entry:
  %%saved = alloca [%d x i8], align 8
  %%status = alloca i1
  store i1 0, ptr %%status
  call void @brava_rt_panic_save_state.nr(ptr %%saved)
%s  %%raised = load i1, ptr %%status
  br i1 %%raised, label %%failed, label %%done
failed:
  call void @brava_rt_panic_release_current.nr()
  call void @brava_rt_panic_restore_state.nr(ptr %%saved)
  ret i1 false
done:
  call void @brava_rt_panic_discard_saved.nr(ptr %%saved, i1 false)
  ret i1 %%holds
}`, name, panicStateSize, call))
	}
}

func debugEditSlot(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkEnum || debugEditScalar(ti) || debugEditWholeScalar(ti) ||
		check.DebugInlineOption(ti) || check.DebugPointerOption(ti)
}

// debugEditWholeScalar qualifies scalar locals that the debugger writes
// whole: code points, glyph subsets and 64- and 128-bit integer words.
func debugEditWholeScalar(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkChar || check.IsWord(ti) || check.IsWide(ti) ||
		ti.Kind == check.TkReal && ti.HasRealBounds && ti.FloatDigits > 0 ||
		ti.Kind == check.TkDecimal && ti.ExactLow != nil && ti.ExactHigh != nil)
}

func debugEditScalar(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkBoolean || ti.Kind == check.TkByte ||
		(ti.Kind == check.TkRange && !check.IsRangeValue(ti) && !check.IsWide(ti) && !check.IsWord(ti)))
}

// emitDebugBoundedOwnedWriters emits, for each bounded List, Set or Map
// local of counted values, the edits that can grow it: the owned List
// append, the String Set add and the Map puts, each limited to the
// local's capacity. Replacements and removals use the ordinary writers.
func (l *lowerer) emitDebugBoundedOwnedWriters(file string) {
	var lists, sets, maps []debugCollectionEdit
	for node, ti := range l.cr.LocalTypes {
		decl, local := node.(*parse.TypedVarDecl)
		if !local || !check.DebugBoundedOwned(ti) {
			continue
		}
		name, view := check.DebugLocalEditKey(decl), check.AsList(ti)
		switch view.Kind {
		case check.TkSequence:
			lists = append(lists, debugCollectionEdit{name: "list_owned_bounded_" + name, runtime: "@brava_rt_seq_edit_borrowed",
				hasValue: true, slotIndex: true, resultCapacity: view.BoundedCap})
		case check.TkSet:
			if check.DebugSetStringElement(ti) != nil {
				sets = append(sets, debugCollectionEdit{name: "set_add_string_bounded_" + name,
					runtime: "@brava_rt_set_add_seq_borrowed", resultCapacity: view.BoundedCap})
			}
		case check.TkCollection:
			maps = append(maps,
				debugCollectionEdit{name: "map_put_bounded_" + name, runtime: "@brava_rt_coll_put_persistent",
					hasValue: true, resultCapacity: 2 * view.BoundedCap},
				debugCollectionEdit{name: "map_put_owned_bounded_" + name, runtime: "@brava_rt_coll_put_borrowed",
					hasValue: true, resultCapacity: 2 * view.BoundedCap})
			if check.DebugMapRecordKey(ti) != nil && l.orderedMap(ti) {
				maps = append(maps, debugCollectionEdit{name: "map_put_record_key_bounded_" + name,
					runtime: "@brava_rt_coll_put_ordered_borrowed", hasValue: true, resultCapacity: 2 * view.BoundedCap})
			}
		}
	}
	for _, group := range [][]debugCollectionEdit{lists, sets} {
		sort.Slice(group, func(i, j int) bool { return group[i].name < group[j].name })
		if len(group) > 0 {
			l.emitDebugCollectionWriters(file, false, group)
		}
	}
	sort.Slice(maps, func(i, j int) bool { return maps[i].name < maps[j].name })
	if len(maps) > 0 {
		l.emitDebugCollectionWriters(file, true, maps)
	}
}
