package lower

import (
	"fmt"
	"path/filepath"
	"slices"
	"sort"
	"strings"

	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

type debugInfo struct {
	meta         *ir.Metadata // the module's registry, where the nodes live
	interned     map[string]string
	decls        map[*parse.FunctionDecl]debugDecl
	functions    map[*ir.Function]debugDecl
	globals      []string
	unit         string
	signature    string
	inlineFrames map[*parse.FunctionDecl]debugFrame
	scopeCopies  map[*oir.ScopeCopy]debugFrame
	optimized    bool
}

type debugDecl struct {
	file, pkg, name string
	line            int
}

func newDebugInfo(m *ir.Module, pkg *parse.Package, externs []ExternPkg, opts Options) *debugInfo {
	d := &debugInfo{
		meta:         &m.Meta,
		interned:     map[string]string{},
		decls:        map[*parse.FunctionDecl]debugDecl{},
		functions:    map[*ir.Function]debugDecl{},
		inlineFrames: map[*parse.FunctionDecl]debugFrame{},
		scopeCopies:  map[*oir.ScopeCopy]debugFrame{},
		optimized:    opts.DebugOptimized,
	}
	d.indexPackage(pkg)
	for _, ext := range externs {
		d.indexPackage(ext.Pkg)
	}
	file := d.file(pkg.Files[0].Name)
	producer := opts.DebugProducer
	if producer == "" {
		producer = "bravac"
	}
	d.unit = d.add(fmt.Sprintf("distinct !DICompileUnit(language: DW_LANG_C, file: %s, producer: %s, isOptimized: %t, runtimeVersion: 0, emissionKind: FullDebug)", file, debugQuote(producer), d.optimized))
	d.signature = d.add("!DISubroutineType(types: !{null})")
	return d
}

func (d *debugInfo) indexPackage(pkg *parse.Package) {
	for _, f := range pkg.Files {
		var index func(parse.Node, string)
		index = func(node parse.Node, prefix string) {
			switch n := node.(type) {
			case *parse.FunctionDecl:
				name := prefix + n.Name.Name
				d.decls[n] = debugDecl{file: f.Name, pkg: pkg.Name, name: name}
				if n.Body == nil {
					return
				}
				oir.Walk(n.Body, func(child parse.Node) bool {
					if nested, ok := child.(*parse.NestedFuncStmt); ok {
						index(nested.Decl, name+".")
						return false
					}
					return true
				})
			case *parse.ClassDecl:
				for _, child := range n.Public {
					index(child, prefix+n.Name.Name+".")
				}
				for _, child := range n.Private {
					index(child, prefix+n.Name.Name+".")
				}
			default:
				parse.Walk(node, func(child parse.Node) {
					if fn, ok := child.(*parse.FunctionDecl); ok {
						if _, indexed := d.decls[fn]; !indexed {
							index(fn, prefix)
						}
					}
				})
			}
		}
		for _, node := range f.Decls {
			index(node, "")
		}
	}
}

func debugQuote(s string) string {
	var out strings.Builder
	out.WriteByte('"')
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < 32 || c >= 127 || c == '"' || c == '\\' {
			fmt.Fprintf(&out, "\\%02X", c)
		} else {
			out.WriteByte(c)
		}
	}
	out.WriteByte('"')
	return out.String()
}

// add registers a node in the module's one metadata registry
// (docs/spec/design/llvm_facts_design.md 5.1) and gives its reference.
func (d *debugInfo) add(node string) string {
	return d.meta.Add(node)
}

func (d *debugInfo) unique(node string) string {
	if id, ok := d.interned[node]; ok {
		return id
	}
	id := d.add(node)
	d.interned[node] = id
	return id
}

func (d *debugInfo) file(name string) string {
	if abs, err := filepath.Abs(name); err == nil {
		name = abs
	}
	return d.unique(fmt.Sprintf("!DIFile(filename: %s, directory: %s)", debugQuote(filepath.Base(name)), debugQuote(filepath.ToSlash(filepath.Dir(name)))))
}

func (d *debugInfo) location(scope string, line, column int) string {
	return d.unique(fmt.Sprintf("!DILocation(line: %d, column: %d, scope: %s)", line, column, scope))
}

type debugBlock struct {
	span   parse.Span
	scope  string
	parent string
}

type debugFrame struct {
	file      string
	scope     string
	blocks    []debugBlock
	inlinedAt string
}

func (e *oirEmitter) debugFunction() func(p6Site) string {
	l, d := e.l, e.l.debug
	if d == nil {
		return nil
	}
	decl, ok := d.decls[e.fd]
	if !ok {
		return nil
	}
	line, _ := l.sourcePosition(decl.file, parse.NodeSpan(e.fd).Start)
	if line == 0 {
		return nil
	}
	decl.line = line
	fn := e.fn
	d.functions[fn] = decl
	fn.DebugScope = d.add("")
	fn.DebugImplicit = d.location(fn.DebugScope, 0, 0)
	frame := d.lexicalFrame(l, e.fd, decl.file, fn.DebugScope)
	e.debugLocals(frame)
	return func(site p6Site) string {
		var n parse.Node
		var call *oir.InlineCall
		var copy *oir.ScopeCopy
		switch {
		case site.in != nil:
			n, call, copy = site.in.Src, site.in.Inline, site.in.ScopeCopy
		case site.term != nil:
			n, call, copy = site.term.Src, site.term.Inline, site.term.ScopeCopy
		}
		if n == nil {
			return ""
		}
		offset := parse.NodeSpan(n).Start
		return d.frameLocation(l, d.copyScope(l, d.frameAt(l, frame, call), copy), offset, offset)
	}
}

func (d *debugInfo) lexicalFrame(l *lowerer, fn *parse.FunctionDecl, source, scope string) debugFrame {
	file := d.file(source)
	var blocks []debugBlock
	oir.Walk(fn.Body, func(node parse.Node) bool {
		if _, nested := node.(*parse.NestedFuncStmt); nested {
			return false
		}
		if block, ok := node.(*parse.Block); ok && block != fn.Body {
			blocks = append(blocks, debugBlock{span: block.Span})
		}
		return true
	})
	sort.SliceStable(blocks, func(i, j int) bool {
		a, b := blocks[i].span, blocks[j].span
		return a.Start < b.Start || (a.Start == b.Start && a.End > b.End)
	})
	var parents []debugBlock
	for i := range blocks {
		block := &blocks[i]
		for len(parents) != 0 && block.span.End > parents[len(parents)-1].span.End {
			parents = parents[:len(parents)-1]
		}
		parent := scope
		if len(parents) != 0 {
			parent = parents[len(parents)-1].scope
		}
		block.parent = parent
		line, col := l.sourcePosition(source, block.span.Start)
		block.scope = d.add(fmt.Sprintf("distinct !DILexicalBlock(scope: %s, file: %s, line: %d, column: %d)", parent, file, line, col))
		parents = append(parents, *block)
	}
	return debugFrame{file: source, scope: scope, blocks: blocks}
}

// LLDB resolves one source breakpoint per lexical block. A consumer
// emitted for multiple cleanup contexts needs a distinct block and
// variable scope for each copy.
func (d *debugInfo) copyScope(l *lowerer, frame debugFrame, copy *oir.ScopeCopy) debugFrame {
	if copy == nil {
		return frame
	}
	if cached, ok := d.scopeCopies[copy]; ok {
		return cached
	}
	frame = d.copyScope(l, frame, copy.Parent)
	frame.blocks = slices.Clone(frame.blocks)
	file := d.file(frame.file)
	scopes := map[string]string{}
	for i := range frame.blocks {
		block := &frame.blocks[i]
		if block.span.Start < copy.Span.Start || block.span.End > copy.Span.End {
			continue
		}
		if parent, ok := scopes[block.parent]; ok {
			block.parent = parent
		}
		old := block.scope
		line, col := l.sourcePosition(frame.file, block.span.Start)
		block.scope = d.add(fmt.Sprintf("distinct !DILexicalBlock(scope: %s, file: %s, line: %d, column: %d)", block.parent, file, line, col))
		scopes[old] = block.scope
	}
	d.scopeCopies[copy] = frame
	return frame
}

func (d *debugInfo) frameAt(l *lowerer, root debugFrame, call *oir.InlineCall) debugFrame {
	if call == nil {
		return root
	}
	decl, ok := d.decls[call.Decl]
	if !ok {
		return root
	}
	frame, ok := d.inlineFrames[call.Decl]
	if !ok {
		line, _ := l.sourcePosition(decl.file, parse.NodeSpan(call.Decl).Start)
		file := d.file(decl.file)
		parent := file
		if decl.pkg != "" {
			parent = d.unique(fmt.Sprintf("!DINamespace(name: %s, scope: null)", debugQuote(decl.pkg)))
		}
		scope := d.add(fmt.Sprintf("distinct !DISubprogram(name: %s, scope: %s, file: %s, line: %d, type: %s, scopeLine: %d, spFlags: DISPFlagDefinition, unit: %s)",
			debugQuote(decl.name), parent, file, line, d.signature, line, d.unit))
		frame = d.lexicalFrame(l, call.Decl, decl.file, scope)
		d.inlineFrames[call.Decl] = frame
	}
	at := parse.NodeSpan(call.At).Start
	caller := d.frameAt(l, root, call.Parent)
	frame.inlinedAt = d.frameLocation(l, caller, at, at)
	return frame
}

func (d *debugInfo) frameLocation(l *lowerer, f debugFrame, pos, scopePos int) string {
	line, col := l.sourcePosition(f.file, pos)
	scope := f.scopeAt(scopePos)
	if f.inlinedAt != "" {
		return d.unique(fmt.Sprintf("!DILocation(line: %d, column: %d, scope: %s, inlinedAt: %s)", line, col, scope, f.inlinedAt))
	}
	return d.location(scope, line, col)
}

func (f debugFrame) scopeAt(offset int) string {
	for i := len(f.blocks) - 1; i >= 0; i-- {
		if block := f.blocks[i]; block.span.Start <= offset && offset < block.span.End {
			return block.scope
		}
	}
	return f.scope
}

func (d *debugInfo) finish(m *ir.Module) {
	for _, fn := range m.Funcs {
		decl, ok := d.functions[fn]
		if !ok {
			continue
		}
		file := d.file(decl.file)
		scope := file
		if decl.pkg != "" {
			scope = d.unique(fmt.Sprintf("!DINamespace(name: %s, scope: null)", debugQuote(decl.pkg)))
		}
		flags := "DISPFlagDefinition"
		if d.optimized {
			flags += " | DISPFlagOptimized"
		}
		link := strings.Trim(strings.TrimPrefix(p6Sym(fn), "@"), "\"")
		d.meta.Set(fn.DebugScope, fmt.Sprintf("distinct !DISubprogram(name: %s, linkageName: %s, scope: %s, file: %s, line: %d, type: %s, scopeLine: %d, spFlags: %s, unit: %s)", debugQuote(decl.name), debugQuote(link), scope, file, decl.line, d.signature, decl.line, flags, d.unit))
	}
	if len(d.globals) != 0 {
		list := d.unique("!{" + strings.Join(d.globals, ", ") + "}")
		d.meta.Set(d.unit, strings.TrimSuffix(d.meta.Get(d.unit), ")")+", globals: "+list+")")
	}
	dwarf := d.add("!{i32 2, !\"Dwarf Version\", i32 5}")
	version := d.add("!{i32 2, !\"Debug Info Version\", i32 3}")
	m.Meta.Named("!llvm.dbg.cu = !{" + d.unit + "}")
	m.Meta.Named("!llvm.module.flags = !{" + dwarf + ", " + version + "}")
}

func (d *debugInfo) global(name, file, typ string, line int, local bool, offset int) string {
	location := "!DIExpression()"
	if offset != 0 {
		location = fmt.Sprintf("!DIExpression(DW_OP_plus_uconst, %d)", offset)
	}
	return d.globalLocation(name, file, typ, line, local, location)
}

func (d *debugInfo) globalLocation(name, file, typ string, line int, local bool, location string) string {
	id := d.add(fmt.Sprintf("distinct !DIGlobalVariable(name: %s, scope: %s, file: %s, line: %d, type: %s, isLocal: %t, isDefinition: true)",
		debugQuote(name), d.unit, file, line, typ, local))
	expr := d.add(fmt.Sprintf("!DIGlobalVariableExpression(var: %s, expr: %s)", id, location))
	d.globals = append(d.globals, expr)
	return expr
}

// globalPieces describes one global variable whose value is the
// composition of several constant expressions (DW_OP_LLVM_fragment pieces).
func (d *debugInfo) globalPieces(name, file, typ string, line int, local bool, exprs []string) {
	id := d.add(fmt.Sprintf("distinct !DIGlobalVariable(name: %s, scope: %s, file: %s, line: %d, type: %s, isLocal: %t, isDefinition: true)",
		debugQuote(name), d.unit, file, line, typ, local))
	for _, location := range exprs {
		d.globals = append(d.globals, d.add(fmt.Sprintf("!DIGlobalVariableExpression(var: %s, expr: %s)", id, location)))
	}
}

// cloneFunction gives a stack-check twin its own subprogram. LLVM forbids
// using one distinct DISubprogram on two definitions.
func (d *debugInfo) cloneFunction(from, to *ir.Function) {
	if from.DebugScope == "" {
		return
	}
	d.functions[to] = d.functions[from]
	to.DebugScope = d.add("")
	refs := map[string]string{from.DebugScope: to.DebugScope}
	var clone func(string) string
	clone = func(ref string) string {
		if ref == "" || ref == "null" {
			// no scope (a node whose scope is null) has nothing to clone
			return ref
		}
		if id, ok := refs[ref]; ok {
			return id
		}
		node := d.meta.Get(ref)
		prefix, tail, _ := strings.Cut(node, "scope: ")
		scope, end, _ := strings.Cut(tail, ",")
		suffix := "," + end
		if end == "" {
			scope = strings.TrimSuffix(scope, ")")
			suffix = ")"
		}
		id := d.add(prefix + "scope: " + clone(scope) + suffix)
		refs[ref] = id
		return id
	}
	to.DebugImplicit = clone(from.DebugImplicit)
	for _, v := range from.DebugDeclares {
		v.Variable, v.Location = clone(v.Variable), clone(v.Location)
		to.DebugDeclares = append(to.DebugDeclares, v)
	}
	for _, b := range to.Blocks {
		for i, loc := range b.Locations {
			b.Locations[i] = clone(loc)
		}
	}
}
