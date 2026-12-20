// Package ir implements a thin builder for LLVM IR text generation.
// The builder has no dependency on libLLVM: it produces strings that
// the standard `opt` / `llc` tools can consume. The design is
// specified in llvm_compiler/07_lowering.md §1.
package ir

import (
	"fmt"
	"regexp"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
)

// Module is one LLVM IR module — corresponds to one Brava source file.
type Module struct {
	Name       string
	Triple     string
	DataLayout string
	// Features: the target's LLVM features (B2, facts.Target), carried by
	// every definition as "target-features" ("" for none).
	Features string
	Types    []string    // type declarations (raw lines)
	Globals  []string    // global constants (raw lines)
	Externs  []Signature // declarations of external functions (structured, 5.1)
	Funcs    []*Function
	// Meta: the module's numbered metadata, debug information included
	// (docs/spec/design/llvm_facts_design.md 5.1)
	Meta Metadata
	// Mode: the program's -promises mode (5.4); Lint: a promise spelled
	// outside facts is a defect the printer panics on (section 4)
	Mode Mode
	Lint bool
	// Runtime: the module is the runtime unit (R1 promises are its own)
	Runtime bool
	// CheckAlign, CheckDistinct: the helpers mode `check` calls to assert
	// an alignment and two loans' distinct cells (checkmode.go); the
	// lowerer defines them in that mode
	CheckAlign, CheckDistinct string
	// CheckNonNull: the helper mode `check` calls after a load that
	// promises `!nonnull`, with the loaded pointer.
	CheckNonNull string
	// CheckUnreachable: the helper an `unreachable` resting on C7 becomes
	// in modes `none` and `check` (it ends the process: C6); the lowerer
	// defines it in those modes
	CheckUnreachable string
	// NoReturn: the callees that never return (C6, from the runtime's
	// facts record or the unit's own derivation, and the C8 foreign
	// entries): an `unreachable` resting on C6 follows a call of one
	// (the validator)
	NoReturn map[string]bool
	// Denied: the runtime functions a unit other than the runtime never
	// calls, each with what it reads (the accessors of the layouts the
	// compiler builds, lower/rt_accessors.go: their reads are inline
	// instructions); the validator refuses a line that names one
	Denied map[string]string
	// the functions defined as text in Globals (DefinesText), read
	// incrementally
	textDefs    map[string]int // (the index of the global defining it)
	textScanned int
}

// DefinesText reports a function the module defines as text in its
// globals (a helper the lowerer writes whole: a Store primitive, a part
// function, a naked stub), as the globals stand now.
func (m *Module) DefinesText(sym string) bool {
	_, ok := m.TextBody(sym)
	return ok
}

// TextBody is the body lines (between its `define` line and its closing
// brace) of a function the module defines as text in its globals.
func (m *Module) TextBody(sym string) ([]string, bool) {
	if m.textScanned > len(m.Globals) {
		m.textDefs, m.textScanned = nil, 0 // (globals were taken out)
	}
	if m.textDefs == nil {
		m.textDefs = map[string]int{}
	}
	for ; m.textScanned < len(m.Globals); m.textScanned++ {
		for _, ln := range strings.Split(m.Globals[m.textScanned], "\n") {
			if name := textDefineName(ln); name != "" {
				m.textDefs[name] = m.textScanned
			}
		}
	}
	gi, ok := m.textDefs[sym]
	if !ok || gi >= len(m.Globals) {
		return nil, false
	}
	var body []string
	in := false
	for _, ln := range strings.Split(m.Globals[gi], "\n") {
		switch {
		case textDefineName(ln) == sym:
			in = true
		case in && strings.TrimSpace(ln) == "}":
			return body, true
		case in:
			body = append(body, ln)
		}
	}
	return nil, false // (a stale index: the globals were rewritten in place)
}

// ForgetTextDefs drops what DefinesText read (globals were rewritten or
// taken out).
func (m *Module) ForgetTextDefs() { m.textDefs, m.textScanned = nil, 0 }

// textDefineName is the symbol a `define` line defines ("" otherwise).
func textDefineName(ln string) string {
	t := strings.TrimSpace(ln)
	if !strings.HasPrefix(t, "define ") {
		return ""
	}
	at := strings.Index(t, " @")
	if at < 0 {
		return ""
	}
	rest := t[at+1:]
	if strings.HasPrefix(rest, `@"`) {
		if k := strings.Index(rest[2:], `"`); k >= 0 {
			return rest[:k+3]
		}
		return ""
	}
	if k := strings.IndexByte(rest, '('); k > 0 {
		return rest[:k]
	}
	return ""
}

// ModuleConfig holds optional configuration for module creation.
type ModuleConfig struct {
	// Target is the LLVM target triple. Defaults to "x86_64-pc-windows-msvc".
	Target string
}

// NewModule returns a module pre-populated with the x86-64 Windows MSVC
// target triple and data layout. Other targets can override Triple and
// DataLayout after construction, or pass a ModuleConfig to NewModuleWithConfig.
func NewModule(name string) *Module {
	return NewModuleWithConfig(name, ModuleConfig{})
}

// NewModuleWithConfig returns a module using the provided configuration.
func NewModuleWithConfig(name string, cfg ModuleConfig) *Module {
	triple := cfg.Target
	if triple == "" {
		triple = "x86_64-pc-windows-msvc"
	}
	layout := "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
	if strings.Contains(strings.ToLower(triple), "linux") {
		// ELF: the x86-64 System V layout (the mangling is `m:e`, not `m:w`)
		layout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
	}
	return &Module{
		Name:   name,
		Triple: triple,
		// i128:128 is the x86-64 layout llc assumes (LLVM 18+); without
		// it opt placed an i128 after an i1 at offset 8 and llc at 16, so
		// a `{i1, i128}` optional (an `@` wide range or delta, finding
		// #514) was written at one offset and read at the other.
		DataLayout: layout,
	}
}

// Function is an LLVM function definition being built.
type Function struct {
	Name          string
	Sig           Signature // linkage, result, symbol, parameters and function attributes
	Blocks        []*BasicBlock
	DebugScope    string
	DebugImplicit string
	DebugDeclares []DebugDeclare
	nextReg       int
	nextLbl       int
}

// BasicBlock is a labelled sequence of IR instructions.
type BasicBlock struct {
	Label string
	Lines []string
	// Locations parallels Lines when source positions are tracked for this block.
	Locations []string
}

type DebugDeclare struct {
	Slot, Variable, Location string
	// ValueType is set when Slot is an SSA value rather than an address.
	ValueType string
}

func (b *BasicBlock) Location(i int) string {
	if i < len(b.Locations) {
		return b.Locations[i]
	}
	return ""
}

// Append adds instructions from the same source position. Empty positions
// cover compiler-generated instructions.
func (b *BasicBlock) Append(loc string, lines ...string) {
	if loc != "" && b.Locations == nil {
		b.Locations = make([]string, len(b.Lines))
	}
	if b.Locations != nil {
		for range lines {
			b.Locations = append(b.Locations, loc)
		}
	}
	b.Lines = append(b.Lines, lines...)
}

// Builder is the currently-active insertion point. A lowering pass holds
// one Builder, switches between functions with Enter/Leave, and emits
// instructions with Emit. Register and label allocators live on the
// function, so they are shared across nested block entries.
type Builder struct {
	Mod   *Module
	Fn    *Function
	Block *BasicBlock
	// Boxes lists, in order, the heap boxes the builder made for 128-bit
	// values crossing a word slot (lower.coerce): a probe operation that
	// stores none of them frees the ones its own encoding made (phase P3).
	Boxes []Box
}

// Box is one heap box the builder made: its register and the block that
// defines it.
type Box struct {
	Reg   string
	Block *BasicBlock
}

// NewBuilder returns a builder with no active function.
func NewBuilder(m *Module) *Builder { return &Builder{Mod: m} }

// Enter switches the builder to a new or existing function. The caller
// must call StartBlock before emitting any instructions.
func (b *Builder) Enter(fn *Function) {
	b.Fn = fn
	b.Block = nil
}

// NewFunction appends a new function to the module with the given
// signature (result type and parenthesised parameter list, e.g.
// `i64 @add(i64 %x, i64 %y)`). The caller typically follows with
// StartBlock("entry").
func (b *Builder) NewFunction(sig, name string) *Function {
	return b.NewFunctionSig(MustSignature(sig), name)
}

// NewFunctionSig is NewFunction with a structured signature (its
// promises attached as facts values, docs/spec/design/llvm_facts_design.md 5.1).
func (b *Builder) NewFunctionSig(sig Signature, name string) *Function {
	fn := &Function{Name: name, Sig: sig.Clone()}
	b.Mod.Funcs = append(b.Mod.Funcs, fn)
	b.Enter(fn)
	return fn
}

// StartBlock appends a new basic block with the given label (or a
// fresh generated label if empty) and makes it the builder's current
// insertion point.
func (b *Builder) StartBlock(label string) *BasicBlock {
	if label == "" {
		label = b.FreshLabel("bb")
	}
	blk := &BasicBlock{Label: label}
	b.Fn.Blocks = append(b.Fn.Blocks, blk)
	b.Block = blk
	return blk
}

// Emit appends one instruction line to the current block. The line is
// automatically indented by two spaces. Callers format the instruction
// body themselves.
func (b *Builder) Emit(format string, args ...any) {
	if b.Block == nil {
		panic("ir: Emit without a current block")
	}
	b.Block.Lines = append(b.Block.Lines, "  "+fmt.Sprintf(format, args...))
}

// FreshReg returns a new unique register name for the current function,
// in the form `%N`.
func (b *Builder) FreshReg() string {
	n := b.Fn.nextReg
	b.Fn.nextReg++
	return fmt.Sprintf("%%%d", n)
}

// FreshLabel returns a new unique label name for the current function,
// using the given prefix.
func (b *Builder) FreshLabel(prefix string) string {
	n := b.Fn.nextLbl
	b.Fn.nextLbl++
	if k := len(prefix); k > 0 && prefix[k-1] >= '0' && prefix[k-1] <= '9' {
		// a prefix ending in a digit is kept apart from the counter:
		// `image_case1` + 921 and `image_case19` + 21 would be one label
		return fmt.Sprintf("%s_%d", prefix, n)
	}
	return fmt.Sprintf("%s%d", prefix, n)
}

// AddExtern adds a declaration to the module's extern block, written as
// its signature's text (without the `declare` keyword). One declaration
// per symbol: two with the same symbol but other parameter register
// names (%t vs %c) are the same declaration.
func (m *Module) AddExtern(decl string) {
	m.AddExternSig(MustSignature(decl))
}

// AddExternSig adds a structured declaration, once per symbol.
func (m *Module) AddExternSig(s Signature) {
	if m.HasExtern(s.Name) {
		return
	}
	m.Externs = append(m.Externs, s)
}

// HasExtern reports whether the module declares the symbol (with its `@`).
func (m *Module) HasExtern(name string) bool {
	for _, ext := range m.Externs {
		if ext.Name == name {
			return true
		}
	}
	return false
}

// RemoveExtern removes a previously added declaration of the symbol (with
// its `@`): a function forward-declared and later defined, which LLVM
// would refuse as a redefinition.
func (m *Module) RemoveExtern(name string) {
	for i, ext := range m.Externs {
		if ext.Name == name {
			m.Externs = append(m.Externs[:i], m.Externs[i+1:]...)
			return
		}
	}
}

// AddGlobal adds a module-level global constant line to the module.
// The caller writes the full line (e.g. `@foo = constant i32 42`).
func (m *Module) AddGlobal(line string) {
	m.Globals = append(m.Globals, line)
}

// AddTypeDecl adds a `%Name = type {...}` line at the top of the module.
func (m *Module) AddTypeDecl(line string) {
	m.Types = append(m.Types, line)
}

// String serialises the module to LLVM IR text. The format follows
// llvm_compiler/07_lowering.md §2.
func (m *Module) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "; Brava — %s\n", m.Name)
	fmt.Fprintf(&b, "target triple = %q\n", m.Triple)
	fmt.Fprintf(&b, "target datalayout = %q\n\n", m.DataLayout)

	if len(m.Types) > 0 {
		b.WriteString("; Type declarations\n")
		for _, t := range m.Types {
			b.WriteString(t)
			b.WriteString("\n")
		}
		b.WriteString("\n")
	}
	var groups attrGroups
	if len(m.Externs) > 0 {
		b.WriteString("; Externs\n")
		for _, e := range m.Externs {
			m.lintSig(e)
			if m.Lint {
				if err := m.validateSig(e); err != nil {
					panic(fmt.Sprintf("ir: validator: %s: %v", e.Name, err))
				}
			}
			b.WriteString("declare ")
			b.WriteString(e.text(false, m.promiseTexts))
			attrs := e.fnAttrs(m.promiseTexts)
			if BravaSymbol(e.Name) {
				attrs = append(attrs, m.promiseTexts([]facts.Promise{facts.NoUnwind()})...)
			}
			if g := groups.ref(attrs); g != "" {
				b.WriteString(" " + g)
			}
			b.WriteString("\n")
		}
		b.WriteString("\n")
	}
	if len(m.Globals) > 0 {
		b.WriteString("; Globals\n")
		for _, g := range m.Globals {
			lines := strings.Split(m.defineAttrs(g), "\n")
			var out []string
			body, naked := false, false
			var name string
			var labels []string
			var blocks [][]string
			defs := map[string]string{}
			for _, ln := range lines {
				// a text-defined function's accesses are asserted in mode
				// check like a built function's (checkmode.go)
				switch {
				case strings.HasPrefix(ln, "define "):
					body, naked = true, strings.Contains(ln, " naked")
					name, labels, blocks = textDefineName(ln), []string{"entry"}, [][]string{nil}
					defs = map[string]string{}
				case ln == "}":
					body = false
					if m.Lint {
						if err := m.validateUnreachable(name, naked, labels, blocks); err != nil {
							panic(fmt.Sprintf("ir: validator: %s: %v", name, err))
						}
					}
				case body && strings.HasSuffix(strings.TrimSpace(ln), ":") && !strings.HasPrefix(ln, " "):
					lab := strings.TrimSuffix(strings.TrimSpace(ln), ":")
					if len(labels) == 1 && labels[0] == "entry" && len(blocks[0]) == 0 {
						labels, blocks = labels[:0], blocks[:0]
					}
					labels, blocks = append(labels, lab), append(blocks, nil)
				case body:
					blocks[len(blocks)-1] = append(blocks[len(blocks)-1], ln)
					// (a text body defines each address before the
					// accesses through it)
					tbaaDefs(defs, ln)
					if m.Lint {
						if err := m.validateTbaa(ln, defs); err != nil {
							panic(fmt.Sprintf("ir: validator: %s: %v: %s", name, err, strings.TrimSpace(Plain(ln))))
						}
						if err := m.validateDenied(ln); err != nil {
							panic(fmt.Sprintf("ir: validator: %s: %v: %s", name, err, strings.TrimSpace(Plain(ln))))
						}
					}
					if !naked {
						out = append(out, m.textChecks(ln)...)
					}
				}
				out = append(out, m.resolve(ln))
			}
			b.WriteString(strings.Join(out, "\n"))
			b.WriteString("\n")
		}
		b.WriteString("\n")
	}
	linux := strings.Contains(strings.ToLower(m.Triple), "linux")
	for _, fn := range m.Funcs {
		// "no-builtins": a Brava module links no C library (D-RC-19), so
		// LLVM must not turn a copy or fill loop into a call of memcpy or
		// memset (an inline block's element copy into a result slot did:
		// `undefined symbol: memcpy` at the link).
		// A Linux function keeps a frame pointer: the call chain of a
		// panic is read by walking the saved frame pointers (brava.stack_capture).
		m.lintSig(fn.Sig)
		if m.Lint {
			m.validateFn(fn)
		}
		attrs := append(fn.Sig.fnAttrs(m.promiseTexts), "\"no-builtins\"")
		// nounwind (L5: a panic is a status return; no foreign exception
		// is unwound through a Brava frame, design 3.5) and the unwind
		// table it would otherwise drop: the stack capture and the
		// platform's search phase walk every frame
		attrs = append(attrs, m.promiseTexts([]facts.Promise{facts.NoUnwind()})...)
		attrs = append(attrs, "uwtable")
		if m.Features != "" {
			attrs = append(attrs, m.featuresAttr())
		}
		if linux {
			attrs = append(attrs, "\"frame-pointer\"=\"all\"")
		} else {
			attrs = append(attrs, ProbeStackAttr)
		}
		line := "define " + fn.Sig.text(false, m.promiseTexts) + " " + groups.ref(attrs)
		if fn.DebugScope != "" {
			line += " !dbg " + fn.DebugScope
		}
		fmt.Fprintf(&b, "%s {\n", line)
		for _, blk := range fn.Blocks {
			fmt.Fprintf(&b, "%s:\n", blk.Label)
			for i, ln := range blk.Lines {
				if blk.Label == "entry" && i == len(blk.Lines)-1 {
					for _, v := range fn.DebugDeclares {
						if v.ValueType == "" {
							fmt.Fprintf(&b, "  #dbg_declare(ptr %s, %s, !DIExpression(), %s)\n", v.Slot, v.Variable, v.Location)
						} else {
							fmt.Fprintf(&b, "  #dbg_value(%s %s, %s, !DIExpression(), %s)\n", v.ValueType, v.Slot, v.Variable, v.Location)
						}
					}
				}
				loc := blk.Location(i)
				if loc == "" {
					loc = fn.DebugImplicit
				}
				for _, c := range m.checksAt(fn, blk, i, ln) {
					if loc != "" {
						c += ", !dbg " + loc
					}
					b.WriteString(c)
					b.WriteString("\n")
				}
				ln = m.resolve(ln)
				code, comment, _ := strings.Cut(ln, " ; p6.")
				if loc != "" && !strings.HasPrefix(strings.TrimSpace(code), ";") {
					ln = code + ", !dbg " + loc
					if comment != "" {
						ln += " ; p6." + comment
					}
				}
				b.WriteString(ln)
				b.WriteString("\n")
				for _, c := range m.checksAfter(fn, blk.Lines[i]) {
					if loc != "" {
						c += ", !dbg " + loc
					}
					b.WriteString(c)
					b.WriteString("\n")
				}
			}
		}
		b.WriteString("}\n\n")
	}
	for _, ln := range groups.lines() {
		b.WriteString(ln)
		b.WriteString("\n")
	}
	for _, md := range m.Meta.Lines() {
		b.WriteString(md)
		b.WriteString("\n")
	}
	// Note: _fltused for MSVC floating-point is provided by runtime.obj.
	// Do NOT emit it here — it would cause a duplicate-symbol link error.
	out := b.String()
	if err := m.validateFeatures(out); err != nil {
		panic("ir: validator: " + err.Error())
	}
	return out
}

// validateFeatures checks B2 (docs/spec/design/llvm_facts_design.md section 8) over the
// printed module: with a target, every definition carries its features,
// and no line names other features.
func (m *Module) validateFeatures(text string) error {
	if m.Features == "" {
		return nil
	}
	want := m.featuresAttr()
	lines := strings.Split(text, "\n")
	grouped := map[string]bool{} // the attribute groups carrying the features
	for _, ln := range lines {
		if strings.Contains(ln, `"target-features"=`) && !strings.Contains(ln, want) {
			return fmt.Errorf("B2: target features other than the target's: %s", ln)
		}
		if mm := vAttrGroup.FindStringSubmatch(ln); mm != nil && strings.Contains(ln, want) {
			grouped[mm[1]] = true
		}
	}
	for _, ln := range lines {
		if !strings.HasPrefix(ln, "define ") || strings.Contains(ln, want) {
			continue
		}
		ok := false
		for _, g := range vGroupRef.FindAllStringSubmatch(ln[strings.LastIndex(ln, ")"):], -1) {
			ok = ok || grouped[g[1]]
		}
		if !ok {
			return fmt.Errorf("B2: a definition without the target's features: %s", ln)
		}
	}
	return nil
}

var (
	vAttrGroup = regexp.MustCompile(`^attributes (#\d+) = \{`)
	vGroupRef  = regexp.MustCompile(`(#\d+)\b`)
)

// defineAttrs marks each function a global text defines (a helper
// written whole) as Module.String marks every builder function:
// "no-builtins" (no C library is linked, so no loop may become a memcpy /
// memset call) and the target's "target-features" (B2).
func (m *Module) defineAttrs(g string) string {
	if !strings.Contains(g, "define ") {
		return g
	}
	var out strings.Builder
	linux := strings.Contains(strings.ToLower(m.Triple), "linux")
	for _, ln := range strings.SplitAfter(g, "\n") {
		t := strings.TrimLeft(ln, " ")
		if strings.HasPrefix(t, "define ") && strings.HasSuffix(strings.TrimRight(ln, "\n"), " {") {
			// attributes go before a personality clause, which ends the head
			at := func() int {
				if j := strings.Index(ln, " personality "); j >= 0 {
					return j
				}
				return strings.LastIndex(ln, " {")
			}
			i := at()
			if (strings.HasSuffix(strings.TrimRight(ln, "\n"), ") {") || strings.Contains(ln, ") personality ")) && !strings.Contains(ln, "no-builtins") {
				ln = ln[:i] + " \"no-builtins\"" + ln[i:]
				i = at()
			}
			if m.Features != "" && !strings.Contains(ln, `"target-features"`) {
				ln = ln[:i] + " " + m.featuresAttr() + ln[i:]
				i = at()
			}
			// a Windows definition probes a large frame through the compiler's
			// own routine, never the platform's __chkstk (ProbeStackAttr)
			if !linux && !strings.Contains(ln, " naked ") && !strings.Contains(ln, `"probe-stack"`) {
				ln = ln[:i] + " " + ProbeStackAttr + ln[i:]
				i = at()
			}
			// every definition but a naked stub has its unwind table and,
			// but a foreign entry's SEH scope (ForeignEntryAttr), nounwind
			if !strings.Contains(ln, " naked ") && !strings.Contains(ln, " uwtable") {
				add := " uwtable"
				if !strings.Contains(ln, ForeignEntryAttr) && !strings.Contains(ln, "nounwind") {
					add += " " + Mark(facts.NoUnwind())
				}
				ln = ln[:i] + add + ln[i:]
			}
		}
		out.WriteString(ln)
	}
	return out.String()
}

// StackProbeSymbol is the routine every Windows function calls to probe a
// frame of a page or more, in place of the platform's `__chkstk`: a naked
// helper the runtime's entry unit defines (lower.emitStackProbe), kept by
// the link (lower.keepList). Nothing delivered calls code that Brava did
// not compile (#2700).
const StackProbeSymbol = "brava_stack_probe"

// ProbeStackAttr is the function attribute that names it: LLVM's code
// generator reads the value as the probe routine's name and calls it, with
// the frame size in RAX, as it would call `__chkstk`.
const ProbeStackAttr = `"probe-stack"="` + StackProbeSymbol + `"`

// ForeignEntryAttr marks a foreign entry's SEH scope (a callback's
// trampoline, a C export's entry: lower.foreignEntry): its invoke unwinds
// to the scope's catchswitch, so it is the one definition without
// nounwind.
const ForeignEntryAttr = `"brava-foreign-entry"`

// BravaSymbol reports whether a declared symbol is a Brava or runtime
// function (`@brava_...`), never a foreign one: nounwind holds for it
// (L5), never for a foreign declaration.
func BravaSymbol(name string) bool {
	return strings.HasPrefix(strings.Trim(strings.TrimPrefix(name, "@"), `"`), "brava_")
}

// featuresAttr is the "target-features" attribute of the module's target.
func (m *Module) featuresAttr() string {
	return `"target-features"="` + m.Features + `"`
}

// LoadSource is what a load reads (docs/spec/design/llvm_facts_design.md section 4, a
// promise's Provenance): the facts a promise on the load may rest on
// depend on it (a frame slot carries none, section 2.2 L1).
type LoadSource int

const (
	LoadUnknown LoadSource = iota
	LoadSlot               // a frame slot (an alloca)
	LoadParam              // a `mutable` parameter's cell
	LoadField              // a field of a Box value
	LoadElement            // an element of a Box value
	LoadRuntime            // runtime raw memory (R1)
)

// Load is one load instruction, as structured values: its result
// register, its physical type, its address, what the address is and the
// Brava type of the loaded value when known (the facts a load promise
// rests on: docs/spec/design/llvm_facts_design.md 3.4).
type Load struct {
	Dst, Ty, Addr string
	Volatile      bool
	Atomic        string // the ordering of an atomic load ("" for none)
	Align         string // the alignment operand (a promise reference or `align N`), "" for none
	From          LoadSource
	Type          *check.TypeInfo // the Brava type of the loaded value, when known
	Promises      []string        // metadata attachments (promise references), each `!kind !N`
}

// LoadLine is a load's instruction text (without the indentation).
func LoadLine(ld Load) string {
	var b strings.Builder
	b.WriteString(ld.Dst + " = load ")
	if ld.Atomic != "" {
		b.WriteString("atomic ")
	}
	if ld.Volatile {
		b.WriteString("volatile ")
	}
	b.WriteString(ld.Ty + ", ptr " + ld.Addr)
	if ld.Atomic != "" {
		b.WriteString(" " + ld.Atomic)
	}
	if ld.Align != "" {
		b.WriteString(", " + ld.Align)
	}
	for _, p := range ld.Promises {
		b.WriteString(", " + p)
	}
	return b.String()
}

// EmitLoad emits a load (docs/spec/design/llvm_facts_design.md 5.1): the one emitter of the
// loads the builder writes (a whole helper written as text keeps its own).
func (b *Builder) EmitLoad(ld Load) {
	b.Emit("%s", LoadLine(ld))
}
