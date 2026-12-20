// Package facts is the one place a promise to LLVM is made
// (docs/spec/design/llvm_facts_design.md sections 0, 2, 3 and 4).
//
// A promise is something LLVM may assume: a parameter, result or function
// attribute, load metadata, an instruction flag (`inbounds`, `nsw`), an
// explicit alignment, `unreachable`. A false one makes the program
// undefined, so each is the image of a fact of the design's section 2 by a
// row of its section 3, and only this package constructs one: a Promise's
// fields are unexported, and every constructor names the fact it rests
// on. The IR builder (lower/ir) accepts attributes and metadata only as
// Promise, Hint or AbiRule values, and a print-time lint (Lint) refuses a
// promise spelled in emitted text that no value accounts for.
//
// Hints change only time and size (`noinline`, `!prof`); ABI rules are
// calling-convention requirements (`zeroext`). Neither is a promise, and
// each has its own constructor here too, so that every word the printer
// writes after a signature or on an instruction is accounted for.
package facts

import (
	"fmt"
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Fact names a row of the design's table 2.2. A promise is emitted only
// with the fact it rests on.
type Fact string

const (
	L1 Fact = "L1" // a Box value is non-null and 8-aligned
	L2 Fact = "L2" // no Brava value is undef or poison (F1a)
	L3 Fact = "L3" // a bound value lies in its type's set (proof; V1 only)
	L4 Fact = "L4" // a Box value's payload is at least size(T) bytes, 8-aligned
	L5 Fact = "L5" // a panic is a status return; nothing unwinds through a Brava frame
	L6 Fact = "L6" // a seq's own words and its element slots are different bytes
	I1 Fact = "I1" // an integer expression lies in its computed interval (proof)
	C1 Fact = "C1" // a `mutable` parameter is the only access path to the caller's slot
	C4 Fact = "C4" // a function symbol raises no panic
	C5 Fact = "C5" // a function is a raise entry
	C6 Fact = "C6" // a function never returns
	C7 Fact = "C7" // a point is unreachable
	C8 Fact = "C8" // a foreign entry never returns (trusted, a closed list)
	V1 Fact = "V1" // the program meets R-00-VERIFY-11
	B1 Fact = "B1" // statically linked; only declared gateways import
	B2 Fact = "B2" // the target: triple and features
	B3 Fact = "B3" // a foreign signature's integer signedness and width
	R1 Fact = "R1" // runtime raw-memory code stays in its allocations (trusted)
	S1 Fact = "S1" // a frame's read of the stack-bound word gives its own stack's bound
	// Typed is the alignment LLVM implies for a typed access whatever the
	// lowerer says (the "irreducible" promises of mode `none`, 5.4): an
	// access of an ABI type at its own ABI alignment.
	Typed Fact = "typed"
	// Width is a flag that holds by the operands' widths alone: an add or
	// mul of values zero-extended into a type twice as wide cannot wrap.
	// LLVM derives it itself (known bits), so mode `none` keeps it.
	Width Fact = "width"
	// CountedLoop is the counter of a counted loop (a range `for`): it is
	// incremented only while it is not the last value, so the increment
	// stays between the range's bounds and does not wrap. The shape of the
	// emitted control flow states it (an `icmp eq` of the counter, or of the
	// trip counter, against its last value guards the block of the add),
	// in every build.
	CountedLoop Fact = "K1"
	// Naked is the terminator of a naked function, whose body is one
	// inline asm that ends every path itself (`ret`, `jmp`, `ud2`): LLVM
	// requires the terminator, and no call may stand before it. Mode
	// `none` keeps it.
	Naked Fact = "naked"
)

// Class is what a fact rests on.
type Class int

const (
	Structural Class = iota // how the compiler represents and moves values
	Proof                   // the proof (V1)
	Trusted                 // a reviewed claim (R1, C8)
)

// ClassOf is the class of a fact.
func ClassOf(f Fact) Class {
	switch f {
	case L3, I1, V1:
		return Proof
	case R1, C8:
		return Trusted
	}
	return Structural
}

// Rep is a value's representation (design 2.1). The lowerer decides it
// (repOf, which reads lowerer state); this package only receives it.
type Rep int

const (
	RepUnknown Rep = iota
	Box            // pointer to a Store value: header at -16/-8, payload behind
	Word           // a machine word carried in a ptr, no object
	FnRecord       // pointer to a {code, env} record
	Poly           // an erased type-parameter ptr: a Box or a word
	Scalar         // an integer, enum, Byte, Char, Boolean or Real
	Opt            // a {i1, T} scalar optional
	OptBox         // an @T of a Box kind; null is NONE
	Aggregate      // multi-result tuples, Range(T) pairs
	Raw            // a runtime raw address
)

func (r Rep) String() string {
	return [...]string{"unknown", "Box", "Word", "FnRecord", "Poly", "Scalar", "Opt", "OptBox", "Aggregate", "Raw"}[r]
}

// LoadSource is where a loaded address comes from (5.3: the validator
// checks load metadata never sits on an address tracing to an alloca).
type LoadSource int

const (
	FromUnknown LoadSource = iota
	FromSlot               // a frame slot (an alloca)
	FromParam              // a `mutable` parameter's cell
	FromField              // a field of a Box value
	FromElement            // an element of a Box value
	FromRuntime            // runtime raw memory (R1)
	FromStatic             // a static global's storage
)

// Provenance is where a promise was made: what the validator compares
// with independent ground truth (5.3).
type Provenance struct {
	Node   parse.Node
	Type   *check.TypeInfo
	Rep    Rep
	Source LoadSource
	Param  int // the parameter's index, -1 for none
}

// Promise is one promise: its spelling, the fact it rests on, and where it
// was made. Only this package makes one; the zero Promise is refused by
// the builder.
type Promise struct {
	text string
	why  Fact
	at   Provenance
}

// Text is the promise's spelling in the IR.
func (p Promise) Text() string { return p.text }

// Why is the fact the promise rests on.
func (p Promise) Why() Fact { return p.why }

// At is where the promise was made.
func (p Promise) At() Provenance { return p.at }

// Zero reports the zero Promise (made by no constructor).
func (p Promise) Zero() bool { return p.text == "" }

func (p Promise) String() string { return fmt.Sprintf("%s (%s)", p.text, p.why) }

// Irreducible reports a promise mode `none` keeps (design 5.4): one LLVM
// would make whatever the lowerer says (a typed access's own alignment, a
// static layout's inbounds) or that the code's shape already states
// (`unreachable` after a call that never returns).
func (p Promise) Irreducible() bool {
	return Irreducible(p.why, p.text)
}

// Irreducible is Promise.Irreducible on a promise's fact and spelling, as
// a line carries them (lower/ir's references).
func Irreducible(why Fact, text string) bool {
	return why == Typed || why == Width || (text == "unreachable" && (why == C6 || why == C8 || why == Naked))
}

func promise(text string, why Fact, at Provenance) Promise {
	if text == "" || why == "" {
		panic("facts: a promise needs its spelling and its fact")
	}
	return Promise{text: text, why: why, at: at}
}

// Hint is a directive that changes only time and size (design 0).
type Hint struct{ text string }

func (h Hint) Text() string { return h.text }

// AbiRule is a calling-convention requirement of the target (design 0).
type AbiRule struct{ text string }

func (a AbiRule) Text() string { return a.text }

// Hints.
var (
	NoInline     = Hint{"noinline"}
	AlwaysInline = Hint{"alwaysinline"}
	Cold         = Hint{"cold"}
	OptNone      = Hint{"optnone"}
)

// Directives are function attributes that are neither promises nor hints:
// they choose how code is generated (`naked`, the frame pointer) or what
// LLVM may call (`"no-builtins"`), and say nothing LLVM may assume about
// values. The lint allows them.
var Directives = map[string]bool{
	"naked":                      true,
	"nest":                       true,
	`"no-builtins"`:              true,
	`"frame-pointer"="all"`:      true,
	"noinline":                   true, // hint
	"alwaysinline":               true, // hint
	"cold":                       true, // hint
	"optnone":                    true, // hint
	"uwtable":                    true, // unwind tables: a code-generation choice
	"zeroext":                    true, // ABI rule
	"signext":                    true, // ABI rule
	"inreg":                      true, // ABI rule
	"sret":                       true, // ABI rule (with its type)
	"byval":                      true, // ABI rule (with its type)
	`"target-features"`:          true, // B2 is a promise only through its value, checked by the validator
	`"stack-probe-size"`:         true,
	`"probe-stack"="inline-asm"`: true,
	// the Windows probe routine of every function (ir.ProbeStackAttr)
	`"probe-stack"="brava_stack_probe"`: true,
}

// ---- constructors: one per row of the design's section 3 ----

// StatusSlot is the status slot parameter's promises (3.1, L5): the
// callee writes the flag through it alone and never keeps it.
func StatusSlot() []Promise {
	at := Provenance{Param: 0}
	return []Promise{promise("noalias", L5, at), promise("captures(none)", L5, at),
		promise("nonnull", L5, at), promise("dereferenceable(1)", L5, at), promise("writeonly", L5, at)}
}

// MutableLoan is a `mutable` parameter's promises (3.1, C1): `noalias`,
// and the caller's slot it points at: non-null, size bytes, aligned to
// align (the store size and ABI alignment of the slot's LLVM type; 0
// when the lowerer does not size it). Only where the mutable discipline
// ran on the unit (c1), else none.
func MutableLoan(c1 bool, param int, ti *check.TypeInfo, size, align int) []Promise {
	if !c1 {
		return nil
	}
	at := Provenance{Type: ti, Param: param}
	ps := []Promise{promise("noalias", C1, at), promise("nonnull", C1, at), promise("noundef", C1, at)}
	if size > 0 && align > 0 {
		ps = append(ps, promise(fmt.Sprintf("dereferenceable(%d)", size), C1, at), promise(fmt.Sprintf("align %d", align), C1, at))
	}
	return ps
}

// Param is a Brava parameter's promises (3.1): `noundef` (L2), and on a
// borrowed Box, `nonnull align 8` (L1).
func Param(param int, ti *check.TypeInfo, box bool) []Promise {
	at := Provenance{Type: ti, Param: param}
	ps := []Promise{promise("noundef", L2, at)}
	if box {
		ps = append(ps, promise("nonnull", L1, at), promise("align 8", L1, at))
	}
	return ps
}

// BoxResult is a no-raise function's Box result's `nonnull align 8` (3.2:
// L1, with C4 deciding where; a raising one's panic exit returns null).
func BoxResult() []Promise {
	at := Provenance{Param: -1}
	return []Promise{promise("nonnull", L1, at), promise("align 8", L1, at)}
}

// Result is a Brava result's `noundef` (3.2, L2; L5: a panic exit
// returns zeroinitializer).
func Result(ti *check.TypeInfo) []Promise {
	return []Promise{promise("noundef", L2, Provenance{Type: ti, Param: -1})}
}

// NoUnwind is `nounwind` on a Brava or runtime function (3.3, L5): a
// panic is a status return. Never on a foreign declaration.
func NoUnwind() Promise {
	return promise("nounwind", L5, Provenance{Param: -1})
}

// NoReturn is `noreturn` on a function whose every path ends in a C6 call
// or a C8 foreign call (C6), or on a C8 foreign entry's declaration.
func NoReturn(why Fact) Promise {
	if why != C6 && why != C8 {
		panic("facts: noreturn rests on C6 or C8, not " + string(why))
	}
	return promise("noreturn", why, Provenance{Param: -1})
}

// AcquireResult is `noalias` on the result of the runtime's acquire
// (3.3, R1): fresh, unaliased storage.
func AcquireResult() Promise {
	return promise("noalias", R1, Provenance{Param: -1})
}

// Inbounds is `inbounds` on a field or element address of a Box value
// (3.4, L4 with a checked or static index) or on a runtime-unit raw
// address (R1). Never on a user or Core gateway's raw address
// (R-16-INTR-15 promises neither bounds nor alignment).
func Inbounds(why Fact, at Provenance) Promise {
	if why != L4 && why != R1 && why != Typed {
		panic("facts: inbounds rests on L4, R1 or a static layout, not " + string(why))
	}
	return promise("inbounds", why, at)
}

// Align is an explicit alignment on an access (3.4): the slot's or the
// field's ABI alignment (L1/L4, Typed), or a runtime raw access's (R1).
func Align(n int, why Fact, at Provenance) Promise {
	if n <= 0 || n&(n-1) != 0 {
		panic(fmt.Sprintf("facts: alignment %d", n))
	}
	return promise(fmt.Sprintf("align %d", n), why, at)
}

// NoWrapWidened is `nuw` on an add or mul whose operands are zero-extended
// into a type at least twice their width (Width): the exact result fits.
func NoWrapWidened() Promise {
	return promise("nuw", Width, Provenance{Param: -1})
}

// NoWrapCounterS is `nsw` on the signed increment of a counted loop's
// counter (K1): the add runs only while the counter is not the loop's last
// value.
func NoWrapCounterS() Promise {
	return promise("nsw", CountedLoop, Provenance{Param: -1})
}

// NoWrapCounterU is `nuw` on the increment of a counted loop's counter
// (K1) that is known not to be negative, or of an unsigned counter or the
// trip counter: the add runs only while the counter is not the loop's last
// value.
func NoWrapCounterU() Promise {
	return promise("nuw", CountedLoop, Provenance{Param: -1})
}

// NoUndefLoad is `!noundef` on a load of a field of a Box value: the
// field was written at construction, before any read (R-04-INIT-1), from
// a defined value (L2). empty is the module's `!{}` node.
func NoUndefLoad(empty string, at Provenance) Promise {
	return promise("!noundef "+empty, L2, at)
}

// NonNullLoad is `!nonnull` on a `ptr` load of a field whose type is a
// Box (L1: a Box value is non-null). empty is the module's `!{}` node.
func NonNullLoad(empty string, at Provenance) Promise {
	return promise("!nonnull "+empty, L1, at)
}

// TBAA is `!tbaa tag` on an access of a Box value's header or payload
// (L4: the header is the 16 bytes before the payload, which holds the
// fields at their layout's offsets, so a header access and a payload
// access never overlap). tag is the module's access tag of the region
// (ir.Module.TbaaTag); the interior header of an inline block counts as a
// header, and a covering bulk access or a runtime raw access carries no
// tag (docs/spec/design/llvm_facts_design.md 3.4).
func TBAA(tag string, at Provenance) Promise {
	return promise("!tbaa "+tag, L4, at)
}

// TBAASeq is `!tbaa tag` on a seq's own words or one of its element slots
// (L6: the words are the first 24 bytes of the seq's payload, the slots
// are behind its data pointer, and a slot holds a word or a narrow scalar,
// never a header or a seq's words; docs/spec/design/llvm_facts_design.md 3.4a). tag is the
// module's access tag of the region (seq or slot).
func TBAASeq(tag string, at Provenance) Promise {
	return promise("!tbaa "+tag, L6, at)
}

// Unreachable is `unreachable` at a point C7 proves unreachable: right
// after a call of a C6 function or a C8 foreign entry (C6: irreducible,
// the validator checks the call before it), where the lowering proves it
// (C7: an exhaustive dispatch; mode `none` and `check` turn it into a
// fatal call), in a C8 entry's own definition after the system call that
// ends the process (C8), as a naked function's terminator (Naked), or on
// the failure edge of a ProofGuarded check when @brava.proven holds (V1:
// the program meets R-00-VERIFY-11, which discharges the check; modes
// `none` and `check` turn it into a fatal call, 7.3).
func Unreachable(why Fact, at Provenance) Promise {
	if why != C6 && why != C7 && why != C8 && why != Naked && why != V1 {
		panic("facts: unreachable rests on C6, C7, C8, V1 or a naked body, not " + string(why))
	}
	return promise("unreachable", why, at)
}

// StackBoundVolatile is the form of the stack check's read of the running
// stack's bound word (R-15-CAT-8; gs:[0x1478] on Windows, the thread
// control block's word on Linux): plain, resting on S1, so that LLVM may
// merge it with another read of the word or move it where no write it can
// see intervenes, and the prologue no longer makes every function opaque to
// attribute inference. A plain read promises that no write LLVM cannot see
// races with it and that its value does not change between writes LLVM
// sees: S1 holds both (derivations.md). Reduced (mode `none`, which keeps
// no reducible promise) the read is volatile, as before S1.
func StackBoundVolatile(reduced bool) bool {
	return reduced
}

// ---- the print-time lint ----

// spellings are the words of the IR that are promises wherever they
// appear on an instruction or after a signature.
var spellings = []string{
	"nounwind", "noreturn", "noalias", "nonnull", "noundef", "nsw", "nuw", "exact", "inbounds",
	"dereferenceable", "dereferenceable_or_null", "captures", "nocapture", "readonly", "writeonly",
	"readnone", "willreturn", "nosync", "nofree", "memory", "speculatable", "unreachable",
	"!nonnull", "!noundef", "!range", "!tbaa", "!invariant.load", "!dereferenceable", "!align",
	"llvm.assume", "unnamed_addr", "align",
}

// Words is the promise spellings found in an emitted line, outside quoted
// text and comments, in order: what Lint compares with the promises the
// line was given.
func Words(line string) []string {
	code := stripQuoted(line)
	if i := strings.Index(code, ";"); i >= 0 {
		code = code[:i]
	}
	// an alloca's alignment is a request for aligned storage, not an
	// assumption about memory LLVM did not make
	alloca := strings.Contains(code, "= alloca ") || isGlobalDef(code)
	var out []string
	for _, tok := range tokens(code) {
		if alloca && tok == "align" {
			continue
		}
		for _, s := range spellings {
			if tok == s || strings.HasPrefix(tok, s+"(") {
				out = append(out, s)
				break
			}
		}
	}
	return out
}

// Undefined reports an `undef` or `poison` operand in an emitted line,
// outside quoted text and comments: L2 says no Brava value is undefined,
// so the lowerer writes neither (an aggregate is built from
// zeroinitializer, design 3.2).
func Undefined(line string) bool {
	if !strings.Contains(line, "undef") && !strings.Contains(line, "poison") {
		return false
	}
	code := stripQuoted(line)
	if i := strings.Index(code, ";"); i >= 0 {
		code = code[:i]
	}
	for _, tok := range tokens(code) {
		if tok == "undef" || tok == "poison" {
			return true
		}
	}
	return false
}

// Lint reports a promise spelled in line that the given promises do not
// account for (one spelling per promise, the multisets equal), or a
// promise given that the line does not carry.
func Lint(line string, given []Promise) error {
	words := Words(line)
	var have []string
	for _, p := range given {
		if p.Zero() {
			return fmt.Errorf("facts: a zero promise on %q", strings.TrimSpace(line))
		}
		w := p.text
		if i := strings.IndexAny(w, " ("); i >= 0 {
			w = w[:i]
		}
		have = append(have, w)
	}
	sort.Strings(words)
	sort.Strings(have)
	if strings.Join(words, " ") != strings.Join(have, " ") {
		return fmt.Errorf("facts: promises %v spelled on %q, given %v", words, strings.TrimSpace(line), have)
	}
	return nil
}

// isGlobalDef reports a global variable's definition: its alignment, like
// an alloca's, asks for aligned storage.
func isGlobalDef(code string) bool {
	t := strings.TrimSpace(code)
	if !strings.HasPrefix(t, "@") {
		return false
	}
	return strings.Contains(t, " global ") || strings.Contains(t, " constant ")
}

func stripQuoted(s string) string {
	var b strings.Builder
	in := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '"' {
			in = !in
			b.WriteByte(' ')
			continue
		}
		if in {
			continue
		}
		b.WriteByte(c)
	}
	return b.String()
}

func tokens(s string) []string {
	return strings.FieldsFunc(s, func(r rune) bool {
		return r == ' ' || r == ',' || r == '\t' || r == '{' || r == '}' || r == '[' || r == ']' || r == '='
	})
}
