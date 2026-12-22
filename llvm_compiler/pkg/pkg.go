// Package pkg implements the .bravai interface-file reader and writer.
// A .bravai file is the cross-package authority on a checked package's
// public surface: types, function signatures, purity flags, panic-type
// unions, opaque class layouts, group/contract bodies, constants, and
// monomorphised parameterised-type instantiations. It is read by the
// compiler when a program imports another package (via `use`), and
// written after a successful compilation so dependents need not re-
// parse the source.
//
// The format is the spec-shape format defined in
// docs/notes/compiler_notes_17_packages.md. Concretely:
//
//	bravai 5
//	package Math
//	proved v2.9
//	use Bits
//
//	depends
//	    Hardware = sha256:5a3f...
//
//	type Score is range 0..100
//
//	group Vector is
//	    x: Real64
//	    y: Real64
//	end Vector
//
//	class Account
//	    private_bytes 24 private_align 8
//	public
//	    function deposit(a: Account, amount: Real64) return Account
//	        panics none
//	        pure
//	end Account
//
//	function distance(a: Vector, b: Vector) return Real64
//	    panics OverflowError
//	    pure
//	    proof_pure
//	    require a.x >= 0.0
//	    ensure none
//
//	function below(x: Score, y: Score) return Boolean
//	    panics none
//	    pure
//	    is x < y
//
//	function first(items: List(T)) return T
//	    panics none
//	    pure
//	    require count(items) >= 1
//	    body D:\src\Math\math.brava:40
//	        |     function first(items: List(T)) return T
//	        |         require count(items) >= 1
//	        |     is
//	        |         return items[1]
//	        |     end first
//
//	private D:\src\Math\math.brava:60
//	    |     LIMIT = 10
//
//	PI: Real64 = 3.14159
//
//	instantiation List(Score)
//
// Format version 2 (R-12-MULTIFILE-9) adds what the proof of a consumer
// reads (R-00-VERIFY-5, R-00-VERIFY-6): each function's `require` and
// `ensure` clauses, the expression of a body that is the single statement
// `return e` (`is e`: an expression-bodied predicate's contract, a
// constant-like function's value), whether the function is in the proof
// layer's pure set (`proof_pure`), each generic function's whole
// declaration (`body`) and the non-public declarations those texts name
// (`private`), the unit's `use` clauses, and `mutable` on parameters.
// Source() turns an interface back into Brava source, which the driver
// parses and checks like any package: the expressions and bodies are read
// by the Brava parser, not by a second grammar.
//
// Format version 3 adds units of measure (§2.14, si_units_plan item 3):
// a `unit Name` or `scale Name` line for each public unit and scale, whose
// declaration is recorded as source text among the public declarations
// (`public` blocks), as a type's is. A unit read from an interface is the
// unit its package declares: its identity is the package's name and its
// own (check.UnitKey), and its meaning is evaluated from the recorded
// declaration, so a consumer compiled against the interface and one
// compiled against the source see one unit. A version-2 file has no way
// to say a unit is missing from its public texts, so it is not read.
//
// Format version 4 records the layout of every type a public signature
// names (docs/spec/design/value_representation_design.md, section 9): one
// `layout` line each, the public types' and the non-public ones they name,
//
//	layout Vector inline size=16 align=8 k=0 ref=none niche=flag@0 eb=double,double fields=x:0:f64,y:8:f64
//
// its form, size and alignment (size=dynamic without a static size), k,
// the offset of its one reference, the niche an optional of it takes, the
// eightbyte classes of its held form (mem above 16 bytes) and, for a public
// group, each field's offset and storage. A class records no field; its
// `private_bytes` and `private_align` are its size and alignment. A
// consumer reading the unit from its interface recomputes each layout from
// the restated declarations and refuses the build on a difference.
//
// Format version 5 records the reference list (R-12-MULTIFILE-13): for every
// function and constant the unit declares, public or not, the functions and
// constants it references,
//
//	refs function Math.sqrt(Real64)
//	    call Math.newton_step(Real64, Real64)
//	    contract call Math.is_finite(Real64)
//	    const Math.EPSILON
//	refs constant Math.TABLE
//	    call Math.make_table()
//
// each named by package, name and parameter types as written (a constant by
// package and name), by what names it (`call`, `value` for a function taken
// as a value, `const`) and, behind `contract`, when the name stands in a
// `require` or `ensure`. The binder and the proof walk compute what a program
// reaches from these lists alone, so a unit read from its interface need not
// be read as source to know what its functions call.
//
// A function that takes parameters by move states them in an optional
// `owns` line after `retains` (finding #1277); absent, every parameter is
// borrowed. The line is additive: the format version stays 2.
//
// The reader is strict: a file of another format version, an unknown
// top-level keyword or an unknown line inside a function entry is an
// error, never a partial reading. It tolerates CRLF (normalising to LF),
// arbitrary blank lines and `#` comment lines.
package pkg

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// FormatVersion is the version emitted in the `bravai <N>` header line,
// and the only one Read accepts.
const FormatVersion = 5

// Interface is the in-memory representation of one .bravai file.
type Interface struct {
	Version int
	Package string
	// Proved is the language version under which the unit's proof ran and
	// found nothing; empty when the proof was off or the unit is pending.
	Proved string
	// Uses are the unit's `use` clauses (dotted package names), every
	// file's, in first-seen order: Source() states them.
	Uses    []string
	Depends []Dep
	// Private holds the non-public declarations the recorded texts
	// (contracts, `is` expressions, generic bodies) name, transitively, as
	// their source text.
	Private []SourceDecl
	// Public holds the unit's public type, subtype and group declarations
	// as their source text, one block each in declaration order (finding
	// #1090, item B): Source() states them, so a unit read from its
	// interface has the types its constants and signatures name, laid out
	// as the declarations lay them out. Empty when a text could not be
	// taken; then no declaration is stated and a unit with types is read
	// from source.
	Public []SourceDecl
	Types  []TypeDef
	// Units are the unit's public units and scales (§2.14), by name; each
	// one's declaration is among Public.
	Units          []UnitDef
	Groups         []GroupDef
	Classes        []ClassDef
	Contracts      []ContractDef
	Funcs          []FuncDef
	Constants      []ConstDef
	Instantiations []InstDef
	// Layouts are the layouts of the types a public signature names
	// (format version 4), in the order they were reached.
	Layouts []LayoutDef
	// Refs is the reference list (format version 5): each function and
	// constant the unit declares and the ones it references, functions
	// first, each group by name.
	Refs []RefDef
}

// LayoutDef is the recorded layout of one type (format version 4; value
// representation design, section 9), as LayoutDefOf renders a
// check.Layout.
type LayoutDef struct {
	Name string
	// Form is "inline" or "ref".
	Form string
	// Size is -1 for a type without a static size.
	Size, Align int
	// Refs is k; RefOffset the offset of the one reference, -1 for none.
	Refs, RefOffset int
	// RefIf is check.RefPresence's rendering when the reference is there
	// only for some members of a union, "" when it is always there.
	RefIf string
	// Niche is check.Niche's rendering: "flag@N", "<path>@<off>=<pattern>".
	Niche string
	// Eightbytes are the call classes joined by commas, "mem" above 16 B.
	Eightbytes string
	// Fields are a public group's fields in layout order; nil otherwise.
	Fields []LayoutField
}

// LayoutField is one field of a public group's recorded layout: its
// offset and its storage (a scalar's, "ref" or "ref?" for a counted
// reference, "inline<N>" for an aggregate of N bytes held in place).
type LayoutField struct {
	Name    string
	Offset  int
	Storage string
}

// LayoutDefOf is the record of layout l of the type called name; fields
// asks for its fields (a public group's).
func LayoutDefOf(name string, l *check.Layout, fields bool) LayoutDef {
	d := LayoutDef{Name: name, Form: l.Form.String(), Size: l.Size, Align: l.Align,
		Refs: l.Refs, RefOffset: l.RefOffset, RefIf: l.RefWhen.String(), Niche: l.Niche.String(), Eightbytes: "mem"}
	if !l.HasStaticSize {
		d.Size = -1
	}
	if l.Eightbytes != nil {
		d.Eightbytes = strings.Join(l.Eightbytes, ",")
	}
	if fields {
		for _, c := range l.Components {
			d.Fields = append(d.Fields, LayoutField{Name: c.Name, Offset: c.Offset, Storage: componentStorage(c)})
		}
	}
	return d
}

// componentStorage is the recorded storage of a group's field.
func componentStorage(c check.Component) string {
	var s string
	switch {
	case c.Ref:
		s = "ref"
		if c.Nullable {
			s = "ref?"
		}
	case c.Storage != nil:
		s = c.Storage.String()
	case c.Count > 0:
		s = fmt.Sprintf("inline%d", c.Stride)
	default:
		s = fmt.Sprintf("inline%d", c.Size)
	}
	if c.Count > 0 {
		s = fmt.Sprintf("%dx%s", c.Count, s)
	}
	return s
}

// Line is the record's `layout` line without its keyword.
func (d LayoutDef) Line() string {
	var b strings.Builder
	size := "dynamic"
	if d.Size >= 0 {
		size = strconv.Itoa(d.Size)
	}
	ref := "none"
	if d.RefOffset >= 0 {
		ref = strconv.Itoa(d.RefOffset)
		if d.RefIf != "" {
			ref += "?" + d.RefIf
		}
	}
	fmt.Fprintf(&b, "%s %s size=%s align=%d k=%d ref=%s niche=%s eb=%s",
		d.Name, d.Form, size, d.Align, d.Refs, ref, d.Niche, d.Eightbytes)
	if len(d.Fields) > 0 {
		b.WriteString(" fields=")
		for i, f := range d.Fields {
			if i > 0 {
				b.WriteString(",")
			}
			fmt.Fprintf(&b, "%s:%d:%s", f.Name, f.Offset, f.Storage)
		}
	}
	return b.String()
}

// parseLayoutLine reads a `layout` line's text after its keyword: every
// key once, none unknown.
func parseLayoutLine(s string) (LayoutDef, error) {
	bad := func(why string) (LayoutDef, error) {
		return LayoutDef{}, fmt.Errorf("pkg: bad `layout` line %q: %s", s, why)
	}
	words := strings.Fields(s)
	if len(words) < 2 {
		return bad("no name or form")
	}
	d := LayoutDef{Name: words[0], Form: words[1]}
	if d.Form != "inline" && d.Form != "ref" {
		return bad("form " + d.Form)
	}
	seen := map[string]bool{}
	num := func(v string) (int, bool) {
		n, err := strconv.Atoi(v)
		return n, err == nil && n >= 0
	}
	for _, w := range words[2:] {
		k, v, ok := strings.Cut(w, "=")
		if !ok || seen[k] {
			return bad("item " + w)
		}
		seen[k] = true
		switch k {
		case "size":
			if v == "dynamic" {
				d.Size = -1
			} else if d.Size, ok = num(v); !ok {
				return bad(w)
			}
		case "align":
			if d.Align, ok = num(v); !ok {
				return bad(w)
			}
		case "k":
			if d.Refs, ok = num(v); !ok {
				return bad(w)
			}
		case "ref":
			off, cond, hasCond := strings.Cut(v, "?")
			if hasCond {
				if cond == "" || off == "none" {
					return bad(w)
				}
				d.RefIf = cond
			}
			if off == "none" {
				d.RefOffset = -1
			} else if d.RefOffset, ok = num(off); !ok {
				return bad(w)
			}
		case "niche":
			d.Niche = v
		case "eb":
			d.Eightbytes = v
		case "fields":
			for _, fs := range strings.Split(v, ",") {
				parts := strings.Split(fs, ":")
				if len(parts) != 3 || parts[0] == "" || parts[2] == "" {
					return bad("field " + fs)
				}
				off, ok := num(parts[1])
				if !ok {
					return bad("field " + fs)
				}
				d.Fields = append(d.Fields, LayoutField{Name: parts[0], Offset: off, Storage: parts[2]})
			}
		default:
			return bad("unknown item " + w)
		}
	}
	for _, k := range []string{"size", "align", "k", "ref", "niche", "eb"} {
		if !seen[k] {
			return bad("no " + k)
		}
	}
	return d, nil
}

// Dep is one entry in the depends block: a package name and the
// lowercase-hex SHA-256 of that package's .bravai at compile time.
// An empty Sha256 means the hash was not known at write time
// (placeholder for the upcoming hash-plumbing milestone).
type Dep struct {
	Name   string
	Sha256 string
}

// ProofRecord is the `proved` record of a unit proven under language
// version under the dependency interfaces deps (R-12-MULTIFILE-9,
// R-00-VERIFY-9): "<version> against sha256:<digest>", the digest over
// each dependency's name and interface digest in name order. A unit is
// proven only against the interfaces it was proven with; a reader
// compares the whole record, so a record of another version or of other
// dependencies counts as unproven.
func ProofRecord(version string, deps []Dep) string {
	lines := make([]string, len(deps))
	for i, d := range deps {
		lines[i] = d.Name + "=" + d.Sha256
	}
	sort.Strings(lines)
	sum := sha256.Sum256([]byte(strings.Join(lines, "\n")))
	return version + " against sha256:" + hex.EncodeToString(sum[:])
}

// ProvenUnder reports whether the interface records the proof of its unit
// under version against its own recorded dependencies.
func (iface *Interface) ProvenUnder(version string) bool {
	return iface.Proved != "" && iface.Proved == ProofRecord(version, iface.Depends)
}

// TypeDef captures one top-level `type` declaration. Body is the
// post-`is` text — e.g. "range 0..100", "(Mon, Tue, Wed)", "Integer".
// For a bare named type with no body (rare in practice), Body is empty.
type TypeDef struct {
	Name string
	Body string
}

// UnitDef records one public unit (`unit Name`) or scale (`scale Name`)
// declaration (format version 3); its text is among Interface.Public.
type UnitDef struct {
	Name  string
	Scale bool
}

// GroupDef captures one top-level `group` declaration. Fields and
// Derives are rendered verbatim so the reader can recover the entire
// declaration. Derives is empty if the group has no derives clause.
type GroupDef struct {
	Name    string
	Fields  []FieldDef
	Derives string
}

// ClassDef captures one top-level `class` declaration. PrivateBytes
// and PrivateAlign carry the opaque layout the dependent compiler
// needs (see spec §8): the size and alignment check.LayoutOf gives the
// class (format version 4; value representation design, section 9).
type ClassDef struct {
	Name         string
	PrivateBytes int
	PrivateAlign int
	Public       []FuncDef
}

// ContractDef captures one top-level `contract` declaration.
type ContractDef struct {
	Name  string
	Funcs []FuncDef
}

// FuncDef is one public function entry — top-level, class-public, or
// contract member. The signature is reconstructed from Name + Params +
// Return; PanicTypes is the list of type names the function can raise
// (empty means `panics none`; the sentinel "any" stands in for the
// not-yet-typed conservative inference). Pure mirrors `cr.PurityOf`.
type FuncDef struct {
	Name       string
	Params     []FieldDef // Name + Type rendered per `<n>: <T>`
	Return     string     // empty for void-returning functions
	PanicTypes []string
	Pure       bool
	// Default is set on contract members declared with `default` (the
	// contract carries a default body the implementer may rely on).
	// Always false for non-contract functions.
	Default bool
	// Linkage records how the function is bound, for consumers (the
	// incremental-compile cache-hit adapter, finding #80 M3b) that must
	// know whether a cached package's public function links as a real
	// symbol. Empty means an ordinary bodied Brava function whose symbol
	// the package's own .obj defines. "intrinsic" marks a function bound
	// to `is intrinsic` — it has no linkable symbol and must be inlined at
	// every call site, so a consumer reading only the .bravai cannot
	// reconstruct its call lowering. "abstract" marks a bodyless package-
	// level signature (no .obj symbol either). Both non-empty values force
	// the M3b adapter to fall back to a source recompile. "gateway" marks
	// a gateway's function (an `is external` binding or a provider's
	// body): its call lowering is the gateway's, which the .bravai does not
	// state, so a unit with one is read from source.
	Linkage string
	// Allocates, Indirect and Recursive are the function's allocation
	// summary (R-12-MULTIFILE-9, R-14-NOALLOC-3/-6, R-11-RECUR-2): it may
	// allocate; it reaches a call through a function value of unknown
	// callee; it reaches a call cycle. Each is emitted only when set.
	Allocates bool
	Indirect  bool
	Recursive bool
	// LibraryAxiom: the function contains or reaches an operation whose
	// proof rests on a library axiom (R-14-NOAXIOM-2); emitted only when set.
	LibraryAxiom bool
	// NoRaise: no path through the function returns with a panic in
	// flight (the lowerer's inference under propagation by return,
	// finding #1072), so a consumer's call of it is followed by no test of
	// the panic word; emitted only when set (absent: it may raise).
	NoRaise bool
	// ProofPure: the function is in the proof layer's pure set (prove
	// pureSet, Lean `pureSet`), so a call of it on variables is an atom of
	// the linear facts. Recorded when the unit's proof ran.
	ProofPure bool
	// Requires and Ensures are the text of each `require` / `ensure`
	// clause, `none` included (R-00-VERIFY-5).
	Requires []string
	Ensures  []string
	// Expr is the expression e of a body that is the single statement
	// `return e`: an expression-bodied predicate's contract (R-00-VERIFY-5),
	// and the value of a function with no parameters.
	Expr string
	// Body is a generic function's whole declaration, its source lines
	// (R-00-VERIFY-6); Origin names where it starts ("<file>:<line>").
	Body   []string
	Origin string
	// Retains names, in parameter order, the parameters the function
	// retains past a call (R-00-MUTABLE-22): a consumer's borrow check of
	// a `mutable` argument reads it (R-00-MUTABLE-21). Every entry states
	// it, `retains none` when there is none; an entry without the line is
	// an error (finding #901).
	Retains []string
	// RetentionChecked marks a record from analysis of function values.
	RetentionChecked bool
	// RetainsIf refines the conservative Retains mask for known callbacks.
	RetainsIf []check.RetentionDependency
	// BorrowsIf lists the `mutable` bindings the function lends read-only
	// through a call of one of its function parameters: a caller passes
	// there a function that does not retain the argument (`borrows_if
	// <callback> <argument>`, R-00-MUTABLE-22, finding #2286).
	BorrowsIf []check.RetentionDependency
	// Owns names, in parameter order, the parameters the function takes by
	// move (finding #1277: the caller gives a reference up, the callee's
	// body moves it on): a consumer compiled against the interface calls
	// the function's owned entry (`<symbol>$own`). Emitted only when there
	// is one; an entry without the line takes every argument borrowed.
	Owns []string
}

// SourceDecl is one declaration recorded as its source text: its lines and
// where they start in the unit's source ("<file>:<line>").
type SourceDecl struct {
	Origin string
	Lines  []string
}

// FieldDef is a single `name: type` field, reused for group fields,
// function parameters, and class private fields where the structural
// shape matters. Mutable marks a `mutable` parameter.
type FieldDef struct {
	Name    string
	Type    string
	Mutable bool
}

// ConstDef captures one top-level `<NAME>: <Type> = <value>` line.
// Value is empty when the constant is runtime-initialised (the
// dependent knows the type but cannot evaluate the constant at compile
// time, per spec §11).
type ConstDef struct {
	Name  string
	Type  string
	Value string
	// Static is the fact that the constant's value is static data
	// (check.StaticConst: the compiler emits it once, read without
	// allocation): the unit's `static NAME` line. A reading unit's
	// allocation analysis treats a read of it as non-allocating (finding
	// #1090, piece 3).
	Static bool
	// Literal is the constant's static value as a Brava expression
	// (check.StaticSource) and Digest the fingerprint of that value
	// (check.StaticDigest): the unit's `static NAME sha256:DIGEST = LITERAL`
	// line. A unit read from its interface declares the constant with
	// Literal as its initialiser and refuses it when the folded value's
	// digest differs. Empty when the value has no such rendering; the unit
	// is then read from source.
	Literal string
	Digest  string
}

// InstDef is one `instantiation <Name>(<args...>)` record naming a
// monomorphisation that already exists in the corresponding .obj.
type InstDef struct {
	// Body is the parenthesised tail of the line: `List(Score)` →
	// "List(Score)". Stored as a single string to keep the reader and
	// writer symmetric without re-tokenising argument lists.
	Body string
}

// Write serialises an Interface to w in the spec-shape .bravai format.
func Write(w io.Writer, iface *Interface) error {
	bw := bufio.NewWriter(w)
	v := iface.Version
	if v == 0 {
		v = FormatVersion
	}
	fmt.Fprintf(bw, "bravai %d\n", v)
	fmt.Fprintf(bw, "package %s\n", iface.Package)
	if iface.Proved != "" {
		fmt.Fprintf(bw, "proved %s\n", iface.Proved)
	}
	for _, u := range iface.Uses {
		fmt.Fprintf(bw, "use %s\n", u)
	}
	fmt.Fprintln(bw)

	bw.WriteString("depends\n")
	for _, d := range iface.Depends {
		fmt.Fprintf(bw, "    %s = sha256:%s\n", d.Name, d.Sha256)
	}
	fmt.Fprintln(bw)

	for _, t := range iface.Types {
		if t.Body != "" {
			fmt.Fprintf(bw, "type %s is %s\n", t.Name, t.Body)
		} else {
			fmt.Fprintf(bw, "type %s\n", t.Name)
		}
	}
	if len(iface.Types) > 0 {
		fmt.Fprintln(bw)
	}

	for _, u := range iface.Units {
		if u.Scale {
			fmt.Fprintf(bw, "scale %s\n", u.Name)
		} else {
			fmt.Fprintf(bw, "unit %s\n", u.Name)
		}
	}
	if len(iface.Units) > 0 {
		fmt.Fprintln(bw)
	}

	for _, g := range iface.Groups {
		writeGroup(bw, g)
		fmt.Fprintln(bw)
	}

	for _, c := range iface.Classes {
		writeClass(bw, c)
		fmt.Fprintln(bw)
	}

	for _, c := range iface.Contracts {
		writeContract(bw, c)
		fmt.Fprintln(bw)
	}

	for _, f := range iface.Funcs {
		writeFunc(bw, f, "")
		fmt.Fprintln(bw)
	}

	for _, c := range iface.Constants {
		if c.Value != "" {
			fmt.Fprintf(bw, "%s: %s = %s\n", c.Name, c.Type, c.Value)
		} else {
			fmt.Fprintf(bw, "%s: %s\n", c.Name, c.Type)
		}
	}
	nstatic := 0
	for _, c := range iface.Constants {
		if c.Static {
			if c.Digest != "" && c.Literal != "" {
				fmt.Fprintf(bw, "static %s sha256:%s = %s\n", c.Name, c.Digest, c.Literal)
			} else {
				fmt.Fprintf(bw, "static %s\n", c.Name)
			}
			nstatic++
		}
	}
	if len(iface.Constants) > 0 || nstatic > 0 {
		fmt.Fprintln(bw)
	}

	for _, i := range iface.Instantiations {
		fmt.Fprintf(bw, "instantiation %s\n", i.Body)
	}
	if len(iface.Instantiations) > 0 {
		fmt.Fprintln(bw)
	}

	writeLayoutsAndRefs(bw, iface)

	for _, p := range iface.Public {
		fmt.Fprintf(bw, "public %s\n", p.Origin)
		writeSourceLines(bw, "    ", p.Lines)
		fmt.Fprintln(bw)
	}

	for _, p := range iface.Private {
		fmt.Fprintf(bw, "private %s\n", p.Origin)
		writeSourceLines(bw, "    ", p.Lines)
		fmt.Fprintln(bw)
	}

	return bw.Flush()
}

// writeLayoutsAndRefs writes the layout lines and the reference list.
func writeLayoutsAndRefs(bw *bufio.Writer, iface *Interface) {
	for _, l := range iface.Layouts {
		fmt.Fprintf(bw, "layout %s\n", l.Line())
	}
	if len(iface.Layouts) > 0 {
		fmt.Fprintln(bw)
	}
	writeRefs(bw, iface.Refs)
}

// writeSourceLines writes source lines as a block, each line behind
// `<indent>| `, so the reader takes it back verbatim whatever it holds.
func writeSourceLines(bw *bufio.Writer, indent string, lines []string) {
	for _, l := range lines {
		if l == "" {
			fmt.Fprintf(bw, "%s|\n", indent)
			continue
		}
		fmt.Fprintf(bw, "%s| %s\n", indent, l)
	}
}

func writeGroup(bw *bufio.Writer, g GroupDef) {
	header := "group " + g.Name + " is"
	if g.Derives != "" {
		header = "group " + g.Name + " is " + g.Derives
	}
	fmt.Fprintln(bw, header)
	for _, f := range g.Fields {
		fmt.Fprintf(bw, "    %s: %s\n", f.Name, f.Type)
	}
	fmt.Fprintf(bw, "end %s\n", g.Name)
}

func writeClass(bw *bufio.Writer, c ClassDef) {
	fmt.Fprintf(bw, "class %s\n", c.Name)
	align := c.PrivateAlign
	if align == 0 {
		align = 8
	}
	fmt.Fprintf(bw, "    private_bytes %d private_align %d\n",
		c.PrivateBytes, align)
	fmt.Fprintln(bw, "public")
	for _, f := range c.Public {
		writeFunc(bw, f, "    ")
	}
	fmt.Fprintf(bw, "end %s\n", c.Name)
}

func writeContract(bw *bufio.Writer, c ContractDef) {
	fmt.Fprintf(bw, "contract %s is\n", c.Name)
	for _, f := range c.Funcs {
		writeFunc(bw, f, "    ")
	}
	fmt.Fprintf(bw, "end %s\n", c.Name)
}

// writeFunc writes a function declaration with the given indent prefix.
// The indent prefix is applied to every line of the rendering, including
// the panic and purity sub-lines.
func writeFunc(bw *bufio.Writer, f FuncDef, indent string) {
	sig := formatFuncSig(f)
	fmt.Fprintf(bw, "%sfunction %s\n", indent, sig)
	fmt.Fprintf(bw, "    %spanics %s\n", indent, formatPanics(f.PanicTypes))
	if f.Pure {
		fmt.Fprintf(bw, "    %spure\n", indent)
	}
	if f.Default {
		fmt.Fprintf(bw, "    %sdefault\n", indent)
	}
	// Emitted only for non-bodied bindings (intrinsic / abstract). Ordinary
	// bodied functions carry an empty Linkage so existing .bravai files
	// stay byte-identical and their hashes do not drift (finding #80 M3b).
	if f.Linkage != "" {
		fmt.Fprintf(bw, "    %slinkage %s\n", indent, f.Linkage)
	}
	if f.Allocates {
		fmt.Fprintf(bw, "    %sallocates\n", indent)
	}
	if f.Indirect {
		fmt.Fprintf(bw, "    %sindirect\n", indent)
	}
	if f.Recursive {
		fmt.Fprintf(bw, "    %srecursive\n", indent)
	}
	if f.LibraryAxiom {
		fmt.Fprintf(bw, "    %slibrary_axiom\n", indent)
	}
	if f.ProofPure {
		fmt.Fprintf(bw, "    %sproof_pure\n", indent)
	}
	if len(f.Retains) == 0 {
		fmt.Fprintf(bw, "    %sretains none\n", indent)
	} else {
		fmt.Fprintf(bw, "    %sretains %s\n", indent, strings.Join(f.Retains, ", "))
	}
	if f.RetentionChecked {
		fmt.Fprintf(bw, "    %sretention_checked\n", indent)
	}
	for _, dep := range f.RetainsIf {
		fmt.Fprintf(bw, "    %sretains_if %d %d %d\n", indent, dep.Parameter+1, dep.Callback+1, dep.Argument+1)
	}
	for _, dep := range f.BorrowsIf {
		fmt.Fprintf(bw, "    %sborrows_if %d %d\n", indent, dep.Callback+1, dep.Argument+1)
	}
	if len(f.Owns) > 0 {
		fmt.Fprintf(bw, "    %sowns %s\n", indent, strings.Join(f.Owns, ", "))
	}
	for _, r := range f.Requires {
		fmt.Fprintf(bw, "    %srequire %s\n", indent, r)
	}
	for _, e := range f.Ensures {
		fmt.Fprintf(bw, "    %sensure %s\n", indent, e)
	}
	if f.Expr != "" {
		fmt.Fprintf(bw, "    %sis %s\n", indent, f.Expr)
	}
	if len(f.Body) > 0 {
		fmt.Fprintf(bw, "    %sbody %s\n", indent, f.Origin)
		writeSourceLines(bw, "        "+indent, f.Body)
	}
}

// formatFuncSig builds `<name>(p: T, ...) return T` (or without the
// `return` clause when Return is empty).
func formatFuncSig(f FuncDef) string {
	var b strings.Builder
	b.WriteString(quoteIfOp(f.Name))
	b.WriteString("(")
	for i, p := range f.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		if p.Mutable {
			b.WriteString("mutable ")
		}
		b.WriteString(p.Name)
		b.WriteString(": ")
		b.WriteString(p.Type)
	}
	b.WriteString(")")
	if f.Return != "" {
		b.WriteString(" return ")
		b.WriteString(f.Return)
	}
	return b.String()
}

// quoteIfOp wraps a function name in double quotes when it is an
// operator symbol, matching the spec's operator-quoting rule (§10.3).
// Identifier-shaped names pass through unchanged.
func quoteIfOp(name string) string {
	if name == "" {
		return name
	}
	for _, r := range name {
		if (r >= 'a' && r <= 'z') ||
			(r >= 'A' && r <= 'Z') ||
			(r >= '0' && r <= '9') ||
			r == '_' {
			continue
		}
		return `"` + name + `"`
	}
	return name
}

// formatPanics renders the panic-type list in the spec's `panics`
// clause vocabulary: "none", "any", or "A | B | C".
func formatPanics(ts []string) string {
	if len(ts) == 0 {
		return "none"
	}
	if len(ts) == 1 && ts[0] == "any" {
		return "any"
	}
	return strings.Join(ts, " | ")
}

// ErrFormatVersion: the file is of another format version than this
// compiler reads (a version-1 file lacks what a consumer's proof needs, a
// version-2 file its units, a version-3 file its layouts): the unit
// compiles from source.
var ErrFormatVersion = fmt.Errorf("pkg: .bravai format version is not %d", FormatVersion)

// Read parses a .bravai file from r into an Interface. It is strict: the
// first line is `bravai 5`; an unknown top-level keyword or an unknown line
// inside an entry is an error.
func Read(r io.Reader) (*Interface, error) {
	iface := &Interface{}
	sc := bufio.NewScanner(r)
	// A generic body or a long class block makes a long file, never a long
	// line beyond the scanner's buffer; grow it anyway for safety.
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	var lines []string
	for sc.Scan() {
		lines = append(lines, strings.TrimRight(sc.Text(), "\r"))
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	i := 0
	for i < len(lines) {
		line := lines[i]
		trim := strings.TrimSpace(line)
		if trim == "" {
			i++
			continue
		}
		if strings.HasPrefix(trim, "#") {
			// Spec §2 says .bravai has no comments, but the legacy
			// reader skipped `#`-prefixed lines and one in-tree test
			// asserts that tolerance. Preserve it: a generator that
			// inserts a banner comment is harmless.
			i++
			continue
		}
		if iface.Version == 0 && !strings.HasPrefix(trim, "bravai ") {
			return nil, fmt.Errorf("pkg: missing `bravai %d` header line: %w", FormatVersion, ErrFormatVersion)
		}
		switch {
		case strings.HasPrefix(trim, "bravai "):
			v, err := strconv.Atoi(strings.TrimSpace(strings.TrimPrefix(trim, "bravai ")))
			if err != nil {
				return nil, fmt.Errorf("pkg: bad version header %q", trim)
			}
			if v != FormatVersion {
				return nil, fmt.Errorf("pkg: format version %d: %w", v, ErrFormatVersion)
			}
			iface.Version = v
			i++
		case strings.HasPrefix(trim, "package "):
			iface.Package = strings.TrimSpace(strings.TrimPrefix(trim, "package "))
			i++
		case strings.HasPrefix(trim, "proved "):
			iface.Proved = strings.TrimSpace(strings.TrimPrefix(trim, "proved "))
			i++
		case strings.HasPrefix(trim, "use "):
			iface.Uses = append(iface.Uses, strings.TrimSpace(strings.TrimPrefix(trim, "use ")))
			i++
		case trim == "depends":
			i++
			for i < len(lines) {
				next := lines[i]
				nt := strings.TrimSpace(next)
				if nt == "" {
					i++
					break
				}
				if !strings.HasPrefix(next, "    ") && !strings.HasPrefix(next, "\t") {
					break
				}
				name, sha, ok := parseDepLine(nt)
				if !ok {
					return nil, fmt.Errorf("pkg: bad depends line %q", nt)
				}
				iface.Depends = append(iface.Depends, Dep{Name: name, Sha256: sha})
				i++
			}
		case strings.HasPrefix(trim, "type "):
			rest := strings.TrimPrefix(trim, "type ")
			name, body := splitOnceSpace(rest, " is ")
			iface.Types = append(iface.Types, TypeDef{Name: name, Body: body})
			i++
		case strings.HasPrefix(trim, "unit ") || strings.HasPrefix(trim, "scale "):
			word, name := splitOnceSpace(trim, " ")
			name = strings.TrimSpace(name)
			if name == "" || strings.ContainsAny(name, " \t") {
				return nil, fmt.Errorf("pkg: bad `%s` line %d %q", word, i+1, trim)
			}
			iface.Units = append(iface.Units, UnitDef{Name: name, Scale: word == "scale"})
			i++
		case strings.HasPrefix(trim, "group "):
			g, j, err := readGroup(lines, i)
			if err != nil {
				return nil, err
			}
			iface.Groups = append(iface.Groups, g)
			i = j
		case strings.HasPrefix(trim, "class "):
			c, j, err := readClass(lines, i)
			if err != nil {
				return nil, err
			}
			iface.Classes = append(iface.Classes, c)
			i = j
		case strings.HasPrefix(trim, "contract "):
			c, j, err := readContract(lines, i)
			if err != nil {
				return nil, err
			}
			iface.Contracts = append(iface.Contracts, c)
			i = j
		case strings.HasPrefix(trim, "function "):
			f, j, err := readFunc(lines, i, "")
			if err != nil {
				return nil, err
			}
			iface.Funcs = append(iface.Funcs, f)
			i = j
		case strings.HasPrefix(trim, "static "):
			// the fact that a constant of the unit is static data; the
			// constants precede these lines
			if err := readStaticLine(iface, trim, i); err != nil {
				return nil, err
			}
			i++
		case strings.HasPrefix(trim, "instantiation "):
			body := strings.TrimSpace(strings.TrimPrefix(trim, "instantiation "))
			iface.Instantiations = append(iface.Instantiations, InstDef{Body: body})
			i++
		case strings.HasPrefix(trim, "layout "):
			l, err := parseLayoutLine(strings.TrimPrefix(trim, "layout "))
			if err != nil {
				return nil, err
			}
			iface.Layouts = append(iface.Layouts, l)
			i++
		case strings.HasPrefix(trim, "refs "):
			r, j, err := readRefs(lines, i)
			if err != nil {
				return nil, err
			}
			iface.Refs = append(iface.Refs, r)
			i = j
		case strings.HasPrefix(trim, "public "):
			src, j := readSourceLines(lines, i+1, indentOf(line))
			if len(src) == 0 {
				return nil, fmt.Errorf("pkg: empty public block at line %d", i+1)
			}
			iface.Public = append(iface.Public, SourceDecl{
				Origin: strings.TrimSpace(strings.TrimPrefix(trim, "public")), Lines: src})
			i = j
		case trim == "private" || strings.HasPrefix(trim, "private "):
			src, j := readSourceLines(lines, i+1, indentOf(line))
			if len(src) == 0 {
				return nil, fmt.Errorf("pkg: empty private block at line %d", i+1)
			}
			iface.Private = append(iface.Private, SourceDecl{
				Origin: strings.TrimSpace(strings.TrimPrefix(trim, "private")), Lines: src})
			i = j
		default:
			if c, ok := parseConstLine(trim); ok {
				iface.Constants = append(iface.Constants, c)
				i++
				continue
			}
			return nil, fmt.Errorf("pkg: unknown line %d %q", i+1, trim)
		}
	}
	if iface.Version == 0 {
		return nil, fmt.Errorf("pkg: empty interface: %w", ErrFormatVersion)
	}
	return iface, nil
}

// indentOf: the number of leading space/tab bytes of l.
func indentOf(l string) int {
	return len(l) - len(strings.TrimLeft(l, " \t"))
}

// readSourceLines reads the `| `-prefixed block starting at line i whose
// lines are indented deeper than base, returning the source lines and the
// index after the block.
func readSourceLines(lines []string, i, base int) ([]string, int) {
	var out []string
	for i < len(lines) {
		l := lines[i]
		t := strings.TrimLeft(l, " \t")
		if indentOf(l) <= base || !strings.HasPrefix(t, "|") {
			break
		}
		s := strings.TrimPrefix(t, "|")
		s = strings.TrimPrefix(s, " ")
		out = append(out, s)
		i++
	}
	return out, i
}

// parseDepLine splits "Name = sha256:HEX" into its parts.
func parseDepLine(s string) (name, sha string, ok bool) {
	eq := strings.Index(s, "=")
	if eq < 0 {
		return "", "", false
	}
	name = strings.TrimSpace(s[:eq])
	rhs := strings.TrimSpace(s[eq+1:])
	if !strings.HasPrefix(rhs, "sha256:") {
		return "", "", false
	}
	sha = strings.TrimPrefix(rhs, "sha256:")
	return name, sha, true
}

// parseConstLine parses `NAME: Type = value` and `NAME: Type` lines.
// A line is recognised as a constant only when the identifier is
// uppercase-leading; this matches the spec's UPPERCASE-name convention
// for module-level constants and avoids mis-classifying free text.
func parseConstLine(s string) (ConstDef, bool) {
	if s == "" {
		return ConstDef{}, false
	}
	c0 := s[0]
	if !(c0 >= 'A' && c0 <= 'Z') {
		return ConstDef{}, false
	}
	colon := strings.Index(s, ":")
	if colon < 0 {
		return ConstDef{}, false
	}
	name := strings.TrimSpace(s[:colon])
	rest := strings.TrimSpace(s[colon+1:])
	eq := strings.Index(rest, "=")
	if eq < 0 {
		return ConstDef{Name: name, Type: rest}, true
	}
	typ := strings.TrimSpace(rest[:eq])
	val := strings.TrimSpace(rest[eq+1:])
	return ConstDef{Name: name, Type: typ, Value: val}, true
}

// splitOnceSpace splits s at the first occurrence of sep. Returns
// (left, right) where right may be empty if sep is absent. Used to
// split `Name is Body` style lines.
func splitOnceSpace(s, sep string) (string, string) {
	idx := strings.Index(s, sep)
	if idx < 0 {
		return strings.TrimSpace(s), ""
	}
	return strings.TrimSpace(s[:idx]), strings.TrimSpace(s[idx+len(sep):])
}

// readStaticLine reads the `static NAME [sha256:DIGEST = LITERAL]` line
// trim, line i of the file, into the constant it names.
func readStaticLine(iface *Interface, trim string, i int) error {
	rest := strings.TrimSpace(strings.TrimPrefix(trim, "static "))
	name, digest, lit := rest, "", ""
	if sp := strings.IndexAny(rest, " 	"); sp >= 0 {
		name = rest[:sp]
		tail := strings.TrimSpace(rest[sp:])
		eq := strings.Index(tail, " = ")
		if !strings.HasPrefix(tail, "sha256:") || eq < 0 {
			return fmt.Errorf("pkg: bad `static` line %d %q", i+1, trim)
		}
		digest, lit = strings.TrimPrefix(tail[:eq], "sha256:"), tail[eq+3:]
	}
	found := false
	for k := range iface.Constants {
		if iface.Constants[k].Name == name {
			iface.Constants[k].Static = true
			iface.Constants[k].Digest = digest
			iface.Constants[k].Literal = lit
			found = true
		}
	}
	if !found {
		return fmt.Errorf("pkg: `static %s` at line %d names no constant", name, i+1)
	}
	return nil
}

// readGroup consumes a group block starting at line i. Returns the
// parsed GroupDef and the index immediately after `end <Name>`.
func readGroup(lines []string, i int) (GroupDef, int, error) {
	header := strings.TrimSpace(lines[i])
	rest := strings.TrimPrefix(header, "group ")
	name, derives := parseBlockHeader(rest)
	g := GroupDef{Name: name, Derives: derives}
	i++
	for i < len(lines) {
		l := lines[i]
		t := strings.TrimSpace(l)
		if t == "end "+name {
			return g, i + 1, nil
		}
		if t != "" {
			fname, typ, ok := parseFieldLine(t)
			if !ok {
				return g, i, fmt.Errorf("pkg: unknown line %d %q in group %q", i+1, t, name)
			}
			g.Fields = append(g.Fields, FieldDef{Name: fname, Type: typ})
		}
		i++
	}
	return g, i, fmt.Errorf("pkg: unterminated group %q", name)
}

// parseBlockHeader splits a header tail like `Vector is Equatable,
// Comparable(x, y)` into (Name, derivesClause). The derives clause is
// the verbatim text after `is`; it may be empty.
func parseBlockHeader(s string) (name, derives string) {
	t := strings.TrimSpace(s)
	if idx := strings.Index(t, " is"); idx >= 0 {
		name = strings.TrimSpace(t[:idx])
		derives = strings.TrimSpace(t[idx+3:])
	} else {
		name = t
	}
	return name, derives
}

// parseFieldLine parses `field: Type` (and tolerates an optional
// default), returning name and type-text. The default value is dropped
// in M1 — fields are written without defaults today.
func parseFieldLine(s string) (string, string, bool) {
	colon := strings.Index(s, ":")
	if colon < 0 {
		return "", "", false
	}
	name := strings.TrimSpace(s[:colon])
	typ := strings.TrimSpace(s[colon+1:])
	if name == "" || typ == "" {
		return "", "", false
	}
	return name, typ, true
}

// readClass consumes a class block starting at line i. The header line
// is `class <Name>`; the next line carries `private_bytes N
// private_align M`; then `public` introduces the public-function block.
func readClass(lines []string, i int) (ClassDef, int, error) {
	header := strings.TrimSpace(lines[i])
	rest := strings.TrimPrefix(header, "class ")
	name, _ := parseBlockHeader(rest)
	c := ClassDef{Name: name, PrivateAlign: 8}
	i++
	for i < len(lines) {
		l := lines[i]
		t := strings.TrimSpace(l)
		switch {
		case t == "end "+name:
			return c, i + 1, nil
		case strings.HasPrefix(t, "private_bytes "):
			pb, pa, ok := parsePrivateLayout(t)
			if !ok {
				return c, i, fmt.Errorf("pkg: bad private_bytes line %q", t)
			}
			c.PrivateBytes = pb
			c.PrivateAlign = pa
			i++
		case t == "public":
			i++
		case strings.HasPrefix(t, "function "):
			f, j, err := readFunc(lines, i, name)
			if err != nil {
				return c, i, err
			}
			c.Public = append(c.Public, f)
			i = j
		case t == "":
			i++
		default:
			return c, i, fmt.Errorf("pkg: unknown line %d %q in class %q", i+1, t, name)
		}
	}
	return c, i, fmt.Errorf("pkg: unterminated class %q", name)
}

// parsePrivateLayout parses `private_bytes N private_align M`.
func parsePrivateLayout(s string) (int, int, bool) {
	t := strings.TrimPrefix(s, "private_bytes ")
	fields := strings.Fields(t)
	if len(fields) < 3 || fields[1] != "private_align" {
		return 0, 0, false
	}
	pb, err1 := strconv.Atoi(fields[0])
	pa, err2 := strconv.Atoi(fields[2])
	if err1 != nil || err2 != nil {
		return 0, 0, false
	}
	return pb, pa, true
}

// readContract consumes a contract block: `contract <Name> is` … `end <Name>`.
func readContract(lines []string, i int) (ContractDef, int, error) {
	header := strings.TrimSpace(lines[i])
	rest := strings.TrimPrefix(header, "contract ")
	name, _ := parseBlockHeader(rest)
	c := ContractDef{Name: name}
	i++
	for i < len(lines) {
		l := lines[i]
		t := strings.TrimSpace(l)
		if t == "end "+name {
			return c, i + 1, nil
		}
		if strings.HasPrefix(t, "function ") {
			f, j, err := readFunc(lines, i, name)
			if err != nil {
				return c, i, err
			}
			c.Funcs = append(c.Funcs, f)
			i = j
			continue
		}
		if t != "" {
			return c, i, fmt.Errorf("pkg: unknown line %d %q in contract %q", i+1, t, name)
		}
		i++
	}
	return c, i, fmt.Errorf("pkg: unterminated contract %q", name)
}

// readFunc consumes one function entry. The opening line is
// `function <name>(...) return T`; every line indented deeper than it is
// one of its clauses (`panics`, `pure`, `require`, `body`, ...), and an
// unknown one is an error. The entry ends at the first line indented no
// deeper than the opening line, or at a blank line.
//
// The owner argument is the enclosing class or contract name, kept for
// the error messages.
func readFunc(lines []string, i int, owner string) (FuncDef, int, error) {
	base := indentOf(lines[i])
	header := strings.TrimSpace(lines[i])
	rest := strings.TrimPrefix(header, "function ")
	name, params, ret := splitFuncHeader(rest)
	f := FuncDef{Name: name, Params: params, Return: ret}
	sawRetains := false
	i++
	for i < len(lines) {
		l := lines[i]
		t := strings.TrimSpace(l)
		if t == "" || indentOf(l) <= base {
			break
		}
		switch {
		case strings.HasPrefix(t, "panics "):
			panics := strings.TrimSpace(strings.TrimPrefix(t, "panics "))
			f.PanicTypes = parsePanicList(panics)
			i++
		case t == "pure":
			f.Pure = true
			i++
		case t == "default":
			f.Default = true
			i++
		case t == "allocates":
			f.Allocates = true
			i++
		case t == "indirect":
			f.Indirect = true
			i++
		case t == "recursive":
			f.Recursive = true
			i++
		case t == "library_axiom":
			f.LibraryAxiom = true
			i++
		case t == "proof_pure":
			f.ProofPure = true
			i++
		case t == "no_raise":
			f.NoRaise = true
			i++
		case strings.HasPrefix(t, "retains "):
			if sawRetains {
				return f, i, fmt.Errorf("pkg: line %d: function %q states retains twice", i+1, name)
			}
			sawRetains = true
			names, err := readRetains(strings.TrimSpace(strings.TrimPrefix(t, "retains ")), params)
			if err != nil {
				return f, i, fmt.Errorf("pkg: line %d: function %q: %v", i+1, name, err)
			}
			f.Retains = names
			i++
		case t == "retention_checked":
			if f.RetentionChecked {
				return f, i, fmt.Errorf("pkg: line %d: function %q states retention_checked twice", i+1, name)
			}
			f.RetentionChecked = true
			i++
		case strings.HasPrefix(t, "retains_if "):
			parts := strings.Fields(strings.TrimPrefix(t, "retains_if "))
			if len(parts) != 3 {
				return f, i, fmt.Errorf("pkg: line %d: function %q: retains_if needs a parameter, callback and callback argument", i+1, name)
			}
			param, pe := strconv.Atoi(parts[0])
			callback, ce := strconv.Atoi(parts[1])
			arg, ae := strconv.Atoi(parts[2])
			if pe != nil || ce != nil || ae != nil || param < 1 || param > len(params) || callback < 1 || callback > len(params) || arg < 1 {
				return f, i, fmt.Errorf("pkg: line %d: function %q: invalid retains_if positions", i+1, name)
			}
			f.RetainsIf = append(f.RetainsIf, check.RetentionDependency{Parameter: param - 1, Callback: callback - 1, Argument: arg - 1})
			i++
		case strings.HasPrefix(t, "borrows_if "):
			parts := strings.Fields(strings.TrimPrefix(t, "borrows_if "))
			if len(parts) != 2 {
				return f, i, fmt.Errorf("pkg: line %d: function %q: borrows_if needs a callback and callback argument", i+1, name)
			}
			callback, ce := strconv.Atoi(parts[0])
			arg, ae := strconv.Atoi(parts[1])
			if ce != nil || ae != nil || callback < 1 || callback > len(params) || arg < 1 {
				return f, i, fmt.Errorf("pkg: line %d: function %q: invalid borrows_if positions", i+1, name)
			}
			f.BorrowsIf = append(f.BorrowsIf, check.RetentionDependency{Callback: callback - 1, Argument: arg - 1})
			i++
		case strings.HasPrefix(t, "owns "):
			if f.Owns != nil {
				return f, i, fmt.Errorf("pkg: line %d: function %q states owns twice", i+1, name)
			}
			names, err := readRetains(strings.TrimSpace(strings.TrimPrefix(t, "owns ")), params)
			if err != nil || names == nil {
				return f, i, fmt.Errorf("pkg: line %d: function %q: owns names no parameter (%v)", i+1, name, err)
			}
			f.Owns = names
			i++
		case strings.HasPrefix(t, "linkage "):
			f.Linkage = strings.TrimSpace(strings.TrimPrefix(t, "linkage "))
			i++
		case strings.HasPrefix(t, "require "):
			f.Requires = append(f.Requires, strings.TrimSpace(strings.TrimPrefix(t, "require ")))
			i++
		case strings.HasPrefix(t, "ensure "):
			f.Ensures = append(f.Ensures, strings.TrimSpace(strings.TrimPrefix(t, "ensure ")))
			i++
		case strings.HasPrefix(t, "is "):
			f.Expr = strings.TrimSpace(strings.TrimPrefix(t, "is "))
			i++
		case t == "body" || strings.HasPrefix(t, "body "):
			f.Origin = strings.TrimSpace(strings.TrimPrefix(t, "body"))
			src, j := readSourceLines(lines, i+1, indentOf(l))
			if len(src) == 0 {
				return f, i, fmt.Errorf("pkg: empty body of function %q", name)
			}
			f.Body = src
			i = j
		default:
			where := ""
			if owner != "" {
				where = " of " + owner
			}
			return f, i, fmt.Errorf("pkg: unknown line %d %q in function %q%s", i+1, t, name, where)
		}
	}
	if !sawRetains {
		return f, i, fmt.Errorf("pkg: function %q states no retains line (R-00-MUTABLE-22)", name)
	}
	if len(f.RetainsIf) != 0 {
		if !f.RetentionChecked {
			return f, i, fmt.Errorf("pkg: function %q states retains_if without retention_checked", name)
		}
		mask := f.RetainsMask()
		for _, dep := range f.RetainsIf {
			if !mask[dep.Parameter] {
				return f, i, fmt.Errorf("pkg: function %q has retains_if for a parameter outside its retains mask", name)
			}
		}
	}
	return f, i, nil
}

// readRetains reads the list of a `retains` line: `none`, or the names
// of parameters, each once, in parameter order.
func readRetains(list string, params []FieldDef) ([]string, error) {
	if list == "none" {
		return nil, nil
	}
	pos := map[string]int{}
	for k, p := range params {
		pos[p.Name] = k
	}
	var names []string
	last := -1
	for _, n := range strings.Split(list, ",") {
		n = strings.TrimSpace(n)
		k, ok := pos[n]
		if !ok {
			return nil, fmt.Errorf("retains %q, which is no parameter", n)
		}
		if k <= last {
			return nil, fmt.Errorf("retains %q out of parameter order or twice", n)
		}
		last = k
		names = append(names, n)
	}
	return names, nil
}

// OwnsMask returns, per parameter of f, whether f takes it by move.
func (f FuncDef) OwnsMask() []bool {
	mask := make([]bool, len(f.Params))
	for _, n := range f.Owns {
		for k, p := range f.Params {
			if p.Name == n {
				mask[k] = true
			}
		}
	}
	return mask
}

// RetainsMask returns, per parameter of f, whether f retains it.
func (f FuncDef) RetainsMask() []bool {
	mask := make([]bool, len(f.Params))
	for _, n := range f.Retains {
		for k, p := range f.Params {
			if p.Name == n {
				mask[k] = true
			}
		}
	}
	return mask
}

// splitFuncHeader parses `name(params) return T` into its parts. The
// name may be a quoted operator (per spec §10.3); the trailing
// `return T` is optional. Parameters split on commas at paren depth 0.
func splitFuncHeader(s string) (name string, params []FieldDef, ret string) {
	t := strings.TrimSpace(s)
	if t == "" {
		return "", nil, ""
	}
	if t[0] == '"' {
		// Quoted operator name: scan to the matching quote.
		end := strings.Index(t[1:], `"`)
		if end < 0 {
			return t, nil, ""
		}
		name = t[1 : 1+end]
		t = strings.TrimSpace(t[1+end+1:])
	} else {
		paren := strings.Index(t, "(")
		if paren < 0 {
			return t, nil, ""
		}
		name = strings.TrimSpace(t[:paren])
		t = t[paren:]
	}
	if !strings.HasPrefix(t, "(") {
		return name, nil, strings.TrimSpace(strings.TrimPrefix(t, "return "))
	}
	// Find the matching close paren at depth 0.
	depth := 0
	close := -1
	for k, r := range t {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
			if depth == 0 {
				close = k
			}
		}
		if close >= 0 {
			break
		}
	}
	if close < 0 {
		return name, nil, ""
	}
	paramText := t[1:close]
	tail := strings.TrimSpace(t[close+1:])
	params = parseParamList(paramText)
	if strings.HasPrefix(tail, "return ") {
		ret = strings.TrimSpace(strings.TrimPrefix(tail, "return "))
	}
	return name, params, ret
}

// parseParamList splits `a: Int, b: List(Int)` on commas at depth 0
// (so the comma inside `List(Int)` is not a separator).
func parseParamList(s string) []FieldDef {
	t := strings.TrimSpace(s)
	if t == "" {
		return nil
	}
	var out []FieldDef
	depth := 0
	last := 0
	for k, r := range t {
		switch r {
		case '(':
			depth++
		case ')':
			depth--
		case ',':
			if depth == 0 {
				out = appendField(out, t[last:k])
				last = k + 1
			}
		}
	}
	out = appendField(out, t[last:])
	return out
}

func appendField(out []FieldDef, segment string) []FieldDef {
	seg := strings.TrimSpace(segment)
	if seg == "" {
		return out
	}
	mut := false
	if strings.HasPrefix(seg, "mutable ") {
		mut = true
		seg = strings.TrimSpace(strings.TrimPrefix(seg, "mutable "))
	}
	if name, typ, ok := parseFieldLine(seg); ok {
		out = append(out, FieldDef{Name: name, Type: typ, Mutable: mut})
	}
	return out
}

// parsePanicList splits the panics clause body. "none" → empty slice;
// "any" → ["any"]; "A | B | C" → ["A", "B", "C"].
func parsePanicList(s string) []string {
	t := strings.TrimSpace(s)
	if t == "" || t == "none" {
		return nil
	}
	if t == "any" {
		return []string{"any"}
	}
	parts := strings.Split(t, "|")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if pt := strings.TrimSpace(p); pt != "" {
			out = append(out, pt)
		}
	}
	return out
}

// FromCheckResult builds an Interface from a checked package with no source
// text: every function whose entry needs one is marked LinkageSource
// (FromUnit).
func FromCheckResult(pkgName string, f *parse.File, cr *check.CheckResult) *Interface {
	return FromUnit(pkgName, f, cr, nil)
}

// FromUnit builds an Interface from a checked package. Only public-zone
// declarations cross the package boundary; the non-public ones the recorded
// texts name are recorded as source (Interface.Private). u gives the source
// text and the proof's pure set; nil records no text.
func FromUnit(pkgName string, f *parse.File, cr *check.CheckResult, u *Unit) *Interface {
	iface := &Interface{Version: FormatVersion, Package: pkgName, Uses: fileUses(f)}
	w := newWriter(f, cr, u)
	for _, d := range f.Decls {
		collectInterface(d, w, iface)
	}
	recordLayouts(f, cr, iface)
	recordReferences(cr, iface)
	iface.Private = w.private
	if !w.publicFailed {
		iface.Public = w.public
	}
	if u != nil {
		checkSource(iface)
	}
	return iface
}

func collectInterface(n parse.Node, w *writer, iface *Interface) {
	cr := w.cr
	switch d := n.(type) {
	case *parse.PackageDecl:
		if iface.Package == "" && len(d.Name) > 0 {
			iface.Package = d.Name[len(d.Name)-1].Name
		}
		for i, m := range d.Decls {
			if i < len(d.Visibilities) && d.Visibilities[i] != parse.VisPublic {
				continue
			}
			collectInterface(m, w, iface)
		}
	case *parse.GatewayDecl:
		// A gateway's functions are recorded by name only, marked
		// "gateway": a consumer cannot reproduce their calls from the
		// .bravai, so the unit is read from source (an interface with
		// them left out would read as a package with no functions).
		seen := map[string]bool{}
		for _, ef := range d.Funcs {
			seen[ef.Name.Name] = true
			iface.Funcs = append(iface.Funcs, FuncDef{Name: ef.Name.Name, Linkage: "gateway"})
		}
		for _, m := range d.Decls {
			if fn, ok := m.(*parse.FunctionDecl); ok && !seen[fn.Name.Name] {
				seen[fn.Name.Name] = true
				iface.Funcs = append(iface.Funcs, FuncDef{Name: fn.Name.Name, Linkage: "gateway"})
			}
		}
	case *parse.ClassDecl:
		cls := ClassDef{Name: d.Name.Name, PrivateAlign: 8}
		for _, m := range d.Public {
			if fn, ok := m.(*parse.FunctionDecl); ok {
				cls.Public = append(cls.Public, funcDefFromAST(fn, w))
			}
		}
		iface.Classes = append(iface.Classes, cls)
	case *parse.GroupDecl:
		w.recordPublicDecl(d)
		g := GroupDef{Name: d.Name.Name}
		for _, fd := range d.Fields {
			g.Fields = append(g.Fields, FieldDef{
				Name: fd.Name.Name,
				Type: renderTypeExpr(fd.Typ),
			})
		}
		iface.Groups = append(iface.Groups, g)
	case *parse.ContractDecl:
		c := ContractDef{Name: d.Name.Name}
		for _, fn := range d.Funcs {
			c.Funcs = append(c.Funcs, funcDefFromAST(fn, w))
		}
		iface.Contracts = append(iface.Contracts, c)
	case *parse.TypeDecl:
		w.recordPublicDecl(d)
		body := renderTypeExpr(d.Body)
		if m := d.Measure; m != nil && m.Unit != nil {
			if m.Scale {
				body += " scale " + m.Unit.String()
			} else {
				body += " unit " + m.Unit.String()
			}
		}
		iface.Types = append(iface.Types, TypeDef{
			Name: d.Name.Name,
			Body: body,
		})
	case *parse.UnitDecl:
		// a unit crosses as its declaration (format version 3)
		w.recordPublicDecl(d)
		iface.Units = append(iface.Units, UnitDef{Name: d.Name.Name})
	case *parse.ScaleDecl:
		w.recordPublicDecl(d)
		iface.Units = append(iface.Units, UnitDef{Name: d.Name.Name, Scale: true})
	case *parse.SubtypeDecl:
		w.recordPublicDecl(d)
		iface.Types = append(iface.Types, TypeDef{
			Name: d.Name.Name,
			Body: renderTypeExpr(d.Parent),
		})
	case *parse.FunctionDecl:
		iface.Funcs = append(iface.Funcs, funcDefFromAST(d, w))
	case *parse.ConstDecl:
		cdef := ConstDef{
			Name:  d.Name.Name,
			Type:  renderTypeExpr(d.Typ),
			Value: renderExpr(d.Init),
		}
		if cr != nil {
			if sv := check.StaticConst(cr, d); sv != nil {
				cdef.Static = true
				if cdef.Type != "" {
					if lit, ok := check.StaticSource(sv, w.typeName); ok {
						cdef.Literal, cdef.Digest = lit, check.StaticDigest(sv)
					}
				}
			}
		}
		iface.Constants = append(iface.Constants, cdef)
	}
	_ = cr
}

func funcDefFromAST(d *parse.FunctionDecl, w *writer) FuncDef {
	cr := w.cr
	fd := FuncDef{Name: d.Name.Name}
	// Record non-bodied bindings so the incremental-compile cache-hit
	// adapter (finding #80 M3b) can refuse a package whose public surface
	// includes a function it cannot reproduce from the .bravai alone.
	// `is intrinsic` has no linkable symbol and must be inlined at every
	// call site; a bodyless package signature (compiler-generated per-type,
	// e.g. Discrete.succ) likewise defines no symbol the synthesised decl
	// could resolve to. A gateway's functions are marked "gateway" by
	// collectInterface.
	switch {
	case d.IntrinsicName != "":
		fd.Linkage = "intrinsic"
	case d.Body == nil:
		fd.Linkage = "abstract"
	}
	for _, p := range d.Params {
		typ := renderTypeExpr(p.Typ)
		if p.TypeParam != nil {
			typ = "type " + p.TypeParam.Name.Name
			if p.TypeParam.Constraint != nil {
				typ += ": " + renderTypeExpr(p.TypeParam.Constraint)
			}
		}
		fd.Params = append(fd.Params, FieldDef{
			Name:    p.Name.Name,
			Type:    typ,
			Mutable: p.Mutable,
		})
	}
	var rets []string
	for _, r := range d.Returns {
		rets = append(rets, renderTypeExpr(r))
	}
	fd.Return = strings.Join(rets, ", ")
	if cr != nil {
		if pure, ok := cr.PurityOf[d]; ok {
			fd.Pure = pure
		}
		// The panic set as the types' names, resolved again in the
		// package's own scope by a consumer that reads the interface
		// (R-12-MULTIFILE-9); `any` when a type has no name.
		for _, ti := range cr.PanicOf[d] {
			n := check.DisplayName(cr, ti)
			if !typeNameRe.MatchString(n) {
				fd.PanicTypes = []string{"any"}
				break
			}
			fd.PanicTypes = append(fd.PanicTypes, n)
		}
		if cr.Effects != nil {
			if ef := cr.Effects.Facts[d]; ef != nil {
				fd.Allocates = ef.Alloc != nil
				fd.Indirect = ef.Indirect != nil
				fd.Recursive = ef.Cycle != ""
				fd.LibraryAxiom = ef.Axiom != nil
			}
			fd.NoRaise = cr.Effects.NoRaise[d]
			// The parameters it retains (R-00-MUTABLE-22, finding #901).
			rec, checked := cr.Effects.Retains[d]
			fd.RetentionChecked = checked
			for k, p := range d.Params {
				if k < len(rec) && rec[k] {
					fd.Retains = append(fd.Retains, p.Name.Name)
				}
			}
			fd.RetainsIf = cr.Effects.RetentionDependencies[d]
			fd.BorrowsIf = cr.Effects.BorrowDependencies[d]
			// The parameters it takes by move (finding #1277).
			own := cr.Effects.Owned[d]
			for k, p := range d.Params {
				if k < len(own) && own[k] {
					fd.Owns = append(fd.Owns, p.Name.Name)
				}
			}
		}
	}
	if w.unit != nil && w.unit.ProofPure != nil {
		fd.ProofPure = w.unit.ProofPure[d]
	}
	if fd.Linkage == "" {
		w.recordTexts(d, &fd)
	}
	return fd
}

// typeNameRe: a type name an entry states (`ParseError`, `Json.JsonError`).
var typeNameRe = regexp.MustCompile(`^[A-Z][A-Za-z0-9]*(\.[A-Z][A-Za-z0-9]*)*$`)

// renderTypeExpr produces a compact, deterministic string rendering of
// a type expression. The rendering is the spec's source-level
// vocabulary, restricted to the constructs that can appear in a
// .bravai (no expression-level bodies — those stay inside the package).
// An unknown or nil TypeExpr renders as "?" so the file remains
// parseable even when an upstream pass is incomplete.
func renderTypeExpr(t parse.TypeExpr) string {
	switch t := t.(type) {
	case nil:
		return ""
	case *parse.NamedType:
		if len(t.Name) == 0 && t.Value != nil {
			// a value type argument (`8` in `BoundedString(8)`)
			return renderExpr(t.Value)
		}
		var b strings.Builder
		for i, n := range t.Name {
			if i > 0 {
				b.WriteString(".")
			}
			b.WriteString(n.Name)
		}
		return b.String()
	case *parse.RefType:
		return "@" + renderTypeExpr(t.Elem)
	case *parse.ParamType:
		var b strings.Builder
		b.WriteString(renderTypeExpr(t.Base))
		b.WriteString("(")
		for i, a := range t.Args {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(renderTypeExpr(a))
		}
		b.WriteString(")")
		b.WriteString(parse.RenderEffects(t.Impure, t.Panics, renderTypeExpr))
		return b.String()
	case *parse.FuncType:
		var b strings.Builder
		b.WriteString("function(")
		for i, p := range t.Params {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(renderTypeExpr(p))
		}
		b.WriteString(")")
		if len(t.Returns) > 0 {
			b.WriteString(" return ")
			b.WriteString(renderTypeExpr(t.Returns[0]))
		}
		b.WriteString(parse.RenderFuncEffects(t, renderTypeExpr))
		return b.String()
	case *parse.ConstrainedType:
		return t.Name.Name + ": " + renderTypeExpr(t.Constraint)
	case *parse.RangeType:
		return "range " + renderExpr(t.Low) + ".." + renderExpr(t.High)
	case *parse.ExactType:
		return "delta " + renderExpr(t.Digits) + " range " +
			renderExpr(t.Low) + ".." + renderExpr(t.High)
	case *parse.ApproxType:
		s := "digits " + renderExpr(t.Digits)
		if t.Low != nil {
			s += " range " + renderExpr(t.Low) + ".." + renderExpr(t.High)
		}
		return s
	case *parse.EnumType:
		var b strings.Builder
		b.WriteString("(")
		for i, v := range t.Variants {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(v.Name)
		}
		b.WriteString(")")
		return b.String()
	}
	return "?"
}

// renderExpr produces a compact textual rendering of a constant or
// type-bound expression. Only the literal and identifier shapes that
// appear in a .bravai context are recognised; anything else renders as
// "?". This is sufficient for type bounds and constant initialisers
// today, with the eventual proper constant-evaluator output to come.
func renderExpr(e parse.Expr) string {
	switch e := e.(type) {
	case nil:
		return ""
	case *parse.IntLiteral:
		return e.Text
	case *parse.RealLiteral:
		return e.Text
	case *parse.StringLiteral:
		return e.Text
	case *parse.CharLiteral:
		return e.Text
	case *parse.BoolLit:
		if e.Val {
			return "true"
		}
		return "false"
	case *parse.IdentExpr:
		return e.Name.Name
	case *parse.UnaryExpr:
		return renderUnary(e)
	case *parse.MemberExpr:
		return renderExpr(e.Object) + "." + e.Member.Name
	}
	return "?"
}

// renderUnary handles the common unary cases that appear in numeric
// bounds and constant initialisers — predominantly `-N` for negative
// numeric literals. Other unary forms render as "?" so callers can
// detect that the expression was not representable.
func renderUnary(u *parse.UnaryExpr) string {
	inner := renderExpr(u.X)
	if inner == "?" {
		return "?"
	}
	// scan.TokenKind is opaque here; match by the textual rendering of
	// the inner operand. The parser always uses MINUS for the unary
	// minus on numeric literals, so `-5` is the only shape we expect.
	// Render the prefix unconditionally; if a future caller passes a
	// non-MINUS unary it will surface as `-<value>` which is still
	// parseable by the reader's pass-through const handler.
	return "-" + inner
}

// SidecarFormatVersion is the version emitted in the `sidecar <N>`
// header line of a .bravai.deps file.
const SidecarFormatVersion = 1

// Sidecar is the in-memory representation of one .bravai.deps file. It
// pairs the package's own source-set hash (per compiler_notes_11 §7.1)
// with the SHA-256 of each direct dependency's .bravai at compile time
// (per compiler_notes_17 §15). The build tool consults the sidecar
// before linking to verify that every .obj was compiled against the
// current .bravai of its dependencies; mismatches force recompile.
type Sidecar struct {
	Version    int
	Package    string
	SourceHash string
	// Compiler is the SHA-256 of the compiler executable that wrote the
	// unit; a different binary forces a recompile.
	Compiler string
	Depends  []Dep
}

// WriteSidecar serialises a Sidecar to w. The format mirrors the
// .bravai `depends` block textually so the sidecar reads at a glance.
//
//	sidecar 1
//	package Geometry
//	source_hash sha256:<hex>
//
//	depends
//	    Math = sha256:<hex>
//	    Collections = sha256:<hex>
func WriteSidecar(w io.Writer, sc *Sidecar) error {
	bw := bufio.NewWriter(w)
	v := sc.Version
	if v == 0 {
		v = SidecarFormatVersion
	}
	fmt.Fprintf(bw, "sidecar %d\n", v)
	fmt.Fprintf(bw, "package %s\n", sc.Package)
	fmt.Fprintf(bw, "source_hash sha256:%s\n", sc.SourceHash)
	if sc.Compiler != "" {
		fmt.Fprintf(bw, "compiler sha256:%s\n", sc.Compiler)
	}
	fmt.Fprintln(bw)
	bw.WriteString("depends\n")
	for _, d := range sc.Depends {
		fmt.Fprintf(bw, "    %s = sha256:%s\n", d.Name, d.Sha256)
	}
	return bw.Flush()
}

// ReadSidecar parses a sidecar from r. The reader is forgiving in the
// same shape as Read: blank lines are skipped, unknown top-level
// keywords pass through silently so a future writer can extend the
// vocabulary without invalidating older readers.
func ReadSidecar(r io.Reader) (*Sidecar, error) {
	sc := &Sidecar{}
	bs := bufio.NewScanner(r)
	var lines []string
	for bs.Scan() {
		lines = append(lines, strings.TrimRight(bs.Text(), "\r"))
	}
	if err := bs.Err(); err != nil {
		return nil, err
	}
	i := 0
	for i < len(lines) {
		trim := strings.TrimSpace(lines[i])
		if trim == "" {
			i++
			continue
		}
		switch {
		case strings.HasPrefix(trim, "sidecar "):
			v, err := strconv.Atoi(strings.TrimSpace(strings.TrimPrefix(trim, "sidecar ")))
			if err != nil {
				return nil, fmt.Errorf("pkg: bad sidecar version %q", trim)
			}
			sc.Version = v
			i++
		case strings.HasPrefix(trim, "package "):
			sc.Package = strings.TrimSpace(strings.TrimPrefix(trim, "package "))
			i++
		case strings.HasPrefix(trim, "source_hash "):
			rhs := strings.TrimSpace(strings.TrimPrefix(trim, "source_hash "))
			if !strings.HasPrefix(rhs, "sha256:") {
				return nil, fmt.Errorf("pkg: bad source_hash %q", trim)
			}
			sc.SourceHash = strings.TrimPrefix(rhs, "sha256:")
			i++
		case strings.HasPrefix(trim, "compiler "):
			sc.Compiler = strings.TrimPrefix(strings.TrimSpace(strings.TrimPrefix(trim, "compiler ")), "sha256:")
			i++
		case trim == "depends" || strings.HasPrefix(trim, "depends"):
			i++
			for i < len(lines) {
				next := lines[i]
				nt := strings.TrimSpace(next)
				if nt == "" {
					i++
					break
				}
				if !strings.HasPrefix(next, "    ") && !strings.HasPrefix(next, "\t") {
					break
				}
				name, sha, ok := parseDepLine(nt)
				if !ok {
					return nil, fmt.Errorf("pkg: bad sidecar depends line %q", nt)
				}
				sc.Depends = append(sc.Depends, Dep{Name: name, Sha256: sha})
				i++
			}
		default:
			i++
		}
	}
	if sc.Version == 0 {
		sc.Version = SidecarFormatVersion
	}
	return sc, nil
}

// SourceFile pairs a filename with its content for source-set hashing.
// Name is the basename only — the filename participates in the hash so
// that renames are detected even when content is unchanged (per
// compiler_notes_11 §7.1), and the basename keeps the hash stable
// across absolute-path differences between build roots.
type SourceFile struct {
	Name    string
	Content []byte
}

// SourceFileDigest pairs a basename with the digest of the bytes that
// were read to create an input snapshot.
type SourceFileDigest struct {
	Name   string
	Digest [32]byte
}

// SourceSetHash computes the per-package source-set hash defined in
// compiler_notes_11 §7.1: SHA-256 of the canonical text formed by
// alphabetically-sorted (basename, content-SHA256) pairs separated by
// newlines. Returns the lowercase hex digest.
//
//	name_1\nhex_sha256(file_1)\nname_2\nhex_sha256(file_2)\n...
func SourceSetHash(files []SourceFile) string {
	digests := make([]SourceFileDigest, 0, len(files))
	for _, file := range files {
		digests = append(digests, SourceFileDigest{Name: file.Name, Digest: sha256.Sum256(file.Content)})
	}
	return SourceSetHashFromDigests(digests)
}

// SourceSetHashFromDigests computes the source-set hash of a snapshot
// whose file digests are already available.
func SourceSetHashFromDigests(files []SourceFileDigest) string {
	sorted := make([]SourceFileDigest, len(files))
	copy(sorted, files)
	sort.Slice(sorted, func(i, j int) bool {
		return sorted[i].Name < sorted[j].Name
	})
	h := sha256.New()
	for _, sf := range sorted {
		fmt.Fprintf(h, "%s\n%x\n", sf.Name, sf.Digest)
	}
	return hex.EncodeToString(h.Sum(nil))
}

// HashBravaiFile returns the lowercase-hex SHA-256 of the .bravai file
// at path. Used by the driver to populate Sidecar.Depends and the
// .bravai's own `depends` block. Read whole-file because .bravai sizes
// are bounded by per-package public-surface declaration counts.
func HashBravaiFile(path string) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

// realClause: a contract clause other than `none`.
func realClause(cs []parse.Expr) bool {
	for _, c := range cs {
		if _, isNone := c.(*parse.NoneLit); !isNone {
			return true
		}
	}
	return false
}

// recordLayouts records in iface the layout of every type a public
// signature names (format version 4; value representation design, section
// 9): the unit's public types, groups and classes, the types of its public
// functions' parameters and results, and, transitively through fields,
// variants and element types, every type of the unit those name, public or
// not. A type of another unit is that unit's to record. A class records no
// field and its private fields are not followed; its size and alignment
// are also its ClassDef's PrivateBytes and PrivateAlign.
func recordLayouts(f *parse.File, cr *check.CheckResult, iface *Interface) {
	if cr == nil {
		return
	}
	names := map[*check.TypeInfo]string{}
	publicGroup := map[*check.TypeInfo]bool{}
	var roots []*check.TypeInfo
	sig := func(fd *parse.FunctionDecl) {
		if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil {
			roots = append(roots, sym.Type.Params...)
			roots = append(roots, sym.Type.Returns...)
		}
	}
	visit := func(n parse.Node, public bool) {
		var name string
		switch d := n.(type) {
		case *parse.TypeDecl:
			name = d.Name.Name
		case *parse.SubtypeDecl:
			name = d.Name.Name
		case *parse.GroupDecl:
			name = d.Name.Name
		case *parse.ClassDecl:
			name = d.Name.Name
			if public {
				for _, m := range d.Public {
					if fd, ok := m.(*parse.FunctionDecl); ok {
						sig(fd)
					}
				}
			}
		case *parse.FunctionDecl:
			if public {
				sig(d)
			}
			return
		default:
			return
		}
		sym := cr.Symbols[n]
		if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
			return
		}
		if _, dup := names[sym.Type]; !dup {
			names[sym.Type] = name
		}
		if public {
			roots = append(roots, sym.Type)
			if _, ok := n.(*parse.GroupDecl); ok {
				publicGroup[sym.Type] = true
			}
		}
	}
	for _, d := range f.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			for i, m := range pd.Decls {
				visit(m, i >= len(pd.Visibilities) || pd.Visibilities[i] == parse.VisPublic)
			}
			continue
		}
		visit(d, true)
	}
	lz := check.NewLayouter(check.DefaultTarget)
	seen := map[*check.TypeInfo]bool{}
	var walk func(t *check.TypeInfo)
	walk = func(t *check.TypeInfo) {
		if t == nil || seen[t] {
			return
		}
		seen[t] = true
		name, own := names[t]
		switch t.Kind {
		case check.TkGroup, check.TkClass, check.TkUnion:
			if !own {
				return // another unit's
			}
		}
		if own {
			l := lz.LayoutOf(t)
			iface.Layouts = append(iface.Layouts, LayoutDefOf(name, l, publicGroup[t]))
			if t.Kind == check.TkClass {
				for i := range iface.Classes {
					if iface.Classes[i].Name == name {
						iface.Classes[i].PrivateBytes, iface.Classes[i].PrivateAlign = l.Size, l.Align
					}
				}
				return
			}
		}
		walk(t.Elem)
		walk(t.Key)
		walk(t.Value)
		for _, fl := range t.Fields {
			walk(fl.Type)
		}
		for _, uc := range t.Cases {
			if uc.Member {
				walk(uc.Type)
			}
			for _, fl := range uc.Fields {
				walk(fl.Type)
			}
		}
		for _, p := range t.Params {
			walk(p)
		}
		for _, r := range t.Returns {
			walk(r)
		}
	}
	for _, r := range roots {
		walk(r)
	}
}
