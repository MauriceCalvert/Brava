// Package parse implements Pass 2 of the Brava LLVM compiler. This file
// (ast.go) defines the AST node types listed in
// llvm_compiler/04_ast.md. The AST is immutable after construction; the
// type checker reads it and writes its results into a separate
// CheckResult, never mutating nodes in place.
package parse

import (
	"bravac/diag"
	"bravac/scan"
)

// Span aliases diag.Span so node fields read like the chapter spec without
// requiring callers to qualify the package.
type Span = diag.Span

// Ident is a bare name with its source location.
type Ident struct {
	Name string
	Span Span
}

// File is the root of the AST for one source file.
type File struct {
	Name         string // absolute path; may be empty for synthetic input
	Decls        []Node // top-level declarations in source order
	sourceDigest [32]byte
}

// SourceDigest identifies the bytes parsed into this file.
func (f *File) SourceDigest() [32]byte { return f.sourceDigest }

// nodeSpan reports the span covering the whole file (start of first decl
// to end of last decl). If there are no decls it returns the zero span.
func (f *File) nodeSpan() Span {
	if len(f.Decls) == 0 {
		return Span{}
	}
	return Span{Start: f.Decls[0].nodeSpan().Start, End: f.Decls[len(f.Decls)-1].nodeSpan().End}
}

// ----------------------------------------------------------------------
// Marker interfaces.
// ----------------------------------------------------------------------

// Node is the base marker interface for every AST node. The exported
// NodeSpan helper below provides a public way to read the span without
// touching the unexported method.
type Node interface{ nodeSpan() Span }

// NodeSpan returns the span of any AST node. It is the public escape hatch
// for the unexported nodeSpan() method on Node.
func NodeSpan(n Node) Span { return n.nodeSpan() }

// Decl marks a top-level declaration node.
type Decl interface {
	Node
	declNode()
}

// Stmt marks a statement node.
type Stmt interface {
	Node
	stmtNode()
}

// Expr marks an expression node.
type Expr interface {
	Node
	exprNode()
}

// TypeExpr marks a type-expression node.
type TypeExpr interface {
	Node
	typeNode()
}

// Marker structs. Each concrete node embeds the appropriate marker so that
// the unexported marker method is provided in one place rather than
// duplicated on every node. This keeps the interface-disjointness check
// (see ast_test.go) meaningful while concentrating coverage in a single
// callable method per category.
type declMark struct{}
type stmtMark struct{}
type exprMark struct{}
type typeMark struct{}

func (declMark) declNode() { _ = (*declMark)(nil) }
func (stmtMark) stmtNode() { _ = (*stmtMark)(nil) }
func (exprMark) exprNode() { _ = (*exprMark)(nil) }
func (typeMark) typeNode() { _ = (*typeMark)(nil) }

// ----------------------------------------------------------------------
// Declarations (chapter 4 §2).
// ----------------------------------------------------------------------

type UseDecl struct {
	declMark
	Span Span
	Path []Ident // qualified: [Math, Trig] for "use Math.Trig"
	// extra holds the further paths of a `use A, B` list until
	// expandUseLists splices them in as sibling UseDecls (R-12-USE-2).
	extra []*UseDecl
}

type TypeDecl struct {
	declMark
	Span Span
	Name Ident
	Body TypeExpr // RangeType | ExactType | ApproxType | EnumType | UnionTypeBody | NamedType | …
	// Measure is the `unit U` / `scale S` clause that ends a range,
	// `delta` or `digits` declaration (R-02-UNIT-4, R-02-SCALE-2); nil
	// when absent. The checker rejects it on any other body.
	Measure *Measure
}

type SubtypeDecl struct {
	declMark
	Span   Span
	Name   Ident
	Parent TypeExpr
	Low    Expr // narrowed lower bound (nil if absent)
	High   Expr // narrowed upper bound (nil if absent)
	// Except is the `except` operand list (R-02-EXCEPT-1, #431).
	Except     []Expr
	ExceptSpan Span
	// Measure is a `unit` or `scale` clause written on the subtype: a
	// subtype has its base's, so the checker rejects it (E_UNIT_DECL,
	// R-02-UNIT-4).
	Measure *Measure
}

type GroupDecl struct {
	declMark
	Span    Span
	Name    Ident
	Params  []TypeParam
	Fields  []FieldDef
	Derives *DerivesClause
	// Invariants are the `invariant <expr>` clauses (R-04-INV-1), over the fields' bare
	// names; expandGroupInvariants turns them into contract clauses.
	Invariants []Expr
}

type ClassDecl struct {
	declMark
	Span   Span
	Name   Ident
	Params []TypeParam
	Impls  []TypeExpr // implemented contracts
	// External marks `class Name is external`: storage and operations
	// are provided outside Brava (collection classes, StringBuilder).
	External bool
	Private  []Node // fields and private functions
	Public   []Node // public function signatures and bodies
}

type ContractDecl struct {
	declMark
	Span  Span
	Name  Ident
	Bases []TypeExpr // composed contracts (if any)
	Funcs []*FunctionDecl
}

type PackageDecl struct {
	declMark
	Span Span
	Name []Ident // qualified: [Math, Trig]
	// Decls is the source-order flat list of all package members.
	// Each member's zone (public/internal/private) is recorded in
	// Visibilities at the same index. Brief-17 stage 6 retired the
	// per-zone slices (Public/Internal/Private) in favour of this
	// flat representation; consumers that need zone separation now
	// read it from *parse.Package's Public/Internal/Private entry
	// slices (which also carry file-of-origin annotations) or filter
	// the flat list by Visibilities[i] themselves.
	Decls        []Node
	Visibilities []Visibility
	// Provides names the consumer package this package provides
	// `is separate` bodies for — `package ClockMocked provides Clock`
	// sets Provides = [Clock]. nil for an ordinary (non-provider)
	// package (brief 80, §12.14).
	Provides []Ident
}

type GatewayDecl struct {
	declMark
	Span  Span
	Name  []Ident
	Funcs []*ExternalFunction
	// Decls preserves the gateway's members as full FunctionDecls so a
	// provider gateway (`gateway ClockWindows provides Clock`) can
	// carry real Brava bodies, not only `is external` signatures. Funcs
	// remains the external-only projection consumed by the existing
	// lowerGateway path (brief 80, §12.14).
	Decls []Node
	// Provides names the consumer package this gateway provides
	// `is separate` bodies for. nil for an ordinary gateway
	// (brief 80, §12.14).
	Provides []Ident
}

type FunctionDecl struct {
	declMark
	Span     Span
	Name     Ident
	Params   []Parameter
	Returns  []TypeExpr
	Requires []Expr
	// Ensures holds the `ensure` postconditions (finding #426). They were
	// folded into Requires and so checked at entry, before `f'result`
	// existed, reporting a postcondition failure as a precondition.
	Ensures       []Expr
	Locals        []Node // TypedVarDecl | MutableVarDecl in the 'is' section
	Body          *Block // nil for FunctionSig (bodyless signature)
	IntrinsicName string // non-empty for `is intrinsic "name"`
	// IntrinsicArgs are the metadata strings after the intrinsic name
	// (`is intrinsic "llvm.read_register.i64" "cr3"`, R-16-INTR-5).
	IntrinsicArgs []string
	// IsExternal marks `is external [...]` functions (both the
	// `is external "lib" "sym"` form and the short runtime-binding
	// form). It distinguishes a deliberate external binding from a
	// bare signature: both have Body == nil and may carry no strings,
	// so without this flag the #205 checker cannot tell them apart
	// (brief 80 stage 2).
	IsExternal bool
	// IsSeparate marks `is separate` functions — a bodyless form whose
	// body is supplied by a build-selected provider (§11.1.3, §12.14;
	// brief 80). Body is nil; the function is legal in a package or a
	// gateway.
	IsSeparate bool
	// Panics is the declaration's `panics` clause, nil when absent. It is
	// mandatory on an `is separate` slot and illegal on any other
	// function declaration (R-11-SEPARATE-3, E_PANICS_CLAUSE).
	Panics *PanicsClause
	// Yields marks declarations whose signature uses `yield T` instead
	// of `return T`. For bodied functions the blockYields walk would
	// suffice, but external yield-fn signatures have no body; the lower
	// pass consults this flag to set the return type to TkSequence(T)
	// rather than the bare yield type. Finding #120 (#142 split).
	Yields bool
	// InvariantOf names the group whose invariant predicate this function is (generated by
	// expandGroupInvariants, R-04-INV-2), "" for a source function.
	InvariantOf string
	// ExportSym is the C symbol of a gateway function marked
	// `is exported "symbol"` (§16.8, R-16-CEXP-1), "" otherwise. The
	// function has a Brava body; `exported` is contextual after `is`.
	ExportSym  string
	ExportSpan Span
	// Gateway names the gateway declaring the function, "" elsewhere:
	// a gateway function called from outside it is Brava-facing
	// (R-16-HWTYPE-2).
	Gateway string
	// Ctor is non-nil for a class constructor (§7.4). The parser
	// desugars `constructor Name(params) require … is body end Name`
	// into an ordinary function named CtorFuncName(Name, template)
	// that returns the class: each top-level field assignment becomes
	// a CtorField local and a synthetic internal construction call is
	// appended as the final `return` (desugarConstructors).
	Ctor *CtorInfo
	// KeyDerived marks a comparison operator ("==" or "<") the parser
	// derives from a class's `equality_key` / `order_key` projection
	// (R-06-HASH-3/4, desugarKeyProjections). Every other comparison
	// operator function on a class is hand-written (R-06-HASH-5).
	KeyDerived bool
	// Interface marks a declaration read from a unit's interface file
	// (R-12-MULTIFILE-9): its body is in that unit's object, not here, so
	// Body is nil though the function is an ordinary Brava-bodied one (it
	// links as one and takes the Brava calling convention). Only the
	// driver sets it, on the bodyless public functions of a package
	// reconstructed from its .bravai (pkg Interface.Source).
	Interface bool
}

// CtorInfo records what a desugared constructor was written as.
type CtorInfo struct {
	Class    Ident    // the name after `constructor` (the class's name)
	Template bool     // first parameter written `from old: Name` (§7.4.2)
	Fields   []string // fields assigned by the body, in assignment order
}

// CtorFuncName is the internal function name of a class's
// constructors: `new_Box` for ordinary constructors and `copy_Box` for
// template constructors. A lowercase prefix joined by `_` to a
// MixedCase name fits no Brava name category (R-01-IDENT_CASE-7), so a
// user declaration can never collide with it. Calls `Box(...)` /
// `Box(from b, ...)` are bound to these names by the resolver.
func CtorFuncName(class string, template bool) string {
	if template {
		return "copy_" + class
	}
	return "new_" + class
}

// CtorDisplayName maps an internal constructor function name back to
// the class name it is called by, or returns name unchanged.
func CtorDisplayName(name string) string {
	for _, pre := range []string{"new_", "copy_"} {
		if len(name) > len(pre) && name[:len(pre)] == pre &&
			name[len(pre)] >= 'A' && name[len(pre)] <= 'Z' {
			return name[len(pre):]
		}
	}
	return name
}

// PanicsClause is a function declaration's `panics` clause
// (R-11-SEPARATE-3): `panics none`, `panics any`, or `panics A | B`.
type PanicsClause struct {
	Present bool
	None    bool
	Any     bool
	Types   []TypeExpr
	Span    Span
}

type YieldFunctionDecl struct {
	declMark
	Span     Span
	Name     Ident
	Params   []Parameter
	YieldTyp TypeExpr
	Locals   []Node
	Body     *Block
}

type ExternalFunction struct {
	declMark
	Span    Span
	Name    Ident
	Params  []Parameter
	Returns []TypeExpr
	Lib     string // empty = stub (no external binding)
	Sym     string
	// Ensures are the `ensure` clauses of the binding (R-16-EXT-2),
	// checked on return from the foreign code.
	Ensures []Expr
	// Bodied: the gateway function has a Brava body (it is no binding):
	// its FunctionDecl in the gateway's Decls is lowered as a function,
	// and nothing is declared for it as a foreign or runtime symbol.
	Bodied bool
}

// CallbackKind classifies the protocol of a callback declaration.
type CallbackKind uint8

const (
	CallbackPush CallbackKind = iota
	CallbackPull
	CallbackRequestResponse
)

type CallbackDecl struct {
	declMark
	Span     Span
	Name     Ident
	Kind     CallbackKind
	Params   []Parameter
	Returns  []TypeExpr
	Capacity Expr // nil if unbounded
	// Overflow is the `overflow block | drop | overwrite` policy
	// (R-16-CB-14); "" means the default, block.
	Overflow string
	// Gateway names the gateway that declares the callback ("" outside
	// a gateway, where it is E_V21_GATEWAY); its bridge symbols are
	// mangled under it.
	Gateway string
}

// LayoutDecl is a `layout Name is [options] lines end Name` declaration
// (§16.11). Its body syntax is provisional (R-16-LAYOUT-3), so each line
// is kept as its words; the checker interprets and validates them
// (R-16-LAYOUT-4, E_LAYOUT).
type LayoutDecl struct {
	declMark
	Span    Span
	Name    Ident
	Options []Ident // header words after `is`: big_endian, lsb_first, ...
	Lines   []LayoutLine
}

// LayoutLine is one line of a layout body: its words in source order.
// A word is an identifier, keyword, number or punctuation token's text.
type LayoutLine struct {
	Span  Span
	Words []LayoutWord
}

// LayoutWord is one token of a layout line.
type LayoutWord struct {
	Text string
	Span Span
}

func (n *LayoutDecl) nodeSpan() Span { return n.Span }

// TypedVarDecl is both a declaration (when it appears in a class body or
// in a function's locals list) and a statement (when it appears in a
// function body). It satisfies both Decl and Stmt by embedding both
// markers; this is the only such overlap in the AST.
type TypedVarDecl struct {
	declMark
	stmtMark
	Span Span
	Name Ident
	Typ  TypeExpr
	Init Expr // nil if uninitialised
	// CtorField marks the local a constructor's `field = expr`
	// statement desugars to (§7.4): it owns the value until the
	// synthetic construction call at `end Name` moves it into the
	// instance.
	CtorField bool
}

// MutableVarDecl is the same as TypedVarDecl but for `mutable` bindings.
// It is also both a Decl and a Stmt.
type MutableVarDecl struct {
	declMark
	stmtMark
	Span Span
	Name Ident
	Typ  TypeExpr
	Init Expr // nil if uninitialised
}

// ConstDecl is a package-level constant (UPPERCASE name). The parser
// distinguishes ConstDecl from TypedVarDecl by the naming convention at the
// declaration site.
type ConstDecl struct {
	declMark
	Span Span
	Name Ident
	Typ  TypeExpr
	Init Expr
}

// StringLiteralDecl is a tiny helper node used by the parser to stash
// linker metadata (the "lib" and "sym" strings of an `is external`
// clause) inside a function declaration's Locals list. It is not part
// of the user-visible AST; downstream passes recognise the type and
// extract the Text field. A full LLVM compiler would add dedicated
// fields to FunctionDecl, but this avoids rippling a schema change
// through the rest of the pipeline.
type StringLiteralDecl struct {
	declMark
	Span Span
	Text string
}

func (n *StringLiteralDecl) nodeSpan() Span { return n.Span }

// nodeSpan accessors for every declaration node.
func (n *UseDecl) nodeSpan() Span           { return n.Span }
func (n *TypeDecl) nodeSpan() Span          { return n.Span }
func (n *SubtypeDecl) nodeSpan() Span       { return n.Span }
func (n *GroupDecl) nodeSpan() Span         { return n.Span }
func (n *ClassDecl) nodeSpan() Span         { return n.Span }
func (n *ContractDecl) nodeSpan() Span      { return n.Span }
func (n *PackageDecl) nodeSpan() Span       { return n.Span }
func (n *GatewayDecl) nodeSpan() Span       { return n.Span }
func (n *FunctionDecl) nodeSpan() Span      { return n.Span }
func (n *YieldFunctionDecl) nodeSpan() Span { return n.Span }
func (n *ExternalFunction) nodeSpan() Span  { return n.Span }
func (n *CallbackDecl) nodeSpan() Span      { return n.Span }
func (n *TypedVarDecl) nodeSpan() Span      { return n.Span }
func (n *MutableVarDecl) nodeSpan() Span    { return n.Span }
func (n *ConstDecl) nodeSpan() Span         { return n.Span }

// ----------------------------------------------------------------------
// Structural / helper nodes (chapter 4 §3).
// ----------------------------------------------------------------------

type Parameter struct {
	Span    Span
	Name    Ident
	Typ     TypeExpr
	Mutable bool
	Default Expr // nil if no default
	// From marks a template constructor's first parameter, written
	// `from old: Name` (§7.4.2).
	From bool
	// TypeParam is the type parameter of a `type` parameter, written
	// `name: type T` or `name: type T: Contract` (R-11-TYPEPARAM-1):
	// the call passes a type, positionally or by name, and T is bound to
	// it. Typ is nil, exactly as for the bare type-parameter slot whose
	// Name is the letter itself; TypeParamName returns the letter for
	// both forms.
	TypeParam *TypeParam
}

// RenderFuncEffects renders a function type's effects as source text —
// ` impure` and ` panics …` — with render for the listed types, or "".
func RenderFuncEffects(t *FuncType, render func(TypeExpr) string) string {
	return RenderEffects(t.Impure, t.Panics, render)
}

// RenderEffects renders the effects a function type or an Iterable /
// Iterator type states (R-11-FNTYPE-1, R-06-ITER-EFFECT-1) as source text.
func RenderEffects(impure bool, pc *PanicsClause, render func(TypeExpr) string) string {
	out := ""
	if impure {
		out += " impure"
	}
	if pc != nil {
		switch {
		case pc.Any:
			out += " panics any"
		case pc.None || len(pc.Types) == 0:
			out += " panics none"
		default:
			out += " panics "
			for i, ty := range pc.Types {
				if i > 0 {
					out += " | "
				}
				out += render(ty)
			}
		}
	}
	return out
}

// TypeParamName returns the type parameter a parameter introduces — the
// letter of a `name: type T` parameter or of a bare slot — or "" for a
// value parameter.
func (p *Parameter) TypeParamName() string {
	if p.TypeParam != nil {
		return p.TypeParam.Name.Name
	}
	if p.Typ == nil {
		return p.Name.Name
	}
	return ""
}

type TypeParam struct {
	Name       Ident
	Constraint TypeExpr // nil if unconstrained
	// Unit is the unit required of the type argument, `T: Approximate
	// unit Radian` (R-11-TYPEPARAM-5); nil when none is stated.
	Unit *UnitExpr
}

type FieldDef struct {
	Span    Span
	Name    Ident
	Typ     TypeExpr
	Default Expr // nil if no default
}

type DerivesClause struct {
	Span      Span
	Contracts []DerivesItem
}

type DerivesItem struct {
	Contract TypeExpr
	Fields   []Ident // for Comparable(field1, field2)
}

type Block struct {
	Span  Span
	Stmts []Stmt
}

// nodeSpan lets *Block satisfy the Node interface so it can key into
// CheckResult maps (each block gets its own scope).
func (n *Block) nodeSpan() Span { return n.Span }

type WhenClause struct {
	Span    Span
	Pattern WhenPattern
	Body    *Block
}

// WhenPattern is one of: value list, type name, or 'others'.
type WhenPattern struct {
	Values   []Expr   // discrete values or ranges (non-nil → value dispatch)
	TypeName TypeExpr // type match in case/union dispatch (non-nil → type dispatch)
	Others   bool     // true → 'when others'
}

// ----------------------------------------------------------------------
// Type expression nodes (chapter 4 §4).
// ----------------------------------------------------------------------

type NamedType struct {
	typeMark
	Span Span
	Name []Ident // qualified path
	// Value is the expression of a value type argument (`2` in
	// `BoundedList(T, 2)`); Name is then empty.
	Value Expr
}

type RefType struct {
	typeMark
	Span Span
	Elem TypeExpr
}

type ParamType struct {
	typeMark
	Span Span
	Base TypeExpr
	Args []TypeExpr
	// Impure and Panics are the effects an `Iterable(T)` or `Iterator(T)`
	// type states (R-06-ITER-EFFECT-1), as a function type does
	// (R-11-FNTYPE-1): `Iterable(Byte) impure panics IoFailure`. Omitted,
	// the type is pure and `panics none`. Only those two bases take them.
	Impure bool
	Panics *PanicsClause
}

type FuncType struct {
	typeMark
	Span    Span
	Params  []TypeExpr
	Returns []TypeExpr
	// Impure and Panics are the type's effects (R-11-FNTYPE-1): the
	// contextual `impure` and a `panics` clause after the return type.
	// Omitted, the type is pure and `panics none`, the strictest.
	Impure bool
	Panics *PanicsClause
}

type ConstrainedType struct {
	typeMark
	Span       Span
	Name       Ident
	Constraint TypeExpr
	// Unit is the unit required of the type argument (R-11-TYPEPARAM-5);
	// nil when none is stated.
	Unit *UnitExpr
}

type RangeType struct {
	typeMark
	Span Span
	Low  Expr
	High Expr
	// Except lists the members a subset removes (`"a".."z" except ("a",
	// "e")`, R-02-EXCEPT-1); nil when absent. On an integer range it is
	// E_EXCEPT (R-02-EXCEPT-3).
	Except []Expr
	// ExceptSpan locates the `except` keyword when Except is non-nil.
	ExceptSpan Span
}

type ExactType struct {
	typeMark
	Span   Span
	Digits Expr
	Low    Expr
	High   Expr
}

type ApproxType struct {
	typeMark
	Span   Span
	Digits Expr
	Low    Expr // nil if no range constraint
	High   Expr
}

type EnumType struct {
	typeMark
	Span     Span
	Variants []Ident
	// Comparable marks `type X is Comparable (...)` (R-02-ENUM-5): the
	// ordering operators exist, in declaration order.
	Comparable bool
	// Cyclic marks `type X is Cyclic (...)` (R-02-CYCLIC-1, #2635): the
	// members form a circle, with the machinery of R-02-MOD-4 and
	// R-02-MOD-5 and no order.
	Cyclic bool
	// Code marks a `code` enumeration (R-02-CODE-1), whose members are
	// numbered.
	Code bool
	// Entries are the written variant-list entries (names, glyphs,
	// `Name as "g"`, glyph runs, numbers, number runs, `except`); the
	// parser expands them into Variants (finding #431). Nil for a plain
	// list of names written before #431 shapes existed is never the case:
	// every entry is recorded.
	Entries []EnumEntry
	// Glyphs is parallel to Variants: the variant's glyph, "" for a
	// glyph-less variant (R-02-GLYPH-1, -2).
	Glyphs []string
	// Codes is parallel to Variants for a code enumeration: the member's
	// number (R-02-CODE-3).
	Codes []int64
}

// EnumEntry is one written entry of a variant list (finding #431).
type EnumEntry struct {
	Span   Span
	Name   Ident  // a named variant; "" for a bare glyph or number
	Value  Expr   // `as` value, a glyph literal, a number, or a RangeExpr run
	Except []Expr // `except` operands (values or RangeExpr runs)
}

// UnionTypeBody is a union declaration in one of its two forms (§5):
//
//   - a variant list `(V1, V2(field: T, ...), ...)` declares new
//     variants (R-05-INLINE-1); VariantList is true and each member
//     carries its own Fields. A variant list in which no variant carries
//     data is an enumeration and parses as EnumType instead.
//   - `A | B | ...` combines types already declared (R-05-SYNTAX-1);
//     VariantList is false and each member's Type names the existing
//     type. A `|` member written with a field list (`V(f: T)`) mixes
//     the two forms (R-05-INLINE-6); the parser reports it and keeps the
//     fields for recovery.
type UnionTypeBody struct {
	typeMark
	Span        Span
	Members     []UnionMember
	VariantList bool
}

type UnionMember struct {
	Span   Span
	Name   Ident      // variant name, or the last segment of the member type
	Fields []FieldDef // variant list: the payload; nil for unit variants (Quit, EOF, …)
	Type   TypeExpr   // `|` form: the existing member type; nil in a variant list
}

func (n *NamedType) nodeSpan() Span       { return n.Span }
func (n *RefType) nodeSpan() Span         { return n.Span }
func (n *ParamType) nodeSpan() Span       { return n.Span }
func (n *FuncType) nodeSpan() Span        { return n.Span }
func (n *ConstrainedType) nodeSpan() Span { return n.Span }
func (n *RangeType) nodeSpan() Span       { return n.Span }
func (n *ExactType) nodeSpan() Span       { return n.Span }
func (n *ApproxType) nodeSpan() Span      { return n.Span }
func (n *EnumType) nodeSpan() Span        { return n.Span }
func (n *UnionTypeBody) nodeSpan() Span   { return n.Span }

// ----------------------------------------------------------------------
// Statement nodes (chapter 4 §5).
// ----------------------------------------------------------------------

// NameBindStmt covers "x = expr". The type checker decides at use time
// whether this is a fresh declaration or an assignment to an existing
// binding (depending on whether the name is already in scope).
type NameBindStmt struct {
	stmtMark
	Span Span
	LHS  Expr // typically IdentExpr; MemberExpr/IndexExpr for assignment
	RHS  Expr
}

type CompoundAssignStmt struct {
	stmtMark
	Span Span
	LHS  Expr
	Op   scan.TokenKind // PLUS_EQ | MINUS_EQ | STAR_EQ | SLASH_EQ | STARSTAR_EQ | AMP_EQ
	RHS  Expr
}

type DestructureStmt struct {
	stmtMark
	Span  Span
	Names []Ident
	// Types holds each target's declared type in the declaring form
	// `q: T, r: T = f()` (finding #455); a nil entry is an untyped target
	// that assigns (or, on first use, binds) the name. Nil or shorter than
	// Names when no target is typed.
	Types []TypeExpr
	RHS   Expr
}

type IfStmt struct {
	stmtMark
	Span   Span
	Cond   Expr
	Then   *Block
	Elsifs []ElsifClause
	Else   *Block // nil if absent
}

type ElsifClause struct {
	Span Span
	Cond Expr
	Body *Block
}

type CaseStmt struct {
	stmtMark
	Span    Span
	Subject Expr
	Whens   []WhenClause
}

type LoopStmt struct {
	stmtMark
	Span  Span
	Label Ident // optional label for labeled exit
	Body  *Block
}

type WhileStmt struct {
	stmtMark
	Span  Span
	Label Ident
	Cond  Expr
	// Invariants are the `invariant <expr>` clauses of the header
	// (R-10-INVARIANT-2), in source order.
	Invariants []Expr
	Body       *Block
}

type ForStmt struct {
	stmtMark
	Span  Span
	Label Ident
	Var   Ident // loop variable (type inferred)
	Var2  Ident // second var for "for k, v in collection" (zero value if absent)
	// More holds the loop variables after the second, `for a, b, c in
	// f()` over a yield of three or more values (R-11-YIELD-2).
	More []Ident
	Iter Expr // the iterable expression
	Step Expr // nil unless "step N" present
	// Invariants are the `invariant <expr>` clauses of the header, after the
	// range and `step` (R-10-INVARIANT-2), in source order.
	Invariants []Expr
	Body       *Block
}

// Vars returns the loop variables in order.
func (s *ForStmt) Vars() []Ident {
	vs := []Ident{s.Var}
	if s.Var2.Name != "" {
		vs = append(vs, s.Var2)
	}
	return append(vs, s.More...)
}

type ReturnStmt struct {
	stmtMark
	Span   Span
	Values []Expr // one or more for multiple returns
}

type YieldStmt struct {
	stmtMark
	Span  Span
	Value Expr
	// More holds the second and later values of a multi-value
	// `yield a, b` (R-11-YIELD-2); nil for a single value.
	More []Expr
}

type YieldFromStmt struct {
	stmtMark
	Span Span
	Iter Expr
}

type PanicStmt struct {
	stmtMark
	Span       Span
	Value      Expr
	LocationID Expr // optional second argument: panic(msg, loc)
}

type AssertStmt struct {
	stmtMark
	Span    Span
	Cond    Expr
	Message Expr // string literal (optional, may be nil)
}

type ExitWhenStmt struct {
	stmtMark
	Span  Span
	Label Ident // empty = innermost loop
	Cond  Expr  // nil = unconditional exit
}

type NextWhenStmt struct {
	stmtMark
	Span Span
	Cond Expr // nil = unconditional next
}

type TryStmt struct {
	stmtMark
	Span        Span
	Body        *Block
	PanicVar    Ident     // "e" in "when panic(e)"
	InfoVar     Ident     // optional "info" in "when panic(e, info)"
	Handler     *Block    // when there is no nested case dispatch
	HandlerCase *CaseStmt // the case dispatch inside the handler; nil if "when others" only
}

type WithStmt struct {
	stmtMark
	Span     Span
	Bindings []WithBinding
	Body     *Block
	// Fail is the failure arm of an owning Result or optional initialiser
	// (R-15-WITH-33): `when Err(name)` or `when NONE`, after the body and
	// before `when panic`. Nil when absent.
	Fail     *WithFail
	PanicVar Ident // optional panic handler
	Handler  *Block
}

// WithFail is a `with` statement's failure arm (R-15-WITH-33). The arm
// runs, instead of the body, when the acquisition fails; the binding does
// not exist in it.
type WithFail struct {
	Span Span
	// None marks `when NONE` (an owning optional); otherwise the arm is
	// `when Err(Var)` (an owning Result) and Var is bound to the error.
	None bool
	Var  Ident
	Body *Block
}

type WithBinding struct {
	Span Span
	Name Ident
	// Typ is the binding's declared type, `with h: T = …` (R-15-WITH-23).
	// The parser accepts an omitted annotation (nil) so that the checker
	// reports it as E_TYPE rather than a bare parse error.
	Typ TypeExpr
	// Mutable marks `with mutable b: T = …` (R-15-WITH-16, R-00-MUTABLE-9).
	Mutable bool
	Init    Expr
	// Pack is set for a binding of several results,
	// `with out: Sender(T), in: Receiver(T) = channel()` (R-15-WITH-31):
	// its Names and Types are the targets in result order (the first is
	// this binding's own Name and Typ) and its RHS is Init, the one call
	// that returns them all. It is a view for the passes that treat the
	// targets as a destructuring; it is not a statement of the tree.
	Pack *DestructureStmt
	// PackMutable is each target's `mutable` mark, in Pack's order.
	PackMutable []bool
}

type SpawnStmt struct {
	stmtMark
	Span Span
	Body *Block
}

type SelectStmt struct {
	stmtMark
	Span     Span
	Branches []SelectBranch
}

type SelectBranch struct {
	Span    Span
	Var     Ident // receive variable (zero for send or timeout)
	Channel Expr  // channel expression
	IsSend  bool
	Value   Expr // send value (nil for receive)
	Timeout Expr // non-nil for timeout branch
	Body    *Block
	// Typ is the binding's declared type (`when v: T = receive(c)`,
	// R-13-SELECT-6); nil when omitted, which the checker rejects.
	Typ TypeExpr
	// Recv is the branch's whole right-hand side as written; Channel is
	// its argument when Recv is `receive(c)`.
	Recv Expr
	// TimeoutSpan locates the `timeout` word of a timeout branch.
	TimeoutSpan Span
}

type RespondStmt struct {
	stmtMark
	Span    Span
	Request Expr
	Value   Expr
}

type ExprStmt struct {
	stmtMark
	Span Span
	Expr Expr
}

// NestedFuncStmt is a function declared inside another function's body
// (§11.6, R-11-NEST-1). Decl is the full declaration; the inner function
// is visible only within the enclosing block and may read the enclosing
// parameters and locals it names.
type NestedFuncStmt struct {
	stmtMark
	Span Span
	Decl *FunctionDecl
}

func (n *NameBindStmt) nodeSpan() Span       { return n.Span }
func (n *CompoundAssignStmt) nodeSpan() Span { return n.Span }
func (n *DestructureStmt) nodeSpan() Span    { return n.Span }
func (n *IfStmt) nodeSpan() Span             { return n.Span }
func (n *CaseStmt) nodeSpan() Span           { return n.Span }
func (n *LoopStmt) nodeSpan() Span           { return n.Span }
func (n *WhileStmt) nodeSpan() Span          { return n.Span }
func (n *ForStmt) nodeSpan() Span            { return n.Span }
func (n *ReturnStmt) nodeSpan() Span         { return n.Span }
func (n *YieldStmt) nodeSpan() Span          { return n.Span }
func (n *YieldFromStmt) nodeSpan() Span      { return n.Span }
func (n *PanicStmt) nodeSpan() Span          { return n.Span }
func (n *AssertStmt) nodeSpan() Span         { return n.Span }
func (n *ExitWhenStmt) nodeSpan() Span       { return n.Span }
func (n *NextWhenStmt) nodeSpan() Span       { return n.Span }
func (n *TryStmt) nodeSpan() Span            { return n.Span }
func (n *WithStmt) nodeSpan() Span           { return n.Span }
func (n *WithFail) nodeSpan() Span           { return n.Span }
func (n *SpawnStmt) nodeSpan() Span          { return n.Span }
func (n *SelectStmt) nodeSpan() Span         { return n.Span }
func (n *RespondStmt) nodeSpan() Span        { return n.Span }
func (n *ExprStmt) nodeSpan() Span           { return n.Span }
func (n *NestedFuncStmt) nodeSpan() Span     { return n.Span }

// ----------------------------------------------------------------------
// Expression nodes (chapter 4 §6).
// ----------------------------------------------------------------------

type IntLiteral struct {
	exprMark
	Span Span
	Text string // raw source text (parser converts to value)
	// UnitOne marks the literal `1` that unit erasure puts where a unit
	// operand stands for the quantity one of its unit (R-02-UNIT-5,
	// R-02-UNIT-11; check/unit_erase.go): it adopts the numeric type of
	// its context, real types included.
	UnitOne bool
	// UnitConv marks, with UnitOne, the literal unit erasure puts as the
	// right operand of a conversion `x to U` (R-02-UNIT-9): the checker
	// types `x * 1` and, once the operand's type is known, replaces the
	// literal by the factor or leaves the conversion to
	// check.ExactConversionOf (check/unit_convert.go). It never reaches
	// the lowerer as a value.
	UnitConv bool
	// UnitShift marks the literal `0` unit erasure adds to a conversion
	// between scales, `(x * 1) + 0` for `p to S` (R-02-SCALE-4): the place
	// of the offset of the affine map, which the checker fills once the
	// operand's scale is known (check/unit_convert.go). With UnitConv
	// cleared it stands for nothing, and check.ErasedQuantity reads the
	// sum as its left operand.
	UnitShift bool
}

type RealLiteral struct {
	exprMark
	Span Span
	Text string
}

type CharLiteral struct {
	exprMark
	Span Span
	Text string // includes surrounding single quotes
}

// StringLiteral covers ordinary "...", triple-quoted """...""", and the
// f-prefix variants. Parts is non-nil only when IsFmt is true; the parser
// fills it during interpolation parsing.
type StringLiteral struct {
	exprMark
	Span     Span
	Text     string // raw source text including delimiters
	IsTriple bool
	IsFmt    bool
	Parts    []FmtPart
}

// FmtPart is one segment of an interpolated string. IsExpr=false means a
// literal segment with the verbatim text in Text; IsExpr=true means an
// interpolated expression in Expr.
//
// There is no `{expr:spec}` form (R-03-FSTR-3): the parser rejects a
// specifier with E_FSTR_GRAMMAR.
type FmtPart struct {
	IsExpr bool
	Text   string
	Expr   Expr
}

type BoolLit struct {
	exprMark
	Span Span
	Val  bool
}

type NoneLit struct {
	exprMark
	Span Span
}

type IdentExpr struct {
	exprMark
	Span Span
	Name Ident
}

type BinaryExpr struct {
	exprMark
	Span  Span
	Op    scan.TokenKind
	Left  Expr
	Right Expr
	// Parenthesised is true if the expression was wrapped in `(...)` in
	// the source. The rule pass uses this to enforce the mixed-binary-
	// boolean precedence rule (R-01-OP_BOOL-2, R-09-MIX-1/-2): `a and b
	// or c` is rejected, `(a and b) or c` is accepted.
	Parenthesised bool
	// Implies marks the desugared form of `a implies b` (R-09-IMPLIES-1):
	// Op is KW_OR, Left is the synthesised `not a` (a Parenthesised
	// UnaryExpr over the written left operand) and Right is `b`, so
	// `(not a) or b` evaluates a, then b only when a is TRUE
	// (short-circuit) and every consumer that understands `or` and `not`
	// (checker, lowerer, CTE, prover) handles it without change. The
	// rule pass reads the flag for the mixing and chaining rules
	// (R-09-IMPLIES-2) and the prover may read it to keep the source
	// form.
	Implies bool
}

type UnaryExpr struct {
	exprMark
	Span Span
	Op   scan.TokenKind // MINUS or KW_NOT
	X    Expr
	// Parenthesised mirrors BinaryExpr.Parenthesised; the rule pass uses
	// it for `not a and b` (R-09-MIX-2): `not a` must be parenthesised
	// when combined with `and`/`or`/`xor` to be unambiguous.
	Parenthesised bool
}

type ConcatExpr struct {
	exprMark
	Span  Span
	Left  Expr
	Right Expr
}

type RangeExpr struct {
	exprMark
	Span Span
	Low  Expr
	High Expr
}

type CallExpr struct {
	exprMark
	Span     Span
	Func     Expr // IdentExpr | MemberExpr | (rare) CallExpr for curried calls
	TypeArgs []TypeExpr
	Args     []Argument
	// Synthetic marks the internal construction call a desugared
	// constructor ends with (§7.4); a user-written field-list call is
	// rejected (R-07-CTOR-1).
	Synthetic bool
	// CtorClass is set by the resolver when a call `Name(...)` on a
	// class is bound to the class's constructors (its callee renamed to
	// CtorFuncName): the class name as written, for diagnostics.
	CtorClass string
	// CtorTemplate marks a bound call written `Name(from t, …)`: its
	// first argument is the template of a template constructor.
	CtorTemplate bool
	// ArgSource is set when the checker reordered a call's named arguments
	// into parameter order (R-11-NAMED-1): ArgSource[k] is the source
	// position of Args[k]. Arguments are evaluated in source order
	// (R-11-ARGORDER-1), so the lowerer walks it. nil: Args is in source
	// order.
	ArgSource []int
	// Quant is "all" or "some" on the call a quantifier expression
	// `all x in xs: p` / `some x in xs: p` desugars to
	// (`xs.from(x).all(p)` / `xs.from(x).any(p)`, R-09-QUANT-1); empty
	// on every other call. Parenthesised is set (for a quantifier only)
	// when the source wrapped it in `(...)` (R-09-QUANT-2).
	Quant         string
	Parenthesised bool
}

type Argument struct {
	Span    Span
	Name    Ident // empty if positional
	Value   Expr
	Mutable bool // "mutable" keyword before the argument
	// From marks the template argument of a copy-with-changes
	// construction, `Date(from a, day = 16)` (R-04-TEMPLATE-1): it is
	// written first, unnamed, and checked by R-04-TEMPLATE-3.
	From bool
	// KeyExpr is non-nil only when the argument is a Map-literal
	// key-value pair whose key is an expression (e.g.
	// `Map(Cell(...) = value)`). When set, Value is the value side.
	KeyExpr Expr
	// KeyText is true when Name carries a LITERAL Map key (a quoted
	// string or numeric token from the `"k" = v` / `1 = v` forms). It
	// distinguishes the legal empty-string key (`Map("" = v)` — Name
	// is "") from a plain positional argument: without it the empty
	// key fell into the interned-"_0" expression-key fallback and was
	// stored unfindable (finding #318).
	KeyText bool
	// KeyString is true when that literal key is a quoted string
	// (`"k" = v`), so its type is String (finding #1147).
	KeyString bool
}

type MemberExpr struct {
	exprMark
	Span   Span
	Object Expr
	Member Ident
}

type IndexExpr struct {
	exprMark
	Span  Span
	Array Expr
	Index Expr // RangeExpr for slice; otherwise single Expr for element
	// Via is "slice" for a `slice(xs, a..b)` call and "at" for an
	// `xs.at(keys)` selection, both desugared to an IndexExpr by the
	// parser (R-09-IDX-12/-13); "" for a written `xs[i]`, which takes
	// exactly one index or key (R-09-IDX-1).
	Via string
	// KeyPair marks the two-key form `slice(m, lo, hi)` of a Set or Map
	// (R-09-IDX-12); Index is then the RangeExpr of its two keys.
	KeyPair bool
}

type SafeNavExpr struct {
	exprMark
	Span   Span
	Object Expr
	Member Ident
}

type ExistenceExpr struct {
	exprMark
	Span Span
	X    Expr
}

// AttrExpr is the apostrophe-attribute form: x'first, x'last, x'count, …
type AttrExpr struct {
	exprMark
	Span Span
	X    Expr
	Attr Ident
}

// BadExpr / BadDecl are placeholders inserted by the parser when it cannot
// build a real node from the surrounding tokens. They keep downstream
// passes from crashing on partial input.
type BadExpr struct {
	exprMark
	Span Span
}
type BadDecl struct {
	declMark
	Span Span
}

func (n *IntLiteral) nodeSpan() Span    { return n.Span }
func (n *RealLiteral) nodeSpan() Span   { return n.Span }
func (n *CharLiteral) nodeSpan() Span   { return n.Span }
func (n *StringLiteral) nodeSpan() Span { return n.Span }
func (n *BoolLit) nodeSpan() Span       { return n.Span }
func (n *NoneLit) nodeSpan() Span       { return n.Span }
func (n *IdentExpr) nodeSpan() Span     { return n.Span }
func (n *BinaryExpr) nodeSpan() Span    { return n.Span }
func (n *UnaryExpr) nodeSpan() Span     { return n.Span }
func (n *ConcatExpr) nodeSpan() Span    { return n.Span }
func (n *RangeExpr) nodeSpan() Span     { return n.Span }
func (n *CallExpr) nodeSpan() Span      { return n.Span }
func (n *MemberExpr) nodeSpan() Span    { return n.Span }
func (n *IndexExpr) nodeSpan() Span     { return n.Span }
func (n *SafeNavExpr) nodeSpan() Span   { return n.Span }
func (n *ExistenceExpr) nodeSpan() Span { return n.Span }
func (n *AttrExpr) nodeSpan() Span      { return n.Span }
func (n *BadExpr) nodeSpan() Span       { return n.Span }
func (n *BadDecl) nodeSpan() Span       { return n.Span }

// FailBody is the body of the with statement's failure arm
// (R-15-WITH-33), nil when it has none.
func (n *WithStmt) FailBody() *Block {
	if n.Fail == nil {
		return nil
	}
	return n.Fail.Body
}
