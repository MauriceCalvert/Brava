// Package prove is the proof layer of bravac: the path-sensitive interval
// analysis of R-00-VERIFY-7 that discharges every logic-panic site of
// R-00-VERIFY-4 or reports it as E_UNPROVEN.
//
// It is a port of the reference definition, the Lean core's proof layer
// (lean/featherweight/Featherweight/Proof.lean, proven sound by theorem
// T7), construct by construct. It runs over Featherweight core terms: the
// translation of the checked bravac AST that `bravac --emit-core` writes
// (llvm_compiler/core), extended in proof mode (core.TranslateForProof) with
// the surface constructs the core does not have — each an `opaque` term
// that keeps the obligations of its operands and of its own spec rule
// (llvm_compiler/specs/prover.md). Running both the Lean reference and this
// port over the same core term is the agreement check of phase 1
// (verification/tools/prove_agree.py).
package prove

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"strconv"
)

// ---- types ------------------------------------------------------------------

type TyKind int

const (
	TRange TyKind = iota
	TIntegral
	TDecimal
	TFloat
	TBoolean
	TEnum
	TRecord
	TUnion
	TOpt
	TList
	TSet
	TMap
	TFn
	TIter
	THandle
	TPosition
	// TOpaque is a proof-mode type the core does not model (a class, a
	// channel, ...). Checked says whether binding one of its values involves a
	// logic check somewhere inside (it holds a bounded scalar).
	TOpaque
	// TNamed is a member of a recursive group of records and unions (Lean
	// `Ty.named`, finding #897): Name the member, Group each member's
	// definition, in which a reference to a member of the same group is an
	// open TNamed with an empty Group. Unfold closes the definition.
	TNamed
)

// NamedTy is a record field or union member.
type NamedTy struct {
	Name string
	Ty   *Ty
}

type Ty struct {
	K      TyKind
	Name   string
	Lo, Hi *big.Int // range; decimal (in units of 10^-Places)
	Places int
	Digits int    // float
	FLo    uint64 // float bounds, binary64 bits
	FHi    uint64
	Lits   []string
	Fields []NamedTy // record fields, union members
	Elem   *Ty       // opt, list, set, iter
	Key    *Ty       // map
	Val    *Ty       // map
	Params []*Ty     // fn
	Result *Ty       // fn
	List   string    // position: the list variable
	// Checked: an opaque type holding a bounded scalar.
	Checked bool
	// Generic: an opaque type naming a type parameter (#831). A binding to
	// it needs a value already of it. A call whose type arguments are known
	// calls the callee's instance (core instanceAt, #832), whose types are
	// concrete.
	Generic bool
	// Except: a range type with excluded values (R-02-EXCEPT-1); Ex lists
	// the excluded closed intervals (Lean `Ty.range … except`).
	Except bool
	Ex     [][2]*big.Int
	// Group: a named type's group (TNamed); empty for an open reference.
	Group []NamedTy
	// Win: an enumeration subset type (`type Weekday is Monday..Friday`,
	// R-02-SUBSET-2): the first and last position of the subset in the
	// enumeration Lits (finding #2780); nil for a whole enumeration.
	Win []int
}

// enumOrds: the positions a value of the enumeration type t may be at.
func (t *Ty) enumOrds() []int {
	if t.Win != nil {
		var out []int
		for k := t.Win[0]; k <= t.Win[1] && k < len(t.Lits); k++ {
			out = append(out, k)
		}
		return out
	}
	out := make([]int, len(t.Lits))
	for k := range t.Lits {
		out[k] = k
	}
	return out
}

// closeRefs replaces each open reference (a TNamed with no group) by one
// with the group g (Lean `Ty.closeRefs`).
func (t *Ty) closeRefs(g []NamedTy) *Ty {
	if t == nil {
		return nil
	}
	switch t.K {
	case TNamed:
		if len(t.Group) == 0 {
			c := *t
			c.Group = g
			return &c
		}
		return t
	case TRecord, TUnion:
		c := *t
		c.Fields = closeFields(t.Fields, g)
		return &c
	case TOpt, TList, TSet, TIter:
		c := *t
		c.Elem = t.Elem.closeRefs(g)
		return &c
	case TMap:
		c := *t
		c.Key, c.Val = t.Key.closeRefs(g), t.Val.closeRefs(g)
		return &c
	}
	return t
}

func closeFields(fs []NamedTy, g []NamedTy) []NamedTy {
	out := make([]NamedTy, len(fs))
	for i, f := range fs {
		out[i] = NamedTy{f.Name, f.Ty.closeRefs(g)}
	}
	return out
}

// unfold: the definition a group member stands for, closed (Lean
// `Ty.unfold`); nil for any other type or a member the group lacks.
func (t *Ty) unfold() *Ty {
	if t == nil || t.K != TNamed {
		return nil
	}
	for _, m := range t.Group {
		if m.Name == t.Name {
			return m.Ty.closeRefs(t.Group)
		}
	}
	return nil
}

// Eq is Lean's `Ty.beq`: structural equality.
func (a *Ty) Eq(b *Ty) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.K != b.K {
		return false
	}
	switch a.K {
	case TRange:
		return a.Name == b.Name && a.Lo.Cmp(b.Lo) == 0 && a.Hi.Cmp(b.Hi) == 0
	case TDecimal:
		return a.Name == b.Name && a.Places == b.Places && a.Lo.Cmp(b.Lo) == 0 && a.Hi.Cmp(b.Hi) == 0
	case TFloat:
		return a.Name == b.Name && a.Digits == b.Digits && a.FLo == b.FLo && a.FHi == b.FHi
	case TEnum:
		if a.Name != b.Name || len(a.Lits) != len(b.Lits) || len(a.Win) != len(b.Win) {
			return false
		}
		for i := range a.Win {
			if a.Win[i] != b.Win[i] {
				return false
			}
		}
		for i := range a.Lits {
			if a.Lits[i] != b.Lits[i] {
				return false
			}
		}
		return true
	case TRecord, TUnion:
		if a.Name != b.Name || len(a.Fields) != len(b.Fields) {
			return false
		}
		for i := range a.Fields {
			if a.Fields[i].Name != b.Fields[i].Name || !a.Fields[i].Ty.Eq(b.Fields[i].Ty) {
				return false
			}
		}
		return true
	case TOpt, TList, TSet, TIter:
		return a.Elem.Eq(b.Elem)
	case TMap:
		return a.Key.Eq(b.Key) && a.Val.Eq(b.Val)
	case TFn:
		if len(a.Params) != len(b.Params) {
			return false
		}
		for i := range a.Params {
			if !a.Params[i].Eq(b.Params[i]) {
				return false
			}
		}
		return a.Result.Eq(b.Result)
	case THandle, TOpaque:
		return a.Name == b.Name
	case TNamed:
		if a.Name != b.Name || len(a.Group) != len(b.Group) {
			return false
		}
		for i := range a.Group {
			if a.Group[i].Name != b.Group[i].Name || !a.Group[i].Ty.Eq(b.Group[i].Ty) {
				return false
			}
		}
		return true
	case TPosition:
		return a.List == b.List
	}
	return true
}

func (t *Ty) String() string {
	if t == nil {
		return "?"
	}
	switch t.K {
	case TRange:
		return fmt.Sprintf("%s (%s..%s)", t.Name, t.Lo, t.Hi)
	case TIntegral:
		return "Integral"
	case TDecimal:
		return fmt.Sprintf("%s (%s..%s units of 10^-%d)", t.Name, t.Lo, t.Hi, t.Places)
	case TFloat:
		return fmt.Sprintf("%s (%s..%s)", t.Name, fmtFlt(t.FLo), fmtFlt(t.FHi))
	case TBoolean:
		return "Boolean"
	case TOpt:
		return "@" + t.Elem.String()
	case TList:
		return "List(" + t.Elem.String() + ")"
	case TSet:
		return "Set(" + t.Elem.String() + ")"
	case TMap:
		return "Map(" + t.Key.String() + ", " + t.Val.String() + ")"
	case TPosition:
		return "Position(" + t.List + ")"
	}
	if t.Name != "" {
		return t.Name
	}
	return "?"
}

// ---- values -------------------------------------------------------------------

type ValKind int

const (
	VInt ValKind = iota
	VDec
	VFlt
	VBool
	VLit
	VRecord
	VTagged
	VNone
	VSome
	VList
	VSet
	VMap
	VClosure
	VIter
	VHandle
	VOther
)

type NamedVal struct {
	Name string
	V    *Val
}

type Val struct {
	K       ValKind
	N       *big.Int // int; dec units
	Places  int
	Single  bool   // flt format
	Bits    uint64 // flt
	B       bool
	Enum    string
	Ord     int
	S       string
	Name    string
	Fields  []NamedVal
	Tag     string
	Payload *Val // tagged, some, closure env, iter source
	Elems   []*Val
	Entries [][2]*Val
	Fn      string
}

// ---- expressions ----------------------------------------------------------------

// Prim is a core primitive; RoundDiv carries its places and mode,
// one-operand pow its exponent, and fconv its destination format.
type Prim struct {
	Op         string
	PA, PB, PR int
	Mode       string
	N          int
	ToFormat   string
}

type ExprKind int

const (
	EVal ExprKind = iota
	EVar
	EPrim
	ERecord
	EField
	EInject
	ECall
	ECallValue
	EGateway
	// EOpaque (proof mode): a surface construct the core does not model.
	EOpaque
)

type NamedExpr struct {
	Name string
	E    *Expr
}

type Expr struct {
	K      ExprKind
	V      *Val
	X      string // var; field name; inject tag; call / gateway name
	Op     Prim
	Args   []*Expr
	Fields []NamedExpr // record
	Name   string      // record name
	E      *Expr       // field, inject, callValue's function
	// opaque
	Ty  *Ty    // the static type, when known
	Why string // what is not modelled
	// Ob: the construct's own logic-panic obligation that the interval
	// domain cannot discharge (always E_UNPROVEN when reached); empty if none.
	Ob string
	// Typed: the value lies in Ty's declared range (a callee's declared
	// result, R-00-VERIFY-5); otherwise nothing is known of it.
	Typed bool
	// Conv: an explicit conversion of Args[0] to Ty, a binding
	// (R-02-CONV-2); Scale multiplies a decimal's units by 10^Scale.
	Conv  bool
	Scale int
	// Inline: Args[0] is the initialiser of a constant of type Ty; the value
	// is what it gives within Ty, else Ty's declared range.
	Inline bool
	// ConstVal: the compile-time value of a constant (R-12-CONST-1), no
	// arguments: Lean `.val v`, known by Ty only.
	ConstVal bool
}

// ---- statements ---------------------------------------------------------------

type Arg struct {
	Loan bool
	X    string
	E    *Expr
}

type PatKind int

const (
	PTag PatKind = iota
	PNone
	PSome
	PLit
	// POther (proof mode): an arm the core does not model; no binder.
	POther
)

type Pat struct {
	K      PatKind
	Tag    string
	Binder string
	Enum   string
	Ord    int
}

type Arm struct {
	Pat  Pat
	Body []*Stmt
}

type Handler struct {
	Catch  string // "group:<g>", "payload:<name>", "others"
	Binder string
	Body   []*Stmt
}

type StmtKind int

const (
	SDecl StmtKind = iota
	SAssign
	SLoanCall
	SCond
	SCase
	SWhile
	SExit
	SNext
	SRet
	SPanic
	SRaise
	STry
	SWith
	SMove
	SRelease
	// the map owner steps (Core.lean mapRelease, mapClear, mapPut, mapMerge, mapTake):
	// X is the map owner, Dst the second name (the moved owner of a put, the consumed map of a
	// merge, the owner a take binds), E the key, Fn the merge's resolver
	SMapRelease
	SMapClear
	SMapPut
	SMapMerge
	SMapTake
	// SWithMatch: a consuming match of a fallible owner (Core.lean `withMatch`): X is the
	// owner consumed, Dst the success binder, Then the success block, Fn the failure's
	// error binder ("" when none), Else the failure block
	SWithMatch
	// SOpaque (proof mode): a statement the core does not model. Its
	// expressions are analysed, then the variables it assigns are forgotten
	// (back to their declared ranges); the blocks it runs follow it as
	// SOpaqueBlock statements (Core.lean `Stmt.opaque`, finding #910).
	SOpaque
	// SOpaqueBlock (proof mode): a block an opaque statement runs, analysed
	// from the state before it with what it assigns forgotten, as a loop body
	// is; its next and exit states go to the enclosing loop, the state after
	// it is the state before it (Core.lean `Stmt.opaqueBlock`).
	SOpaqueBlock
	// SAssert checks a single condition at the current program point.
	SAssert
)

// catalogueRaises mirrors Core.Catalogue.name and Catalogue.cls.
var catalogueRaises = map[string]struct {
	name  string
	logic bool
}{
	"rangeOverflow":     {"RangeOverflow", true},
	"divisionByZero":    {"DivisionByZero", true},
	"indexOutOfRange":   {"IndexOutOfRange", true},
	"emptyCollection":   {"EmptyCollection", true},
	"stepZero":          {"StepZero", true},
	"assertError":       {"AssertError", true},
	"allocationFailure": {"AllocationFailure", false},
	"stackExhausted":    {"StackExhausted", false},
	"duplicateKey":      {"DuplicateKey", false},
	"foreignFault":      {"ForeignFault", false},
}

type Stmt struct {
	K    StmtKind
	X    string
	Ty   *Ty
	E    *Expr
	Fn   string
	Args []Arg
	Then []*Stmt
	Else []*Stmt
	Arms []Arm
	Invs []*Expr
	Body []*Stmt
	Hs   []Handler
	Dst  string
	// opaque
	Exprs   []*Expr
	Assigns []string
	Why     string
	// At is the source location (proof mode), "" when unknown.
	At string
}

// ---- programs ---------------------------------------------------------------------

type Param struct {
	Name    string
	Ty      *Ty
	Mutable bool
}

type Fn struct {
	Name    string
	Params  []Param
	Result  *Ty // nil: a procedure
	Require []*Expr
	Ensure  []*Expr
	Body    []*Stmt
	// External (proof mode): the signature and contract of a function whose
	// body is not proven here (another package's, or a library operation's
	// spec contract); calls use it, proveProgram skips it.
	External bool
	// Pure (proof mode, an external read from an interface file): its
	// interface records it in the pure set, in place of the body that
	// would decide that (`proof_pure`, R-12-MULTIFILE-9).
	Pure bool
	// LibKernel (proof mode, R-17-MATH-15): the kernel of the trusted base
	// the function computes ("ln", …), "" for any other (Core.lean
	// `Fn.libKernel`).
	LibKernel string
	At        string
}

type Gateway struct {
	Name   string
	Params []*Ty
	Result *Ty
	Ensure []*Expr
}

type Program struct {
	Fns      []*Fn
	Gateways []*Gateway
	Main     string
	// ProofMode: the program is bravac's proof-mode translation, not a term
	// the Lean reference also proves; the reported Lean-side gaps are closed
	// only here (prover.md, "Divergences").
	ProofMode          bool
	byName             map[string]*Fn
	pure               map[string]bool // pureSet, computed once
	expandedPredicates map[*Expr]*Expr
}

func (p *Program) fn(name string) *Fn {
	if p.byName == nil {
		p.byName = map[string]*Fn{}
		for _, f := range p.Fns {
			if _, ok := p.byName[f.Name]; !ok {
				p.byName[f.Name] = f
			}
		}
	}
	return p.byName[name]
}

// ---- decoding (Lean's derived JSON encoding, docs in core/terms.go) -----------

type decodeError struct{ msg string }

func (e decodeError) Error() string { return e.msg }

func fail(format string, args ...any) {
	panic(decodeError{fmt.Sprintf(format, args...)})
}

// Decode reads a core Program term: the in-memory form core.Translate
// returns, or one decoded from JSON with UseNumber.
func Decode(t any) (p *Program, err error) {
	defer func() {
		if r := recover(); r != nil {
			if de, ok := r.(decodeError); ok {
				p, err = nil, de
				return
			}
			panic(r)
		}
	}()
	m := obj(t)
	p = &Program{Main: str(m["main"])}
	if pm, ok := m["proofMode"]; ok {
		p.ProofMode = boolean(pm)
	}
	for _, f := range arr(m["fns"]) {
		p.Fns = append(p.Fns, decFn(f))
	}
	for _, g := range arr(m["gateways"]) {
		gm := obj(g)
		gw := &Gateway{Name: str(gm["name"]), Result: decTy(gm["result"])}
		for _, t := range arr(gm["params"]) {
			gw.Params = append(gw.Params, decTy(t))
		}
		for _, e := range arr(gm["ensure"]) {
			gw.Ensure = append(gw.Ensure, decExpr(e))
		}
		p.Gateways = append(p.Gateways, gw)
	}
	return p, nil
}

// asInline: the expression itself (a constant read is an inlined opaque
// term since finding #910; kept as the identity for its callers).
func asInline(e *Expr) *Expr { return e }

// DecodeJSON reads a core Program from its JSON text.
func DecodeJSON(b []byte) (*Program, error) {
	dec := json.NewDecoder(bytes.NewReader(b))
	dec.UseNumber()
	var t any
	if err := dec.Decode(&t); err != nil {
		return nil, err
	}
	return Decode(t)
}

func obj(t any) map[string]any {
	m, ok := t.(map[string]any)
	if !ok {
		fail("expected an object, got %T", t)
	}
	return m
}

func arr(t any) []any {
	if t == nil {
		return nil
	}
	a, ok := t.([]any)
	if !ok {
		fail("expected an array, got %T", t)
	}
	return a
}

func str(t any) string {
	s, ok := t.(string)
	if !ok {
		fail("expected a string, got %T", t)
	}
	return s
}

func boolean(t any) bool {
	b, ok := t.(bool)
	if !ok {
		fail("expected a Boolean, got %T", t)
	}
	return b
}

func integer(t any) *big.Int {
	switch x := t.(type) {
	case json.Number:
		n, ok := new(big.Int).SetString(string(x), 10)
		if !ok {
			fail("bad integer %s", x)
		}
		return n
	case string:
		n, ok := new(big.Int).SetString(x, 10)
		if !ok {
			fail("bad integer %s", x)
		}
		return n
	case int:
		return big.NewInt(int64(x))
	case int64:
		return big.NewInt(x)
	case float64:
		return big.NewInt(int64(x))
	}
	fail("expected an integer, got %T", t)
	return nil
}

func smallInt(t any) int { return int(integer(t).Int64()) }

func u64(t any) uint64 {
	switch x := t.(type) {
	case string:
		n, err := strconv.ParseUint(x, 10, 64)
		if err != nil {
			fail("bad UInt64 %s", x)
		}
		return n
	case json.Number:
		n, err := strconv.ParseUint(string(x), 10, 64)
		if err != nil {
			fail("bad UInt64 %s", x)
		}
		return n
	case uint64:
		return x
	}
	fail("expected a UInt64, got %T", t)
	return 0
}

// ctorOf splits a constructor term: a bare string (no arguments) or a
// one-key object.
func ctorOf(t any) (string, map[string]any) {
	switch x := t.(type) {
	case string:
		return x, nil
	case map[string]any:
		if len(x) != 1 {
			// a constructor carries its source location beside it in proof mode
			// only inside its argument object; a top-level object has one key
			fail("expected a one-key constructor object, got %d keys", len(x))
		}
		for k, v := range x {
			if v == nil {
				return k, map[string]any{}
			}
			return k, obj(v)
		}
	}
	fail("expected a constructor, got %T", t)
	return "", nil
}

func pairOf(t any) (any, any) {
	a := arr(t)
	if len(a) != 2 {
		fail("expected a pair")
	}
	return a[0], a[1]
}

func decTy(t any) *Ty {
	if t == nil {
		return nil
	}
	k, a := ctorOf(t)
	switch k {
	case "range":
		ty := &Ty{K: TRange, Name: str(a["name"]), Lo: integer(a["lo"]), Hi: integer(a["hi"]), Except: len(arr(a["except"])) > 0}
		for _, x := range arr(a["except"]) {
			l, h := pairOf(x)
			ty.Ex = append(ty.Ex, [2]*big.Int{integer(l), integer(h)})
		}
		return ty
	case "integral":
		return &Ty{K: TIntegral}
	case "decimal":
		return &Ty{K: TDecimal, Name: str(a["name"]), Places: smallInt(a["places"]), Lo: integer(a["lo"]), Hi: integer(a["hi"])}
	case "float":
		return &Ty{K: TFloat, Name: str(a["name"]), Digits: smallInt(a["digits"]), FLo: u64(a["lo"]), FHi: u64(a["hi"])}
	case "boolean":
		return &Ty{K: TBoolean}
	case "enum":
		ty := &Ty{K: TEnum, Name: str(a["name"])}
		for _, l := range arr(a["literals"]) {
			ty.Lits = append(ty.Lits, str(l))
		}
		if w := arr(a["window"]); len(w) == 2 {
			ty.Win = []int{smallInt(w[0]), smallInt(w[1])}
		}
		return ty
	case "record", "union":
		ty := &Ty{K: TRecord, Name: str(a["name"])}
		key := "fields"
		if k == "union" {
			ty.K, key = TUnion, "members"
		}
		for _, f := range arr(a[key]) {
			n, ft := pairOf(f)
			ty.Fields = append(ty.Fields, NamedTy{str(n), decTy(ft)})
		}
		return ty
	case "opt":
		return &Ty{K: TOpt, Elem: decTy(a["elem"])}
	case "list":
		return &Ty{K: TList, Elem: decTy(a["elem"])}
	case "set":
		return &Ty{K: TSet, Elem: decTy(a["elem"])}
	case "iter":
		return &Ty{K: TIter, Elem: decTy(a["elem"])}
	case "map":
		return &Ty{K: TMap, Key: decTy(a["key"]), Val: decTy(a["value"])}
	case "fn":
		ty := &Ty{K: TFn, Result: decTy(a["result"])}
		for _, p := range arr(a["params"]) {
			ty.Params = append(ty.Params, decTy(p))
		}
		return ty
	case "handle":
		return &Ty{K: THandle, Name: str(a["name"])}
	case "position":
		return &Ty{K: TPosition, List: str(a["list"])}
	case "named":
		ty := &Ty{K: TNamed, Name: str(a["name"])}
		for _, m := range arr(a["group"]) {
			n, mt := pairOf(m)
			ty.Group = append(ty.Group, NamedTy{str(n), decTy(mt)})
		}
		return ty
	case "opaque":
		ty := &Ty{K: TOpaque, Name: str(a["name"])}
		if c, ok := a["checked"]; ok {
			ty.Checked = boolean(c)
		}
		if g, ok := a["generic"]; ok {
			ty.Generic = boolean(g)
		}
		return ty
	}
	fail("unknown type constructor %s", k)
	return nil
}

func decVal(t any) *Val {
	k, a := ctorOf(t)
	switch k {
	case "int":
		return &Val{K: VInt, N: integer(a["n"])}
	case "dec":
		return &Val{K: VDec, N: integer(a["units"]), Places: smallInt(a["places"])}
	case "flt":
		f, _ := ctorOf(a["fmt"])
		return &Val{K: VFlt, Single: f == "single", Bits: u64(a["bits"])}
	case "bool":
		return &Val{K: VBool, B: boolean(a["b"])}
	case "lit":
		return &Val{K: VLit, Enum: str(a["enum"]), Ord: smallInt(a["ordinal"])}
	case "record":
		v := &Val{K: VRecord, Name: str(a["name"])}
		for _, f := range arr(a["fields"]) {
			n, fv := pairOf(f)
			v.Fields = append(v.Fields, NamedVal{str(n), decVal(fv)})
		}
		return v
	case "tagged":
		return &Val{K: VTagged, Tag: str(a["tag"]), Payload: decVal(a["payload"])}
	case "none":
		return &Val{K: VNone}
	case "some":
		return &Val{K: VSome, Payload: decVal(a["v"])}
	case "list", "set":
		v := &Val{K: VList}
		if k == "set" {
			v.K = VSet
		}
		for _, e := range arr(a["elems"]) {
			v.Elems = append(v.Elems, decVal(e))
		}
		return v
	case "map":
		v := &Val{K: VMap}
		for _, e := range arr(a["entries"]) {
			x, y := pairOf(e)
			v.Entries = append(v.Entries, [2]*Val{decVal(x), decVal(y)})
		}
		return v
	case "closure":
		return &Val{K: VClosure, Fn: str(a["fn"]), Payload: decVal(a["env"])}
	case "iter":
		return &Val{K: VIter, Payload: decVal(a["source"])}
	case "handle":
		return &Val{K: VHandle}
	}
	return &Val{K: VOther}
}

func decPrim(t any) Prim {
	k, a := ctorOf(t)
	if k == "roundDiv" {
		m, _ := ctorOf(a["mode"])
		return Prim{Op: k, PA: smallInt(a["dividendPlaces"]), PB: smallInt(a["divisorPlaces"]), PR: smallInt(a["places"]), Mode: m}
	}
	if k == "decInt" {
		return Prim{Op: k, PA: smallInt(a["places"])}
	}
	if k == "pow" && a != nil {
		return Prim{Op: k, N: smallInt(a["n"])}
	}
	if k == "fconv" {
		to, _ := a["to"].(string)
		return Prim{Op: k, ToFormat: to}
	}
	return Prim{Op: k}
}

func decExprs(t any) []*Expr {
	var out []*Expr
	for _, e := range arr(t) {
		out = append(out, decExpr(e))
	}
	return out
}

// isUnitOneFloat: e is the float literal 1.0, the quantity one of a unit
// erasure in a digits context (R-02-UNIT-5).
func isUnitOneFloat(e *Expr) bool {
	if e.K != EVal || e.V == nil || e.V.K != VFlt {
		return false
	}
	return e.V.Bits == 0x3FF0000000000000 || (e.V.Single && e.V.Bits == 0x3F800000)
}

func decExpr(t any) *Expr {
	k, a := ctorOf(t)
	switch k {
	case "val":
		return &Expr{K: EVal, V: decVal(a["v"])}
	case "var":
		return &Expr{K: EVar, X: str(a["x"])}
	case "prim":
		e := &Expr{K: EPrim, Op: decPrim(a["op"]), Args: decExprs(a["args"])}
		// `n * 1` of the unit erasure (`level / DecibelWatt` reads the number
		// `level * 1.0`) is n: a fact stated over the product must narrow n
		if e.Op.Op == "mul" && len(e.Args) == 2 {
			if isUnitOneFloat(e.Args[1]) {
				return e.Args[0]
			}
			if isUnitOneFloat(e.Args[0]) {
				return e.Args[1]
			}
		}
		return e
	case "record":
		e := &Expr{K: ERecord, Name: str(a["name"])}
		for _, f := range arr(a["fields"]) {
			n, fe := pairOf(f)
			e.Fields = append(e.Fields, NamedExpr{str(n), decExpr(fe)})
		}
		return e
	case "field":
		return &Expr{K: EField, E: decExpr(a["e"]), X: str(a["name"])}
	case "inject":
		return &Expr{K: EInject, X: str(a["tag"]), E: decExpr(a["payload"])}
	case "call":
		return &Expr{K: ECall, X: str(a["fn"]), Args: decExprs(a["args"])}
	case "callValue":
		return &Expr{K: ECallValue, E: decExpr(a["fn"]), Args: decExprs(a["args"])}
	case "gateway":
		return &Expr{K: EGateway, X: str(a["name"]), Args: decExprs(a["args"])}
	case "opaque":
		e := &Expr{K: EOpaque, Ty: decTy(a["ty"]), Args: decExprs(a["args"]), Why: str(a["why"])}
		if ob, ok := a["ob"]; ok && ob != nil {
			e.Ob = str(ob)
		}
		if ty, ok := a["typed"]; ok {
			e.Typed = boolean(ty)
		}
		if c, ok := a["inlined"]; ok {
			e.Inline = boolean(c)
		}
		if c, ok := a["constval"]; ok {
			e.ConstVal = boolean(c)
		}
		if c, ok := a["conv"]; ok {
			e.Conv = boolean(c)
			e.Scale = smallInt(a["scale"])
		}
		return e
	}
	fail("unknown expression constructor %s", k)
	return nil
}

func decBlock(t any) []*Stmt {
	var out []*Stmt
	for _, s := range arr(t) {
		out = append(out, decStmt(s))
	}
	return out
}

func decPat(t any) Pat {
	k, a := ctorOf(t)
	switch k {
	case "tag":
		return Pat{K: PTag, Tag: str(a["tag"]), Binder: str(a["binder"])}
	case "none":
		return Pat{K: PNone}
	case "some":
		return Pat{K: PSome, Binder: str(a["binder"])}
	case "lit":
		return Pat{K: PLit, Enum: str(a["enum"]), Ord: smallInt(a["ordinal"])}
	}
	return Pat{K: POther}
}

func decStmt(t any) *Stmt {
	k, a := ctorOf(t)
	s := &Stmt{}
	if a != nil {
		if at, ok := a["@at"]; ok {
			s.At = str(at)
		}
	}
	switch k {
	case "decl":
		s.K, s.X, s.Ty, s.E = SDecl, str(a["x"]), decTy(a["ty"]), decExpr(a["e"])
	case "assign":
		s.K, s.X, s.E = SAssign, str(a["x"]), decExpr(a["e"])
	case "loanCall":
		s.K, s.Fn = SLoanCall, str(a["fn"])
		for _, x := range arr(a["args"]) {
			ak, aa := ctorOf(x)
			if ak == "loan" {
				s.Args = append(s.Args, Arg{Loan: true, X: str(aa["x"])})
			} else {
				s.Args = append(s.Args, Arg{E: decExpr(aa["e"])})
			}
		}
	case "cond":
		s.K, s.E, s.Then, s.Else = SCond, decExpr(a["c"]), decBlock(a["thenBranch"]), decBlock(a["elseBranch"])
	case "case":
		s.K, s.E = SCase, decExpr(a["scrutinee"])
		for _, arm := range arr(a["arms"]) {
			p, b := pairOf(arm)
			s.Arms = append(s.Arms, Arm{decPat(p), decBlock(b)})
		}
	case "assert":
		s.K, s.E = SAssert, decExpr(a["e"])
	case "while":
		s.K, s.E, s.Invs, s.Body = SWhile, decExpr(a["c"]), decExprs(a["invariants"]), decBlock(a["body"])
	case "exit":
		s.K = SExit
	case "next":
		s.K = SNext
	case "ret":
		s.K, s.E = SRet, decExpr(a["e"])
	case "panic":
		s.K, s.E = SPanic, decExpr(a["e"])
		if g, ok := a["logic"]; ok && g != nil {
			s.X = str(g)
		}
	case "raise":
		group := str(a["g"])
		if _, ok := catalogueRaises[group]; !ok {
			fail("unknown catalogue panic %q", group)
		}
		s.K, s.X = SRaise, group
	case "try":
		s.K, s.Body = STry, decBlock(a["body"])
		for _, h := range arr(a["handlers"]) {
			c, rest := pairOf(h)
			b, body := pairOf(rest)
			ck, ca := ctorOf(c)
			catch := "others"
			switch ck {
			case "group":
				g, _ := ctorOf(ca["g"])
				catch = "group:" + g
			case "payload":
				catch = "payload:" + str(ca["recordName"])
			}
			s.Hs = append(s.Hs, Handler{catch, str(b), decBlock(body)})
		}
	case "with":
		s.K, s.X, s.Ty, s.E, s.Body = SWith, str(a["h"]), decTy(a["ty"]), decExpr(a["e"]), decBlock(a["body"])
	case "move":
		s.K, s.Dst, s.X = SMove, str(a["dst"]), str(a["src"])
	case "release":
		s.K, s.X = SRelease, str(a["h"])
	case "mapRelease":
		s.K, s.X, s.E = SMapRelease, str(a["m"]), decExpr(a["k"])
	case "mapClear":
		s.K, s.X = SMapClear, str(a["m"])
	case "mapPut":
		s.K, s.X, s.E, s.Dst = SMapPut, str(a["m"]), decExpr(a["k"]), str(a["x"])
	case "mapMerge":
		s.K, s.X, s.Dst, s.Fn = SMapMerge, str(a["a"]), str(a["b"]), str(a["f"])
	case "mapTake":
		s.K, s.Dst, s.X, s.E, s.Body = SMapTake, str(a["x"]), str(a["m"]), decExpr(a["k"]), decBlock(a["body"])
	case "withMatch":
		s.K, s.X, s.Dst = SWithMatch, str(a["src"]), str(a["x"])
		s.Then, s.Else = decBlock(a["success"]), decBlock(a["failure"])
		if e, ok := a["error"].(string); ok {
			s.Fn = e
		}
	case "opaque":
		s.K, s.Why = SOpaque, str(a["why"])
		s.Exprs = decExprs(a["exprs"])
		for _, x := range arr(a["assigns"]) {
			s.Assigns = append(s.Assigns, str(x))
		}
	case "opaqueBlock":
		s.K, s.Body = SOpaqueBlock, decBlock(a["body"])
	default:
		fail("unknown statement constructor %s", k)
	}
	return s
}

func decFn(t any) *Fn {
	m := obj(t)
	f := &Fn{Name: str(m["name"]), Result: decTy(m["result"])}
	for _, p := range arr(m["params"]) {
		pm := obj(p)
		mut := false
		if b, ok := pm["isMutable"]; ok {
			mut = boolean(b)
		}
		f.Params = append(f.Params, Param{str(pm["name"]), decTy(pm["ty"]), mut})
	}
	f.Require = decExprs(m["require"])
	f.Ensure = decExprs(m["ensure"])
	f.Body = decBlock(m["body"])
	if x, ok := m["external"]; ok {
		f.External = boolean(x)
	}
	if x, ok := m["isPure"]; ok {
		f.Pure = boolean(x)
	}
	if x, ok := m["libKernel"]; ok && x != nil {
		f.LibKernel = str(x)
	}
	if at, ok := m["@at"]; ok {
		f.At = str(at)
	}
	return f
}
