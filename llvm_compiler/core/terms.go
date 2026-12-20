// Package core translates a checked Brava program into Featherweight core
// terms (docs/rationale/27_featherweight_brava.md §4, plan stage 4) and
// writes them as JSON for the Lean reference interpreter at
// lean/featherweight.
//
// The wire format is Lean's derived ToJson/FromJson encoding of the types
// in lean/featherweight/Featherweight/Core.lean (instances in
// Featherweight/Json.lean); docs/schema/featherweight_core.schema.json
// describes it. The encoding rules, as Lean derives them:
//
//   - a constructor with no arguments is a JSON string: "boolean", "exit"
//   - a constructor with arguments is a one-key object, the key the
//     constructor name, the value an object of its named arguments:
//     {"range": {"name": "Small", "lo": 0, "hi": 100}}
//   - a structure is a plain object of its fields
//   - a pair (a × b) is a two-element array; a × b × c nests as [a, [b, c]]
//   - Option is null or the value; Int/Nat are exact JSON numbers;
//     UInt64 is a decimal string
//
// Every constructor below mirrors one Lean constructor of the same name.
// A change to Core.lean is a format change: update this file and the
// schema with it.
package core

import (
	"bytes"
	"encoding/json"
	"math/big"
	"sort"
)

// T is one encoded core term.
type T = any

func ctor(name string, args map[string]T) T { return map[string]T{name: args} }

// num encodes an exact integer as a JSON number (never through float64).
func num(n *big.Int) T { return json.Number(n.String()) }

func num64(n int64) T { return json.Number(big.NewInt(n).String()) }

func pair(a, b T) T { return []T{a, b} }

func list(xs []T) T {
	if xs == nil {
		return []T{}
	}
	return xs
}

// ---- Ty -----------------------------------------------------------------

// tyRange is a named integer range (Core.lean `Ty.range`): nominal
// (R-02-COUNT-8), with sup its declared ancestors, nearest first, that a
// value widens to implicitly (R-02-SUBTYPE_ASSIGN-1). The empty name is an
// anonymous range, which fits every integer type. It excludes no value;
// tyRangeExcept gives one with excluded intervals.
func tyRange(name string, lo, hi *big.Int, sup ...string) T {
	return tyRangeExcept(name, lo, hi, nil, sup...)
}

// tyRangeExcept is a range whose closed intervals ex (pairs lo, hi) are
// excluded (R-02-EXCEPT-1): CodePoint's surrogates (R-02-CODE-2) and the
// holes of a glyph subset.
func tyRangeExcept(name string, lo, hi *big.Int, ex [][2]int64, sup ...string) T {
	ss := make([]T, len(sup))
	for i, n := range sup {
		ss[i] = n
	}
	xs := make([]T, len(ex))
	for i, p := range ex {
		xs[i] = list([]T{num(big.NewInt(p[0])), num(big.NewInt(p[1]))})
	}
	return ctor("range", map[string]T{"name": name, "lo": num(lo), "hi": num(hi), "sup": list(ss), "except": list(xs)})
}

var (
	tyIntegral T = "integral"
	tyBoolean  T = "boolean"
)

// tyString is `String`, the surface name of `List(CodePoint)` (R-03-STRING-1,
// R-03-STRING-4): the core has no type of its own for it (Core.lean `stringTy`,
// finding #1283).
var tyString = tyList(tyCodePoint)

// tyCodePoint is CodePoint, known in the core by its number: the range
// `CodePoint 0..0x10FFFF except 0xD800..0xDFFF` (Core.lean `codePointTy`,
// R-02-CODE-2, R-02-CODE-3).
var tyCodePoint = tyRangeExcept("CodePoint", big.NewInt(0), big.NewInt(0x10FFFF), surrogates)

// surrogates is the interval R-02-CODE-2 excludes from CodePoint.
var surrogates = [][2]int64{{0xD800, 0xDFFF}}

// glyphSubset is a glyph subset of CodePoint (`type Digit is "0".."9"
// except ...`, R-02-SUBSET-1): the range lo..hi without its holes and the
// surrogates, widening implicitly to CodePoint (R-02-SUBTYPE_ASSIGN-1).
func glyphSubset(name string, lo, hi int64, holes []int64) T {
	var ex [][2]int64
	add := func(a, b int64) {
		if b < lo || hi < a {
			return
		}
		if n := len(ex); n > 0 && ex[n-1][1]+1 >= a {
			if b > ex[n-1][1] {
				ex[n-1][1] = b
			}
			return
		}
		ex = append(ex, [2]int64{a, b})
	}
	hs := append([]int64(nil), holes...)
	sort.Slice(hs, func(i, j int) bool { return hs[i] < hs[j] })
	done := false
	for _, h := range hs {
		if !done && h >= 0xD800 {
			add(0xD800, 0xDFFF)
			done = true
		}
		add(h, h)
	}
	if !done {
		add(0xD800, 0xDFFF)
	}
	return tyRangeExcept(name, big.NewInt(lo), big.NewInt(hi), ex, "CodePoint")
}

func tyEnum(name string, literals []string) T {
	ls := make([]T, len(literals))
	for i, l := range literals {
		ls[i] = l
	}
	return ctor("enum", map[string]T{"name": name, "literals": list(ls)})
}

// field pairs are (String × Ty), (String × Expr) or (String × Val).
func fields(names []string, vals []T) T {
	out := make([]T, len(names))
	for i := range names {
		out[i] = pair(names[i], vals[i])
	}
	return list(out)
}

func tyRecord(name string, fnames []string, ftys []T) T {
	return ctor("record", map[string]T{"name": name, "fields": fields(fnames, ftys)})
}

func tyUnion(name string, tags []string, payloads []T) T {
	return ctor("union", map[string]T{"name": name, "members": fields(tags, payloads)})
}

func tyOpt(e T) T    { return ctor("opt", map[string]T{"elem": e}) }
func tyList(e T) T   { return ctor("list", map[string]T{"elem": e}) }
func tySet(e T) T    { return ctor("set", map[string]T{"elem": e}) }
func tyMap(k, v T) T { return ctor("map", map[string]T{"key": k, "value": v}) }
func tyIter(e T) T   { return ctor("iter", map[string]T{"elem": e}) }

// tyHandle is a `Releasable` handle type (Core.lean `Ty.handle`).
func tyHandle(name string) T { return ctor("handle", map[string]T{"name": name}) }

// tyEntry is the element type of an iterator over a Map: Core.lean `entryTy`.
func tyEntry(k, v T) T { return tyRecord("KeyValue", []string{"key", "value"}, []T{k, v}) }

// ---- Val ----------------------------------------------------------------

func valInt(n *big.Int) T { return ctor("int", map[string]T{"n": num(n)}) }
func valBool(b bool) T    { return ctor("bool", map[string]T{"b": b}) }

// valStr is a string literal, the `List(CodePoint)` value it writes (R-03-STRING-4
// item 2, Core.lean `Val.str`): the list of its code points.
func valStr(s string) T {
	cps := []rune(s)
	vs := make([]T, len(cps))
	for i, c := range cps {
		vs[i] = valInt(big.NewInt(int64(c)))
	}
	return valList(vs)
}

func valLit(enum string, k int) T {
	return ctor("lit", map[string]T{"enum": enum, "ordinal": num64(int64(k))})
}
func valList(xs []T) T { return ctor("list", map[string]T{"elems": list(xs)}) }
func valSet(xs []T) T  { return ctor("set", map[string]T{"elems": list(xs)}) }
func valMap(es []T) T  { return ctor("map", map[string]T{"entries": list(es)}) }

var valNone T = "none"

// ---- Expr ---------------------------------------------------------------

func eVal(v T) T                   { return ctor("val", map[string]T{"v": v}) }
func eVar(x string) T              { return ctor("var", map[string]T{"x": x}) }
func ePrim(op string, args ...T) T { return ctor("prim", map[string]T{"op": op, "args": list(args)}) }
func eRecord(name string, fnames []string, es []T) T {
	return ctor("record", map[string]T{"name": name, "fields": fields(fnames, es)})
}
func eField(e T, name string) T { return ctor("field", map[string]T{"e": e, "name": name}) }
func eInject(tag string, payload T) T {
	return ctor("inject", map[string]T{"tag": tag, "payload": payload})
}
func eCall(fn string, args []T) T { return ctor("call", map[string]T{"fn": fn, "args": list(args)}) }

// ---- Arg, Pat -------------------------------------------------------------

func argValue(e T) T     { return ctor("value", map[string]T{"e": e}) }
func argLoan(x string) T { return ctor("loan", map[string]T{"x": x}) }

func patLit(enum string, k int) T {
	return ctor("lit", map[string]T{"enum": enum, "ordinal": num64(int64(k))})
}
func patTag(tag, binder string) T { return ctor("tag", map[string]T{"tag": tag, "binder": binder}) }
func patSome(binder string) T     { return ctor("some", map[string]T{"binder": binder}) }

var patNone T = "none"

// ---- Stmt ---------------------------------------------------------------

func sDecl(x string, ty, e T) T { return ctor("decl", map[string]T{"x": x, "ty": ty, "e": e}) }
func sAssign(x string, e T) T   { return ctor("assign", map[string]T{"x": x, "e": e}) }
func sLoanCall(fn string, args []T) T {
	return ctor("loanCall", map[string]T{"fn": fn, "args": list(args)})
}
func sCond(c T, thenB, elseB []T) T {
	return ctor("cond", map[string]T{"c": c, "thenBranch": list(thenB), "elseBranch": list(elseB)})
}
func sCase(scr T, pats []T, bodies [][]T) T {
	arms := make([]T, len(pats))
	for i := range pats {
		arms[i] = pair(pats[i], list(bodies[i]))
	}
	return ctor("case", map[string]T{"scrutinee": scr, "arms": list(arms)})
}
func sWhile(c T, invs, body []T) T {
	return ctor("while", map[string]T{"c": c, "invariants": list(invs), "body": list(body)})
}
func sRet(e T) T { return ctor("ret", map[string]T{"e": e}) }

// sWith owns the value of e as h for body, released on every exit unless moved.
func sWith(h string, ty, e T, body []T) T {
	return ctor("with", map[string]T{"h": h, "ty": ty, "e": e, "body": list(body)})
}
func sWithMatch(src, x string, success []T, errorName T, failure []T) T {
	return ctor("withMatch", map[string]T{
		"src": src, "x": x, "success": list(success), "error": errorName, "failure": list(failure),
	})
}
func sMove(dst, src string) T { return ctor("move", map[string]T{"dst": dst, "src": src}) }

// the core's map owner steps (Core.lean mapRelease, mapTake, mapPut, #713, #811)
func sMapRelease(m string, k T) T { return ctor("mapRelease", map[string]T{"m": m, "k": k}) }
func sMapPut(m string, k T, x string) T {
	return ctor("mapPut", map[string]T{"m": m, "k": k, "x": x})
}
func sMapTake(x, m string, k T, body []T) T {
	return ctor("mapTake", map[string]T{"x": x, "m": m, "k": k, "body": list(body)})
}
func sRelease(h string) T { return ctor("release", map[string]T{"h": h}) }

// sPanic names no record type: the translation raises a payload record by its construction.
func sPanic(e T) T { return ctor("panic", map[string]T{"e": e, "record": nil}) }

var (
	sExit T = "exit"
	sNext T = "next"
)

// ---- Program --------------------------------------------------------------

func param(name string, ty T, mutable bool) T {
	return map[string]T{"name": name, "ty": ty, "isMutable": mutable}
}

func fn(name string, params []T, result T, require, ensure, body []T) T {
	return map[string]T{
		"name": name, "params": list(params), "result": result,
		"require": list(require), "ensure": list(ensure), "body": list(body),
		"external": false, "isPure": false, "libKernel": nil,
	}
}

func program(fns []T, main string, gateways ...T) T {
	return map[string]T{"fns": list(fns), "gateways": list(gateways), "main": main}
}

// eGateway is a gateway step (Core.lean `Expr.gateway`, rationale 27 §7).
func eGateway(name string, args ...T) T {
	return ctor("gateway", map[string]T{"name": name, "args": list(args)})
}

// gateway is a gateway declaration (Core.lean `Gateway`): a signature, no ensure.
func gateway(name string, params []T, result T) T {
	return map[string]T{"name": name, "params": list(params), "pnames": []string{}, "result": result, "ensure": []T{}}
}

// gatewayEns is a gateway declaration with the names of its parameters and the `ensure` of its
// binding (R-16-EXT-2): the guard refuses an answer that breaks it.
func gatewayEns(name string, params []T, pnames []string, result T, ens []T) T {
	if ens == nil {
		ens = []T{}
	}
	if pnames == nil {
		pnames = []string{}
	}
	return map[string]T{"name": name, "params": list(params), "pnames": pnames, "result": result, "ensure": ens}
}

// The output gateways (#520): a program's standard output is the log of
// these gateway calls (`St.gwLog`), in call order. `featherweight run`
// answers each with `true` and prints the logged text. outIncomplete is
// declared, never called, when the translation dropped some output.
const (
	gwPrintLine   = "Io.print_line"
	outIncomplete = "Io.output_incomplete"
)

// Encode writes a term as indented JSON. Map keys come out sorted, which
// Lean's decoder ignores.
func Encode(t T) ([]byte, error) {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", " ")
	if err := enc.Encode(t); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func sMapMerge(a, b, f string) T {
	return ctor("mapMerge", map[string]T{"a": a, "b": b, "f": f})
}

func sMapClear(m string) T { return ctor("mapClear", map[string]T{"m": m}) }

// sRaise: `raise g`, the catalogue panic g (a Core.lean `Catalogue` constructor name).
func sRaise(g string) T { return ctor("raise", map[string]T{"g": g}) }
