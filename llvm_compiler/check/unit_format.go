package check

import (
	"reflect"
	"strings"

	"bravac/parse"
)

// Units of measure: formatting (si_units_plan item 9; R-17-FORMAT-6).
//
// A quantity prints as its number, then a space, then the symbol of its
// unit; a point prints its reading and the symbol of its scale; the
// symbols `°`, `′` and `″` follow the number with no space; a plain number
// prints alone. The symbol is a string the compiler supplies at the call
// (R-02-UNIT-11), so this is a rewrite of the checked program, made once
// every rule has run and every expression's unit is known (unitOf), and
// before the passes that follow the rule pass (purity, the constant fold,
// allocation), the lowerer and the prover:
//
//	f"…{q}…"                  →  f"…{q} m…"             the symbol joins the next literal part
//	f"…{to_string(q)}…"       →  f"…{to_string(q)} m…"  likewise for a formatting call in a part
//	to_string(q), fixed(q, …) →  f"{to_string(q)} m"    elsewhere: an f-string of the call and the symbol
//
// The number is formatted exactly as before, by the same call; the symbol
// is a constant after it. Every consumer (the OIR builder, the classic
// lowerer, the clause emitter, the compile-time evaluator) reads the
// result as the ordinary f-string it is, so a static value's text gets
// the same symbol (cte_format.go) and nothing else changes: a program
// without units, or one that prints only plain numbers (`q / Metre`), is
// left untouched.
//
// The unit printed is the one unitOf gives the formatted expression: the
// unit of its type for a value of a named type (spelled as its `unit`
// clause wrote it), the unit after `to` for a conversion, the units of
// the operands combined for any other intermediate (R-17-FORMAT-6). A
// value of a type of points prints its type's scale. A unit the checker
// cannot know (a type parameter's) prints nothing.

// tightSymbols are the symbols written against the number (R-17-FORMAT-6).
var tightSymbols = map[string]bool{"°": true, "′": true, "″": true}

// FormatSuffix is the text a formatted quantity of unit u ends with: a
// space and u's symbol (Text), or the symbol alone where its first name
// is `°`, `′` or `″` (`84°`, `3°/s`); "" for the unit one, a plain number.
func (u *Unit) FormatSuffix() string {
	if u.IsOne() {
		return ""
	}
	lead := ""
	for _, t := range u.Terms {
		if t.Exp.Sign() > 0 {
			lead = t.Symbol
			if lead == "" {
				lead = t.Name
			}
			break
		}
	}
	return symbolSuffix(u.Text(), tightSymbols[lead])
}

// FormatSuffix is the text a formatted reading on s ends with: a space and
// the scale's symbol (`21.5 °C`), or the symbol alone where it is `°`,
// `′` or `″`.
func (s *Scale) FormatSuffix() string {
	if s == nil {
		return ""
	}
	t := s.Text()
	return symbolSuffix(t, tightSymbols[t])
}

func symbolSuffix(sym string, tight bool) string {
	if sym == "" {
		return ""
	}
	if tight {
		return sym
	}
	return " " + sym
}

// TypeFormatSuffix is the text a formatted value of the type ti ends with
// (R-17-FORMAT-6): its scale's or its unit's, "" for a plain number.
// `U'symbol` reads it for the type argument of U (R-17-NUMBER-9).
func TypeFormatSuffix(ti *TypeInfo) string {
	if ti == nil || ti.Kind == TkBad || ti.Kind == TkTypeParam || ti.Kind == TkContract {
		return ""
	}
	if ti.Scale != nil {
		return ti.Scale.FormatSuffix()
	}
	return UnitOfType(ti).FormatSuffix()
}

// unitSuffix is the symbol text of e, a formatted value (see above).
func (c *checker) unitSuffix(e parse.Expr) string {
	v := c.unitOf(e) // a value that is not a number has the unit one
	if v.point != nil {
		return v.point.FormatSuffix() // a point: its scale; `p / S` is a plain reading (R-02-SCALE-2)
	}
	if !v.known || v.zero {
		return "" // a literal zero is in every unit; an unknown unit prints none
	}
	return v.u.FormatSuffix()
}

// formattedOperand is the value a call to the formatter `to_string` or
// `Format.fixed` formats, or nil where call is not one: the universe's
// `to_string(x)` and Format's, bare or qualified, and `fixed(x, …)` by
// position or with `value =`. A program's own `to_string` overload is not
// the formatter: its text is its own.
func (c *checker) formattedOperand(call *parse.CallExpr) parse.Expr {
	var name string
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[fn]
		if sym == nil || sym.Kind != SymFunction {
			return nil
		}
		name = fn.Name.Name
		switch {
		case name == "to_string" && (sym.Decl == nil || IsPackageMember(sym, "Format")):
		case name == "fixed" && IsPackageMember(sym, "Format"):
		default:
			return nil
		}
	case *parse.MemberExpr:
		if sym := c.cr.CoreMethodOverload[call]; sym != nil {
			// the method form `q.to_string()`, `q.fixed(1, HalfEven)`:
			// the receiver is the value (finding #1160)
			if !IsPackageMember(sym, "Format") {
				return nil
			}
			switch {
			case fn.Member.Name == "to_string" && len(call.Args) == 0,
				fn.Member.Name == "fixed" && len(call.Args) == 2:
				return fn.Object
			}
			return nil
		}
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		ps := c.cr.Refs[obj]
		if ps == nil || ps.Kind != SymPackage || obj.Name.Name != "Format" {
			return nil
		}
		name = fn.Member.Name
	default:
		return nil
	}
	switch name {
	case "to_string":
		if len(call.Args) == 1 && call.Args[0].Name.Name == "" {
			return call.Args[0].Value
		}
	case "fixed":
		if v, _, _, ok := formatFixedArgs(call); ok {
			return v
		}
	}
	return nil
}

// formatFixedArgs orders the arguments of `fixed(value, places, mode)` by
// parameter name, as the lowerer does.
func formatFixedArgs(x *parse.CallExpr) (value, places, mode parse.Expr, ok bool) {
	if len(x.Args) != 3 {
		return nil, nil, nil, false
	}
	slots := [3]parse.Expr{}
	for i, a := range x.Args {
		idx := i
		switch a.Name.Name {
		case "":
		case "value":
			idx = 0
		case "places":
			idx = 1
		case "mode":
			idx = 2
		default:
			return nil, nil, nil, false
		}
		if slots[idx] != nil {
			return nil, nil, nil, false
		}
		slots[idx] = a.Value
	}
	return slots[0], slots[1], slots[2], true
}

// unitSymbols is the rewrite of the file's formatting sites (see above).
type unitSymbols struct {
	c    *checker
	seen map[uintptr]bool
	done map[*parse.CallExpr]bool // formatting calls an f-string part has suffixed
}

// attachUnitSymbols appends the symbol of each formatted quantity
// (R-17-FORMAT-6); run after the rule pass and the conversions.
func (c *checker) attachUnitSymbols() {
	if c.file == nil {
		return
	}
	us := &unitSymbols{c: c, seen: map[uintptr]bool{}, done: map[*parse.CallExpr]bool{}}
	us.walk(reflect.ValueOf(c.file))
}

func (us *unitSymbols) walk(v reflect.Value) {
	switch v.Kind() {
	case reflect.Pointer:
		if v.IsNil() || us.seen[v.Pointer()] {
			return
		}
		us.seen[v.Pointer()] = true
		if sl, ok := v.Interface().(*parse.StringLiteral); ok && sl.IsFmt {
			us.fmtString(sl)
		}
		us.walk(v.Elem())
	case reflect.Interface:
		if v.IsNil() {
			return
		}
		us.walk(v.Elem())
		call, ok := v.Interface().(*parse.CallExpr)
		if !ok || !v.CanSet() || us.done[call] {
			return
		}
		if nw := us.wrapCall(call); nw != nil && reflect.TypeOf(nw).AssignableTo(v.Type()) {
			v.Set(reflect.ValueOf(nw))
		}
	case reflect.Struct:
		t := v.Type()
		for i := 0; i < v.NumField(); i++ {
			if t.Field(i).IsExported() {
				us.walk(v.Field(i))
			}
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			us.walk(v.Index(i))
		}
	}
}

// partSuffix is the symbol an f-string part's value ends with: the
// value's own, or, for a formatting call, its operand's.
func (us *unitSymbols) partSuffix(e parse.Expr) string {
	if call, ok := e.(*parse.CallExpr); ok {
		if op := us.c.formattedOperand(call); op != nil {
			us.done[call] = true
			return us.c.unitSuffix(op)
		}
	}
	return us.c.unitSuffix(e)
}

// fmtString joins each interpolated quantity's symbol to the literal part
// after it, or adds one.
func (us *unitSymbols) fmtString(sl *parse.StringLiteral) {
	var out []parse.FmtPart
	changed := false
	for i := 0; i < len(sl.Parts); i++ {
		p := sl.Parts[i]
		out = append(out, p)
		if !p.IsExpr || p.Expr == nil {
			continue
		}
		suf := us.partSuffix(p.Expr)
		if suf == "" {
			continue
		}
		changed = true
		if i+1 < len(sl.Parts) && !sl.Parts[i+1].IsExpr {
			i++
			out = append(out, parse.FmtPart{Text: suf + sl.Parts[i].Text})
		} else {
			out = append(out, parse.FmtPart{Text: suf})
		}
	}
	if changed {
		sl.Parts = out
	}
}

// wrapCall is `f"{call}<symbol>"` for a formatting call of a quantity, or
// nil.
func (us *unitSymbols) wrapCall(call *parse.CallExpr) parse.Expr {
	op := us.c.formattedOperand(call)
	if op == nil {
		return nil
	}
	suf := us.c.unitSuffix(op)
	if suf == "" {
		return nil
	}
	sl := &parse.StringLiteral{
		Span:  parse.NodeSpan(call),
		Text:  `f"{…}` + strings.ReplaceAll(suf, `"`, `""`) + `"`,
		IsFmt: true,
		Parts: []parse.FmtPart{{IsExpr: true, Expr: call}, {Text: suf}},
	}
	us.seen[reflect.ValueOf(sl).Pointer()] = true
	us.c.cr.TypeOf[sl] = typeString
	return sl
}
