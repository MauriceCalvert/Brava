package lower

import (
	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
)

// repOf is the one place the lowerer decides a value's representation
// (docs/spec/design/llvm_facts_design.md 2.1); every promise that rests on a
// representation (L1, L4) asks it, and an unknown representation gets no
// promise. It reads lowerer state: whether a union is ordinal depends on
// the layouts this program declares (ordinalUnion).
func (l *lowerer) repOf(ti *check.TypeInfo) facts.Rep {
	if ti == nil {
		return facts.RepUnknown
	}
	if check.IsRangeValue(ti) {
		return facts.Aggregate // a Range(T) pair
	}
	switch ti.Kind {
	case check.TkBoolean, check.TkByte, check.TkChar, check.TkEnum, check.TkIntegral,
		check.TkCountable, check.TkRange, check.TkDecimal, check.TkReal:
		return facts.Scalar
	case check.TkResults:
		return facts.Aggregate
	case check.TkFunc:
		return facts.FnRecord
	case check.TkTypeParam:
		// erased: a Box or a word (a type witness is null)
		return facts.Poly
	case check.TkUnion:
		if l.ordinalUnion(ti) {
			return facts.Word
		}
		return facts.Box
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkChannel, check.TkGroup:
		return facts.Box
	case check.TkClass:
		// Parse's ParsedValue carries any value as one word, null among
		// them (brava.as_word, finding #527): no object
		if gl, ok := l.layoutForTypeInfo(ti); ok && gl.typeName == "ParsedValue" {
			return facts.Word
		}
		return facts.Box
	case check.TkRef:
		e := ti.Elem
		if e != nil && e.Kind == check.TkRef {
			return l.repOf(e) // `@@T` is `@T` (R-08-MAP_OPT-1)
		}
		if ti.RawAddress {
			if l.cr != nil && l.cr.RuntimeUnit {
				return facts.Raw
			}
			return facts.RepUnknown
		}
		switch l.repOf(e) {
		case facts.Scalar:
			return facts.Opt
		case facts.Box:
			return facts.OptBox
		}
		return facts.RepUnknown
	}
	// Unit, contracts, packages and anything new: no promise
	return facts.RepUnknown
}

// emitCheckHelpers defines the helpers modes `check` and `none` call
// (ir/checkmode.go, ir/promise.go) and names them on the module. Each ends
// the process through the runtime's fatal (a ForeignFault, kind 0) when
// its promise is broken: no status, so C4 and the status ABI of the caller
// are unchanged. In mode `none` only the one an `unreachable` resting on
// C7 becomes. Called after the status pass and before the string table.
func (l *lowerer) emitCheckHelpers() {
	m := l.b.Mod
	if m.Mode == ir.ModeNormal {
		return
	}
	fatal, fret := l.postStatusCallee("@brava_rt_fatal", "void @brava_rt_fatal(i64, ptr)")
	msg := func(text string) string {
		name, _ := l.internString(text)
		if l.staticStrs == nil {
			l.staticStrs = make(map[int]bool)
		}
		l.staticStrs[l.stringIdx[text]] = true
		return "@.strh." + name[len("@.str."):]
	}
	end := func(text string) string {
		return "  %s = getelementptr " + pInbStatic + " i8, ptr " + msg(text) + ", i64 16\n" +
			"  call " + fret + " " + fatal + "(i64 0, ptr %s)\n" +
			"  " + pUnreachNoRet
	}
	m.CheckUnreachable = "@brava_check_unreachable"
	if m.NoReturn == nil {
		m.NoReturn = map[string]bool{}
	}
	m.NoReturn[fatal] = true // (the runtime's fatal: C6 by the record, or the runtime's own derivation)
	m.NoReturn[m.CheckUnreachable] = true
	m.AddGlobal(`define internal void @brava_check_unreachable() noinline cold ` + pNoUnwind + ` {
entry:
` + end("broken promise (-promises="+m.Mode.String()+"): a point the compiler proved unreachable was reached") + `
}`)
	if m.Mode != ir.ModeCheck {
		return
	}
	l.checkStackBounds(end)
	m.CheckAlign, m.CheckDistinct, m.CheckNonNull = "@brava_check_align", "@brava_check_distinct", "@brava_check_nonnull"
	m.AddGlobal(`define internal void @brava_check_align(ptr %p, i64 %n) noinline ` + pNoUnwind + ` {
entry:
  %a = ptrtoint ptr %p to i64
  %m = sub i64 %n, 1
  %b = and i64 %a, %m
  %z = icmp eq i64 %b, 0
  br i1 %z, label %ok, label %bad
ok:
  ret void
bad:
` + end("broken promise (-promises=check): an access below its alignment") + `
}

define internal void @brava_check_distinct(ptr %a, ptr %b) noinline ` + pNoUnwind + ` {
entry:
  %z = icmp ne ptr %a, %b
  br i1 %z, label %ok, label %bad
ok:
  ret void
bad:
` + end("broken promise (-promises=check): two mutable loans share one cell") + `
}

define internal void @brava_check_nonnull(ptr %p) noinline ` + pNoUnwind + ` {
entry:
  %z = icmp ne ptr %p, null
  br i1 %z, label %ok, label %bad
ok:
  ret void
bad:
` + end("broken promise (-promises=check): a field promised non-null holds null") + `
}
`)
}

// postStatusCallee declares, after the status pass, the runtime function
// sym (text: its plain declaration) in the ABI its facts give it, and is
// the callee a call names and the call's result type: `@f.nr` and the
// plain result for a C4 function (the runtime's record, or in the runtime
// unit its own kind), else `@f` and the status form.
// runtimeNeverRaises: the runtime functions a check helper calls that end
// the process, so raise nothing (their unit defines only the `.nr` entry).
var runtimeNeverRaises = map[string]bool{"@brava_rt_fatal": true}

// definesSym reports whether the unit defines the function sym (its
// mangled name, either entry).
func (l *lowerer) definesSym(sym string) bool {
	for _, e := range l.funcByDecl {
		if e.mangled == sym {
			return true
		}
	}
	return false
}

func (l *lowerer) postStatusCallee(sym, text string) (string, string) {
	sig := declSig(l.rtFacts, text)
	noRaise := false
	if l.runtime {
		// the runtime's units are built apart (runtime_units_plan.md): the
		// callee's kind is the one its own unit gave it, and a unit other
		// than the one defining it declares it
		noRaise = l.p6Kinds[sym] == p6KNoRaise || runtimeNeverRaises[sym]
	} else if r, ok := l.rtFacts.Lookup(sym); ok {
		noRaise = r.NoRaise
	}
	if noRaise {
		sig.Name = p6NRSym(sym)
	} else {
		sig = p6StatusSigOf(sig, false)
	}
	if !l.runtime || !l.definesSym(sym) {
		l.b.Mod.AddExternSig(sig)
	}
	return sig.Name, sig.Ret
}
