package check

// The build target's facts (`Platform.OS`, `Platform.PATH_SEPARATOR`, ...)
// are constants with no initialiser: the driver knows their value from the
// build manifest's target triple. A constant computed from one is evaluated
// for that target (finding #1474).

// PlatformKind tags the form of a PlatformValue.
type PlatformKind int

const (
	PlatformEnum  PlatformKind = iota + 1 // an enumeration member: N is its ordinal
	PlatformCount                         // a Count: N
	PlatformText                          // a String: S
	PlatformFlag                          // a Boolean: B
)

// PlatformValue is the value of a Platform member for the build target.
type PlatformValue struct {
	Kind PlatformKind
	N    int64
	S    string
	B    bool
}

// ctePlatformValue is the evaluator's value of the Platform member sym of
// type ti, or false when the build target is not known to the checker or
// the member's form does not match its type.
func ctePlatformValue(env *cteEnv, ps, sym *Symbol) (cteValue, bool) {
	if env.cr == nil || env.cr.PlatformFact == nil || sym == nil || sym.Type == nil {
		return cteValue{}, false
	}
	pv, ok := env.cr.PlatformFact(sym.Name)
	if !ok {
		return cteValue{}, false
	}
	switch pv.Kind {
	case PlatformEnum:
		ti := sym.Type
		if ti.Kind != TkEnum || pv.N < 0 || pv.N >= int64(len(ti.EnumNames)) {
			return cteValue{}, false
		}
		name := ""
		if ps != nil && ps.Members != nil {
			for n, syms := range ps.Members.Symbols {
				for _, ts := range syms {
					if ts.Kind == SymType && ts.Type == ti {
						name = n
					}
				}
			}
		}
		if name == "" {
			return cteValue{}, false
		}
		return cteEnum(name, ti.EnumNames[pv.N], pv.N), true
	case PlatformCount:
		return cteInt(pv.N), true
	case PlatformText:
		return cteString(pv.S), true
	case PlatformFlag:
		return cteBool(pv.B), true
	}
	return cteValue{}, false
}
