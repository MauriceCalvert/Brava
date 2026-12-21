package oir

import (
	"strings"

	"bravac/check"
)

// Rep is a value's run-time representation (docs/implement/rc_migration_plan.md 1.3), the
// representation oracle's answer for a checked type. Ownership reads only
// whether a Rep is counted and whether it is linear (Kind); the emitter of
// P5 will read the rest. The classes follow the Store's descriptor kinds
// of phases P2/P3 (lower/store.go: objectDescriptor, variantDescriptor,
// collDescriptor; Runtime/store_kinds.brava).
type Rep uint8

const (
	RepRaw        Rep = iota // a machine scalar in a register: integers (128-bit included), reals, Boolean, enumerations, code points, Hardware words, an `@T` of a scalar, a function value (Static) or closure
	RepCollection            // a List (a String among them: a List(CodePoint), R-03-STRING-4), Set or Map (and PriorityQueue): a seq with its collection descriptor (D-RC-2)
	RepObject                // a group or class instance (objectDescriptor)
	RepVariant               // a union value (variantDescriptor)
	RepChannel               // a channel end, a callback bridge: counted per holder (R-13-CLIFE)
	RepInline                // a bounded value stored inline (R-17-BOUNDED-2) holding references
	RepLinear                // a Releasable value (outside RC, R-00-RC-9)
	RepPoly                  // a value of a type parameter in an erased generic body
)

var repNames = [...]string{"raw", "collection", "object", "variant", "channel", "inline", "linear", "poly"}

func (r Rep) String() string { return repNames[r] }

type repOracle struct {
	cr  *check.CheckResult
	rel map[*check.TypeInfo]relAnswer
}

func newRepOracle(cr *check.CheckResult) *repOracle {
	return &repOracle{cr: cr, rel: map[*check.TypeInfo]relAnswer{}}
}

func (r *repOracle) releasable(ti *check.TypeInfo, sc *check.Scope) bool {
	switch ti.Kind {
	case check.TkClass, check.TkSequence, check.TkSet, check.TkCollection:
	default:
		return false
	}
	key := ti.ClassName + "|" + strings.Join(ti.ContractNames, ",") + "|" + check.DisplayName(r.cr, ti)
	if a, ok := r.rel[ti]; ok && a.key == key {
		return a.v
	}
	v := check.IsReleasableType(r.cr, sc, ti)
	r.rel[ti] = relAnswer{key: key, v: v}
	return v
}

// relAnswer is a cached Releasable answer with the type's name it was
// given for: a generic instance overwrites the type-parameter nodes in
// place (lowerGenericInstanceBody), so the same TypeInfo pointer names
// another type in the next instance (finding #2986).
type relAnswer struct {
	key string
	v   bool
}

// rep classifies ti; ok is false for a type with no value (a package, an
// unresolved type).
func (r *repOracle) rep(ti *check.TypeInfo, sc *check.Scope) (Rep, bool) {
	if ti == nil {
		return 0, false
	}
	ti = check.AsList(ti)
	switch ti.Kind {
	case check.TkUnit, check.TkBoolean, check.TkIntegral, check.TkCountable, check.TkReal, check.TkChar,
		check.TkByte, check.TkRange, check.TkEnum, check.TkDecimal, check.TkFunc:
		return RepRaw, true
	case check.TkSequence, check.TkSet, check.TkCollection:
		if r.releasable(ti, sc) {
			return RepLinear, true
		}
		// a bounded collection likewise: its counterpart's counted seq
		return RepCollection, true
	case check.TkGroup:
		return RepObject, true
	case check.TkClass:
		if check.ChannelEndSide(r.cr, ti) >= 0 {
			return RepChannel, true
		}
		if r.releasable(ti, sc) {
			return RepLinear, true
		}
		return RepObject, true
	case check.TkUnion:
		return RepVariant, true
	case check.TkChannel:
		return RepChannel, true
	case check.TkRef:
		// `@T`: a nullable reference of a counted T, an inline option of a
		// scalar one
		if ti.Elem == nil {
			return RepPoly, true // an `@T` the checker left without its T
		}
		if rp, ok := r.rep(ti.Elem, sc); ok {
			return rp, true
		}
		return RepPoly, true
	case check.TkTypeParam, check.TkContract:
		return RepPoly, true
	}
	return 0, false
}

// holdsRefs reports whether a bounded collection's elements (or values)
// are references.
func (r *repOracle) holdsRefs(ti *check.TypeInfo, sc *check.Scope) bool {
	for _, el := range []*check.TypeInfo{ti.Elem, ti.Key, ti.Value} {
		if el == nil {
			continue
		}
		if rp, ok := r.rep(el, sc); ok && rp != RepRaw {
			return true
		}
	}
	if ti.Elem == nil && len(ti.Params) > 0 {
		for _, el := range ti.Params {
			if rp, ok := r.rep(el, sc); ok && rp != RepRaw {
				return true
			}
		}
	}
	return false
}

// kind is the ownership kind of ti's values.
func (r *repOracle) kind(ti *check.TypeInfo, sc *check.Scope) (Kind, bool) {
	rp, ok := r.rep(ti, sc)
	if !ok {
		return Kind{}, false
	}
	switch rp {
	case RepRaw:
		return Raw, true
	case RepLinear:
		return RefTo(DescLinear), true
	}
	return RefTo(DescCounted), true
}
