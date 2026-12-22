package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleCollectionOperators applies the element constraints of the
// comparison operators on a collection: ordering (Comparable) and equality
// (Equatable).
func (c *checker) ruleCollectionOperators(bin *parse.BinaryExpr) {
	c.ruleSeqOrderComparable(bin)
	c.ruleCollectionEquality(bin)
}

// ruleCollectionEquality enforces R-17-LIST-5, R-17-SET-5 and R-17-MAP-6
// with R-06-BUILTIN-2 and R-00-SEM_EQ-2: `==` and `<>` on a List, Set or
// Map require every element, member, key and value to be Equatable, and an
// optional `@T` and an approximate real are not. The type is searched at
// every nesting level through List, Set and Map, so
// `List(List(@Small))` is refused as `List(@Small)` is.
//
// The checker types every comparison as Boolean and leaves operator
// dispatch to the lowerer, so this dedicated rule supplies the element
// constraint (as ruleSeqOrderComparable does for the ordering operators).
// The decision rests on the operand's type, never on a name.
func (c *checker) ruleCollectionEquality(bin *parse.BinaryExpr) {
	if bin == nil || (bin.Op != scan.EQEQ && bin.Op != scan.SLASHEQ) {
		return
	}
	lt := c.cr.TypeOf[bin.Left]
	if lt == nil {
		return
	}
	switch lt.Kind {
	case TkSequence, TkSet, TkCollection:
	default:
		return
	}
	if bad := c.notEquatablePart(lt, map[*TypeInfo]bool{}); bad != nil {
		c.errorf(bin.Span, "E_CONTRACT_MISSING",
			"equality on %q requires Equatable elements; %q does not satisfy Equatable (R-06-BUILTIN-1; an optional @T and an approximate real have no equality, R-00-SEM_EQ-2, R-06-BUILTIN-2)",
			DisplayName(c.cr, lt), c.bindTypeName(bad))
	}
}

// notEquatablePart returns the first type inside the collection ti that
// does not satisfy Equatable, searching every element, member, key and
// value at any nesting level; nil when the collection is Equatable.
func (c *checker) notEquatablePart(ti *TypeInfo, seen map[*TypeInfo]bool) *TypeInfo {
	if ti == nil || seen[ti] {
		return nil
	}
	seen[ti] = true
	switch ti.Kind {
	case TkSequence, TkSet, TkCollection:
		for _, part := range collectionParts(ti) {
			if bad := c.notEquatablePart(part, seen); bad != nil {
				return bad
			}
		}
		return nil
	case TkUnion:
		for _, uc := range ti.Cases {
			if uc.Member {
				if bad := c.notEquatablePart(uc.Type, seen); bad != nil {
					return bad
				}
			}
			for _, f := range uc.Fields {
				if bad := c.notEquatablePart(f.Type, seen); bad != nil {
					return bad
				}
			}
		}
		return nil
	}
	if c.satisfiesEquatable(ti) {
		return nil
	}
	return ti
}

// satisfiesEquatable reports whether a type that is not a collection or a
// union satisfies Equatable (R-06-BUILTIN-1): the types that satisfy it by
// definition, and a group or class that lists it. An optional `@T` and an
// approximate real do not (R-00-SEM_EQ-2, R-06-BUILTIN-2). A type this
// check cannot judge (a type parameter, a contract, an unresolved type)
// is left to where it is declared.
func (c *checker) satisfiesEquatable(ti *TypeInfo) bool {
	switch ti.Kind {
	case TkRef, TkFunc, TkChannel:
		return false
	case TkReal:
		return !IsApproximate(ti)
	case TkGroup:
		return c.groupTypeDerives(ti, "Equatable")
	case TkClass:
		return c.classTypeListsEquatable(ti)
	}
	return true
}

// collectionParts returns the element type of a List or Set, or the key
// and value types of a Map.
func collectionParts(ti *TypeInfo) []*TypeInfo {
	if ti.Kind == TkCollection {
		k, v := mapKeyValue(ti)
		return []*TypeInfo{k, v}
	}
	return []*TypeInfo{seqElementType(ti)}
}
