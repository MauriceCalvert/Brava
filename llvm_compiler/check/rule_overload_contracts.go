package check

import (
	"strings"

	"bravac/parse"
)

// R-11-OVERLOAD-3 (finding #3497): two overloads of one name whose parameter
// lists differ only in the contracts of their placeholders are distinct
// exactly when no type satisfies both contracts. `Approximate`, `Exact` and
// `Discrete` are satisfied by different kinds of type (R-06-STD-3), so they
// are pairwise disjoint; every other contract (and a placeholder with none)
// overlaps another. Overlapping overloads are refused at the later
// declaration: a call would otherwise be resolved by declaration order.

// disjointContracts are the built-in contracts no type satisfies two of.
var disjointContracts = map[string]bool{"Approximate": true, "Exact": true, "Discrete": true}

// contractsOverlap reports whether some type can satisfy both contracts a and b.
func contractsOverlap(a, b string) bool {
	return a == b || !(disjointContracts[a] && disjointContracts[b])
}

// overloadShape renders fd's parameter list with every placeholder as `*`
// and returns the contract each placeholder occurrence is held to, in order.
func overloadShape(fd *parse.FunctionDecl) (string, []string) {
	held := placeholderContracts(fd)
	var contracts []string
	parts := make([]string, len(fd.Params))
	for i, p := range fd.Params {
		var t string
		if p.TypeParam != nil { // `to: type U: Approximate`
			name := p.TypeParam.Name.Name
			if _, seen := held[name]; !seen {
				held[name] = constraintName(p.TypeParam.Constraint)
			}
			contracts = append(contracts, held[name])
			t = "type *"
		} else {
			t = renderShape(p.Typ, held, &contracts)
		}
		if p.Mutable {
			t = "mutable " + t
		}
		parts[i] = t
	}
	return "(" + strings.Join(parts, ", ") + ")", contracts
}

func renderShape(t parse.TypeExpr, held map[string]string, out *[]string) string {
	switch x := t.(type) {
	case *parse.ConstrainedType:
		*out = append(*out, constraintName(x.Constraint))
		return "*"
	case *parse.NamedType:
		if len(x.Name) == 1 && isPlaceholderName(x.Name[0].Name) {
			*out = append(*out, held[x.Name[0].Name])
			return "*"
		}
	case *parse.RefType:
		return "@" + renderShape(x.Elem, held, out)
	case *parse.ParamType:
		as := make([]string, len(x.Args))
		for i, a := range x.Args {
			as[i] = renderShape(a, held, out)
		}
		return renderShape(x.Base, held, out) + "(" + strings.Join(as, ", ") + ")"
	}
	return renderTypeExpr(t)
}

// overloadsOverlap reports whether the overloads with these shapes and
// contracts can both be selected by one call.
func overloadsOverlap(shapeA string, ca []string, shapeB string, cb []string) bool {
	if shapeA != shapeB || len(ca) != len(cb) || strings.Contains(shapeA, "<bad>") {
		return false
	}
	for i := range ca {
		if !contractsOverlap(ca[i], cb[i]) {
			return false
		}
	}
	return true
}

// checkContractOverlaps refuses, at the later declaration, an overload whose
// placeholders' contracts can hold together with an earlier one's (R-11-OVERLOAD-3).
func (c *checker) checkContractOverlaps(name string, fns []*parse.FunctionDecl, syms []*Symbol, seen map[*parse.FunctionDecl]bool) {
	shapes := make([]string, len(fns))
	contracts := make([][]string, len(fns))
	keys := make([][]string, len(fns)) // the contracts as the symbols they resolve to
	for i, fd := range fns {
		shapes[i], contracts[i] = overloadShape(fd)
		for _, k := range contracts[i] {
			keys[i] = append(keys[i], builtinContract(syms[i].Scope, k))
		}
	}
	for j := 1; j < len(fns); j++ {
		for i := 0; i < j; i++ {
			if seen[fns[j]] || fileScopedApart(syms[i], syms[j]) || !overloadsOverlap(shapes[i], keys[i], shapes[j], keys[j]) {
				continue
			}
			seen[fns[j]] = true
			c.errorf(fns[j].Name.Span, "E_NAME_AMBIGUOUS",
				"function %q overlaps an earlier overload: a type can satisfy the contracts of both (%s and %s), so a call would be resolved by declaration order (R-11-OVERLOAD-3)",
				name, strings.Join(contracts[i], ", "), strings.Join(contracts[j], ", "))
		}
	}
}
