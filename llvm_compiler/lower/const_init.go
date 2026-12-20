package lower

import (
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerConstRead reads the package constant cd (R-12-CONST-1): its value is
// the one the compile-time evaluator computed, held as static data
// (R-12-CONST-11), so the read is an address or a constant and evaluates
// nothing. A constant declared in a used package carries the value that
// package's checker computed (check.StaticConstOf).
func (l *lowerer) lowerConstRead(cd *parse.ConstDecl) value {
	sv := check.StaticConstOf(l.cr, cd)
	if sv == nil {
		panic(fmt.Sprintf("lower: the package constant %s has no static value (R-12-CONST-11)", cd.Name.Name))
	}
	switch {
	case staticHeapKind(sv.Type):
		return l.staticListRead(sv) // static data (findings #1076, #1474)
	case staticAggregate(sv):
		return l.staticAggregateValue(sv) // a range, an optional scalar, a real, a delta
	case sv.Big != nil:
		panic(fmt.Sprintf("lower: the package constant %s is a named number past the signed word", cd.Name.Name))
	}
	return value{reg: fmt.Sprint(sv.Word), ty: ir.LLVMType(sv.Type)}
}
