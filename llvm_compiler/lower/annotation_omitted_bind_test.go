// Tests for brief 59 / finding #42 gap D — annotation-omitted local
// binding (`today = Date(...)`) must thread the constructor RHS
// through to subsequent reads so the IR references the constructor
// result register rather than an undefined `%today`.
//
// Before brief 59, lowerAssign's IdentExpr arm fell through to a
// silent no-op for any name without a mutSlots entry. The resolver
// already created a fresh SymVariable for the LHS (see
// check/resolve.go:898-922) so the read-side lowerIdent dropped to
// the SymVariable fallback at expr_atom.go:145-148 which produces
// `%<name>` from the symbol name — opt rejects that with "use of
// undefined value '%today'".
//
// Stage-2 fix: in lowerAssign's IdentExpr arm, when the resolved
// symbol is a SymVariable whose Decl is a NameBindStmt, store the
// RHS value into localBindings.

package lower

import (
	"regexp"
	"strings"
	"testing"
)

// TestLowerAnnotationOmittedBind — `today = Date(...)` followed by
// `today.year` must lower the field access against the constructor
// result register, not against `%today`.
func TestLowerAnnotationOmittedBind(t *testing.T) {
	src := `use Io
type Year is 1900..2100
type Month is 1..12
type Day is 1..31

group Date is
    year: Year
    month: Month
    day: Day
end Date

function main() require none ensure none is
    today: Date = Date(year = 2025, month = 6, day = 15)
    Io.print_line(f"{today.year}-{today.month}-{today.day}")
end main
`
	out := compileSource(t, src)

	// The undefined-name reference must be gone.
	if strings.Contains(out, "%today") {
		t.Errorf("IR still references undefined `%%today`:\n%s", out)
	}

	// Layout-aware fast path: the field reads on `today` should go
	// through getelementptr inbounds + load on %Date, not through
	// the runtime field_get dictionary call. Brief 59's
	// layoutForObject extension lets the IdentExpr binding resolve
	// to the Date layout via the NameBindStmt RHS constructor call,
	// even though cr.TypeOf[today] is BadType.
	if strings.Contains(out, "call i64 @brava_rt_field_get") {
		t.Errorf("expected fast-path GEP+load for today.field, "+
			"got runtime field_get fallback:\n%s", out)
	}

	// Three GEP-then-load pairs against %Date for year/month/day.
	gepRe := regexp.MustCompile(`getelementptr inbounds %Date, ptr %(\d+|ly\.slot\d+), i32 0, i32 \d+`)
	if got := len(gepRe.FindAllString(out, -1)); got < 6 {
		// 3 for the constructor stores, 3 for the field reads.
		t.Errorf("expected >=6 GEPs against %%Date (3 stores + 3 reads), "+
			"got %d:\n%s", got, out)
	}
}
