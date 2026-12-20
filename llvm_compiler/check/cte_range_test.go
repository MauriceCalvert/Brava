package check

import "testing"

// A constant of range type or an optional is the compile-time
// evaluator's value as static data
// (findings #1475, #1476).
func TestStaticConstRangeOptionalWide(t *testing.T) {
	cr := assertChecks(t, `
use Memory
type Small is 0..255
type Day is (Mon, Tue, Wed, Thu, Fri)
group Window is
    span: Range(Small)
    days: Range(Day)
    maybe: @Range(Small)
end Window
function span() return Range(Small) require none ensure none is
    return 3..9
end span
function work() return Range(Day) require none ensure none is
    return Tue..Thu
end work
function window() return Window require none ensure none is
    return Window(span = 2..4, days = Mon..Fri, maybe = NONE)
end window
function pick() return @Small require none ensure none is
    return 42
end pick
function nobody() return @Small require none ensure none is
    return NONE
end nobody
SPAN: Range(Small) = span()
WORK: Range(Day) = work()
EMPTY: Range(Small) = 5..2
ALL: Range(Day) = Day'range
WIN: Window = window()
PICK: @Small = pick()
NOBODY: @Small = nobody()
function main() require none ensure none is
end main
`)
	span, _ := staticConstNamed(cr, "SPAN")
	if span == nil || !span.IsRange || span.RangeLo != 3 || span.RangeHi != 9 {
		t.Errorf("SPAN = %+v, want the bounds 3..9", span)
	}
	if w, _ := staticConstNamed(cr, "WORK"); w == nil || !w.IsRange || w.RangeLo != 1 || w.RangeHi != 3 {
		t.Errorf("WORK = %+v, want the ordinals 1..3", w)
	}
	if e, _ := staticConstNamed(cr, "EMPTY"); e == nil || !e.IsRange || e.RangeLo != 5 || e.RangeHi != 2 {
		t.Errorf("EMPTY = %+v, want the bounds 5..2 kept as given", e)
	}
	if a, _ := staticConstNamed(cr, "ALL"); a == nil || !a.IsRange || a.RangeLo != 0 || a.RangeHi != 4 {
		t.Errorf("ALL = %+v, want the ordinals 0..4", a)
	}
	win, _ := staticConstNamed(cr, "WIN")
	if win == nil || len(win.Fields) != 3 || !win.Fields[0].IsRange || !win.Fields[1].IsRange || !win.Fields[2].None {
		t.Errorf("WIN = %+v, want two ranges and a NONE field", win)
	}
	if p, _ := staticConstNamed(cr, "PICK"); p == nil || p.Present == nil || p.Present.Word != 42 {
		t.Errorf("PICK = %+v, want the present 42", p)
	}
	if n, _ := staticConstNamed(cr, "NOBODY"); n == nil || !n.None {
		t.Errorf("NOBODY = %+v, want NONE", n)
	}
}

// A range whose non-empty bounds are not values of its element type
// panics RangeOverflow where it is bound (R-09-RANGE-1, R-12-CONST-8): the
// constant is not static data.
func TestStaticConstRangeBindingPanics(t *testing.T) {
	cr := assertChecksFiltered(t, `
type Small is 0..255
function wide(n: Integral) return Range(Small) require none ensure none is
    return 0..n
end wide
function fits(n: Integral) return Range(Small) require none ensure none is
    return 0..n
end fits
OVER: Range(Small) = wide(300)
OK: Range(Small) = fits(200)
function main() require none ensure none is
end main
`, []string{"E_CTE_PANIC", "E_UNPROVEN"})
	if sv, _ := staticConstNamed(cr, "OVER"); sv != nil {
		t.Errorf("OVER = %+v, want no static value", sv)
	}
	if sv, _ := staticConstNamed(cr, "OK"); sv == nil || sv.RangeHi != 200 {
		t.Errorf("OK = %+v, want 0..200", sv)
	}
}
