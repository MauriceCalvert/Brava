package lower

import (
	"regexp"
	"testing"
)

// TestRaiserInlinedWhenRaisePassesThrough: a function holding a `panic`
// carries no noinline, also when a raise from a callee can pass through
// it (§15, R-15-SINK-20: a folded call is not a frame of its own, and the
// function that raised is always named; operator ruling 2026-12-22). Its
// own raise sites record it as the chain's head.
func TestRaiserInlinedWhenRaisePassesThrough(t *testing.T) {
	src := `
type Num is 0..1000

function narrow(c: Num) return Num require none ensure none is
    if c > 100
        panic "narrow: over a hundred"
    end if
    return c
end narrow

function quotient(c: Num) return Num require none ensure none is
    if c == 0
        panic "quotient: zero"
    end if
    return narrow(c)
end quotient

function main() require none ensure none is
    shown: Num = quotient(5)
    _ = shown
end main
`
	ir := compileSource(t, src)
	for _, fn := range []string{"narrow", "quotient"} {
		def := regexp.MustCompile(`(?m)^define [^\n]*@brava_` + fn + `(\.leaf)?\(.*$`)
		lines := def.FindAllString(ir, -1)
		if len(lines) == 0 {
			t.Fatalf("no definition of %s in:\n%s", fn, ir)
		}
		for _, ln := range lines {
			if irNoinline(ir, ln) {
				t.Errorf("%s is noinline: %s", fn, ln)
			}
		}
		head := regexp.MustCompile(`@brava_rt_panic_(site|head)[^\n]*@brava_` + fn + `\b`)
		if !head.MatchString(ir) {
			t.Errorf("no raise site of %s records it as the chain's head", fn)
		}
	}
}

// irNoinline reports whether the define line def carries noinline, itself
// or through its attribute group (`#N`, whose `attributes #N = { ... }`
// line holds the attributes).
func irNoinline(ir, def string) bool {
	word := regexp.MustCompile(`\bnoinline\b`)
	if word.MatchString(def) {
		return true
	}
	g := regexp.MustCompile(`\) (#\d+)`).FindStringSubmatch(def)
	if g == nil {
		return false
	}
	group := regexp.MustCompile(`(?m)^attributes ` + g[1] + ` = \{.*\}$`).FindString(ir)
	return word.MatchString(group)
}
