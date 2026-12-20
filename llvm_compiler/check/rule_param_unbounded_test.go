package check

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// TestUnboundedInstantiation: R-04-PARAM-4 at the checker, for the forms
// whose accepting fixtures the lowerer cannot compile yet (a generic body
// calling a generic with a composite type argument).
func TestUnboundedInstantiation(t *testing.T) {
	const head = "use Io\n\ntype Small is 0..100\n\n"
	cases := []struct {
		name   string
		src    string
		reject bool
	}{
		{"type through a collection", `
group Wrapper(T) is
    value: T
    kids: List(Wrapper(Wrapper(T)))
end Wrapper

function main() require none ensure none is
    kids: List(Wrapper(Wrapper(Small))) = List()
    first: Wrapper(Small) = Wrapper(value = 3, kids = kids)
    Io.print_line(f"{first.value}")
end main
`, true},
		{"function calls itself larger", `
function depth(x: T, n: Small) return Small require none ensure none is
    if n == 0
        return 0
    end if
    items: List(T) = List(x)
    return depth(items, n - 1)
end depth

function main() require none ensure none is
    Io.print_line(f"{depth(Small(1), 3)}")
end main
`, true},
		{"class function calls itself on a larger instance", `
class Box(T) is
public
    constructor Box(start: T)
        require none
    is
        value = start
    end Box

    function depth(b: Box(T), n: Small) return Small require none ensure none is
        if n == 0
            return 0
        end if
        wider: Box(List(T)) = Box(List(b.value))
        return depth(wider, n - 1)
    end depth
private
    value: T
end Box

function main() require none ensure none is
    first: Box(Small) = Box(Small(3))
    Io.print_line(f"{depth(first, 2)}")
end main
`, true},
		{"plain recursion", `
function count_down(x: T, n: Small) return Small require none ensure none is
    if n == 0
        return 0
    end if
    return count_down(x, n - 1)
end count_down

function main() require none ensure none is
    Io.print_line(f"{count_down(Small(1), 3)}")
end main
`, false},
		{"larger call without a cycle", `
function size_of(x: T) return Small require none ensure none is
    return 1
end size_of

function wrap(x: T) return Small require none ensure none is
    items: List(T) = List(x)
    return size_of(items)
end wrap

function main() require none ensure none is
    Io.print_line(f"{wrap(Small(1))}")
end main
`, false},
		{"class function with a larger result", `
class Box(T) is
public
    constructor Box(start: T)
        require none
    is
        value = start
    end Box

    function value_of(b: Box(T)) return T require none ensure none is
        return b.value
    end value_of

    function wider(b: Box(T)) return Box(List(T)) require none ensure none is
        items: List(T) = List(b.value)
        return Box(items)
    end wider
private
    value: T
end Box

function main() require none ensure none is
    first: Box(Small) = Box(Small(3))
    Io.print_line(f"{value_of(first)}")
end main
`, false},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			src := []byte(head + strings.TrimLeft(tc.src, "\n"))
			f, pd := parse.Parse(src, "probe.brava")
			if diag.HasErrors(pd) {
				t.Fatalf("parse: %v", pd)
			}
			pkg := parse.ProgramUnitPackage(f, "", "")
			cr := NewCheckResult()
			scope, ds := ResolveWithLoader(pkg, BuildUniverse(), cr, newIoLoader(t))
			if !diag.HasErrors(ds) {
				ds = append(ds, CheckWithOptions(pkg, scope, cr, false)...)
			}
			got := false
			for _, d := range ds {
				if d.Code == "E_INSTANTIATION_UNBOUNDED" {
					got = true
				} else if d.Severity == diag.Error {
					t.Errorf("unexpected %s", d.Error(src))
				}
			}
			if got != tc.reject {
				t.Errorf("E_INSTANTIATION_UNBOUNDED reported = %v, want %v", got, tc.reject)
			}
		})
	}
}
