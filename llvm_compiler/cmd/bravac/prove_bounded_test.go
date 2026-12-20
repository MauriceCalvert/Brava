package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestProveBoundedGrowth: under --prove a growth of a bounded collection
// carries the obligation that its result fits the capacity (R-17-BOUNDED-3,
// finding #553); the core states it as a binding of the count to
// 0..Capacity, so an unproven growth is E_UNPROVEN.
func TestProveBoundedGrowth(t *testing.T) {
	head := "use Collections\n\ntype Small is 0..255\n\n"
	for _, c := range []struct {
		name, body string
		bad        bool
	}{
		{"over", `function main() require none ensure none is
    xs: BoundedList(Small, 2) = BoundedList()
    xs = append(xs, 1)
    xs = append(xs, 2)
    xs = append(xs, 3)
end main
`, true},
		{"fits", `function main() require none ensure none is
    xs: BoundedList(Small, 2) = BoundedList()
    xs = append(xs, 1)
    xs = append(xs, 2)
end main
`, false},
		{"unguarded", `function push(xs: BoundedList(Small, 4)) return BoundedList(Small, 4) require none ensure none is
    return append(xs, 1)
end push

function main() require none ensure none is
    xs: BoundedList(Small, 4) = push(BoundedList())
end main
`, true},
		{"guarded", `function push(xs: BoundedList(Small, 4)) return BoundedList(Small, 4) require none ensure none is
    if count(xs) < 4
        return append(xs, 1)
    end if
    return xs
end push

function main() require none ensure none is
    xs: BoundedList(Small, 4) = push(BoundedList())
end main
`, false},
	} {
		dir := t.TempDir()
		src := filepath.Join(dir, c.name+".brava")
		writeFile(t, src, head+c.body)
		err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
		if c.bad && (err == nil || !strings.Contains(err.Error(), "E_UNPROVEN")) {
			t.Errorf("%s: %v, want E_UNPROVEN", c.name, err)
		}
		if !c.bad && err != nil {
			t.Errorf("%s: %v", c.name, err)
		}
	}
}

// TestProveBoundedParamFact: a bounded parameter's count lies in
// 0..Capacity at entry (R-17-BOUNDED-2, finding #838), stated as a
// requirement every call checks; the fact is exactly 0..Capacity.
func TestProveBoundedParamFact(t *testing.T) {
	head := "use Collections\n\ntype Small is 0..255\ntype UpTo4 is 0..4\ntype UpTo3 is 0..3\n\n"
	for _, c := range []struct {
		name, body string
		bad        bool
	}{
		{"entry", `function size(xs: BoundedList(Small, 4)) return UpTo4 require none ensure none is
    value_n: UpTo4 = count(xs)
    return value_n
end size

function main() require none ensure none is
    xs: BoundedList(Small, 4) = BoundedList()
    xs = append(xs, 1)
    value_n: UpTo4 = size(xs)
end main
`, false},
		{"string", `function size(s: BoundedString(4)) return UpTo4 require none ensure none is
    return count(s)
end size
`, false},
		{"narrower", `function size(xs: BoundedList(Small, 4)) return UpTo3 require none ensure none is
    value_n: UpTo3 = count(xs)
    return value_n
end size
`, true},
	} {
		dir := t.TempDir()
		src := filepath.Join(dir, c.name+".brava")
		writeFile(t, src, head+c.body)
		err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
		if c.bad && (err == nil || !strings.Contains(err.Error(), "E_UNPROVEN")) {
			t.Errorf("%s: %v, want E_UNPROVEN", c.name, err)
		}
		if !c.bad && err != nil {
			t.Errorf("%s: %v", c.name, err)
		}
	}
}

// TestProveFloatRules: under --prove the float obligations hold for
// operands known only by their declared ranges: a binding outside the range
// (R-02-FLOAT-INF), a divisor that may be 0 (R-02-FLOAT-NAN, R-09-DIV-7)
// and an intermediate that may reach ±∞ (R-02-FLOAT-CEILING).
func TestProveFloatRules(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		{"inf", `type Coord is digits 15 -1.0e6..1.0e6

function twice(x: Coord) return Coord require none ensure none is
    return x * 2.0
end twice
`, "E_UNPROVEN"},
		{"nan", `type Coord is digits 15 -1.0e6..1.0e6

function ratio(a: Coord, b: Coord) return Coord require none ensure none is
    return a / b
end ratio
`, "E_UNPROVEN"},
		{"ceiling", `type Coord is digits 15 -1.0e300..1.0e300

function square(x: Coord) return Coord require none ensure none is
    return x * x
end square
`, "E_FLOAT_CEILING"},
		{"proven", `type Pixel is digits 6 -1.0e3..1.0e3
type Wide is digits 15 -1.0e7..1.0e7

function area(x: Pixel, y: Pixel) return Wide require none ensure none is
    return Wide(x) * Wide(y)
end area

function half(a: Wide, b: Wide) return Wide require b >= 1.0 ensure none is
    return a / b
end half
`, ""},
	} {
		dir := t.TempDir()
		src := filepath.Join(dir, c.name+".brava")
		writeFile(t, src, c.src)
		err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: %v", c.name, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: %v, want %s", c.name, err, c.want)
		}
	}
}

// TestProveBoundedTrip: a `for x in c` over a bounded source is counted by
// its capacity N (R-10-INVARIANT-1, R-17-BOUNDED-2, finding #880): a local,
// a group field, a `mutable` parameter (each copied, so `forEach` emits the
// bounded form), a parameter that is not `mutable` (its `count(p) <= N`
// requirement), a BoundedMap and a BoundedString. Four Small elements fit
// 0..1020; one less is rejected.
func TestProveBoundedTrip(t *testing.T) {
	head := "use Collections\n\ntype Small is 0..255\ntype Box is group\n    items: BoundedList(Small, 4)\nend Box\n\n"
	bodies := map[string]string{
		"local": `function main() require none ensure none is
    xs: BoundedList(Small, 4) = List(1, 2)
    value_t: Acc = 0
    for x in xs
        value_t = value_t + x
    end for
end main
`,
		"field": `function func_f(b: Box) return Acc require none ensure none is
    value_t: Acc = 0
    for x in b.items
        value_t = value_t + x
    end for
    return value_t
end func_f

function main() require none ensure none is
end main
`,
		"loaned": `function func_f(mutable ys: BoundedList(Small, 4)) return Acc require none ensure none is
    value_t: Acc = 0
    for x in ys
        value_t = value_t + x
    end for
    return value_t
end func_f

function main() require none ensure none is
end main
`,
		"direct": `function func_f(ys: BoundedList(Small, 4)) return Acc require none ensure none is
    value_t: Acc = 0
    for x in ys
        value_t = value_t + x
    end for
    return value_t
end func_f

function main() require none ensure none is
end main
`,
		"map": `function main() require none ensure none is
    value_m: BoundedMap(Small, Small, 4) = BoundedMap()
    value_m = put(value_m, 1, 2)
    value_t: Acc = 0
    for k, v in value_m
        value_t = value_t + v
    end for
end main
`,
		"string": `function main() require none ensure none is
    value_s: BoundedString(1020) = "abc"
    value_t: Acc = 0
    for ch in value_s
        value_t = value_t + 1
    end for
end main
`,
	}
	for name, body := range bodies {
		for _, acc := range []string{"1020", "1019"} {
			dir := t.TempDir()
			src := filepath.Join(dir, name+".brava")
			writeFile(t, src, head+"type Acc is 0.."+acc+"\n\n"+body)
			err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
			if acc == "1019" && (err == nil || !strings.Contains(err.Error(), "RangeOverflow at assignment to value_t")) {
				t.Errorf("%s/%s: %v, want RangeOverflow at assignment to value_t", name, acc, err)
			}
			if acc == "1020" && err != nil {
				t.Errorf("%s/%s: %v", name, acc, err)
			}
		}
	}
}
