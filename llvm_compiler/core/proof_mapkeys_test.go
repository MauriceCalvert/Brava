package core

import (
	"strings"
	"testing"
)

// TestProveMapKeyMembership covers keys established by Map literals, put
// and subscript updates. Stable integer locals can identify exact keys.
// An unknown or missing key stays E_UNPROVEN.
func TestProveMapKeyMembership(t *testing.T) {
	src := func(body string) string {
		return `use Collections
use Memory
type Small is 0..1000

function keep_older(key: Small, older: Small, newer: Small) return Small require none ensure none is
    return older
end keep_older

function main() require none ensure none is
` + body + `
end main
`
	}
	for _, body := range []string{
		`    base: Small = 9
    value_k: Small = base - 8
    value_m: Map(Small, Small) = Map(Small(value_k) = 10)
    value_n: Map(Small, Small) = put(value_m, Small(2), 4)
    value_x: Small = value_n[value_k] + value_n[Small(2)]`,
		`    value_m: Map(Small, Small) = Map(1 = 10, 2 = 20)
    value_x: Small = value_m[Small(2)]`,
		`    value_m: Map(String, Small) = Map("a" = 1)
    value_n: Map(String, Small) = put(value_m, "b", 2)
    value_x: Small = value_n["a"] + value_n["b"]`,
		`    value_m: Map(Small, Small) = Map()
    value_m[Small(3)] = 4
    value_m[Small(1)] = 9
    value_x: Small = value_m[Small(3)]`,
		`    value_m: Map(Small, Small) = Map(1 = 1)
    value_y: @Small = get(value_m, Small(1))
    value_x: Small = 0
    if value_y?
        value_x = value_y
    end if`,
	} {
		if got := strings.Join(proveSrc(t, src(body)), " | "); got != "" {
			t.Errorf("accept %q: got %q", body, got)
		}
	}
	for _, body := range []string{
		`    value_m: Map(Small, Small) = Map(1 = 10)
    value_x: Small = value_m[Small(2)]`,
		`    value_m: Map(Small, Small) = Map(1 = 10)
    value_k: Small = 1
    value_k = 2
    value_x: Small = value_m[value_k]`,
		`    value_a: Map(Small, Small) = Map(1 = 10)
    value_b: Map(Small, Small) = Map(2 = 20)
    value_m: Map(Small, Small) = merge(value_a, value_b, resolve = keep_older)
    value_x: Small = value_m[Small(1)]`,
	} {
		got := strings.Join(proveSrc(t, src(body)), " | ")
		if !strings.Contains(got, "IndexOutOfRange: m[k]") {
			t.Errorf("reject %q: got %q", body, got)
		}
	}
	narrowed := src(`    value_k: Small = 1000
    value_m: Map(Tiny, Small) = Map(1 = 10)
    value_x: Small = value_m[Tiny(value_k)]`)
	narrowed = strings.Replace(narrowed, "type Small is 0..1000", "type Small is 0..1000\ntype Tiny is 0..2", 1)
	if got := strings.Join(proveSrc(t, narrowed), " | "); !strings.Contains(got, "RangeOverflow") {
		t.Errorf("invalid key conversion: %s", got)
	}
}

func TestProveMapAtRangeChecksEveryKey(t *testing.T) {
	src := func(entries, bounds string) string {
		return "use Collections\ntype Small is 0..10\n\n" +
			"function main() require none ensure none is\n" +
			"    items: Map(Small, Small) = Map(" + entries + ")\n" +
			"    for value in items.at(" + bounds + ")\n" +
			"        _ = value\n    end for\nend main\n"
	}
	for _, bounds := range []string{"1..3", "3..1"} {
		if got := proveSrc(t, src("1 = 4, 2 = 5, 3 = 6", bounds)); len(got) != 0 {
			t.Errorf("known range %s: %v", bounds, got)
		}
	}
	if got := strings.Join(proveSrc(t, src("1 = 4, 3 = 6", "1..3")), " | "); !strings.Contains(got, "IndexOutOfRange: m[k]") {
		t.Errorf("missing interior key: %s", got)
	}
}

func TestProveContractAtRangeCount(t *testing.T) {
	src := `use Collections
function inspect(values: List(Byte)) return Byte
    require count(values) >= 2
    ensure count(values.at(1..2)) == 2
    ensure count(values.at(5..4)) == 0
is
    return 7
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("known count of a valid at range: %v", got)
	}
	if got := strings.Join(proveSrc(t, strings.Replace(src, "== 2", "== 3", 1)), " | "); !strings.Contains(got, "AssertError") {
		t.Errorf("incorrect contract count: %s", got)
	}
}

func TestProveContractMapAtRangeCount(t *testing.T) {
	src := `use Collections
type Key is 0..10

function inspect() return Map(Key, Byte)
    require none
    ensure count(inspect'result.at(1..3)) == 3 and count(inspect'result.at(3..1)) == 0
is
    return Map(1 = 7, 2 = 8, 3 = 9)
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("known counts of Map range selections: %v", got)
	}
	invalid := strings.Replace(src, ", 2 = 8", "", 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "IndexOutOfRange: m[k]") {
		t.Errorf("missing proof of the interior key: %s", got)
	}
	wrong := strings.Replace(src, "at(1..3)) == 3", "at(1..3)) == 2", 1)
	if got := strings.Join(proveSrc(t, wrong), " | "); !strings.Contains(got, "AssertError") {
		t.Errorf("incorrect Map selection count: %s", got)
	}
}

func TestProveContractAtDynamicRangeCount(t *testing.T) {
	src := `use Collections
function inspect(values: List(Byte), offset: Byte) return Byte
    require offset <= 10
    require count(values) >= offset + 2
    ensure count(values.at(offset + 1..offset + 2)) == 2
    ensure count(values.at(offset + 2..offset)) == 0
is
    return 7
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("dynamic range under its endpoint guard: %v", got)
	}
	unsafe := strings.Replace(src, "count(values) >= offset + 2", "count(values) >= offset + 1", 1)
	if got := strings.Join(proveSrc(t, unsafe), " | "); !strings.Contains(got, "IndexOutOfRange") {
		t.Errorf("missing proof of the last position: %s", got)
	}
	wrong := strings.Replace(src, ")) == 2", ")) == 1", 1)
	if got := strings.Join(proveSrc(t, wrong), " | "); !strings.Contains(got, "AssertError") {
		t.Errorf("incorrect dynamic count: %s", got)
	}
}

func TestProveContractAtLiteralCollectionCount(t *testing.T) {
	src := `use Collections
function inspect(values: List(Byte)) return Byte
    require count(values) >= 2
    ensure count(values.at(List(2, 1, 2))) == 3
    ensure values.at(Set(2, 1, 2)).count() == 2
is
    return 7
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("List and Set selection counts: %v", got)
	}
	invalid := strings.Replace(src, "List(2, 1, 2)", "List(3, 1, 2)", 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "IndexOutOfRange") {
		t.Errorf("unchecked position in a literal selector: %s", got)
	}
	wrong := strings.Replace(src, ").count() == 2", ").count() == 3", 1)
	if got := strings.Join(proveSrc(t, wrong), " | "); !strings.Contains(got, "AssertError") {
		t.Errorf("an incorrect Set selection count was accepted: %s", got)
	}
}

func TestProveContractAtRangeFirst(t *testing.T) {
	src := `use Collections

function inspect(values: List(Byte)) return Byte
    require count(values) == 1
    ensure none
is
    return values.at(1..2).first()
end inspect

function named() return Byte
    require none
    ensure none
is
    entries: Map(Byte, Byte) = Map(1 = 9)
    return entries.at(1..2).first()
end named

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("first only checks the requested prefix: %v", got)
	}
	for _, tc := range []struct{ selector, want string }{
		{"2..1", "precondition violated in first"},
		{"2..2", "IndexOutOfRange"},
	} {
		invalid := strings.Replace(src, "values.at(1..2)", "values.at("+tc.selector+")", 1)
		if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, tc.want) {
			t.Errorf("selector %s: %s", tc.selector, got)
		}
	}
}

func TestProveAtLastChecksAllKeysAndRequiresAnElement(t *testing.T) {
	const src = `use Collections

type Key is 1..10

function values() return Map(Key, Byte)
    require none
    ensure values'result.at(List(1, 3)).last() >= 0
is
    return Map(1 = 7, 3 = 9)
end values

function main() is
end main
`
	for _, tc := range []struct{ name, source, diagnostic string }{
		{"present", src, ""},
		{"missing first key", strings.Replace(src, "Map(1 = 7, 3 = 9)", "Map(3 = 9)", 1), "IndexOutOfRange"},
		{"empty selector", strings.Replace(src, "List(1, 3)", "List()", 1), "last of an at selection"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := strings.Join(proveSrc(t, tc.source), " | ")
			if tc.diagnostic == "" && got != "" || tc.diagnostic != "" && !strings.Contains(got, tc.diagnostic) {
				t.Fatalf("proof produced %q, want %q", got, tc.diagnostic)
			}
		})
	}
}

func TestProveAtContainsChecksOnlyVisitedKeys(t *testing.T) {
	const src = `use Collections

type Key is 1..10

function values() return Map(Key, Byte)
    require none
    ensure values'result.at(List(1, 3)).contains(7)
is
    return Map(1 = 7)
end values

function main() is
end main
`
	for _, tc := range []struct{ name, from, to, diagnostic string }{
		{"match before missing key", "", "", ""},
		{"Set matches before missing key in iteration order", "List(1, 3)", "Set(3, 1, 3)", ""},
		{"missing key before match", "List(1, 3)", "List(3, 1)", "IndexOutOfRange"},
		{"Set visits a smaller missing key first", "List(1, 3)).contains(7)\nis\n    return Map(1 = 7)",
			"Set(3, 2, 1)).contains(7)\nis\n    return Map(2 = 7)", "IndexOutOfRange"},
		{"missing key reached without a match", "contains(7)", "contains(8)", "IndexOutOfRange"},
		{"no match in a complete selection", "List(1, 3)).contains(7)", "List(1)).contains(8)", "AssertError"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := strings.Join(proveSrc(t, strings.Replace(src, tc.from, tc.to, 1)), " | ")
			if tc.diagnostic == "" && got != "" || tc.diagnostic != "" && !strings.Contains(got, tc.diagnostic) {
				t.Fatalf("proof produced %q, want %q", got, tc.diagnostic)
			}
		})
	}
}

func TestProveAtFirstWithDynamicRange(t *testing.T) {
	src := `use Collections

function inspect(values: List(Byte), last: Byte) return Byte
    require count(values) == 1 and last >= 1
    ensure none
is
    positions: Range(Byte) = 1..last
    return values.at(positions).first()
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("first of a nonempty stored range: %v", got)
	}
	empty := strings.Replace(src, " and last >= 1", "", 1)
	if got := strings.Join(proveSrc(t, empty), " | "); !strings.Contains(got, "first of an at range") {
		t.Fatalf("an empty first prefix was accepted: %s", got)
	}
}

func TestProveAtFirstWithCollectionSelector(t *testing.T) {
	src := `use Collections

type PositionValue is 1..2

function inspect(values: List(Byte), indices: Set(PositionValue)) return Byte
    require count(values) >= 2 and count(indices) >= 1
    ensure none
is
    return values.at(indices).first()
end inspect

function named() return Byte
    require none
    ensure none
is
    entries: Map(Byte, Byte) = Map(1 = 9)
    return entries.at(List(1, 2)).first()
end named

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("qualified Set and List selectors: %v", got)
	}
	for _, tc := range []struct{ from, to, want string }{
		{" and count(indices) >= 1", "", "length"},
		{"List(1, 2)", "List(2, 1)", "IndexOutOfRange"},
	} {
		invalid := strings.Replace(src, tc.from, tc.to, 1)
		if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, tc.want) {
			t.Errorf("selector %s: %s", tc.to, got)
		}
	}
}

func TestProveContractAtStoredCollectionCount(t *testing.T) {
	src := `use Collections
type PositionValue is 1..3

function inspect(values: List(Byte), indices: List(PositionValue), unique: Set(PositionValue)) return Byte
    require count(values) >= 3
    ensure count(values.at(indices)) == count(indices)
    ensure count(values.at(unique)) == count(unique)
is
    return 7
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("counts of runtime List and Set selectors: %v", got)
	}
	invalid := strings.Replace(src, "count(values) >= 3", "count(values) >= 2", 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "IndexOutOfRange") {
		t.Errorf("unchecked position in a stored selector: %s", got)
	}
}

func TestProveContractMapAtLiteralStringSet(t *testing.T) {
	src := `use Collections

function labels() return Map(String, Byte)
    require none
    ensure count(labels'result.at(Set("b", "a", "b"))) == 2
is
    return Map("a" = 7, "b" = 8)
end labels

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("count of a content-deduplicated String Set: %v", got)
	}
	invalid := strings.Replace(src, `"b", "a", "b"`, `"z", "a", "b"`, 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "IndexOutOfRange: m[k]") {
		t.Errorf("missing proof of the requested String key: %s", got)
	}
}

func TestProveStoredAtRangeCount(t *testing.T) {
	src := `use Collections

function inspect(values: List(Byte), offset: Byte) return Byte
    require offset <= 10
    require count(values) >= offset + 2
is
    positions: Range(Byte) = offset + 1..offset + 2
    assert count(values.at(positions)) == 2
    return 7
end inspect

function main() return ExitCode is
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("count of an immutable stored position range: %v", got)
	}
	invalid := strings.Replace(src, "count(values) >= offset + 2", "count(values) >= offset + 1", 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "IndexOutOfRange") {
		t.Errorf("unchecked endpoint in a stored range: %s", got)
	}
	wrong := strings.Replace(src, "count(values.at(positions)) == 2", "count(values.at(positions)) == 3", 1)
	if got := strings.Join(proveSrc(t, wrong), " | "); !strings.Contains(got, "AssertError: assertion") {
		t.Errorf("an incorrect stored selection count was accepted: %s", got)
	}
}

func TestProveStoredMapAtRangeCount(t *testing.T) {
	src := `use Collections
type Key is -10..10

function main() return ExitCode is
    values: Map(Key, Byte) = Map(-1 = 7, 0 = 8, 1 = 9)
    keys: Range(Key) = -1..1
    empty: Range(Key) = 2..1
    assert count(values.at(keys)) == 3 and count(values.at(empty)) == 0
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("count of an immutable stored Map key range: %v", got)
	}
	invalid := strings.Replace(src, ", 0 = 8", "", 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "IndexOutOfRange: m[k]") {
		t.Errorf("missing proof of an interior key in a stored range: %s", got)
	}
}
