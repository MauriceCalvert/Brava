package lower

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// bindStoreProgram stores `a + 5`, a value the checker types Small (1..10)
// that is not in Small's range for a > 5, into a field or slot of type
// Small at each store site. With the proof off (compileSource's unit is
// unproven) every store must be dominated by a range check (N1, value
// representation design 11): a narrow slot would otherwise keep the
// value's low bytes.
const bindStoreProgram = `use Collections
use Io
use Memory

type Small is 1..10

group Pt is
    xx: Small
    yy: Small
end Pt

group Cell(T) is
    vv: T
end Cell

type Shape is (Move(dx: Small), Stop)

function g_ctor(a: Small) return Pt require none ensure none is
    return Pt(xx = a + 5, yy = a)
end g_ctor

function g_template(pp: Pt, a: Small) return Pt require none ensure none is
    return Pt(from pp, xx = a + 5)
end g_template

function g_template_in_place(a: Small) return Small require none ensure none is
    mutable pp: Pt = Pt(xx = a, yy = a)
    pp = Pt(from pp, xx = a + 5)
    return pp.yy
end g_template_in_place

function generic_field(a: Small) return Cell(Small) require none ensure none is
    return Cell(vv = a + 5)
end generic_field

function v_ctor(a: Small) return Shape require none ensure none is
    return Move(dx = a + 5)
end v_ctor

function opt_return(a: Small) return @Small require none ensure none is
    return a + 5
end opt_return

function l_literal(a: Small) return List(Small) require none ensure none is
    return List(a + 5)
end l_literal

function l_append(xs: List(Small), a: Small) return List(Small) require none ensure none is
    return append(xs, a + 5)
end l_append

function l_index(mutable ys: List(Small), a: Small) require none ensure none is
    pos: @Position(ys) = Position(ys)'try(1)
    if pos?
        ys[pos] = a + 5
    end if
end l_index

function l_index_compound(mutable ys: List(Small), a: Small) require none ensure none is
    pos: @Position(ys) = Position(ys)'try(1)
    if pos?
        ys[pos] += a
    end if
end l_index_compound

function l_insert(xs: List(Small), a: Small) return List(Small) require none ensure none is
    return insert(xs, 1, a + 5)
end l_insert

function l_prepend(xs: List(Small), a: Small) return List(Small) require none ensure none is
    return prepend(xs, a + 5)
end l_prepend

function s_literal(a: Small) return Set(Small) require none ensure none is
    return Set(a + 5)
end s_literal

function s_add(s: Set(Small), a: Small) return Set(Small) require none ensure none is
    return add(s, a + 5)
end s_add

function m_literal(a: Small) return Map(Small, Small) require none ensure none is
    return Map(Small(1) = a + 5)
end m_literal

function m_put_key(m: Map(Small, Small), a: Small) return Map(Small, Small) require none ensure none is
    return put(m, a + 5, a)
end m_put_key

function m_put_value(m: Map(Small, Small), a: Small) return Map(Small, Small) require none ensure none is
    return put(m, a, a + 5)
end m_put_value

function m_index_key(mutable m: Map(Small, Small), a: Small) require none ensure none is
    m[a + 5] = a
end m_index_key

function m_index_value(mutable m: Map(Small, Small), a: Small) require none ensure none is
    m[a] = a + 5
end m_index_value

function l_concat(xs: List(Small), a: Small) return List(Small) require none ensure none is
    return xs & (a + 5)
end l_concat

function l_concat_front(xs: List(Small), a: Small) return List(Small) require none ensure none is
    return (a + 5) & xs
end l_concat_front

function s_literal_wide(c: Count) return Set(Small) require none ensure none is
    return Set(c)
end s_literal_wide

function main() require none ensure none is
    Io.print_line(to_string(g_ctor(6).xx))
end main
`

// TestBindStoreEverySite fails when a store of a range-typed value into a
// field or slot is not range checked with the proof off: each probe
// function's IR (its own body and its `$own` body) must hold a range
// check.
func TestBindStoreEverySite(t *testing.T) {
	ir := compileSource(t, bindStoreProgram)
	if dir := os.Getenv("BRAVA_BIND_STORE_DUMP"); dir != "" {
		_ = os.WriteFile(filepath.Join(dir, "bind_store.ll"), []byte(ir), 0o644)
	}
	fns := irFunctions(ir)
	sites := regexp.MustCompile(`(?m)^function ([a-z_]+)\(`).FindAllStringSubmatch(bindStoreProgram, -1)
	for _, m := range sites {
		site := m[1]
		if site == "main" {
			continue
		}
		var bodies []string
		for name, body := range fns {
			if name == "brava_"+site || strings.HasPrefix(name, "brava_"+site+"$") {
				bodies = append(bodies, name)
				if strings.Contains(body, "range_fail") {
					bodies = nil
					break
				}
			}
		}
		if bodies != nil {
			sort.Strings(bodies)
			t.Errorf("%s: the store of a Small temporary is not range checked (functions %v)", site, bodies)
		}
		found := false
		for name := range fns {
			if name == "brava_"+site || strings.HasPrefix(name, "brava_"+site+"$") {
				found = true
			}
		}
		if !found {
			t.Errorf("%s: no function in the IR", site)
		}
	}
}

// TestBindStoreSinglePath: the same-type binding check of a field or slot
// store is reached only through bindStore (and the local option binding),
// so a new store site cannot take the fit without the check by calling
// the check helper directly.
func TestBindStoreSinglePath(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	calls := 0
	for _, f := range files {
		if strings.HasSuffix(f, "_test.go") {
			continue
		}
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, line := range strings.Split(string(src), "\n") {
			if strings.Contains(line, "e.sameTypeBinding(") {
				calls++
			}
		}
	}
	if calls != 2 {
		t.Errorf("e.sameTypeBinding is called %d times; want 2 (bindStore and the option binding)", calls)
	}
}
