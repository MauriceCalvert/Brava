package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

func TestRetentionWithMethodReceiver(t *testing.T) {
	src := []byte(`type Caption is group
    value: String
end Caption

function caption_of(receiver: Caption, fallback: String) return String is
    return receiver.value
end caption_of

function forward_caption(value: Caption, fallback: String) return String is
    return value.caption_of(fallback = fallback)
end forward_caption
`)
	file, cr, cdiags := checkRetentionSource(t, src)
	if diag.HasErrors(cdiags) {
		t.Fatalf("check: %v", cdiags)
	}
	for _, decl := range file.Decls {
		fn, ok := decl.(*parse.FunctionDecl)
		if !ok || fn.Name.Name != "forward_caption" {
			continue
		}
		mask := cr.Effects.Retains[fn]
		if len(mask) != 2 || !mask[0] || mask[1] {
			t.Fatalf("want receiver retained and fallback unretained, got %v", mask)
		}
		return
	}
	t.Fatal("forward_caption not found")
}

func TestRetentionThroughFunctionValue(t *testing.T) {
	src := []byte(`use Collections

function forward(callback_fn: function(List(Byte)) return List(Byte), xs: List(Byte)) return List(Byte) is
    local_fn: function(List(Byte)) return List(Byte) = callback_fn
    return local_fn(xs)
end forward
`)
	file, cr, ds := checkRetentionSource(t, src)
	if diag.HasErrors(ds) {
		t.Fatalf("check: %v", ds)
	}
	for _, decl := range file.Decls {
		if fn, ok := decl.(*parse.FunctionDecl); ok && fn.Name.Name == "forward" {
			mask := cr.Effects.Retains[fn]
			if len(mask) != 2 || !mask[1] {
				t.Fatalf("forward retention = %v; second parameter must be retained", mask)
			}
			return
		}
	}
	t.Fatal("forward not found")
}

// A `mutable` binding passed to a call of a function parameter is checked
// at the call sites of its function, against the function passed there
// (R-00-MUTABLE-22, finding #2286): a retaining one is rejected, a reading
// one accepted.
func TestRetentionRejectsMutableBorrowToFunctionValue(t *testing.T) {
	const invoke = `use Collections

function invoke(callback_fn: function(List(Byte)) return List(Byte)) return List(Byte) is
    mutable values: List(Byte) = List(1)
    kept: List(Byte) = callback_fn(values)
    return kept
end invoke

`
	_, _, ds := checkRetentionSource(t, []byte(invoke+`function keep(xs: List(Byte)) return List(Byte) is
    return xs
end keep

function main() is
    kept: List(Byte) = invoke(keep)
end main
`))
	if len(ds) != 1 || ds[0].Code != "E_MUTABLE_ESCAPE" {
		t.Fatalf("want E_MUTABLE_ESCAPE for the retaining callback, got %v", ds)
	}
	_, _, ds = checkRetentionSource(t, []byte(invoke+`function fresh(xs: List(Byte)) return List(Byte) is
    return List(Byte(1))
end fresh

function main() is
    kept: List(Byte) = invoke(fresh)
end main
`))
	for _, d := range ds {
		if d.Code == "E_MUTABLE_ESCAPE" {
			t.Fatalf("a callback that does not retain its argument is a read-only borrow, got %v", ds)
		}
	}
}

func checkRetentionSource(t *testing.T, src []byte) (*parse.File, *CheckResult, []diag.Diagnostic) {
	t.Helper()
	file, pdiags := parse.Parse(src, "retention.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	unit := parse.ProgramUnitPackage(file, "", "")
	cr := NewCheckResult()
	scope, rdiags := Resolve(unit, BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	return file, cr, Check(unit, scope, cr)
}
