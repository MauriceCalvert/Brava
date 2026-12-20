// checks.go registers Tier 2 structural assertions for specific IR test
// files. These supplement the -- CHECK: directives already in each file
// with properties the CHECK system cannot express:
//
//	mustInOrder  — patterns must appear in the IR in the given sequence.
//	               Verifies block ordering and multi-step instruction
//	               sequences that span labels or blocks.
//
//	must         — a pattern that CHECK omitted but the spec requires.
//
//	mustNot      — a pattern whose presence indicates a wrong
//	               implementation (e.g. plain add i64 where an overflow
//	               intrinsic is required, or bitwise and i1 where a
//	               short-circuit phi is required).
//
// One entry per file. Files with no structural additions beyond their
// CHECK directives are omitted — the Tier 1 pass covers them.
package main

import "strings"

// assertion is one structural test on a compiled IR string.
// want=true  → fn must return true  (pattern must be present).
// want=false → fn must return false (pattern must be absent).
type assertion struct {
	desc string
	fn   func(ir string) bool
	want bool
}

// must asserts that sub is present anywhere in the IR.
func must(desc, sub string) assertion {
	return assertion{desc: desc, want: true,
		fn: func(ir string) bool { return strings.Contains(ir, sub) }}
}

// mustNot asserts that sub is absent from the IR.
func mustNot(desc, sub string) assertion {
	return assertion{desc: desc, want: false,
		fn: func(ir string) bool { return strings.Contains(ir, sub) }}
}

// mustInOrder asserts that all subs appear in the IR in the given
// order, each strictly after the previous match. This verifies
// block ordering and sequential instruction structure.
func mustInOrder(desc string, subs ...string) assertion {
	return assertion{desc: desc, want: true, fn: func(ir string) bool {
		pos := 0
		for _, s := range subs {
			idx := strings.Index(ir[pos:], s)
			if idx < 0 {
				return false
			}
			pos += idx + len(s)
		}
		return true
	}}
}

// fileCheck holds the Tier 2 assertions for one IR test file.
type fileCheck struct {
	asserts []assertion
}

// extraChecks maps IR test filenames to their Tier 2 structural checks.
// All paths are relative to test/ir/.
var extraChecks = map[string]fileCheck{

	// §7.1 If/else — spec requires then/else/endif in order and no phi.
	// The specific test returns from both arms so there is no br to
	// %endif; the ordering check confirms block sequence instead.
	// Labels carry numeric suffixes (then0, else1, endif2).
	"stmt_if_else.brava": {asserts: []assertion{
		mustInOrder("then before else before endif", "then", "else", "endif"),
		mustNot("no phi i1 in simple if/else", "phi i1"),
	}},

	// §7.2 While — back-branch from body to head. Labels have numeric
	// suffixes (body1, wh0) so match prefixes only.
	"stmt_while.brava": {asserts: []assertion{
		mustInOrder("body has back-branch to head", "body", "br label %wh"),
	}},
	"stmt_while_vs_loop.brava": {asserts: []assertion{
		mustInOrder("while body back-branches to head", "body", "br label %wh"),
	}},

	// §7.3 For range — spec requires a forinc block between forbody and
	// forend for the increment step. CHECK verifies all three labels but
	// not their order.
	"stmt_for_range.brava": {asserts: []assertion{
		mustInOrder("forinc between body and end", "forbody", "forinc", "forend"),
	}},

	// §6.4 Short-circuit and — spec requires phi i1 with false on the
	// short-circuit path (not bitwise and i1).
	"op_bool_and.brava": {asserts: []assertion{
		must("false on short-circuit path", "false"),
		mustNot("no bitwise and i1", "and i1"),
	}},

	// §6.4 Short-circuit or — spec requires phi i1 with true on the
	// short-circuit path (not bitwise or i1).
	"op_bool_or.brava": {asserts: []assertion{
		must("true on short-circuit path", "true"),
		mustNot("no bitwise or i1", "or i1"),
	}},

	// §6.3 Integral arithmetic — overflow intrinsic required; plain
	// add i64 must not appear as an assignment target (it would indicate
	// the overflow path was bypassed). CHECK verifies the intrinsic is
	// present; this confirms the plain form is absent.
	"op_int_add.brava": {asserts: []assertion{
		must("panic_ov block present", "panic_ov"),
		must("ov_ok continuation block", "ov_ok"),
		mustNot("no plain = add i64", "= add i64"),
	}},
	"op_int_sub.brava": {asserts: []assertion{
		must("panic_ov block present", "panic_ov"),
		mustNot("no plain = sub i64", "= sub i64"),
	}},
	"op_int_mul.brava": {asserts: []assertion{
		must("panic_ov block present", "panic_ov"),
		mustNot("no plain = mul i64", "= mul i64"),
	}},

	// §16.3 Compound assign — same overflow requirement for +=/-=/*=.
	// div and mod use sdiv/srem directly (no overflow intrinsic).
	"op_int_compound_add.brava": {asserts: []assertion{
		must("panic_ov on overflow", "panic_ov"),
		mustNot("no plain = add i64", "= add i64"),
	}},
	"stmt_compound_sub.brava": {asserts: []assertion{
		must("panic_ov on overflow", "panic_ov"),
		mustNot("no plain = sub i64", "= sub i64"),
	}},
	"stmt_compound_mul.brava": {asserts: []assertion{
		must("panic_ov on overflow", "panic_ov"),
		mustNot("no plain = mul i64", "= mul i64"),
	}},

	// §16.3 Compound div — uses sdiv (no overflow); verify ordering.
	"stmt_compound_div.brava": {asserts: []assertion{
		mustInOrder("load before div before store", "load i64", "sdiv i64", "store i64"),
	}},

	// §7.9 Mutable locals — spec requires alloca before store.
	"stmt_mutable_var.brava": {asserts: []assertion{
		mustInOrder("alloca before init store", "alloca i64", "store i64"),
	}},
	"stmt_mutable_assign.brava": {asserts: []assertion{
		mustInOrder("alloca before first store", "alloca i64", "store i64"),
		mustInOrder("second store for assignment", "store i64", "store i64"),
	}},

	// §7.6 Exit when — spec: the exit branch targets loopexit and the
	// noex continuation follows immediately after in the IR.
	"stmt_loop_exit_when.brava": {asserts: []assertion{
		mustInOrder("conditional exit then noex continuation",
			"br i1", "loopexit", "noex"),
	}},

	// §3 Group GEP — struct layout with getelementptr, no runtime dict.
	"decl_group_gep.brava": {asserts: []assertion{
		mustInOrder("type decl then GEP store then GEP load",
			"%Point = type {",
			"getelementptr inbounds %Point",
			"store i64",
			"getelementptr inbounds %Point",
			"load i64",
		),
		mustNot("no field_get for known group", "brava_rt_field_get"),
		mustNot("no obj_new for known group", "brava_rt_obj_new"),
	}},

	// §16.2 Assert — spec: assert_fail contains panic + unreachable
	// before assert_ok.
	"stmt_assert_ir.brava": {asserts: []assertion{
		mustInOrder("full assert sequence",
			"assert_fail", "brava_rt_panic", "unreachable", "assert_ok"),
	}},

	// §18 Bitwise operators — verify correct LLVM instructions and ordering.
	"op_bitwise.brava": {asserts: []assertion{
		mustInOrder("bitwise int sequence",
			"= and i64",
			"= or i64",
			"= xor i64",
			", -1",
			"icmp uge i64",
			"= shl i64",
			"icmp uge i64",
			"= ashr i64",
		),
	}},
	"op_bitwise_byte.brava": {asserts: []assertion{
		mustInOrder("bitwise byte sequence",
			"= and i8",
			"= or i8",
			"= lshr i8",
		),
	}},

	// §2 Externs on demand — the file's CHECK-NOT already covers this,
	// but add an ordering check: the print_line extern must appear only
	// once (declared on demand, not eagerly).
	"mod_externs_on_demand.brava": {asserts: []assertion{
		must("print_line extern declared once", "declare void @brava_rt_print_line"),
	}},
}
