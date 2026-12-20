package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// The constructs the run-mode core translation leaves outside the core (docs/rationale/27 §8,
// "Constructs outside the run-mode core") are pinned by shipped fixtures: `--emit-core` on each
// reports E_CORE_UNSUPPORTED with the message of the construct, so a later translation of the
// construct (or a change of its message) is a visible change of this table.
func TestEmitCoreRejectionsPinned(t *testing.T) {
	std, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatal(err)
	}
	tests := filepath.Join("..", "..", "..", "verification", "tests", "core", "17_library")
	pins := []struct{ fixture, want string }{
		// a float passed where the other binary format is expected: the core has no conversion
		// between binary32 and binary64 (#2044); the host float intrinsics are gateway steps (#2032)
		// a `for` over a Query stream (select / order_by chains) has no core iteration form
		{"../10_statements/R-10-LOOP-1/run_for_boxed_elements.brava", "`for` over anything but"},
		// Element-bound flat_map needs a typed mapping argument and a lazy concatenation.
		{"R-17-QUERY-19/pos.brava", "a call of the generic function flat_map whose type arguments are not fixed by its arguments"},
		// concurrency is gateway-side: a channel slot with several answers, a `select`, a
		// `with` of several results
		{"../00_general/R-00-PERF-6/run_select_arm_value_freed.brava", "statement *parse.SelectStmt"},
		// A lazy Iterable contract value has no core representation yet.
		{"../06_contracts/R-06-ITER-1/run_iterable_range_element_overflow.brava", "contract type Iterable"},
		// a BoundedPriorityQueue (capacity bound on enqueue)
		{"R-17-BOUNDED-2/run_inline_priority_queue_order.brava", "BoundedPriorityQueue"},
		// the manifest's system limits are no values of the program
		{"../21_system_manifest/R-21-SCHED-1/pos.brava", "unresolved name SYSTEM_SERVICE_QUANTA_LIMIT"},
		// an enumeration subset type (and the Discrete operations over it)
		{"R-17-DISC-3/pos_subset_val_run.brava", "an enumeration subset type"},
		// a generic call whose type argument only the checker's flow fixes: count(xs.reverse())
		{"../00_general/R-00-PERF-6/run_probe_boxes_freed.brava", "type arguments are not fixed"},
		// Runtime real powers with a real exponent need the versioned kernel.
		{"../00_general/R-00-REALPOW-1/run_runtime_base.brava", "a real power with an exponent of the base's type"},
		// the panic sinks (`register` of a SinkHandle) belong to the panic machinery of the runtime
		{"../15_panic/R-15-REG-13/pos.brava", "a class type with no declaration in the unit"},
		// a yield call fed to another yield function (R-11-YIELD-12)
		{"R-17-COLLMX-Yield-Enum-free/pos.brava", "a yield call fed to another yield function"},
		// Re-raising needs access to the complete event, including suppression.
		{"../15_panic/R-15-TRY-10/pos.brava", "re-raising a caught panic event"},
		// Wall-clock metadata still needs the host effect of a panic.
		{"../15_panic/R-15-INFO-1/run_info_utc_microseconds.brava", "a `when panic(e, info)` handler"},
		// `average`: an integer count divided into a real sum
		// a `mutable` List parameter of Releasable elements
		{"../15_panic/R-15-WITH-12/run_p6_element_release_panics.brava", "a `mutable` List parameter of Releasable elements"},
		{"../12_packages/R-12-CONST-1/run_cte_range_values.brava", "count of an optional range without a statically present range value"},
	}
	for _, p := range pins {
		dir := t.TempDir()
		src := filepath.Join(tests, filepath.FromSlash(p.fixture))
		err := run([]string{"--emit-core", "--stdlib", std, "--out", dir, src})
		if err == nil {
			t.Errorf("%s: want E_CORE_UNSUPPORTED, translated", p.fixture)
			continue
		}
		if !strings.Contains(err.Error(), "E_CORE_UNSUPPORTED") || !strings.Contains(err.Error(), p.want) {
			t.Errorf("%s: want E_CORE_UNSUPPORTED mentioning %q, got %v", p.fixture, p.want, err)
		}
	}
}

func TestEmitCoreConfiguredSinkRejectionPinned(t *testing.T) {
	root, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	src := filepath.Join(root, "verification", "tests", "core", "15_panic", "R-15-REG-2", "run_function_sink_config_options.brava")
	err = run([]string{"--emit-core", "--stdlib", filepath.Join(root, "standard_source"), "--out", t.TempDir(), src})
	if err == nil ||
		strings.Count(err.Error(), "error E_CORE_UNSUPPORTED:") != 4 ||
		strings.Count(err.Error(), "a class type with no declaration in the unit") != 2 ||
		strings.Count(err.Error(), "a call of register") != 2 {
		t.Fatalf("want the two SinkHandle and register rejections, got %v", err)
	}
}
