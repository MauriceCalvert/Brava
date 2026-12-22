package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"bravac/prove"
)

// emitCoreRunFixture translates a corpus fixture to the core and runs it in the Lean interpreter
// (FEATHERWEIGHT_EXE, skipped when unset); the output lines must be the fixture's
// `#@expect-stdout:` lines.
func emitCoreRunFixture(t *testing.T, rel string) string {
	t.Helper()
	return emitCoreRunSource(t, filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel)), rel)
}

func emitCoreRunSource(t *testing.T, path, rel string) string {
	t.Helper()
	return emitCoreRun(t, path, rel, "")
}

func emitCoreRunPanic(t *testing.T, rel, panicName string) string {
	t.Helper()
	t.Helper()
	return emitCoreRun(t, filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel)), rel, panicName)
}

func emitCoreRun(t *testing.T, path, rel, panicName string) string {
	t.Helper()
	exe := os.Getenv("FEATHERWEIGHT_EXE")
	if exe == "" {
		t.Skip("FEATHERWEIGHT_EXE not set") // law: BL-4 opt-in: the Lean interpreter is not part of CI
	}
	std, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatal(err)
	}
	src, err := filepath.Abs(path)
	if err != nil {
		t.Fatal(err)
	}
	text, err := os.ReadFile(src)
	if err != nil {
		t.Fatal(err)
	}
	var want []string
	for _, l := range strings.Split(strings.ReplaceAll(string(text), "\r\n", "\n"), "\n") {
		if rest, ok := strings.CutPrefix(l, "#@expect-stdout:"); ok {
			want = append(want, strings.TrimPrefix(rest, strings.Repeat(" ", min(5, len(rest)-len(strings.TrimLeft(rest, " "))))))
		}
	}
	dir := t.TempDir()
	args := []string{"--emit-core", "--stdlib", std}
	for _, l := range strings.Split(strings.ReplaceAll(string(text), "\r\n", "\n"), "\n") {
		if rest, ok := strings.CutPrefix(l, "#@stdlib-path:"); ok && strings.TrimSpace(rest) != "" {
			args = append(args, "--stdlib-path", filepath.Join(filepath.Dir(src), strings.TrimSpace(rest)))
		}
	}
	if err := run(append(args, "--out", dir, src)); err != nil {
		t.Fatalf("%s: want a translation, got %v", rel, err)
	}
	js := filepath.Join(dir, strings.TrimSuffix(filepath.Base(src), ".brava")+".core.json")
	out, err := exec.Command(exe, "run", js).CombinedOutput()
	if panicName != "" {
		want := "run:   panicked Core.Panic.runtime (Core.Catalogue." + panicName + ")"
		if !strings.Contains(string(out), "check: accepted") || !strings.Contains(string(out), want) {
			t.Fatalf("%s: want %s:\n%s", rel, want, out)
		}
		return string(out)
	}
	if strings.Contains(string(text), "#@expect-panic:") {
		// a fixture that panics by design: the run ends in the defined panic, not a stuck state
		if !strings.Contains(string(out), "check: accepted") || !strings.Contains(string(out), "run:   panicked Core.Panic.runtime") {
			t.Fatalf("%s: want an accepted core that panics at run time:\n%s", rel, out)
		}
		return string(out)
	}
	if err != nil {
		t.Fatalf("%s: lean run: %v\n%s", rel, err, out)
	}
	var got []string
	lines := strings.Split(strings.TrimSuffix(strings.ReplaceAll(string(out), "\r\n", "\n"), "\n"), "\n")
	seenOutput := false
	for _, l := range lines {
		rest, ok := strings.CutPrefix(l, "out: ")
		switch {
		case strings.HasPrefix(l, "output:"):
			seenOutput = true
		case ok:
			got = append(got, rest)
		case seenOutput && len(got) > 0:
			// a line of an output text that holds a line feed (the interpreter prefixes the first)
			got[len(got)-1] += "\n" + l
		}
	}
	if !strings.Contains(string(out), "check: accepted") || !strings.Contains(string(out), "run:   returned") {
		t.Fatalf("%s: the core was not accepted and run to its end:\n%s", rel, out)
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Fatalf("%s: output\n%s\nwant\n%s", rel, strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	return string(out)
}

func TestEmitCoreScalarAttributesRunInLean(t *testing.T) {
	emitCoreRunFixture(t, "02_types/R-02-ATTR-2/pos.brava")
	emitCoreRunFixture(t, "02_types/R-02-CODE-3/pos.brava")
}

func TestEmitCoreStoredEnumerationRangesRunInLean(t *testing.T) {
	emitCoreRunFixture(t, "09_expressions/R-09-RANGE-1/run_range_type.brava")
	emitCoreRunSource(t, filepath.Join("testdata", "stored_enumeration_range.brava"), "stored enumeration range operations")
}

func TestEmitCoreOptionalDigitsPresence(t *testing.T) {
	rel := "08_references/R-08-AT-1/run_optional_scalar_digits.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean optional digits presence:\n%s", out)
	}
}

func TestEmitCoreGlyphRangeIteration(t *testing.T) {
	out := emitCoreRunFixture(t, "09_expressions/R-09-RANGE-2/run_glyph_range_iteration.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proved Clean retained glyph iteration:\n%s", out)
	}
}

func TestEmitCoreGlyphRangeMemberCount(t *testing.T) {
	out := emitCoreRunSource(t, filepath.Join("..", "..", "..", "verification", "tests", "core",
		"09_expressions", "R-09-RANGE-2", "run_glyph_range_member_count.brava"), "glyph range member count")
	if !strings.Contains(out, "proof: proven (T7 applies)") {
		t.Fatalf("want a proven glyph range member count:\n%s", out)
	}
}

func TestEmitCoreStoredWordRangeRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"09_expressions/R-09-RANGE-2/run_word_range_snapshot.brava",
		"09_expressions/R-09-RANGE-2/run_word_range_steps.brava",
	} {
		t.Run(rel, func(t *testing.T) {
			out := emitCoreRunFixture(t, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("%s: want a proved Clean Word64 range run:\n%s", rel, out)
			}
		})
	}
}

func TestEmitCoreSinkResultRunsInLean(t *testing.T) {
	t.Run("construction", func(t *testing.T) {
		out := emitCoreRunFixture(t, "15_panic/R-15-SINK-4/run_sink_result_defaults.brava")
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want a proved Clean SinkResult construction:\n%s", out)
		}
	})
	t.Run("annotations and dispatch", func(t *testing.T) {
		out := emitCoreRunSource(t, filepath.Join("testdata", "sink_result.brava"), "sink result annotations and dispatch")
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proved Clean SinkResult annotations and dispatch:\n%s", out)
		}
	})
}

func TestEmitCorePanicRecordFieldsRunInLean(t *testing.T) {
	out := emitCoreRunSource(t, filepath.Join("testdata", "panic_record_fields.brava"), "bounded panic record fields")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a proven and Clean record projection:\n%s", out)
	}
}

func TestEmitCorePanicOriginFromActualEvent(t *testing.T) {
	for _, rel := range []string{
		"15_panic/R-15-INFO-1/run_info_site.brava",
		"15_panic/R-15-INFO-3/pos_site_read_is_pure.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	t.Run("panic while building the payload", func(t *testing.T) {
		emitCoreRunSource(t, filepath.Join("testdata", "run_panic_origin_before_raise.brava"), "panic before enclosing raise")
	})
	t.Run("catalogue message slot", func(t *testing.T) {
		emitCoreRunSource(t, filepath.Join("testdata", "run_panic_catalogue_info.brava"), "catalogue panic metadata")
	})
}

func TestEmitCorePendingOwnerReleaseRunInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "15_panic/R-15-RET-OWN-1/run_return_cancelled_by_release_panic.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a proved Clean owner release:\n%s", out)
	}
}

func TestEmitCoreFallibleOwnersRunInLean(t *testing.T) {
	for _, rel := range []string{
		"15_panic/R-15-WITH-33/run_result.brava",
		"15_panic/R-15-WITH-30/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) {
			out := emitCoreRunFixture(t, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") {
				t.Fatalf("%s: want a proved fallible owner run:\n%s", rel, out)
			}
		})
	}
}

func TestEmitCoreFallibleOwnerPanicPathsRunInLean(t *testing.T) {
	out := emitCoreRunSource(t, filepath.Join("testdata", "run_fallible_with_panic_paths.brava"), "panic paths of a fallible with")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proved Clean fallible owner cleanup:\n%s", out)
	}
}

// `==` of two integer ranges that differ (Hash.padded_byte compares a `Place` with a `Position`) is
// accepted by the core checker and runs in the Lean interpreter to the language's values.
func TestEmitCoreEqualityOfDifferentRangesRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-HASH-2/pos.brava",
		"17_library/R-17-HASH-4/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// A call of a contract's function in a generic instance is the call of the implementation the
// instance's class has (R-06-COMPOSE-1): `describe(v: T: Vehicle)` calls `Vehicles.name(v)` and the
// instance for a Car calls the Car's `name`. The fixtures run in the Lean interpreter to the
// compiled outputs, the imported one with its package named by `#@stdlib-path`.
func TestEmitCoreContractCallInInstanceRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"06_contracts/R-06-COMPOSE-1/pos_composed_class_run/pos_composed_class_run.brava",
		"06_contracts/R-06-COMPOSE-1/pos_imported_composed_run/pos_imported_composed_run.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreTypedCatchRunsInLean(t *testing.T) {
	t.Run("field read after nested catch", func(t *testing.T) {
		emitCoreRunFixture(t, "15_panic/R-15-TRY-9/pos_handler_nested.brava")
	})
	t.Run("proven field equality", func(t *testing.T) {
		out := emitCoreRunSource(t, filepath.Join("testdata", "nested_panic_case.brava"), "nested panic case")
		if !strings.Contains(out, "proof: proven (T7 applies)") {
			t.Fatalf("want a proven typed catch:\n%s", out)
		}
	})
}

func TestEmitCoreSinkOptionsValues(t *testing.T) {
	rel := "15_panic/R-15-REG-2/run_sink_options_values.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean sink options:\n%s", out)
	}
}

func TestEmitCoreProcedureValuesRunInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "11_functions/R-11-FNTYPE-1/run_procedure_value.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean procedure value delivery:\n%s", out)
	}
}

func TestEmitCoreCheckedListPrefix(t *testing.T) {
	rel := "09_expressions/R-09-QUERY-3/run_query_prefix.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean List prefix:\n%s", out)
	}
}

func TestEmitCoreStartsWithProvesInLean(t *testing.T) {
	out := emitCoreRunSource(t, filepath.Join("testdata", "starts_with_prefix_bounds.brava"), "List prefix boundaries")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a proven and Clean prefix check:\n%s", out)
	}
}

func TestEmitCoreStructuralClassKeyRunsInLean(t *testing.T) {
	emitCoreRunFixture(t, "07_classes/R-07-COLL-KEY-1/pos_class_group_keys.brava")
	for _, name := range []string{"run_class_full_field_order", "run_class_permuted_fields", "run_widened_key_fields"} {
		t.Run(name, func(t *testing.T) {
			out := emitCoreRunFixture(t, "07_classes/R-07-COLL-KEY-1/"+name+".brava")
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want a proven and Clean class key run:\n%s", out)
			}
		})
	}
	emitCoreRunSource(t, filepath.Join("testdata", "structural_class_keys.brava"), "class key order and duplicate Map keys")
}

func TestEmitCoreCaughtPayloadPresenceRunsInLean(t *testing.T) {
	t.Run("direct group payload", func(t *testing.T) {
		emitCoreRunFixture(t, "15_panic/R-15-CAT-3/pos.brava")
	})
	t.Run("narrow scalar payload bits", func(t *testing.T) {
		out := emitCoreRunSource(t, filepath.Join("testdata", "caught_payload_presence.brava"), "caught payload bits")
		if !strings.Contains(out, "proof: proven (T7 applies)") {
			t.Fatalf("want a proven payload test:\n%s", out)
		}
	})
}

func TestEmitCoreCaughtPanicSourceRunsInLean(t *testing.T) {
	out := emitCoreRunSource(t, filepath.Join("testdata", "nested_panic_source.brava"), "original scalar panic site")
	if !strings.Contains(out, "proof: proven (T7 applies)") {
		t.Fatalf("want a proven original panic site:\n%s", out)
	}
}

func TestEmitCoreCatchWithoutPayloadReadsRunsInLean(t *testing.T) {
	t.Run("unused PanicInfo", func(t *testing.T) {
		emitCoreRunFixture(t, "14_program/R-14-NOALLOC-7/pos_payload_derived/pos_payload_derived.brava")
	})
	t.Run("observed PanicInfo presence", func(t *testing.T) {
		emitCoreRunFixture(t, "15_panic/R-15-INFO-1/pos.brava")
	})
}

// Tagged variants and generic Result values must retain the checked payload in run mode.
func TestEmitCoreVariantsAndResultRunInLean(t *testing.T) {
	for _, rel := range []string{
		"05_union_types/R-05-NARROW-3/pos_run_same_variant_assign.brava",
		"08_references/R-08-RESULT-2/pos.brava",
		"17_library/R-17-UTF8-3/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// The exact integer functions of the Bits package (R-17-BITS-1..3) are generated core functions
// over the arithmetic primitives, run by the Lean interpreter to the values the language defines:
// the wide product's halves, the carry and borrow of the word sums, the leading zeros, the
// masked shifts.
func TestEmitCoreBitsHelpersRunInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-BITS-3/pos.brava",
		"17_library/R-17-BITS-3/run_builtin_edges.brava",
		"17_library/R-17-BITS-1/run_shift_left_masked.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreUnsignedBitsWordResultsProven(t *testing.T) {
	rel := "17_library/R-17-BITS-4/run_unsigned_word_results.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean unsigned Bits results:\n%s", out)
	}
}

func TestEmitCoreCrc32Proven(t *testing.T) {
	rel := "17_library/R-17-INFLATE-11/run_crc_32_width.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a proven and Clean CRC-32 run:\n%s", out)
	}
}

func TestEmitCoreAdler32Proven(t *testing.T) {
	rel := "17_library/R-17-INFLATE-11/run_adler_32_bounds.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a proven and Clean Adler-32 run:\n%s", out)
	}
}

func TestEmitCoreSignedBitsWidthsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"09_expressions/R-09-BITS-2/signed_bitnot.brava",
		"09_expressions/R-09-BITS-2/signed_shift_right.brava",
		"09_expressions/R-09-BITXOR-MX-Integer-CTOR/pos.brava",
		"09_expressions/R-09-BITXOR-MX-Integer-LIT/pos.brava",
		"09_expressions/R-09-SHIFT-MX-Integer-CTOR/pos.brava",
		"09_expressions/R-09-SHIFT-MX-Integer-LIT/pos.brava",
		"09_expressions/R-09-SHIFTSGN-MX-Integer-CTOR/pos.brava",
		"09_expressions/R-09-SHIFTSGN-MX-Integer-LIT/pos.brava",
		"09_expressions/R-09-BITS-3/run_signed_shift_width.brava",
		"17_library/R-17-BITS-5/run_lost_bit_signed_negative.brava",
		"17_library/R-17-BITS-5/run_signed_widened_result.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreHardwareWordsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-HW-3/run_modular_operators.brava",
		"17_library/R-17-HW-3/run_uint64_conversion.brava",
		"17_library/R-17-HW-3/run_uint64_conversion_negative.brava",
		"17_library/R-17-HW-4/pos.brava",
		"17_library/R-17-HW-5/pos_count_modulo_width.brava",
		"17_library/R-17-HW-6/pos.brava",
		"17_library/R-17-HW-7/pos.brava",
		"17_library/R-17-HW-8/pos.brava",
		"17_library/R-17-HW-10/pos.brava",
		"17_library/R-17-HW-11/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// Run-mode translations found by running every translated unit in Lean (finding #1960): enum
// ordering through typed helpers, a glyph literal as a member and as a `List` of members, a
// stream's exact intermediate committed element by element to a `List(Tiny)`, `xs.at(positions)`,
// `count` of a collection of handles, a `case` over a range that returns in every arm, `insert`
// at count + 1, a constructor bound to an instance (`Box(Small) = Box(1)`), `Boolean(n)`, a bare `return`
// guarding the rest of a procedure, `when "A"` of a glyph enumeration, and `==` derived from `order_key`.
func TestEmitCoreLeanCheckFindingsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"02_types/R-02-BYTE-2/run_compare_high_bytes.brava",
		"02_types/R-02-ENUM-5/pos.brava",
		"02_types/R-02-GLYPH-1/pos.brava",
		"02_types/R-02-GLYPH-4/pos_arg_list_param.brava",
		"02_types/R-02-SUBTYPE_ASSIGN-4/run_select_intermediate_argument_overflow.brava",
		"09_expressions/R-09-IDX-1/pos.brava",
		"15_panic/R-15-COLLREL-MX-Integer-LIT/pos.brava",
		"17_library/R-17-CLOCKPURE-MX-Integer-LIT/pos.brava",
		"17_library/R-17-LIST-3/persist_run.brava",
		"03_strings/R-03-MULTI-8/pos.brava",
		"14_program/R-14-MAIN-2/run_early_return.brava",
		"02_types/R-02-FIX-BOOLCONV/overflow.brava",
		"02_types/R-02-COV-CNV-BYTE-BOOL/pos.brava",
		"02_types/R-02-SCALMX-Base-fmt/pos.brava",
		"06_contracts/R-06-HASH-7/pos.brava",
		"17_library/R-17-COLLMX-BoundedSet-Count-method/pos.brava",
		"17_library/R-17-COLLMX-IterClass-Delta-method/pos.brava",
		"09_expressions/R-09-DEMORGAN-MX-Byte-LIT/pos.brava",
		"00_general/R-00-VERIFY-6/run_instance_bounds.brava",
		"17_library/R-17-UTF8-3/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// Run-mode translations of finding #1950 / #1953 remainders: a subscript store through a chain
// (`value_g[1][1] = 42`, `ms[1][k] = 4`), the key-range `slice` of a Set, `for i in xs'range step -1`,
// `contains` over a List of optionals, `index_of` of a String (a List of CodePoint), `take(mutable m, k)` of a plain Map
// and `merge(a, b, resolve = f)` (R-17-MAP-10, R-17-MAP-4).
func TestEmitCoreStoreSliceRangeRunInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-COLL-2/run_subscript_store_nested.brava",
		"09_expressions/R-09-IDX-12/pos_group_set_key.brava",
		"10_statements/R-10-LOOP-5/pos_reverse_range.brava",
		"08_references/R-08-NONE-3/run_list_optional_scalar_equality.brava",
		"17_library/R-17-COLLMX-String-CodePoint-free/pos.brava",
		"17_library/R-17-MAP-10/pos.brava",
		"12_packages/R-12-PROVIDED-1/pos_run.brava",
		"07_classes/R-07-BACKING-4/pos.brava",
		"07_classes/R-07-COLL-4/pos.brava",
		"00_general/R-00-MUTABLE-17/run_mutable_binding_value.brava",
		"10_statements/R-10-LOOP-1/run_for_over_collection_call.brava",
		"17_library/R-17-LIST-1/run_store_value_type.brava",
		"17_library/R-17-SET-6/run_set_of_nested_lists_slice.brava",
		"06_contracts/R-06-HASH-4/pos_prove_order_key.brava",
		"17_library/R-17-ASCII-3/run_parse.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// Integer-to-real `'try` (finding #1950 remainder: R-02-SCALMX-Short-conv, -Int128-conv, -Word16-conv):
// `Units'try(a)` of an integer `a` is NONE outside the integers the type holds and the conversion
// `Units(a)` inside; the Boolean, code-point, float and decimal forms (`Word8'try(flag)`,
// `Control'try(c)`) compare with the type's range the same way.
func TestEmitCoreTryConversionsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"02_types/R-02-SCALMX-Short-conv/pos.brava",
		"02_types/R-02-SCALMX-Int128-conv/pos.brava",
		"02_types/R-02-SCALMX-Word16-conv/pos.brava",
		"02_types/R-02-SCALMX-Boolean-conv/pos.brava",
		"02_types/R-02-SUBSET-4/run_code_bounds.brava",
		"03_strings/R-03-OPS_GLYPH-1/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// Run-mode forms of finding #1951 / #1954 remainders: a `when Day.Monday` of an enumeration, the names
// `NONE` / `TRUE` / `FALSE` in a group field default, the library's own `class List(T)` parameters of
// String operations (a call the checker resolved at the built-in collection), and a class template
// construction `C(from old, ...)` with its imported package.
func TestEmitCoreEnumWhenDefaultsTemplateRunInLean(t *testing.T) {
	for _, rel := range []string{
		"02_types/R-02-SCALMX-Day-fmt/pos.brava",
		"02_types/R-02-SCALMX-Suit-fmt/pos.brava",
		"04_groups/R-04-OPT_NONE-1/pos.brava",
		// pad_left, pad_right and repeat raise AllocationFailure past Collections.MAX_PRODUCED_COUNT
		// (R-03-OPS_BOUND-1): the core's `raise` of the resource group (#2068, #2038)
		"03_strings/R-03-STROPS-MX-StrEmpty-LIT/pos.brava",
		"03_strings/R-03-PADWIDTH-MX-StrEmpty-LIT/pos.brava",
		"03_strings/R-03-OPS_PREDICATE-1/pos.brava",
		"07_classes/R-07-STRUCT-8/pos_user_class_builtin_names.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreNarrowedAggregateFormattersRunInLean(t *testing.T) {
	emitCoreRunFixture(t, "08_references/R-08-CHECK-2/pos_run_narrowed_read_aggregates.brava")
}

func TestProofChecksPseudorandomSeedLength(t *testing.T) {
	rel := "17_library/R-17-RANDOM-2/pos.brava"
	root := filepath.Join("..", "..", "..")
	fixture := filepath.Join(root, "verification", "tests", "core", filepath.FromSlash(rel))
	source, err := os.ReadFile(fixture)
	if err != nil {
		t.Fatal(err)
	}
	short := strings.Replace(string(source), ", Byte(0x36))", ")", 1)
	if short == string(source) {
		t.Fatal("the fixed seed must have one byte to remove")
	}
	shortPath := filepath.Join(t.TempDir(), "short_seed.brava")
	writeFile(t, shortPath, short)
	err = run([]string{"--check-only", "--prove=true", "--stdlib", filepath.Join(root, "standard_source"), shortPath})
	if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") ||
		!strings.Contains(err.Error(), "require (count(seed) == 32) of generator at this call") {
		t.Fatalf("%v, want the 31-byte seed to fail the generator require", err)
	}
	t.Run("known answer", func(t *testing.T) {
		emitCoreRunFixture(t, rel)
	})
}

func TestEmitCoreCollectionFieldsFormatInLean(t *testing.T) {
	emitCoreRunFixture(t, "17_library/R-17-FORMAT-5/run_collection_fields.brava")
}

func TestEmitCoreSingleElementListJoinRunsInLean(t *testing.T) {
	rel := "17_library/R-17-LIST-11/run_single_element_join.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean List joins:\n%s", out)
	}
}

func TestEmitCoreListFillRunsInLean(t *testing.T) {
	emitCoreRunFixture(t, "07_classes/R-07-FILL-1/pos.brava")
}

func TestEmitCoreFirstOrCapturedPredicateRunsInLean(t *testing.T) {
	emitCoreRunSource(t, filepath.Join("testdata", "run_first_or_captured_predicate.brava"), "first_or with a captured predicate")
}

// The typed surface of the Parse package in the run mode (#2031): every `Parser(T)` is the one
// layout `Parser(Match)`, `ParsedValue` is the one recursive-group union of the program's value
// shapes (a Boolean, a List of values, a Match and one member per other T), and `find`, `find_after`,
// `find_all`, `map`, `replace_all`, `parse`, `build`, `member_of`, `boundary_of`, `.capture` and the
// Parser `&` are generated calls of Parse's own `typed_*` bodies. Each fixture runs in the Lean
// interpreter: a Match, a numeric T, a String T, a List(T), a Result(T, ParseError), a glyph set.
func TestEmitCoreParseTypedSurfaceRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-PARSE-1/pos.brava",
		"17_library/R-17-PARSE-7/pos.brava",
		"17_library/R-17-PARSE-13/pos.brava",
		"17_library/R-17-PARSE-14/run_typed_skip.brava",
		"17_library/R-17-PARSE-15/run_typed_either.brava",
		"17_library/R-17-PARSE-19/pos.brava",
		"17_library/R-17-PARSE-19/run_map_adapter_freed.brava",
		"17_library/R-17-PARSE-21/pos.brava",
		"17_library/R-17-PARSE-23/run_typed_sequence.brava",
		"17_library/R-17-PARSE-24/pos.brava",
		"17_library/R-17-PARSE-24/run_build_result_case.brava",
		"17_library/R-17-PARSEOP-8/run_typed_parse.brava",
		"17_library/R-17-PARSESEM-1/run_tie_first_alternative_wins.brava",
		"17_library/R-17-PARSE-17/pos_anchors.brava",
		"17_library/R-17-PARSEOP-7/pos_split.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// Narrowing through `elsif`, `and` and `or` chains, and a recursive type group entered from either
// member (a class and a union that hold each other, one `named` group term, #2034/#2035).
func TestEmitCoreNarrowingChainsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-JSON-2/pos.brava",
		"17_library/R-17-XML-2/pos.brava",
		"20_structured_text/R-20-XML_PROLOG-1/pos.brava",
		"20_structured_text/R-20-RESULT-2/pos.brava",
		"20_structured_text/R-20-HTML_QUERY-1/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// The core's `raise` of a catalogue group (#2038, #2045): a Map literal with computed or repeated
// keys raises DuplicateKey, `m.at(keys)` reads each key, and a field-path guard (`o.customer?`)
// narrows the field in its branch (R-08-CHECK-6).
func TestEmitCoreRaiseMapLiteralPathGuardsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"07_classes/R-07-LIT-13/run_map_duplicate_wide_key.brava",
		"07_classes/R-07-LIT-13/run_discard_computed_map.brava",
		"07_classes/R-07-COV-CNV-MAPKEY-EXPRSTR/pos.brava",
		"09_expressions/R-09-IDX-9/run_map_at_content_keys.brava",
		"17_library/R-17-COLLEQ-MX-Nest-LIT/pos.brava",
		"17_library/R-17-MAPOPS-MX-Nest-LIT/pos.brava",
		"04_groups/R-04-OPT_NONE-1/pos_supplied.brava",
		"08_references/R-08-CHECK-3/run_narrowed_field_bind.brava",
		"08_references/R-08-CHECK-6/pos_path_guards_run.brava",
		"08_references/R-08-FIX-RECREF/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// A float of the other binary format (#2044): `fconv` widens exactly and narrows with one rounding
// (R-02-FLOAT-1); a Real64 library function called on a binary32 value is the instance at it, its
// result rounded back; `T'try` of a float of the other format compares in the argument's format.
func TestEmitCoreFloatFormatConversionRunInLean(t *testing.T) {
	for _, rel := range []string{
		"02_types/R-02-FLOAT-1/pos_single.brava",
		"02_types/R-02-FLOAT-1/pos_seven_digits_binary64.brava",
		"02_types/R-02-FLOAT-1/run_round_nearest_even.brava",
		"02_types/R-02-SCALMX-Flt32-conv/pos.brava",
		"02_types/R-02-FLOAT-4/pos.brava",
		"17_library/R-17-MATH-1/prop_sqrt.brava",
		"17_library/R-17-MATH-2/pos.brava",
		"17_library/R-17-MATH-4/run_tan_branch.brava",
		"17_library/R-17-MATH-6/prop_clamp_minmax.brava",
		"17_library/R-17-MATH-15/run_contract_values.brava",
		"12_packages/R-12-SUGGEST-3/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestRoundNearestEvenRejectsRoundedOverflow(t *testing.T) {
	rel := "02_types/R-02-FLOAT-1/run_round_nearest_even_overflow.brava"
	root := filepath.Join("..", "..", "..")
	source := filepath.Join(root, "verification", "tests", "core", filepath.FromSlash(rel))
	err := run([]string{"--check-only", "--prove=true", "--stdlib", filepath.Join(root, "standard_source"), source})
	if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") ||
		!strings.Contains(err.Error(), "RangeOverflow at conversion to Narrow") {
		t.Fatalf("%v, want E_UNPROVEN for the rounded range overflow", err)
	}
	t.Run("core", func(t *testing.T) {
		emitCoreRunPanic(t, rel, "rangeOverflow")
	})
}

// emitCoreHostFixture checks the generated Core and returns the report from
// Lean's guarded default oracle. The report may differ from a native host run.
func emitCoreHostFixture(t *testing.T, rel string) string {
	t.Helper()
	exe := os.Getenv("FEATHERWEIGHT_EXE")
	if exe == "" {
		t.Skip("FEATHERWEIGHT_EXE not set") // law: BL-4 opt-in: the Lean interpreter is not part of CI
	}
	std, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatal(err)
	}
	src, err := filepath.Abs(filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel)))
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	if err := run([]string{"--emit-core", "--stdlib", std, "--out", dir, src}); err != nil {
		t.Fatalf("%s: want a translation, got %v", rel, err)
	}
	js := filepath.Join(dir, strings.TrimSuffix(filepath.Base(src), ".brava")+".core.json")
	out, _ := exec.Command(exe, "run", js).CombinedOutput()
	if !strings.Contains(string(out), "check: accepted") {
		t.Fatalf("%s: the core was not accepted:\n%s", rel, out)
	}
	if !strings.Contains(string(out), "run:   returned") && !strings.Contains(string(out), "run:   foreignFault") && !strings.Contains(string(out), "run:   panicked") {
		t.Fatalf("%s: the run did not end in a defined outcome:\n%s", rel, out)
	}
	return string(out)
}

func TestEmitCoreCheckedForeignProcessContracts(t *testing.T) {
	cases := []struct {
		rel     string
		outcome string
	}{
		{"16_gateways/R-16-EXT-1/run_foreign_import.brava", "returned none"},
		{"16_gateways/R-16-EXT-2/run_ensure_holds.brava", "foreignFault"},
		{"16_gateways/R-16-EXT-2/run_ensure_violated.brava", "returned none"},
	}
	for _, tc := range cases {
		t.Run(tc.rel, func(t *testing.T) {
			out := strings.ReplaceAll(emitCoreHostFixture(t, tc.rel), "\r\n", "\n")
			if !strings.Contains(out, "proof: proven (T7 applies)") ||
				!strings.Contains(out, "clean: yes (T5 applies)") ||
				!strings.Contains(out, "run:   "+tc.outcome+"\n") || strings.Contains(out, "\nout:") {
				t.Fatalf("want proved Clean Core with default process result %q and no output:\n%s", tc.outcome, out)
			}
		})
	}
}

func TestEmitCoreDeterministicExportRunsInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "16_gateways/R-16-CEXP-1/run_export.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a proved Clean call to the exported body:\n%s", out)
	}
}

func TestEmitCoreTaskCancellationReleaseIsClean(t *testing.T) {
	exe := os.Getenv("FEATHERWEIGHT_EXE")
	if exe == "" {
		t.Skip("FEATHERWEIGHT_EXE not set") // law: BL-4 opt-in: the Lean interpreter is not part of CI
	}
	dir := t.TempDir()
	root := filepath.Join("..", "..", "..")
	source := filepath.Join(root, "verification", "tests", "core", "13_concurrency", "R-13-KILL-4", "run_kill_blocked.brava")
	if err := run([]string{"--emit-core", "--stdlib", filepath.Join(root, "standard_source"), "--out", dir, source}); err != nil {
		t.Fatal(err)
	}
	out, _ := exec.Command(exe, "run", filepath.Join(dir, "run_kill_blocked.core.json")).CombinedOutput()
	if !strings.Contains(string(out), "check: accepted") ||
		!strings.Contains(string(out), "proof: proven (T7 applies)") ||
		!strings.Contains(string(out), "clean: yes (T5 applies)") {
		t.Fatalf("task cancellation should translate to checked, proved, Clean Core:\n%s", out)
	}
}

func TestEmitCoreImportedResourceFactoryRunInLean(t *testing.T) {
	fixture := filepath.Join("testdata", "ownership")
	source := filepath.Join(fixture, "main.brava")
	t.Run("Go run proof", func(t *testing.T) {
		out := t.TempDir()
		std := filepath.Join("..", "..", "..", "standard_source")
		if err := run([]string{"--emit-core", "--stdlib", std, "--stdlib-path", filepath.Join(fixture, "packages"), "--out", out, source}); err != nil {
			t.Fatal(err)
		}
		data, err := os.ReadFile(filepath.Join(out, "main.core.json"))
		if err != nil {
			t.Fatal(err)
		}
		prog, err := prove.DecodeJSON(data)
		if err != nil {
			t.Fatal(err)
		}
		if failures := prove.ProveProgram(prog); len(failures) != 0 {
			t.Fatalf("imported resource factory proof: %v", failures[0])
		}
	})
	t.Run("Lean release order", func(t *testing.T) {
		out := emitCoreRunSource(t, source, "imported resource factory")
		if !strings.Contains(out, "clean: yes") {
			t.Fatalf("imported resource owners should satisfy the Clean predicate:\n%s", out)
		}
	})
}

// Generic slots, slots with several results, and the task steps (#2039, #2034): `channel()`,
// `send`, `receive` are one gateway step per instance, `with a, b = channel()` and the destructuring
// of a slot's results bind the ends, and `Task.start` / `Task.detach` / `Task.join` are steps over
// the scope and the non-resource arguments.
func TestEmitCoreGenericSlotsTasksCheckedInLean(t *testing.T) {
	for _, rel := range []string{
		"00_general/R-00-PERF-6/run_refused_message_freed.brava",
		"13_concurrency/R-13-DET-1/pos_task_channel_without_concurrent.brava",
		"13_concurrency/R-13-DET-2/run_deadlock_permuted_schedules.brava",
		"13_concurrency/R-13-CLIFE-1/run_class_object_drops.brava",
		"13_concurrency/R-13-DET-3/run_end_released_when_task_panics.brava",
		"13_concurrency/R-13-SEND-8/run_wrapper_class.brava",
		"15_panic/R-15-CAT-7/run_access_violation_task.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreHostFixture(t, rel) })
	}
}

// Range values (#2036): a `Range(T)` value is the core record of its bounds.
func TestEmitCoreRangeValuesRunInLean(t *testing.T) {
	for _, rel := range []string{
		"00_general/R-00-PERF-6/run_range_list_freed.brava",
		"02_types/R-02-SCALMX-RangeSmall-pass/pos.brava",
		"02_types/R-02-SCALMX-RangeSmall-fmt/pos.brava",
		"02_types/R-02-SCALMX-RangeWord-pass/pos.brava",
		"09_expressions/R-09-RANGE-1/pos.brava",
		"09_expressions/R-09-RANGE-2/run_collect_too_long.brava",
		"17_library/R-17-COLLMX-Range-Count-free/pos.brava",
		"09_expressions/R-09-RANGE-2/run_value_forms.brava",
		"12_packages/R-12-RANGEEQ-MX-Range-CONST/pos.brava",
		"12_packages/R-12-CONST-1/run_cte_optional_range_count.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreGlyphRangeCollectionProvesInLean(t *testing.T) {
	for _, name := range []string{"run_glyph_range_collect", "run_glyph_range_collect_set"} {
		t.Run(name, func(t *testing.T) {
			rel := "09_expressions/R-09-RANGE-2/" + name + ".brava"
			out := emitCoreRunFixture(t, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want a proven and Clean glyph range collection:\n%s", out)
			}
		})
	}
}

func TestEmitCoreStoredListExpressionRange(t *testing.T) {
	rel := "09_expressions/R-09-RANGE-1/run_bind_list_expression_range.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean stored List ranges:\n%s", out)
	}
	emitCoreRunPanic(t, "09_expressions/R-09-RANGE-1/run_bind_list_expression_range_overflow.brava", "rangeOverflow")
}

func TestEmitCoreFixedLayoutEncodeRunsInLean(t *testing.T) {
	for _, fixture := range []struct{ name, rel string }{
		{"checked fixed fields", "16_gateways/R-16-LAYOUT-7/run_encode_fixed_range_bool.brava"},
		{"inline constructor", "16_gateways/R-16-LAYOUT-11/run_encode_inline_ctor.brava"},
		{"checked total result", "17_library/R-17-LAYOUT-2/run_encode_checked_total.brava"},
	} {
		t.Run(fixture.name, func(t *testing.T) {
			path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(fixture.rel))
			out := emitCoreRunSource(t, path, fixture.rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want a proven and Clean fixed Layout encoding:\n%s", out)
			}
		})
	}
}

func TestEmitCoreFixedLayoutDecodeRunsInLean(t *testing.T) {
	t.Run("checked fixed fields and errors", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-9/run_fixed_scalar_decode.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want a proven and Clean fixed Layout decoding:\n%s", out)
		}
	})
	t.Run("default layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-7/run_default_range_bool.brava")
	})
	t.Run("cross-package layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-11/run_cross_package.brava")
	})
	t.Run("enum wire code failures", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-9/run_failures.brava")
	})
	t.Run("default enum layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-7/run_default_enum.brava")
	})
	t.Run("sparse enum codes", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-7/run_sparse_code_enum.brava")
	})
	t.Run("checked explicit enum codes", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-9/run_fixed_enum_codes.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean fixed Layout enum codes:\n%s", out)
		}
	})
}

func TestEmitCoreWideFixedLayoutRunsInLean(t *testing.T) {
	t.Run("original wide fields", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_wide_fields.brava")
	})
	t.Run("proven wide field and truncated reads", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-9/run_wide_truncation_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean wide Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreFixedDeltaLayoutRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"16_gateways/R-16-LAYOUT-7/run_default_delta.brava",
		"16_gateways/R-16-LAYOUT-7/run_default_delta_offset.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	t.Run("proven default delta field", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-7/run_default_delta_checked.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean default delta Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreCountedLayoutRunsInLean(t *testing.T) {
	t.Run("original mixed fields", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-11/run_decode_bits.brava")
	})
	t.Run("proven counted list and suffix", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-9/run_counted_list_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean counted Layout results:\n%s", out)
		}
	})
}

func TestEmitCorePartialLayoutEncodeRunsInLean(t *testing.T) {
	t.Run("original partial layouts", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-6/run_encode_result.brava")
	})
	for _, fixture := range []struct{ name, rel string }{
		{"proven partial bytes and errors", "16_gateways/R-16-LAYOUT-6/run_encode_result_checked.brava"},
		{"checked counted result", "17_library/R-17-LAYOUT-2/run_encode_checked_counted.brava"},
	} {
		t.Run(fixture.name, func(t *testing.T) {
			path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(fixture.rel))
			out := emitCoreRunSource(t, path, fixture.rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want proven and Clean partial Layout results:\n%s", out)
			}
		})
	}
}

func TestEmitCoreSizedLayoutEncodeRunsInLean(t *testing.T) {
	t.Run("original partial extents", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-6/run_partial_extents.brava")
	})
	t.Run("proven byte-size fields and errors", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-6/run_byte_size_header.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean sized Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreWireLayoutPeekRunsInLean(t *testing.T) {
	t.Run("original wire constants", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_wire_constant_order.brava")
	})
	t.Run("proven peek offsets", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-9/run_wire_peek_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean Layout peeks:\n%s", out)
		}
	})
}

func TestEmitCoreLSBLayoutRunsInLean(t *testing.T) {
	rel := "16_gateways/R-16-LAYOUT-3/run_lsb_fixed_flags.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean LSB-first Layout results:\n%s", out)
	}
}

func TestEmitCoreTaggedLayoutRunsInLean(t *testing.T) {
	t.Run("original bit and union layouts", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_bit_order.brava")
	})
	t.Run("proven tag and variant offsets", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-9/run_fixed_union_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean tagged Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreInlineTaggedLayoutRunsInLean(t *testing.T) {
	rel := "16_gateways/R-16-LAYOUT-3/run_inline_union_tag.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean inline tagged Layout results:\n%s", out)
	}
}

func TestEmitCoreGenericLayoutRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"16_gateways/R-16-LAYOUT-11/run_generic_layout.brava",
		"16_gateways/R-16-LAYOUT-11/run_generic_layout_offsets.brava",
	} {
		t.Run(rel, func(t *testing.T) {
			path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
			out := emitCoreRunSource(t, path, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want proven and Clean generic Layout results:\n%s", out)
			}
		})
	}
}

func TestEmitCoreTerminalVarintLayoutRunsInLean(t *testing.T) {
	rel := "16_gateways/R-16-LAYOUT-3/run_terminal_varint.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean terminal varint Layout results:\n%s", out)
	}
}

func TestEmitCoreOpenListLayoutRunsInLean(t *testing.T) {
	t.Run("original extents", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_extents.brava")
	})
	t.Run("proven bounds and offsets", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-13/run_open_octet_extents.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean octet extent Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreOptionalLayoutRunsInLean(t *testing.T) {
	t.Run("complete derived layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_derived.brava")
	})
	t.Run("proven optional offsets and alignment", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-3/run_optional_field_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean optional Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreCodePointLayoutRunsInLean(t *testing.T) {
	t.Run("original class and CodePoint layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_codepoint_class.brava")
	})
	t.Run("proven Unicode bounds and holes", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-3/run_codepoint_layout_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean CodePoint Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreBoundedTextLayoutRunsInLean(t *testing.T) {
	t.Run("original bounded string layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-7/run_bounded_string.brava")
	})
	t.Run("proven bounded UTF-8 and wire positions", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-7/run_bounded_text_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean bounded UTF-8 Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreIeeeLayoutRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"16_gateways/R-16-LAYOUT-7/run_default_ieee.brava",
		"16_gateways/R-16-LAYOUT-3/run_ieee.brava",
		"16_gateways/R-16-LAYOUT-7/run_ieee_wire_boundaries.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	t.Run("proven binary64 wire boundaries", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-7/run_ieee_double_proven.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean IEEE Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreSizedUnionLayoutRunsInLean(t *testing.T) {
	t.Run("original bit-sized variants", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_union_size_bits.brava")
	})
	t.Run("proven bit-sized variant and trailer offsets", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-3/run_bit_sized_variant_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean bit-sized variant results:\n%s", out)
		}
	})
	t.Run("original sized union and trailer", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-3/run_union_size.brava")
	})
	t.Run("proven variant extent precedence", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-3/run_sized_variant_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean sized-variant Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreDefaultVarintListLayoutRunsInLean(t *testing.T) {
	t.Run("default String byte count", func(t *testing.T) {
		emitCoreRunFixture(t, "17_library/R-17-LAYOUT-2/run_default_string.brava")
	})
	t.Run("default String decoding and failure order", func(t *testing.T) {
		out := emitCoreRunFixture(t, "17_library/R-17-LAYOUT-2/run_default_string_decode.brava")
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean String Layout results:\n%s", out)
		}
	})
	t.Run("proven byte count and payload positions", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-7/run_default_octet_varint_bounds.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean byte varint Layout results:\n%s", out)
		}
	})
	t.Run("original octet varint layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-7/run_default_varint_octets.brava")
	})
	t.Run("original varint count layout", func(t *testing.T) {
		emitCoreRunFixture(t, "16_gateways/R-16-LAYOUT-7/run_default_varint_count.brava")
	})
	t.Run("proven varint count and payload positions", func(t *testing.T) {
		rel := "16_gateways/R-16-LAYOUT-7/run_varint_list_bounds.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean varint count Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreBoundedPackedListLayoutRunsInLean(t *testing.T) {
	t.Run("original bounded Tiny layout", func(t *testing.T) {
		emitCoreRunFixture(t, "17_library/R-17-BOUNDED-4/run_default_layout_count.brava")
	})
	t.Run("proven per-item reads and packed padding", func(t *testing.T) {
		rel := "17_library/R-17-BOUNDED-4/run_packed_range_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean bounded range Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreAsciiLayoutRunsInLean(t *testing.T) {
	t.Run("original seven-bit ASCII layout", func(t *testing.T) {
		emitCoreRunFixture(t, "17_library/R-17-ASCII-7/run_layout_seven_bits.brava")
	})
	t.Run("proven prefix and cross-octet boundaries", func(t *testing.T) {
		rel := "17_library/R-17-ASCII-7/run_layout_ascii_offsets.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean seven-bit ASCII Layout results:\n%s", out)
		}
	})
}

func TestEmitCoreNominalRealBindingRunsInLean(t *testing.T) {
	emitCoreRunFixture(t, "17_library/R-17-MATH-3/run_nominal_real_binding.brava")
	emitCoreRunPanic(t, "17_library/R-17-MATH-3/run_nominal_real_binding_range.brava", "rangeOverflow")
	emitCoreRunPanic(t, "17_library/R-17-MATH-3/run_nominal_real_implicit_range.brava", "rangeOverflow")
}

func TestEmitCoreFixedRawEncodeRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_fixed_raw_encode.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean Raw encode results:\n%s", out)
	}
}

func TestEmitCoreNarrowHardwarePowerRunsInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "17_library/R-17-HW-3/run_narrow_word_power.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean narrow word powers:\n%s", out)
	}
}

func TestEmitCoreRawStringRunsInLean(t *testing.T) {
	t.Run("UTF-8 payload and exact extent", func(t *testing.T) {
		out := emitCoreRunFixture(t, "17_library/R-17-HW-14/run_raw_default_string.brava")
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean Raw String results:\n%s", out)
		}
	})
	t.Run("truncated and malformed payloads", func(t *testing.T) {
		out := emitCoreRunFixture(t, "17_library/R-17-HW-14/run_raw_string_extent_errors.brava")
		if !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want Clean Raw String extent failures:\n%s", out)
		}
	})
}

func TestEmitCoreRawOctetListEncodeRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_raw_octet_list_encode.brava"
	out := emitCoreRunFixture(t, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("%s: want proved Clean octet encoding:\n%s", rel, out)
	}
}

func TestEmitCoreRawOctetListDecodeExtentRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_raw_octet_list_decode_extent.brava"
	out := emitCoreRunFixture(t, rel)
	if !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("%s: want Clean decode with the explicit bit extent:\n%s", rel, out)
	}
}

func TestEmitCoreRawPackedListRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_raw_packed_list.brava"
	out := emitCoreRunFixture(t, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("%s: want proved Clean packed list results:\n%s", rel, out)
	}
	rel = "17_library/R-17-HW-14/run_raw_packed_list_extent.brava"
	out = emitCoreRunFixture(t, rel)
	if !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("%s: want Clean exact-span results:\n%s", rel, out)
	}
}

func TestEmitCoreExplicitRawBitLengthRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_explicit_raw_bit_length.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	if out := emitCoreRunSource(t, path, rel); !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want Clean explicit Raw bit length results:\n%s", out)
	}
	emitCoreRunPanic(t, "17_library/R-17-HW-14/run_raw_bit_length_out_of_range.brava", "indexOutOfRange")
}

func TestEmitCoreRawByteExactExtentRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_raw_byte_alignment_pin.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean exact Raw extent results:\n%s", out)
	}
}

func TestEmitCoreRawByteLayoutRunsInLean(t *testing.T) {
	rel := "17_library/R-17-HW-14/run_raw_byte_layout_core.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean byte-backed Raw Layout results:\n%s", out)
	}
}

func TestEmitCoreCheckedProviderRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"12_packages/R-12-IMPL-7/pos.brava",
		"17_library/R-17-HW-11/pos_provider.brava",
	} {
		t.Run(rel, func(t *testing.T) {
			path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
			out := emitCoreRunSource(t, path, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("%s: want a proved Clean run term:\n%s", rel, out)
			}
		})
	}
}

func TestEmitCoreProviderOracleBoundary(t *testing.T) {
	root, err := filepath.Abs("../../..")
	if err != nil {
		t.Fatal(err)
	}
	fixture := filepath.Join(root, "verification", "tests", "core", "17_library", "R-17-HW-11")
	lib := t.TempDir()
	provider := filepath.Join(lib, "MixerObserved")
	if err := os.Mkdir(provider, 0o755); err != nil {
		t.Fatal(err)
	}
	source := `gateway MixerObserved provides Mixer is
    use Io
    function mix(a: Byte, b: Byte) return Byte require none ensure none is
        Io.print_line("host effect")
        return a
    end mix
end MixerObserved
`
	if err := os.WriteFile(filepath.Join(provider, "mixer.brava"), []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	packageProvider := filepath.Join(lib, "MixerPackageObserved")
	if err := os.Mkdir(packageProvider, 0o755); err != nil {
		t.Fatal(err)
	}
	source = strings.ReplaceAll(source, "MixerObserved", "MixerPackageObserved")
	source = strings.Replace(source, "gateway ", "package ", 1)
	source = strings.Replace(source, "    function mix", "public\n    function mix", 1)
	if err := os.WriteFile(filepath.Join(packageProvider, "mixer.brava"), []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		name    string
		binding string
	}{
		{"unbound", ""},
		{"effectful gateway", `, providers = List(ProviderBinding(consumer = "Mixer", provider = "MixerObserved"))`},
		{"effectful package", `, providers = List(ProviderBinding(consumer = "Mixer", provider = "MixerPackageObserved"))`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			out := t.TempDir()
			manifest := filepath.Join(out, "manifest.brava")
			build := `MANIFEST: BuildManifest = BuildManifest(target_triple = "x86_64-pc-windows-msvc"` + tc.binding + ")\n"
			if err := os.WriteFile(manifest, []byte(build), 0o644); err != nil {
				t.Fatal(err)
			}
			args := []string{
				"--emit-core", "--stdlib", filepath.Join(root, "standard_source"),
				"--stdlib-path", filepath.Join(fixture, "fixture"), "--stdlib-path", lib,
				"--manifest", manifest, "--out", out, filepath.Join(fixture, "pos_provider.brava"),
			}
			if err := run(args); err != nil {
				t.Fatal(err)
			}
			core, err := os.ReadFile(filepath.Join(out, "pos_provider.core.json"))
			if err != nil {
				t.Fatal(err)
			}
			if !strings.Contains(string(core), `"Mixer.mix"`) || strings.Contains(string(core), `"MixerObserved.mix"`) ||
				strings.Contains(string(core), `"MixerPackageObserved.mix"`) {
				t.Fatalf("the %s Mixer slot must remain a gateway step", tc.name)
			}
		})
	}
}

// Host gateways answered by their default value (`runOracle`, rationale 27 section 8): a unit whose
// output does not depend on a host answer (a task started and joined, a channel opened) matches
// its expected stdout under the default answers, which every guarded answer is an instance of.
func TestEmitCoreHostDefaultAnswersRunInLean(t *testing.T) {
	for _, rel := range []string{
		"00_general/R-00-PERF-6/run_p6_kill_loop_memory_cap.brava",
		"00_general/R-00-PERF-6/run_wide_task_result_freed.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// `get` of a collection of optionals is the element's own optional (R-08-MAP_OPT-1, -3).
func TestEmitCoreGetOfOptionalElementsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"02_types/R-02-SCALMX-Base-opt/pos.brava",
		"02_types/R-02-SCALMX-Byte-opt/pos.brava",
		"02_types/R-02-SCALMX-Cents-opt/pos.brava",
		"02_types/R-02-SCALMX-Day-opt/pos.brava",
		"02_types/R-02-SCALMX-Flt64-opt/pos.brava",
		"02_types/R-02-SCALMX-Medium-opt/pos.brava",
		"02_types/R-02-SCALMX-Nano-opt/pos.brava",
		"02_types/R-02-SCALMX-Suit-opt/pos.brava",
		"02_types/R-02-SCALMX-Word64-opt/pos.brava",
		"17_library/R-17-COLLMX-BoundedList-Optional-method/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

// Operator functions of classes (R-01-OP_OVERLOAD-1), a library class's `order_key` for `<`
// (Clock's Duration), a Range bound to a List(T) argument or a Set, package-qualified enumeration
// members (`Math.HalfEven`) and host constants (`Platform.*`).
func TestEmitCoreOperatorsRangesHostConstantsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"01_lexical/R-01-OP_OVERLOAD-1/run_class_arith.brava",
		"01_lexical/R-01-OP_OVERLOAD-1/pos.brava",
		"09_expressions/R-09-RANGE-2/run_collect_positions.brava",
		"10_statements/R-10-IF-5/pos.brava",
		"10_statements/R-10-IF-5/run_real_membership.brava",
		"17_library/R-17-PLAT-1/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	for _, rel := range []string{
		"17_library/R-17-CLOCK-13/run_next_deadline.brava",
		"13_concurrency/R-13-KILL-5/foreign/run_foreign_call.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreHostFixture(t, rel) })
	}
}

func TestEmitCoreSingleLiteralArithmeticRunsInLean(t *testing.T) {
	rel := "02_types/R-02-NAMEDNUM-5/run_literal_expression_rounding.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean literal arithmetic:\n%s", out)
	}
}

// Two's-complement Bits operations on signed types (R-17-BITS-3), `round` of a delta value to an
// integer (R-17-MATH-8: `Prim.decInt`) and `fixed` of delta and integral values (R-17-FORMAT-1).
func TestEmitCoreSignedBitsRoundFixedRunInLean(t *testing.T) {
	for _, rel := range []string{
		"09_expressions/R-09-BITS-2/signed_bitnot.brava",
		"09_expressions/R-09-BITS-2/signed_shift_right.brava",
		"02_types/R-02-DELTA-CONV-INT-2/pos.brava",
		"02_types/R-02-DELTA-2/run_times_integer.brava",
		"02_types/R-02-DELTA-2/run_whole_divisor_rounding.brava",
		"01_lexical/R-01-OP_ARITH-1/run_delta_integer_product.brava",
		"01_lexical/R-01-OP_ARITH-1/run_delta_whole_literal_product.brava",
		"09_expressions/R-09-SHIFTSGN-MX-Integer-CTOR/pos.brava",
		"17_library/R-17-BITS-5/run_lost_bit_signed_negative.brava",
		"17_library/R-17-MATH-8/pos.brava",
		"17_library/R-17-MATH-8/run_cash_round_order.brava",
		"17_library/R-17-MATH-8/run_whole_float_literal_formats.brava",
		"17_library/R-17-MATH-8/run_round_delta_past_word.brava",
		"17_library/R-17-MATH-8/run_round_digits_whole_edges.brava",
		"17_library/R-17-MATH-9/pos.brava",
		"17_library/R-17-FORMAT-1/run_fixed_delta.brava",
		"17_library/R-17-FORMAT-1/run_fixed_delta_past_word.brava",
		"17_library/R-17-FORMAT-1/run_fixed_dynamic_named_order.brava",
		"17_library/R-17-FORMAT-1/run_fixed_integral.brava",
		"17_library/R-17-FORMAT-1/pos.brava",
		"17_library/R-17-FORMAT-1/run_fixed_digits_modes.brava",
		"17_library/R-17-FORMAT-1/run_fixed_digits_runtime.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreMockedGPS(t *testing.T) {
	root, err := filepath.Abs("../../..")
	if err != nil {
		t.Fatal(err)
	}
	gps := filepath.Join(root, "examples", "hardware", "gps")
	out := t.TempDir()
	if err := run([]string{"--emit-core", "--stdlib", filepath.Join(root, "standard_source"),
		"--manifest", filepath.Join(gps, "manifest.brava"), "--out", out, filepath.Join(gps, "gps.brava")}); err != nil {
		t.Fatal(err)
	}
	term := filepath.Join(out, "gps.core.json")
	core, err := os.ReadFile(term)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(core), `"SerialMocked.open_port"`) ||
		!strings.Contains(string(core), `"SerialMocked.read_bytes"`) ||
		strings.Contains(string(core), `"Serial.open_port"`) ||
		strings.Contains(string(core), `"Serial.read_bytes"`) {
		t.Fatal("the manifest's pure SerialMocked calls must resolve to their bodies")
	}
	if exe := os.Getenv("FEATHERWEIGHT_EXE"); exe != "" {
		result, err := exec.Command(exe, "run", term).CombinedOutput()
		got := strings.ReplaceAll(string(result), "\r\n", "\n")
		const line = "out: 46.21421,6.15975 alt 402m 12.5kn 1215m from reference\n"
		if err != nil || !strings.Contains(got, "check: accepted\n") || !strings.Contains(got, "clean: yes (T5 applies)\n") ||
			!strings.Contains(got, "run:   returned none\n") || !strings.HasSuffix(got, "output: complete\n"+strings.Repeat(line, 4)) {
			t.Fatalf("want four complete mocked GPS reports in Lean: %v\n%s", err, result)
		}
	}
}

func TestEmitCoreDigitsWholeRoundingOverflow(t *testing.T) {
	emitCoreRunPanic(t, "17_library/R-17-MATH-8/run_round_digits_whole_overflow.brava", "rangeOverflow")
}

func TestEmitCoreDiscreteLoopsAndBoundedStoreRunInLean(t *testing.T) {
	for _, rel := range []string{
		"10_statements/R-10-STEP-4/pos.brava",
		"10_statements/R-10-STEP-4/run_computed_enum_step.brava",
		"10_statements/R-10-STEP-4/run_signed_enum_step.brava",
		"10_statements/R-10-NEXT-2/pos.brava",
		"17_library/R-17-DISC-1/pos.brava",
		"17_library/R-17-DISC-1/spelling_symmetry.brava",
		"17_library/R-17-BOUNDED-2/run_operations.brava",
		"17_library/R-17-BOUNDED-2/run_counterpart_growth.brava",
		"17_library/R-17-BOUNDED-3/run_map_subscript_overflow.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	t.Run("range loop steps", func(t *testing.T) {
		emitCoreRunSource(t, filepath.Join("testdata", "for_range_step_next.brava"), "range loop steps")
	})
	t.Run("optional bounded Map elements", func(t *testing.T) {
		emitCoreRunSource(t, filepath.Join("testdata", "bounded_map_optional_store.brava"), "optional bounded Map elements")
	})
}

func TestEmitCoreRealListAggregationsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-QUERY-5/pos.brava",
		"17_library/R-17-QUERY-5/run_average_function_form.brava",
		"17_library/R-17-QUERY-5/run_delta_average_rounding.brava",
		"17_library/R-17-QUERY-32/run_sum_real.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
}

func TestEmitCoreEmptyRealAverageRaisesAssertError(t *testing.T) {
	const rel = "17_library/R-17-QUERY-5/run_empty_average.brava"
	emitCoreRunPanic(t, rel, "assertError")
}

func TestEmitCoreListSortLengthProven(t *testing.T) {
	for _, fixture := range []string{"sort_preserves_count.brava", "projected_sort_preserves_count.brava"} {
		t.Run(fixture, func(t *testing.T) {
			out := emitCoreRunSource(t, filepath.Join("testdata", fixture), "sort result length")
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want a proven and Clean sort run:\n%s", out)
			}
		})
	}
}

func TestEmitCoreListIndexOfPositionRunsInLean(t *testing.T) {
	out := emitCoreRunSource(t, filepath.Join("..", "..", "..", "verification", "tests", "core",
		"17_library", "R-17-LIST-9", "run_index_of_position_bound.brava"), "List index_of position bound")
	if !strings.Contains(out, "proof: proven (T7 applies)") {
		t.Fatalf("want a proven List index_of position:\n%s", out)
	}
}

func TestEmitCoreNestedListOrderingRunsInLean(t *testing.T) {
	emitCoreRunFixture(t, "17_library/R-17-LIST-9/run_nested_list_sort_min_max.brava")
}

func TestEmitCoreKeyedListOrderingRunsInLean(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-LIST-9/order_by.brava",
		"17_library/R-17-LIST-9/order_by_call_form.brava",
		"17_library/R-17-LIST-9/sort_inline_literal.brava",
		"17_library/R-17-LIST-9/then_by_composite.brava",
		"02_types/R-02-INT_RANGE-3/run_wide_collections.brava",
		"00_general/R-00-PERF-6/run_query_t_param_string_freed.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	t.Run("bounded class field", func(t *testing.T) {
		emitCoreRunSource(t, filepath.Join("testdata", "query_order_bounded_field.brava"), "bounded class field order")
	})
}

// A class sorted by its `order_key`, and a collection constructor the checker leaves to its context
// (`ms == List(...)`, an argument of a slot, an element-typed `List(...)`).
func TestEmitCoreClassSortContextualListsRunInLean(t *testing.T) {
	for _, rel := range []string{
		"01_lexical/R-01-COV-DRV-CLSOP/pos.brava",
		"17_library/R-17-QUERY-29/deferred.brava",
		"17_library/R-17-RANDOM-3/pos.brava",
		"17_library/R-17-RANDOM-7/pos_next_real.brava",
		"02_types/R-02-EXCEPT-1/pos.brava",
		"01_lexical/R-01-OP_ARITH-2/pos.brava",
		"06_contracts/R-06-ITER-1/run_for_over_iterable_class.brava",
		"17_library/R-17-PARSEOP-5/run_typed_find_all.brava",
		"16_gateways/R-16-WRAP-1/run_gateway_constants.brava",
	} {
		t.Run(rel, func(t *testing.T) { emitCoreRunFixture(t, rel) })
	}
	t.Run("13_concurrency/R-13-START-1/run_one_task.brava", func(t *testing.T) {
		emitCoreHostFixture(t, "13_concurrency/R-13-START-1/run_one_task.brava")
	})
}

// The native lowerer still evaluates the whole class iterator (finding #2098).
func TestEmitCoreIterableClassPrefixRunsInLean(t *testing.T) {
	emitCoreRunSource(t, filepath.Join("testdata", "iterable_class_prefix.brava"), "Iterable class prefix")
}

func TestEmitCoreClassSetKeyProjectionRunsInLean(t *testing.T) {
	emitCoreRunFixture(t, "06_contracts/R-06-HASH-6/pos.brava")
}

func TestEmitCoreRealPriorityQueueRunInLean(t *testing.T) {
	emitCoreRunFixture(t, "17_library/R-17-PQ-5/run_real_elements.brava")
}

func TestEmitCoreLiteralEnumSetAccessorsRunInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "17_library/R-17-QUERY-3/run_literal_enum_set_accessors.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean literal Enum Set accessors:\n%s", out)
	}
}

func TestEmitCoreYieldCountRunsInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "17_library/R-17-QUERY-21/run_bounded_direct_yield_count.brava")
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want proven and Clean bounded yield count:\n%s", out)
	}
}

func TestEmitCoreYieldLastRunsInLean(t *testing.T) {
	t.Run("original Iterable terminals", func(t *testing.T) {
		emitCoreRunFixture(t, "00_general/R-00-PERF-6/run_iterable_elem_results_freed.brava")
	})
	t.Run("direct nonempty producer", func(t *testing.T) {
		out := emitCoreRunFixture(t, "17_library/R-17-QUERY-3/run_nonempty_direct_yield_last.brava")
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("want proven and Clean direct last:\n%s", out)
		}
	})
}

func TestEmitCoreYieldIterableSlotRunsInLean(t *testing.T) {
	t.Run("fresh cursors on repeated traversal", func(t *testing.T) {
		emitCoreRunFixture(t, "06_contracts/R-06-ITER-2/pos.brava")
	})
	t.Run("typed panic through an Iterable argument", func(t *testing.T) {
		rel := "06_contracts/R-06-ITER-EFFECT-1/pos_panics_union_terminal.brava"
		path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
		out := emitCoreRunSource(t, path, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("%s: want a proved Clean run term:\n%s", rel, out)
		}
	})
}

func TestEmitCoreCollectStoredIterable(t *testing.T) {
	rel := "06_contracts/R-06-ITER-1/run_collect_stored_iterable.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	if out := emitCoreRunSource(t, path, rel); !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want Clean stored Iterable collection results:\n%s", out)
	}
}

func TestEmitCoreSelectsStoredIterablePositions(t *testing.T) {
	emitCoreRunFixture(t, "09_expressions/R-09-IDX-13/run_at_iterable_string_list.brava")
	emitCoreRunFixture(t, "09_expressions/R-09-IDX-13/run_cursor_positions.brava")
	emitCoreRunPanic(t, "09_expressions/R-09-IDX-13/run_cursor_index_failure.brava", "indexOutOfRange")
	emitCoreRunPanic(t, "09_expressions/R-09-IDX-13/run_direct_cursor_index_failure.brava", "indexOutOfRange")
	emitCoreRunFixture(t, "09_expressions/R-09-IDX-13/run_direct_cursor_argument_snapshot.brava")
	emitCoreRunFixture(t, "09_expressions/R-09-IDX-13/run_direct_cursor_named_arguments.brava")
	out := emitCoreRunPanic(t, "09_expressions/R-09-IDX-13/run_direct_cursor_argument_failure.brava", "indexOutOfRange")
	if strings.Count(out, "out: position") != 1 || strings.Contains(out, "out: unexpected selection") {
		t.Fatalf("want the captured argument evaluated once before the failed selection:\n%s", out)
	}
}

func TestEmitCoreWideCollectionMethodResults(t *testing.T) {
	out := emitCoreRunFixture(t, "02_types/R-02-INT_RANGE-3/run_u128.brava")
	if !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a Clean wide collection result:\n%s", out)
	}
}

func TestEmitCoreMaterializedListIterable(t *testing.T) {
	rel := "06_contracts/R-06-ITER-1/run_materialized_list_iterable.brava"
	path := filepath.Join("..", "..", "..", "verification", "tests", "core", filepath.FromSlash(rel))
	out := emitCoreRunSource(t, path, rel)
	if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("%s: want a proved Clean run term:\n%s", rel, out)
	}
}

func TestEmitCoreTotalListQueriesInLean(t *testing.T) {
	for _, rel := range []string{
		"09_expressions/R-09-QUERY-3/pos.brava",
		"09_expressions/R-09-QUERY-7/pos.brava",
	} {
		t.Run(rel, func(t *testing.T) {
			out := emitCoreRunFixture(t, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("%s: want a proved Clean List query:\n%s", rel, out)
			}
		})
	}
}

func TestEmitCoreMapEntryIterableRunsInLean(t *testing.T) {
	t.Run("corpus", func(t *testing.T) {
		emitCoreRunFixture(t, "06_contracts/R-06-ITER-1/run_iterable_map_entries.brava")
	})
	t.Run("snapshot and restart", func(t *testing.T) {
		emitCoreRunSource(t, filepath.Join("testdata", "map_iterable_snapshot.brava"), "Map Iterable snapshot")
	})
}

func TestEmitCoreDiscreteEnumParse(t *testing.T) {
	for _, rel := range []string{
		"17_library/R-17-DISC-2/pos.brava",
		"17_library/R-17-DISCSAFE-MX-Enum-LIT/pos.brava",
		"17_library/R-17-DISC-2/run_enum_try_parse_text.brava",
	} {
		t.Run(rel, func(t *testing.T) {
			out := emitCoreRunFixture(t, rel)
			if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("%s: want a proved Clean run term:\n%s", rel, out)
			}
		})
	}
	t.Run("invalid enum image", func(t *testing.T) {
		emitCoreRunPanic(t, "17_library/R-17-DISC-2/run_parse_enum_not_image_prove_off.brava", "assertError")
	})
}

func TestEmitCoreDiscreteTypeRange(t *testing.T) {
	emitCoreRunFixture(t, "09_expressions/R-09-RANGE-6/pos.brava")
}

func TestEmitCoreDiscreteIntegerParse(t *testing.T) {
	t.Run("signed ranges and malformed text", func(t *testing.T) {
		rel := "17_library/R-17-DISC-1/run_parse_integer_range.brava"
		out := emitCoreRunFixture(t, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("%s: want a proved Clean run term:\n%s", rel, out)
		}
	})
	t.Run("signed endpoints and non-ASCII input", func(t *testing.T) {
		rel := "17_library/R-17-DISC-2/run_integer_parse_endpoints.brava"
		out := emitCoreRunFixture(t, rel)
		if !strings.Contains(out, "proof: proven (T7 applies)") || !strings.Contains(out, "clean: yes (T5 applies)") {
			t.Fatalf("%s: want a proved Clean run term:\n%s", rel, out)
		}
	})
	t.Run("invalid integer image", func(t *testing.T) {
		emitCoreRunPanic(t, "17_library/R-17-DISC-2/run_parse_integer_not_image.brava", "assertError")
	})
}

func TestEmitCoreOptionalMapFixturesRunInLean(t *testing.T) {
	for _, fixture := range []string{"pos", "run_flat_scalar", "run_optional_delta_literals"} {
		t.Run(fixture, func(t *testing.T) {
			out := emitCoreRunFixture(t, "08_references/R-08-MAP_OPT-1/"+fixture+".brava")
			if !strings.Contains(out, "clean: yes (T5 applies)") {
				t.Fatalf("want a clean optional Map run:\n%s", out)
			}
		})
	}
}

func TestEmitCoreMapContainsPreservesUserOverload(t *testing.T) {
	src := filepath.Join(t.TempDir(), "user_contains.brava")
	writeFile(t, src, `use Collections
use Query
use Memory

function contains(m: Map(Count, @Count), k: Count) return Boolean require none ensure none is
    return k == 9
end contains

function main() require none ensure none is
    keyed: Map(Count, @Count) = Map(Count(1) = NONE)
    assert not contains(keyed, Count(1))
    assert contains(keyed, Count(9))
end main
`)
	emitCoreRunSource(t, src, "local contains overload")
}

func TestEmitCoreIndexedOptionalScalarsRunInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "08_references/R-08-NONE-3/run_list_optional_scalar_operations.brava")
	if !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a clean optional scalar List run:\n%s", out)
	}
}

func TestProveOptionalScalarListField(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	fixture := filepath.Join(root, "verification", "tests", "core", "08_references", "R-08-NONE-3", "run_list_optional_scalar_operations.brava")
	std := filepath.Join(root, "standard_source")
	if err := run([]string{"--check-only", "--stdlib", std, fixture}); err != nil {
		t.Fatal(err)
	}
	source, err := os.ReadFile(fixture)
	if err != nil {
		t.Fatal(err)
	}
	narrow := filepath.Join(t.TempDir(), filepath.Base(fixture))
	writeFile(t, narrow, strings.Replace(string(source), "type Tally is 0..MAX_LENGTH", "type Tally is 0..1000", 1))
	err = run([]string{"--check-only", "--stdlib", std, narrow})
	if err == nil {
		t.Fatal("want the original narrow tally overflow in present_count")
	}
	want := "E_UNPROVEN: in present_count: RangeOverflow at assignment to tally"
	if got := strings.TrimSpace(err.Error()); !strings.Contains(got, want) || strings.Count(got, "E_UNPROVEN") != 1 {
		t.Fatalf("want only the original tally overflow, got %v", err)
	}
}

func TestEmitCoreOptionalScalarStreamRunsInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "08_references/R-08-NONE-3/run_list_optional_scalar_streams.brava")
	if !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a clean optional scalar stream run:\n%s", out)
	}
}

func TestEmitCoreOptionalYieldPreservesNoneElement(t *testing.T) {
	src := filepath.Join(t.TempDir(), "optional_yield.brava")
	writeFile(t, src, `use Collections
use Query
use Memory
type Small is -128..127

function stream() yield @Small require none ensure none is
    yield 0
    yield NONE
    yield 7
end stream

function main() require none ensure none is
    values: List(@Small) = stream()
    kept: List(@Small) = values.where(true)
    dropped: List(@Small) = values.where(false)
    assert count(kept) == 3 and count(dropped) == 0
    mid: @Small = kept[2]
    assert not mid?
end main
`)
	emitCoreRunSource(t, src, "optional yields and constant predicates")
}

func TestProveWideCancellationKeepsDivisionChecks(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	std := filepath.Join(root, "standard_source")
	fixture := filepath.Join(root, "verification", "tests", "core", "02_types", "R-02-INT_RANGE-3", "pos_wide_exact.brava")
	if err := run([]string{"--check-only", "--stdlib", std, fixture}); err != nil {
		t.Fatal(err)
	}

	bad := filepath.Join(t.TempDir(), "cancel_requires_nonzero.brava")
	writeFile(t, bad, `use Math
type Small is 0..100

function cancel(value_v: Small, divisor: Small) return Small require none ensure none is
    return Math.quotient(value_v, divisor) - Math.quotient(value_v, divisor)
end cancel

function main() require none ensure none is
end main
`)
	err := run([]string{"--check-only", "--stdlib", std, bad})
	if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "DivisionByZero") {
		t.Fatalf("want the repeated division to retain its zero check, got %v", err)
	}
}

func TestEmitCoreQualifiedWordConversionProves(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	dir := t.TempDir()
	src := filepath.Join(root, "verification", "tests", "core", "02_types", "R-02-CONV-2", "run_qualified_word.brava")
	if err := run([]string{"--emit-core", "--stdlib", filepath.Join(root, "standard_source"), "--out", dir, src}); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(filepath.Join(dir, "run_qualified_word.core.json"))
	if err != nil {
		t.Fatal(err)
	}
	program, err := prove.DecodeJSON(data)
	if err != nil {
		t.Fatal(err)
	}
	if failures := prove.ProveProgram(program); len(failures) != 0 {
		t.Fatalf("want the exact raw Word64 conversion proven, got %v", failures)
	}
}

func TestEmitCoreDynamicDecimalRoundingRunsInLean(t *testing.T) {
	out := emitCoreRunFixture(t, "02_types/R-02-CONV-7/run_round_wide.brava")
	if !strings.Contains(out, "clean: yes (T5 applies)") {
		t.Fatalf("want a clean dynamic decimal rounding run:\n%s", out)
	}
}

func TestEmitCoreDynamicDecimalRoundingOrderAndOverflow(t *testing.T) {
	input := `#@expect-stdout:     mode
#@expect-stdout:     amount
#@expect-stdout:     -1.24
use Io
use Math

type Fine is delta 0.001 -10.0..10.0
type Coarse is delta 0.01 -10.0..10.0

function amount() return Fine require none ensure none is
    Io.print_line("amount")
    return -1.234
end amount

function next_mode() return Math.Rounding require none ensure none is
    Io.print_line("mode")
    return Math.Rounding.Floor
end next_mode

function main() require none ensure none is
    value_r: Coarse = round(mode = next_mode(), to = Coarse, x = amount())
    Io.print_line(f"{value_r}")
end main
`
	ordered := filepath.Join(t.TempDir(), "ordered.brava")
	writeFile(t, ordered, input)
	emitCoreRunSource(t, ordered, "dynamic rounding named order")

	overflow := filepath.Join(t.TempDir(), "overflow.brava")
	writeFile(t, overflow, strings.Replace(input, "type Coarse is delta 0.01 -10.0..10.0", "type Coarse is delta 0.01 -1.0..1.0", 1))
	out := emitCoreRun(t, overflow, "dynamic rounding destination bound", "rangeOverflow")
	if !strings.Contains(strings.ReplaceAll(out, "\r\n", "\n"), "out: mode\nout: amount\n") {
		t.Fatalf("want each argument evaluated before the range check in written order:\n%s", out)
	}
}
