# 15. Panic and recovery: fixture index

One row per normative rule `R-15-*` of the specification, in document order. The chapter is [`docs/spec/15_panic.md`](../../../../docs/spec/15_panic.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

106 rules; 98 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-15-PANIC-1](R-15-PANIC-1/README.md) | normal | — | `pos.brava` | `panic` is a reserved word. When an operation cannot produce a valid result, it panics. |
| [R-15-PANIC-2](R-15-PANIC-2/README.md) | normal | — | `pos.brava` | Panics arise from arithmetic violations (division by zero, range overflow), invalid access (collection key not found, string index out of range), and explicit programmer decisions. |
| [R-15-PANIC-3](R-15-PANIC-3/README.md) | normal | — | `pos.brava` | Panic carries a typed value. |
| [R-15-PANIC-5](R-15-PANIC-5/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `pos.brava` | A panic payload must not be `Releasable` or contain a `Releasable` component. |
| [R-15-PANIC-6](R-15-PANIC-6/README.md) | robust | `E_CONTRACT_MISSING` | `neg.brava`, `neg_collection_payload.brava`, `neg_union_payload.brava`, `pos.brava`, `run_formatter_never_returns.brava`, `run_formatter_no_preemption_point.brava`, `run_scalar_payload.brava`, `run_scalar_payload_image.brava`, `run_wide_payload.brava`, `run_wide_payload_join.brava` | A panic payload's type must be `Formattable` (strings, numbers and enumerations are. |
| [R-15-PANIC-4](R-15-PANIC-4/README.md) | normal | — | `catalogue_raise.brava`, `pos.brava` | An unrecovered panic terminates the program with a full stack trace. |
| [R-15-EXIT-1](R-15-EXIT-1/README.md) | normal | — | `pos.brava` | An unrecovered panic shall cause the host process to terminate with exit code **134**. |
| [R-15-EXIT-2](R-15-EXIT-2/README.md) | normal | — | `pos.brava` | A program that returns from `main` without panicking exits with code 0. |
| R-15-EXIT-3 | normal | — | — | A `ForeignFault` (R-15-CAT-7) terminates the host process with the exit code given by the build manifest's `foreign_fault_exit_code` field (R-14-MANIFEST-19), by default **139** on every supported host, mirroring the … |
| R-15-EXIT-4 | normal | — | — | A `KillTimeout` (R-15-CAT-9) terminates the host process with the exit code given by the build manifest's `kill_timeout_exit_code` field (R-14-MANIFEST-22), by default **137** on every supported host, mirroring the … |
| [R-15-INFO-1](R-15-INFO-1/README.md) | normal | — | `pos.brava`, `run_info_site.brava`, `run_info_stack.brava`, `run_info_utc_microseconds.brava` | The runtime automatically captures context for every panic. |
| [R-15-INFO-3](R-15-INFO-3/README.md) | normal | — | `neg_clock_read_is_impure.brava`, `pos_site_read_is_pure.brava` | Reading `utc_microseconds` or `stack` of a `PanicInfo` is an impure operation. |
| [R-15-INFO-2](R-15-INFO-2/README.md) | normal | — | `pos.brava` | `suppressed` holds two kinds of follow-on panic captured during the delivery of the original. |
| [R-15-TRY-1](R-15-TRY-1/README.md) | normal | — | `pos.brava`, `run_logic_propagates.brava`, `run_p6_return_check_inline.brava`, `run_p6_return_check_try.brava`, `run_p6_return_check_with_several.brava`, `run_return_check_try.brava` | The `try` block recovers from panics. The compiler traces every function called inside the block, collects every catchable panic type — resource-class catalogue panics and user payloads (R-15-CAT-6) — and builds the … |
| [R-15-TRY-8](R-15-TRY-8/README.md) | normal | — | `neg_function_value.brava`, `pos_function_value.brava` | **The inferred union is a sound over-approximation.** It is computed by the analysis of R-00-PURITY-5. |
| [R-15-TRY-9](R-15-TRY-9/README.md) | normal | — | `pos.brava`, `pos_handler_nested.brava`, `pos_to_root.brava`, `run_unseen_safe_point/` | A panic that matches no `when` of a handler without `when others` propagates unchanged, as if the `try` were absent, with its payload and its `PanicInfo` as raised (R-15-TRY-10). |
| [R-15-TRY-2](R-15-TRY-2/README.md) | normal | — | `pos.brava`, `pos_dispatch_payload.brava` | The handler receives the typed value. An optional second parameter provides the runtime's `PanicInfo`. |
| [R-15-TRY-3](R-15-TRY-3/README.md) | robust | `E_CASE_NONEXHAUSTIVE` | `neg.brava`, `neg_channel_closed.brava`, `neg_crossfn.brava`, `neg_duplicate_key.brava`, `neg_release_payload.brava`, `neg_resource_alloc.brava`, `neg_resource_call.brava`, `neg_task_cancelled.brava`, `neg_task_cancelled_any_function.brava`, `pos.brava`, `pos_crossfn.brava`, `pos_payload_only.brava`, `pos_resource_named.brava`, `pos_resource_run.brava` | The type of `e` is inferred from the call graph. |
| [R-15-TRY-4](R-15-TRY-4/README.md) | normal | — | `neg_fatal_foreign_fault.brava`, `neg_fatal_kill_timeout.brava`, `neg_logic_range_overflow.brava`, `neg_payload_field_type.brava`, `neg_string_payload.brava`, `neg_string_payload_callee.brava`, `pos.brava`, `pos_others_after_member.brava`, `pos_string_others.brava`, `pos_string_payload.brava` | `when others` is permitted in `try`/`when panic` handlers. |
| [R-15-TRY-5](R-15-TRY-5/README.md) | normal | — | `pos.brava` | The `PanicInfo` parameter is optional. |
| [R-15-TRY-6](R-15-TRY-6/README.md) | normal | — | `pos.brava` | `try` is the only mechanism that can recover and resume execution. |
| [R-15-TRY-7](R-15-TRY-7/README.md) | normal | — | `pos.brava` | A `try` that recovers a panic inside a function other than `main` resumes correctly. |
| [R-15-TRY-10](R-15-TRY-10/README.md) | normal | — | `pos.brava` | **A handler re-raises with `panic e`.** Inside a handler, `panic e` naming the handler's own payload binder (also inside a `case e is` arm that narrowed it) raises the caught panic again, unchanged. |
| [R-15-WITH-1](R-15-WITH-1/README.md) | normal | — | `pos.brava`, `pos_early_exit.brava` | The `with` statement manages a resource requiring deterministic cleanup. |
| [R-15-WITH-2](R-15-WITH-2/README.md) | normal | — | `pos.brava` | Optional panic handler — the resource is released in both cases. |
| [R-15-WITH-15](R-15-WITH-15/README.md) | normal | — | `pos.brava` | Without a `when panic` handler, the resource is released and the panic propagates upward. |
| [R-15-WITH-23](R-15-WITH-23/README.md) | robust | `E_TYPE` | `neg.brava`, `pos.brava` | A `with` binding is a declaration and carries a type annotation like every other (R-04-ANNOT-1). |
| [R-15-WITH-31](R-15-WITH-31/README.md) | robust | `E_TYPE` | `neg_moved_member.brava`, `neg_no_annotation.brava`, `neg_target_count.brava`, `run_channel_ends.brava`, `run_two_class_results_reverse_release.brava` | A `with` may bind every result of a call that returns several `Releasable` values. |
| [R-15-WITH-33](R-15-WITH-33/README.md) | robust | `E_TYPE` | `neg_binding_in_arm.brava`, `neg_missing_arm.brava`, `neg_plain_result.brava`, `neg_two_bindings.brava`, `neg_wrong_arm.brava`, `run_branch_owner.brava`, `run_paths.brava`, `run_result.brava` | An acquisition that can fail is taken apart by the `with` that receives it. |
| [R-15-WITH-16](R-15-WITH-16/README.md) | robust | `E_IMMUTABLE` | `neg.brava`, `neg_lend_loop.brava`, `neg_lend_mixed.brava`, `neg_lend_value.brava`, `pos.brava`, `run_rebind_release_panics.brava` | A `with` binding is never rebound: assigning to it in the block is a compile error. |
| [R-15-WITH-3](R-15-WITH-3/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `neg_no_owner.brava`, `neg_two_acquire.brava`, `pos.brava`, `run_result_ok_payload.brava` | **Owners.** Only five things may own a `Releasable` value. |
| [R-15-WITH-17](R-15-WITH-17/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `neg_release.brava`, `pos.brava` | **Borrowing.** An owner may be passed to an ordinary parameter. |
| [R-15-WITH-4](R-15-WITH-4/README.md) | robust | `E_RELEASABLE_MOVED` | `neg.brava`, `neg_loop.brava`, `pos.brava`, `pos_move.brava` | **Moving.** An owning binding may be moved once. |
| [R-15-WITH-21](R-15-WITH-21/README.md) | robust | `E_RELEASABLE_BRANCH` | `neg.brava`, `pos.brava` | **Branches agree.** Where control paths merge, an owning binding must be in the same state on all of them. |
| [R-15-WITH-6](R-15-WITH-6/README.md) | robust | `E_TYPE` | `neg.brava`, `neg_collection.brava`, `pos.brava`, `pos_collection.brava` | A group cannot contain a member whose type satisfies `Releasable`. |
| [R-15-WITH-7](R-15-WITH-7/README.md) | normal | — | `pos.brava` | A class may contain Releasable members, but only if the class itself satisfies `Releasable` and its `release` function explicitly releases every Releasable member. |
| [R-15-WITH-8](R-15-WITH-8/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `neg_return.brava`, `pos.brava`, `pos_two.brava` | The compiler verifies that every Releasable member is released exactly once in the class's `release` function. |
| [R-15-WITH-18](R-15-WITH-18/README.md) | robust | `E_RELEASABLE_MOVED` | `neg.brava`, `neg_use_after.brava`, `pos.brava` | **Release consumes.** `release(x)` is a move. |
| [R-15-WITH-22](R-15-WITH-22/README.md) | normal | — | `pos_run.brava` | **A panicking constructor releases what it took.** A class with a `Releasable` field has no template constructor (R-07-TEMPLATE-3). |
| [R-15-WITH-9](R-15-WITH-9/README.md) | normal | — | `pos.brava` | For multiple unrelated Releasable values, use nested `with` blocks. |
| [R-15-WITH-10](R-15-WITH-10/README.md) | normal | — | `pos.brava` | `List(T)` and `Map(K, V)` are automatically `Releasable` when `T` (or `V`) satisfies `Releasable`. |
| [R-15-WITH-11](R-15-WITH-11/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `pos.brava` | The collection must be owned like any other `Releasable` value (R-15-WITH-3). |
| [R-15-WITH-12](R-15-WITH-12/README.md) | normal | — | `pos.brava`, `run_p6_element_release_panics.brava` | Release order within the collection is element order. |
| [R-15-WITH-24](R-15-WITH-24/README.md) | normal | — | `pos.brava`, `pos_subscript.brava` | A store over a key already present in a `Releasable` map — `put` (R-17-MAP-2) or `m[k] = v` — releases the value it replaces as part of the operation, exactly once. |
| [R-15-WITH-27](R-15-WITH-27/README.md) | normal | — | `pos.brava` | `remove(m, k)` on a `Releasable` map releases the value it removes, as part of the operation, exactly once. |
| [R-15-WITH-28](R-15-WITH-28/README.md) | normal | — | `pos.brava` | `clear(m)` on a `Releasable` map releases every value the map held, in ascending key order (as R-15-WITH-12), after the map is empty. |
| [R-15-WITH-29](R-15-WITH-29/README.md) | normal | — | `pos.brava`, `run_p6_resolve_panics.brava` | `merge(a, b, resolve = f)` on a `Releasable` map moves both `a` and `b` into its result. |
| [R-15-WITH-30](R-15-WITH-30/README.md) | normal | — | `neg_get.brava`, `pos.brava` | `take(mutable m, k)` (R-17-MAP-10) moves the value under `k` out of the map to its caller, who owns it in a `with` binding with a `when NONE` arm (R-15-WITH-33). |
| [R-15-WITH-32](R-15-WITH-32/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `pos.brava` | `slice` of a `Releasable` collection (R-09-IDX-12) is rejected. |
| [R-15-WITH-25](R-15-WITH-25/README.md) | robust | `E_RELEASABLE_SET` | `neg.brava` | The element type of a `Set` is never `Releasable`. |
| [R-15-WITH-26](R-15-WITH-26/README.md) | robust | `E_RELEASABLE_LEAK` | `neg_optional.brava`, `neg_result_case.brava`, `neg_result_discarded.brava`, `neg_result_error_releasable.brava`, `neg_result_local.brava`, `neg_union.brava`, `run_present_owner.brava` | An optional (`@T`) or a union holds plain values only, with two exceptions that exist only in transit (R-15-WITH-3), so that an acquisition that can fail has a type. |
| [R-15-WITH-13](R-15-WITH-13/README.md) | normal | — | `pos.brava`, `run_p6_moved_binding_release_panics.brava`, `run_p6_return_release_panics.brava` | If a `release` function panics during normal exit from a `with` block (no active panic), the panic propagates normally from the `with` statement. |
| [R-15-WITH-14](R-15-WITH-14/README.md) | normal | — | `pos.brava`, `pos_suppressed.brava` | During double panic (a `release` function panics while an existing panic is already unwinding). |
| R-15-WITH-20 | normal | — | — | Moved values are their new owner's responsibility. |
| [R-15-RET-OWN-1](R-15-RET-OWN-1/README.md) | normal | — | `run_postcondition_panic_releases_results.brava`, `run_return_cancelled_by_release_panic.brava`, `run_return_two_results_cancelled.brava` | **A pending return keeps an owner.** A `return` of a `Releasable` value (or of a value holding one) moves it into transit, and transit is an owner until the caller receives it. |
| [R-15-CAT-1](R-15-CAT-1/README.md) | normal | — | `pos.brava` | The runtime emits panics from a closed catalogue of named groups, collected in the `Panic` package (§17). |
| [R-15-CAT-2](R-15-CAT-2/README.md) | normal | — | `explicit_catalogue_catch.brava`, `pos.brava`, `run_logic_uncatchable.brava` | The catalogue is normative. Adding a new runtime-induced panic kind is a spec change. |
| R-15-CAT-6 | normal | — | — | Every catalogue group belongs to exactly one **class**, which fixes what a program may do about it. |
| [R-15-CAT-7](R-15-CAT-7/README.md) | normal | — | `run_access_violation.brava`, `run_access_violation_linux.brava`, `run_access_violation_task.brava`, `run_access_violation_task_linux.brava` | **Foreign failure is fatal.** Any platform or foreign-language exception during an `is external` call, or inside an exported gateway function entered from foreign code (§16.8) — access violation, SIGSEGV/SIGBUS, … |
| [R-15-CAT-8](R-15-CAT-8/README.md) | normal | — | `fixture/`, `ir_twin_unchecked.brava`, `run_cross_package.brava`, `run_recursion.brava`, `run_task.brava`, `run_twin_recursion.brava` | **Stack exhaustion is a defined outcome.** A call in Brava code that would exceed the task's stack raises `StackExhausted` in the caller before the callee's frame is entered. |
| R-15-CAT-9 | normal | — | — | **A task that outlives its kill is fatal.** When a killed task has not ended at the end of the grace period (R-13-KILL-5), the runtime raises `KillTimeout` for it. |
| [R-15-CAT-3](R-15-CAT-3/README.md) | normal | — | `pos.brava` | Group definitions are listed in §17.x (Panic package). |
| [R-15-CAT-4](R-15-CAT-4/README.md) | normal | — | `pos.brava` | `AllocationFailure` and `StackExhausted` are the only catalogue types that can occur spontaneously. |
| R-15-CAT-5 | normal | — | — | A catalogue group may also be used as a **value form** — an inert record describing a would-be panic, *distinct from raising it* (the statement form `panic Panic.<Kind>(...)`, §15.1). |
| [R-15-RESULT-1](R-15-RESULT-1/README.md) | normal | — | `pos.brava` | For functions with expected failure modes, the standard library provides `Result(T, E)` as an alternative to panic. |
| [R-15-SINK-1](R-15-SINK-1/README.md) | normal | — | `pos.brava` | When a panic is not caught by any `try` block, it reaches the **panic boundary** of its task. |
| R-15-SINK-17 | normal | — | — | A `ForeignFault` (R-15-CAT-7) does not reach a panic boundary and forms no walk. |
| [R-15-SINK-2](R-15-SINK-2/README.md) | normal | — | `pos.brava` | User Brava text contains no I/O for unrecovered-panic delivery and no gateway naming the OS console, the system log, an SMTP transport, or any other delivery mechanism. |
| [R-15-SINK-3](R-15-SINK-3/README.md) | normal | — | `pos.brava` | The sink contract and outcome. |
| [R-15-SINK-4](R-15-SINK-4/README.md) | normal | — | `pos.brava`, `run_sink_result_defaults.brava` | `Stop` is delivery-chain control. It does not resume execution. |
| [R-15-SINK-5](R-15-SINK-5/README.md) | normal | — | `pos.brava` | The PanicRecord structure. |
| [R-15-SINK-20](R-15-SINK-20/README.md) | normal | — | `run_handler_info_is_a_value.brava`, `run_payload_image.brava`, `run_payload_image_formatter_panics.brava`, `run_payload_image_in_place.brava`, `run_payload_image_suppressed.brava`, `run_payload_image_truncated.brava`, `run_record_fields.brava`, `run_record_image_truncated.brava`, `run_reserved_record_reuse.brava`, `run_sink_gets_record.brava`, `run_task_chain_names_raiser.brava` | **Raising a panic acquires nothing.** Each task reserves storage for one `PanicRecord` when it starts, with bounded payload image, trace and suppressed-panic fields that truncate rather than grow, so raising a panic … |
| [R-15-SINK-6](R-15-SINK-6/README.md) | normal | — | `pos.brava`, `run_sink_result_annotations.brava`, `run_sink_result_exit_code.brava` | A sink may attach diagnostic data (for example, a crash-dump file path) so that a later sink in the same walk can reference it, by returning it in `SinkResult.annotations`. |
| [R-15-SINK-21](R-15-SINK-21/README.md) | normal | — | `run_annotation_cap.brava`, `run_merge_16_keep_earliest.brava`, `run_merge_truncation_collision.brava` | **The merge is bounded and ordered.** The record's annotation map holds at most 16 entries of at most 256 code points per key and value (§17.26). |
| [R-15-SINK-7](R-15-SINK-7/README.md) | normal | — | `pos.brava` | The sink stack is **per-task** state. It is not a process-wide singleton. |
| [R-15-SINK-8](R-15-SINK-8/README.md) | normal | — | `pos.brava` | At program start, the stack is empty. Every task additionally has a **floor sink** below the stack. |
| [R-15-SINK-9](R-15-SINK-9/README.md) | normal | — | `pos.brava` | `Panic.register(sink)` (§15.9) prepends `sink` to the current task's stack and returns a `SinkHandle`. |
| [R-15-SINK-10](R-15-SINK-10/README.md) | normal | — | `pos.brava` | When a task calls `Task.start` or `Task.detach`, the runtime **snapshot-copies** the parent's current sink stack into the child task before the child's body executes. |
| [R-15-SINK-11](R-15-SINK-11/README.md) | normal | — | `pos.brava` | When a panic reaches a task's panic boundary. |
| [R-15-SINK-12](R-15-SINK-12/README.md) | normal | — | `pos.brava` | The runtime sets a re-entrancy flag on entry to a sink. |
| [R-15-SINK-13](R-15-SINK-13/README.md) | normal | — | `pos.brava` | A sink may panic. The runtime cannot statically forbid this for arbitrary user sinks (the floor sink is `panics none` by construction and therefore exempt). |
| [R-15-SINK-14](R-15-SINK-14/README.md) | normal | — | `pos.brava` | On sink panic. |
| [R-15-SINK-15](R-15-SINK-15/README.md) | normal | — | `pos.brava`, `run_sink_exceeds_budget.brava` | Each sink invocation runs under a time budget, measured on the platform's real `Instant` (R-17-CLOCK-22) — never on the bound Clock provider, so a `ClockMocked` build keeps real budgets. |
| R-15-SINK-18 | normal | — | — | **Stated timing dependence.** Whether a slow sink completes within its budget can change the annotations later sinks see and the program-root exit code, and a sink that outlives its kill ends the process (R-13-KILL-5). |
| [R-15-SINK-16](R-15-SINK-16/README.md) | normal | — | `pos.brava` | `SinkTimeout` is a member of the §15.6 catalogue and is therefore inferable in `try` blocks (though it can only be observed by other sinks via `suppressed`, since `try` does not see panics raised inside sink delivery). |
| [R-15-FLOOR-1](R-15-FLOOR-1/README.md) | normal | — | `pos.brava` | The floor sink is the runtime's last-resort delivery. |
| [R-15-FLOOR-2](R-15-FLOOR-2/README.md) | normal | — | `pos.brava` | The build profile selects the floor sink. |
| [R-15-FLOOR-3](R-15-FLOOR-3/README.md) | normal | — | `manifest.brava`, `neg_allocates.brava`, `neg_panics.brava`, `pos.brava`, `user_neg/`, `user_pos/` | A custom floor sink is any top-level function of type `function(PanicRecord) return SinkResult impure` (so `panics none`, R-11-FNTYPE-1), selected at build configuration time via the manifest's `panic_sink` field … |
| [R-15-FLOOR-4](R-15-FLOOR-4/README.md) | robust | — | `fixture/`, `manifest.brava`, `neg.brava` | For `User(function_name)`, the link step resolves the dotted package-qualified name to a top-level function of type `function(PanicRecord) return SinkResult impure` in the user package graph. |
| [R-15-TERM-1](R-15-TERM-1/README.md) | normal | — | `pos.brava` | Termination outcomes by boundary. |
| [R-15-TERM-2](R-15-TERM-2/README.md) | normal | — | `neg_exit_code_read.brava`, `neg_set_exit_code.brava`, `pos.brava` | The program-root exit code is the `exit_code` of the last completed sink result in the walk whose `exit_code` is not `NONE`. |
| [R-15-REG-1](R-15-REG-1/README.md) | normal | — | `pos.brava` | The `Panic` package (§17.x) provides the user-facing API for adding sinks above the floor. |
| [R-15-REG-2](R-15-REG-2/README.md) | normal | — | `neg_budget_count.brava`, `neg_unknown_option.brava`, `pos.brava`, `run_budget_duration.brava`, `run_function_sink.brava`, `run_function_sink_config_options.brava`, `run_sink_options_values.brava` | `register` takes a sink **function value** (§11.7), never an object. |
| [R-15-SINK-19](R-15-SINK-19/README.md) | robust | `E_TYPE` | `neg.brava`, `pos.brava` | **Configuration is explicit.** A registered sink carries no state captured at registration. |
| [R-15-REG-3](R-15-REG-3/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `pos.brava` | `SinkHandle` satisfies `Releasable`. Construction outside a `with` binding is a compile error (§15.4.1). |
| [R-15-REG-4](R-15-REG-4/README.md) | normal | — | `pos.brava` | Releasing a `SinkHandle` removes its sink from the task's stack. |
| [R-15-REG-5](R-15-REG-5/README.md) | normal | — | `pos.brava` | The per-task stack is an immutable list of registrations — each a sink function value with its configuration value, priority and budget — held in a runtime slot accessed only by the `Panic` package. |
| [R-15-REG-6](R-15-REG-6/README.md) | normal | — | `pos.brava` | The optional `SinkOptions.priority` orders sinks within the stack. |
| [R-15-REG-7](R-15-REG-7/README.md) | normal | — | `pos.brava` | The floor sink is conceptually at +infinity and always last. |
| [R-15-REG-8](R-15-REG-8/README.md) | normal | — | `pos.brava` | `SinkHandle.release` is best-effort. |
| [R-15-REG-11](R-15-REG-11/README.md) | robust | `E_REGISTER_OUT_OF_REACH` | `neg.brava`, `pos.brava` | `Panic.register` may be called only from `main` and from functions transitively reachable from `main`'s body. |
| [R-15-REG-12](R-15-REG-12/README.md) | normal | — | `pos.brava` | A library that wants to provide a sink exports the sink function (and, if it takes configuration, the configuration group) and lets the application register it. |
| [R-15-REG-13](R-15-REG-13/README.md) | normal | — | `pos.brava` | `register` and `release` are impure (they mutate per-task runtime state). |
| [R-15-REG-14](R-15-REG-14/README.md) | normal | — | `pos.brava` | A sink function is impure when it does I/O. |
| [R-15-REG-15](R-15-REG-15/README.md) | normal | — | `pos.brava` | All sinks — the runtime-provided floor implementations and any user-supplied sinks — are top-level Brava functions. |
| [R-15-REG-16](R-15-REG-16/README.md) | normal | — | `pos.brava` | The walk loop, the snapshot mechanism, the timeout timer, the re-entrancy flag, and the suppressed-panic accumulation are all Brava runtime code under the C-export discipline of §16.8. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-15-COV-RES-PANIC-STMTS](R-15-COV-RES-PANIC-STMTS/README.md) | R-15-TRY-3 | `neg.brava` |
| [R-15-COV-RES-WITH-PANIC-CASE](R-15-COV-RES-WITH-PANIC-CASE/README.md) | R-15-TRY-3 | `neg.brava` |
| [R-15-FIX-TRYREBIND](R-15-FIX-TRYREBIND/README.md) | R-15-TRY-1 | `pos.brava` |
| [R-15-WITH-5](R-15-WITH-5/README.md) | R-15-WITH-5, C-4-1 (the directory's own id is retired) | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-15-COLLREL-MX-*` | R-15-WITH-10 | 1 |
| `R-15-DBLPANIC-MX-*` | R-15-WITH-14 | 1 |
| `R-15-WITHORDER-MX-*` | R-15-WITH-9 | 1 |
