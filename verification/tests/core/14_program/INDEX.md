# 14. Program structure: fixture index

One row per normative rule `R-14-*` of the specification, in document order. The chapter is [`docs/spec/14_program.md`](../../../../docs/spec/14_program.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

44 rules; 29 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-14-MAIN-1](R-14-MAIN-1/README.md) | robust | `E_MAIN` | `neg.brava`, `pos.brava` | The entry point of a brava program is a function named `main`. |
| [R-14-MAIN-2](R-14-MAIN-2/README.md) | normal | — | `pos.brava`, `run_early_return.brava` | When `main` has no return type, the exit code is `0` (success). |
| [R-14-MAIN-3](R-14-MAIN-3/README.md) | normal | — | `pos.brava` | To communicate a non-zero exit code to the operating system, `main` returns an `ExitCode`. |
| [R-14-MAIN-4](R-14-MAIN-4/README.md) | normal | — | `pos.brava` | An unrecovered panic terminates the program with exit code 134 by default (§15.1.1). |
| [R-14-MAIN-5](R-14-MAIN-5/README.md) | normal | — | `pos.brava` | A panic sink may set another exit code in its result (`SinkResult.exit_code`, R-15-TERM-2). |
| [R-14-ARGS-1](R-14-ARGS-1/README.md) | normal | — | `pos.brava` | Command-line arguments are accessed through the Args package. |
| [R-14-MANIFEST-1](R-14-MANIFEST-1/README.md) | normal | — | `pos.brava` | Every Brava programme other than a single-file script (R-14-MANIFEST-14) is accompanied by a build manifest. |
| [R-14-MANIFEST-7](R-14-MANIFEST-7/README.md) | robust | `E_MANIFEST_IN_SOURCE` | `neg.brava`, `neg_use.brava`, `pos.brava` | User source contains no manifest content. |
| [R-14-MANIFEST-2](R-14-MANIFEST-2/README.md) | normal | — | `pos.brava` | The `target_triple` field is the single source of truth for the target-dependent *facts*. |
| [R-14-MANIFEST-3](R-14-MANIFEST-3/README.md) | normal | — | `pos.brava` | The manifest cannot contradict the triple in its derived facts. |
| R-14-MANIFEST-11 | normal | — | — | The `providers` field is an explicit consumer→provider map (§12.14, R-12-IMPL-5). |
| R-14-MANIFEST-13 | robust | `E_MANIFEST_NOT_FOUND` | — | The manifest is located from the program's **source root**, never from the working directory of the compile invocation. |
| [R-14-MANIFEST-14](R-14-MANIFEST-14/README.md) | robust | `E_MANIFEST_NOT_FOUND` | `pos.brava`, `project/` | A source root without a manifest (and no `--manifest`) does not build. |
| [R-14-MANIFEST-15](R-14-MANIFEST-15/README.md) | robust | `E_GROUP_MISSING_FIELD` | `manifest.brava`, `neg.brava` | A manifest states its target: `target_triple` has no default (§17.31), so a manifest omitting it is rejected like any group construction missing an undefaulted member (`E_GROUP_MISSING_FIELD`). |
| R-14-MANIFEST-16 | normal | — | — | Every build records the configuration it used. |
| [R-14-MANIFEST-8](R-14-MANIFEST-8/README.md) | structural | — | `pos.brava` | Migration between deployments is a manifest change, not a source change. |
| R-14-MANIFEST-12 | normal | — | — | The `cte_step_limit` and `cte_allocation_limit` fields raise or lower the normative compile-time-evaluation limits (R-12-CONST-7, R-12-CONST-10. |
| [R-14-MANIFEST-4](R-14-MANIFEST-4/README.md) | normal | — | `pos.brava` | The `panic_sink` field selects the runtime-installed floor sink (§15.8.6). |
| [R-14-MANIFEST-9](R-14-MANIFEST-9/README.md) | normal | — | `pos.brava` | The field's type is the union `PanicSinkChoice` declared in §17.31. |
| [R-14-MANIFEST-10](R-14-MANIFEST-10/README.md) | normal | — | `pos.brava` | Compile-time evaluation applies inside the manifest as in any other Brava expression. |
| [R-14-MANIFEST-5](R-14-MANIFEST-5/README.md) | normal | — | `pos.brava` | The default value of `panic_sink` is `PanicSinkChoice.Console` (the default of the `BuildManifest` group's `panic_sink` field. |
| R-14-MANIFEST-17 | normal | — | — | The `BuildManifest` group (§17.31) has exactly these fields. |
| [R-14-MANIFEST-18](R-14-MANIFEST-18/README.md) | robust | `E_ROOT_NOT_FOUND` | `absolute/`, `fixture/`, `missing/`, `pos/` | Each member of `roots` is a path, written with `/` separators and relative to the program's source root, naming the directory of one library root — typically a vendored library beside the project … |
| [R-14-MANIFEST-19](R-14-MANIFEST-19/README.md) | normal | — | `fault/`, `fault_linux/` | `foreign_fault_exit_code` is the code with which the process exits after a `ForeignFault` (R-15-EXIT-3), default 139 (`128 + SIGSEGV`). |
| [R-14-MANIFEST-21](R-14-MANIFEST-21/README.md) | normal | — | `one/`, `range/` | `kill_grace_milliseconds` is the grace period a killed task has in which to end (R-13-KILL-5), default 5 000 ms, the length of a sink's default budget. |
| [R-14-MANIFEST-22](R-14-MANIFEST-22/README.md) | normal | — | `one/`, `range/` | `kill_timeout_exit_code` is the code with which the process exits after a `KillTimeout` (R-15-EXIT-4), default 137 (`128 + SIGKILL`). |
| [R-14-MANIFEST-23](R-14-MANIFEST-23/README.md) | normal | — | `avxfma/`, `level3/`, `unknown/` | `instruction_set` is the x86-64 instruction set the image's code may use, default `Level3`. |
| R-14-MANIFEST-24 | normal | — | — | `callback_values` is the most callback values (§16.4) the program constructs over its whole run, default 0, which declares none. |
| R-14-MANIFEST-25 | robust | `E_MEMORY_REGION_UNDECLARED` | — | `memory_region` is the size in bytes of the program's memory region (R-16-REGION-1), `0` to `2**40`, default 0, which declares none. |
| [R-14-MANIFEST-20](R-14-MANIFEST-20/README.md) | normal | — | `many/`, `one/`, `range/` | `workers` is the most OS threads the task scheduler runs on (R-13-SCHED-1), which starts them on demand. |
| R-14-REACH-1 | normal | — | — | **Exactly what is reachable.** An executable contains exactly the functions and constants reachable from its entry point, and nothing else. |
| R-14-REACH-2 | normal | — | — | **Roots and references.** The roots are the entry point (`main`, §14.1) and the runtime's **fixed roots** — the start-up stub, the task scheduler, the panic machinery and the floor sink selected by the manifest … |
| R-14-REACH-3 | normal | — | — | **The report is certification evidence.** The reachability report traces every symbol of the executable to the source unit that defines it and to a chain of references from a root. |
| R-14-NOALLOC-1 | normal | — | — | **Declared per program, in the manifest.** The build manifest's `memory_discipline` field (§17.31) is `Unrestricted` (the default) or `Static(steady_state_function = "name")`, naming a top-level function of the program. |
| R-14-NOALLOC-2 | normal | — | — | **Two phases.** *Start-up* is `main` outside its calls of the steady-state function, and may allocate freely. |
| [R-14-NOALLOC-3](R-14-NOALLOC-3/README.md) | robust | `E_ALLOCATION_IN_STEADY_STATE` | `neg/`, `neg_bounded_above_frame/`, `neg_bounded_above_frame_map/`, `neg_bounded_map_store_local/`, `neg_bounded_pq_above_frame/`, `neg_bounded_pq_enqueue/`, `neg_bounded_pq_local/`, `neg_bounded_pq_passed/`, `neg_bounded_pq_text_element/`, `neg_fnvalue/`, `neg_generic_member/`, `neg_handler_keeps_info/`, `neg_liststore/`, `neg_mapstore/`, `neg_operator/`, `neg_payload_list_field/`, `neg_payload_to_string/`, `neg_promote/`, `neg_queue/`, `neg_sink/`, `neg_spawn_keyword/`, `neg_stdlib/`, `neg_task/`, `neg_task_detach_in_steady/`, `neg_task_start_in_steady/`, `neg_universe_member/`, `pos/`, `pos_bounded_pq_frame/`, `pos_bounded_pq_frame_limit/`, `pos_bounded_queue/`, `pos_bounded_queue_is_empty/`, `pos_bounded_small_locals/`, `pos_bounded_startup_param/`, `pos_class_const/`, `pos_collections_is_empty/`, `pos_computed_const/`, `pos_crosspkg_computed_const/`, `pos_literal/`, `pos_literal_copy.brava`, `pos_member/`, `pos_several_results/`, `pos_static_const/`, `pos_task_started_at_startup/`, `pos_whole/`, `run_generic_loop/`, `run_generic_union_loop/`, `run_group_escape_loop/`, `run_group_escapes/`, `run_group_loop/`, `run_member_union_loop/`, `run_temp_read.brava`, `run_variant_loop/`, `run_variant_ref_loop/` | **No allocation in the steady state.** A steady-state function that contains, or reaches, an operation that may allocate is rejected with `E_ALLOCATION_IN_STEADY_STATE`, naming the operation and the call chain. |
| R-14-NOALLOC-4 | normal | — | — | **Channels have capacity.** Every channel used in the steady state is created at start-up with a capacity (R-13-SEND-5), so `send` never grows a buffer. |
| R-14-NOALLOC-5 | normal | — | — | **Bounded collections replace growth.** Steady-state code uses the bounded collection types (§17.1.5). |
| [R-14-NOALLOC-6](R-14-NOALLOC-6/README.md) | normal | — | `pos_stack/` | **Stack is bounded.** The steady-state call graph is acyclic (R-11-RECUR-2), and a call through a function value other than a function-typed parameter (whose targets are resolved at each call site, R-00-PURITY-5) is … |
| [R-14-NOALLOC-7](R-14-NOALLOC-7/README.md) | normal | — | `pos_payload_derived/` | **Panics use reserved storage.** Each task reserves one panic record when it starts, as in every program (R-15-SINK-20). |
| R-14-NOALLOC-8 | normal | — | — | **Start-up data stays usable.** Reading start-up data and changing its reference counts allocate nothing. |
| [R-14-NOALLOC-9](R-14-NOALLOC-9/README.md) | robust | `E_STACK_BOUND_EXCEEDED` | `neg_chain/`, `neg_frame/`, `neg_task/`, `pos_frames/` | **The worst-case stack is computed and fits.** The build computes the worst-case stack of every steady-state root (R-14-NOALLOC-2). |
| [R-14-NOAXIOM-1](R-14-NOAXIOM-1/README.md) | normal | — | `run_refused_ln/` | **Declared per program, in the manifest.** The build manifest's `library_axioms` field (§17.31) is `Accepted` (the default) or `Refused`. |
| [R-14-NOAXIOM-2](R-14-NOAXIOM-2/README.md) | robust | `E_LIBRARY_AXIOM` | `neg_direct/`, `neg_generic/`, `neg_math_power/`, `neg_transitive/`, `pos_integral_power/` | **No proof rests on a library axiom.** Under `Refused`, a function of the program that contains, or reaches through any chain of calls (into any package, the standard library included, and through generic instances), … |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-14-MANIFEST-6](R-14-MANIFEST-6/README.md) | R-14-MANIFEST-6 (the directory's own id is retired) | `pos.brava` |
