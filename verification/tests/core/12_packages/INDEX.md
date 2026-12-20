# 12. Packages: fixture index

One row per normative rule `R-12-*` of the specification, in document order. The chapter is [`docs/spec/12_packages.md`](../../../../docs/spec/12_packages.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

85 rules; 78 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-12-DEF-1](R-12-DEF-1/README.md) | normal | — | `pos.brava` | Packages organise code into modules with public and private parts. |
| [R-12-STRUCT-1](R-12-STRUCT-1/README.md) | normal | — | `pos.brava` | A package is declared with `package Name is` ... |
| [R-12-ZONE-1](R-12-ZONE-1/README.md) | normal | — | `pos.brava` | A package has three visibility zones: `public`, `internal`, and `private`. |
| [R-12-ZONE-3](R-12-ZONE-3/README.md) | normal | — | `fixture/`, `neg.brava`, `pos.brava` | **public** — visible to all code that says `use PackageName`. |
| [R-12-ZONE-2](R-12-ZONE-2/README.md) | normal | — | `pos.brava` | The zones are optional. A package may have any combination. |
| [R-12-PUBCONT-1](R-12-PUBCONT-1/README.md) | normal | — | `pos.brava` | A package's public zone may contain types, groups, contracts, classes, constants (UPPERCASE names), and function declarations. |
| [R-12-PUBCONT-2](R-12-PUBCONT-2/README.md) | robust | `E_PACKAGE_VARIABLE` | `fixture/`, `neg.brava`, `pos.brava` | A package declares constants only, in every zone — `public`, `internal` and `private` alike. |
| R-12-PUBCONT-3 | normal | — | — | Long-lived mutable state lives in tasks: it is held in a task's locals and reached through channels — the resource-actor pattern (§13.2.2, §16.10). |
| [R-12-USE-1](R-12-USE-1/README.md) | normal | — | `pos.brava` | A package is imported with `use Name`. |
| [R-12-USE-2](R-12-USE-2/README.md) | normal | — | `pos.brava`, `pos_second_package_bare.brava` | A single `use` clause may name several packages, separated by commas. |
| [R-12-USE-3](R-12-USE-3/README.md) | normal | — | `pos.brava` | The list may break across lines after a comma. |
| [R-12-USE-6](R-12-USE-6/README.md) | robust | `E_IMPORT_CYCLE` | `fixture/`, `neg.brava`, `neg_broken_not_cycle.brava`, `pos.brava` | **Acyclic imports.** The `use` graph between packages — an edge from `P` to `Q` when any file of `P` says `use Q`, parent and child included — is acyclic. |
| [R-12-COLL-1](R-12-COLL-1/README.md) | robust | `E_NAME_AMBIGUOUS` | `neg.brava`, `pos.brava`, `pos_qualified_class_function.brava` | If two imported packages export the same name, or a package's own declaration has the same name as a name exported by a package the file imports, unqualified use is a compile error. |
| [R-12-COLL-2](R-12-COLL-2/README.md) | robust | `E_NAME_AMBIGUOUS` | `fixture/`, `neg.brava`, `neg_core_codepoint.brava`, `neg_core_imported.brava`, `neg_core_result.brava`, `neg_function.brava`, `neg_own_decl.brava`, `neg_shared_variant_bare.brava`, `neg_use_order_no_fit.brava`, `pos.brava`, `pos_imported_constants.brava`, `pos_run_qualified_variant_value.brava`, `pos_run_shared_variant_ctor.brava`, `pos_run_shared_variant_names.brava`, `run_use_order_link.brava` | **Single meaning.** A bare name in a file resolves against one flat set. |
| [R-12-PROVIDED-1](R-12-PROVIDED-1/README.md) | normal | — | `neg_qualified_unknown.brava`, `pos_run.brava`, `run_qualified_combiners_freed.brava` | **Compiler-provided members.** The compiler provides some members of library packages itself. |
| [R-12-PROVIDED-2](R-12-PROVIDED-2/README.md) | robust | `E_TYPE` | `neg_fill_value.brava`, `neg_no_form_abs.brava`, `neg_no_form_empty.brava`, `neg_no_form_pop.brava`, `pos_fill_type.brava` | A call of a compiler-provided operation whose arguments no form of the operation takes is rejected with `E_TYPE`, as a call of a declared function whose arguments match none of its signatures is. |
| [R-12-HIER-1](R-12-HIER-1/README.md) | normal | — | `pos.brava` | Packages may use dotted names. A dotted name is a path in the source tree (R-12-HIER-4). |
| [R-12-HIER-2](R-12-HIER-2/README.md) | normal | — | `pos.brava` | `use Math` imports Math only, not its children. |
| [R-12-HIER-3](R-12-HIER-3/README.md) | normal | — | `pos.brava` | A descendant package sees each ancestor's `public` and `internal` zones (not `private`) once it `use`s that ancestor. |
| [R-12-HIER-4](R-12-HIER-4/README.md) | robust | `E_PACKAGE_DIRECTORY_MISMATCH` | `fixture/`, `neg_header.brava`, `neg_single_file.brava`, `pos.brava`, `pos_nested.brava` | **One form.** A package is always a directory. |
| [R-12-HIER-5](R-12-HIER-5/README.md) | structural | — | `fixture/`, `pos_absolute_use.brava`, `run_use_not_reexported.brava` | **One entity, one name.** Every entity has exactly one canonical name, `P.Q.ident`. |
| [R-12-ORDER-1](R-12-ORDER-1/README.md) | normal | — | `pos.brava` | Within a package, all type, function, constant, group, class, and contract names are visible throughout the package regardless of declaration order. |
| [R-12-RESOLVE-IDENT-1](R-12-RESOLVE-IDENT-1/README.md) | robust | `E_UNRESOLVED_IDENTIFIER` | `neg.brava`, `neg_unknown_method.brava`, `pos.brava` | A bare identifier reference that does not bind to any in-scope declaration (parameter, local, function, type, imported package, universe entry) is a compile error with diagnostic `E_UNRESOLVED_IDENTIFIER`. |
| [R-12-RESOLVE-QUALIFIED-1](R-12-RESOLVE-QUALIFIED-1/README.md) | robust | `E_UNRESOLVED_QUALIFIED_NAME` | `neg.brava`, `pos.brava` | A qualified `P.x` reference where `P` is an in-scope package but `x` is not in `P`'s exported zone is a compile error with diagnostic `E_UNRESOLVED_QUALIFIED_NAME`. |
| [R-12-USE-4](R-12-USE-4/README.md) | robust | `E_USE_NOT_FOUND` | `neg.brava` | A `use P` clause naming a package `P` that is not found under any root of the build (R-12-DISK-9) is a compile error with diagnostic `E_USE_NOT_FOUND`. |
| [R-12-USE-5](R-12-USE-5/README.md) | robust | `E_USE_REDUNDANT` | `adjacent_use_string.brava`, `neg.brava`, `pos.brava` | A `use Core` clause is a compile error with diagnostic `E_USE_REDUNDANT`. |
| [R-12-GATEWAY-1](R-12-GATEWAY-1/README.md) | normal | — | `neg_external_only_members.brava`, `pos.brava`, `pos_external_only_members.brava` | Regular packages may use gateways. Purity is tracked per function (§0.2). |
| [R-12-CONST-1](R-12-CONST-1/README.md) | normal | — | `crosspkg_attr_bound.brava`, `crosspkg_nonint.brava`, `fixture/`, `ir_crosspkg_static_noalloc.brava`, `ir_cte_bounded_noalloc.brava`, `ir_cte_computed_noalloc.brava`, `ir_cte_decimal_noalloc.brava`, `ir_cte_delta_keys_noalloc.brava`, `ir_cte_nested_collection_noalloc.brava`, `ir_cte_optional_const_noalloc.brava`, `ir_cte_optional_noalloc.brava`, `ir_cte_parser_noalloc.brava`, `ir_cte_range_noalloc.brava`, `ir_cte_real_noalloc.brava`, `ir_cte_round_noalloc.brava`, `ir_cte_scalar_const_word.brava`, `ir_cte_string_noalloc.brava`, `ir_cte_text_noalloc.brava`, `ir_cte_triple_fmt_noalloc.brava`, `ir_static_list_noalloc.brava`, `ir_static_set_map_group_noalloc.brava`, `pos.brava`, `pos_prove_const_call_atom.brava`, `run_const_call_build_twice.brava`, `run_crosspkg_group_string_field.brava`, `run_crosspkg_static_values.brava`, `run_crosspkg_static_values_iface.brava`, `run_cte_bounded_values.brava`, `run_cte_class_values.brava`, `run_cte_computed_values.brava`, `run_cte_decimal_values.brava`, `run_cte_delta_keys_values.brava`, `run_cte_nested_collection_values.brava`, `run_cte_optional_const_values.brava`, `run_cte_optional_range_count.brava`, `run_cte_optional_values.brava`, `run_cte_parser_values.brava`, `run_cte_range_values.brava`, `run_cte_real_values.brava`, `run_cte_round_values.brava`, `run_cte_round_wide_values.brava`, `run_cte_string_values.brava`, `run_cte_text_values.brava`, `run_cte_triple_fmt_values.brava`, `run_cte_wide_text_values.brava`, `run_iface_public_types.brava`, `run_iface_static_shapes.brava`, `run_static_list_values.brava`, `run_static_set_map_group_values.brava` | Package-level constants may be initialised by calls to pure functions. |
| [R-12-CONST-11](R-12-CONST-11/README.md) | robust | `E_CTE_UNSUPPORTED` | `neg_unsupported_try.brava`, `qualified_range_bound.brava` | **Every constant is evaluated at compile time.** The initialiser of a package constant is evaluated by the compiler, and the value is the constant. |
| [R-12-CONST-12](R-12-CONST-12/README.md) | normal | — | `run_class_constant_copy.brava` | **A class constant is one immutable object.** A package constant of a class type, a `Parser(T)` among them, is built by its constructor at compile time (R-07-CTOR-12) and is one immortal, immutable object in the … |
| [R-12-CONST-2](R-12-CONST-2/README.md) | robust | `E_TYPE` | `neg.brava`, `pos.brava` | The initialising function must be pure. |
| [R-12-CONST-8](R-12-CONST-8/README.md) | robust | `E_CTE_PANIC` | `neg.brava`, `neg_explicit_panic.brava`, `pos.brava` | **A constant has a value or the program does not build.** A panic raised while evaluating a package constant's initialiser is a compile error, `E_CTE_PANIC`, reporting the constant, the panic's type and its message. |
| [R-12-CONST-9](R-12-CONST-9/README.md) | robust | `E_RELEASABLE_LEAK` | `neg.brava`, `pos.brava` | **No `Releasable` constants.** A package constant whose type is or contains a `Releasable` type is rejected. |
| [R-12-CONST-3](R-12-CONST-3/README.md) | robust | `E_RECURSION` | `neg.brava`, `pos.brava` | Initialisation order between constants within a package is determined by dependency. |
| [R-12-CONST-4](R-12-CONST-4/README.md) | robust | `E_RECURSION` | `fixture/`, `neg.brava`, `pos.brava` | Cross-package constant circularity is detected the same way. |
| [R-12-CONST-5](R-12-CONST-5/README.md) | robust | `E_CTE_STEP_LIMIT` | `neg.brava`, `pos.brava`, `pos_real_power.brava` | Pure functions guarantee determinism but not termination. |
| [R-12-CONST-7](R-12-CONST-7/README.md) | boundary | — | `neg.brava`, `pos.brava` | The limits are normative, so the same source builds or fails alike under every conforming compiler. |
| [R-12-CONST-10](R-12-CONST-10/README.md) | robust | `E_CTE_ALLOCATION_LIMIT` | `neg.brava`, `pos.brava` | **Allocation limit.** Compile-time evaluation of one constant may create at most 67,108,864 (2^26) **allocation units** — one unit per collection element, string code point, and group or class value created — unless … |
| [R-12-CONST-6](R-12-CONST-6/README.md) | normal | — | `neg_binding_range.brava`, `neg_nested_local_range.brava`, `pos.brava`, `pos_exact_integer.brava` | Compile-time evaluation uses the run-time core semantics. |
| [R-12-CONST-13](R-12-CONST-13/README.md) | normal | — | `fixture/`, `run_warm_constant.brava` | **Evaluation does not depend on build state.** Whether a constant evaluates, and to what value, is a function of the source alone. |
| [R-12-MULTIFILE-1](R-12-MULTIFILE-1/README.md) | normal | — | `Demo/`, `manifest.brava`, `pos.brava` | A package may be split across several source files in the package's directory. |
| [R-12-MULTIFILE-2](R-12-MULTIFILE-2/README.md) | robust | `E_PACKAGE_NAME_MISMATCH` | `Demo/`, `manifest.brava`, `pos.brava` | Every `.brava` file in the directory declaring `package Name is` (or `gateway Name is`) must agree on `Name` and on the introducer. |
| [R-12-MULTIFILE-3](R-12-MULTIFILE-3/README.md) | robust | `E_PACKAGE_DIRECTORY_MISMATCH` | `fixture/`, `neg.brava`, `pos.brava` | A file under directory `Math/` that declares `package Math.Trig is ...` is a placement error. |
| [R-12-MULTIFILE-4](R-12-MULTIFILE-4/README.md) | normal | — | `pos.brava` | Each file carries its own zones. Within a file, zones appear at most once each, in the fixed order `public`, `internal`, `private` (§12.2). |
| [R-12-MULTIFILE-5](R-12-MULTIFILE-5/README.md) | normal | — | `pos.brava` | Each file declares its own `use` clauses. |
| [R-12-MULTIFILE-6](R-12-MULTIFILE-6/README.md) | normal | — | `pos.brava` | The §12.7 declaration-order rule extends across files for `public` and `internal` declarations. |
| [R-12-VIS-PRIVATE-CROSS-FILE](R-12-VIS-PRIVATE-CROSS-FILE/README.md) | robust | `E_VISIBILITY_PRIVATE_CROSS_FILE` | `fixture/`, `neg.brava`, `pos.brava`, `pos_variant_namesake.brava` | `private` declarations are scoped to the declaring source file only. |
| [R-12-MULTIFILE-11](R-12-MULTIFILE-11/README.md) | normal | — | `fixture/`, `run_private_namesakes.brava` | Because a `private` name lives only in its file's scope, sibling files may each declare a `private` name of the same spelling without conflict. |
| [R-12-MULTIFILE-12](R-12-MULTIFILE-12/README.md) | robust | `E_SHADOW` | `Demo/`, `Fine/` | A `private` name may not reuse the spelling of a `public` or `internal` name of the same package, whichever file declares that name. |
| [R-12-VIS-INTERNAL](R-12-VIS-INTERNAL/README.md) | robust | `E_VISIBILITY_INTERNAL` | `fixture/`, `neg.brava`, `neg_union_variant.brava`, `pos.brava`, `pos_run_union_variant_own_name.brava` | A reference from an importing package (`use P`) to a name in `P`'s `internal` zone is a compile error with diagnostic `E_VISIBILITY_INTERNAL`. |
| [R-12-VIS-PRIVATE](R-12-VIS-PRIVATE/README.md) | robust | `E_VISIBILITY_PRIVATE` | `fixture/`, `neg.brava`, `neg_enum_literal_bare.brava`, `neg_method_call_private_fn.brava`, `neg_union_variant_bare.brava`, `neg_union_variant_qualified.brava`, `pos.brava`, `pos_field_named_like_private_fn.brava`, `pos_run_union_variants_own_names.brava` | A reference from an importing package (`use P`) to a name in `P`'s `private` zone is a compile error with diagnostic `E_VISIBILITY_PRIVATE`. |
| [R-12-MULTIFILE-10](R-12-MULTIFILE-10/README.md) | normal | — | `fixture/`, `run_file_order.brava` | File order within a package is unobservable by construction. |
| [R-12-MULTIFILE-8](R-12-MULTIFILE-8/README.md) | normal | — | `pos.brava` | The package is the unit of separate compilation regardless of file count. |
| R-12-MULTIFILE-9 | normal | — | — | A package's `.bravai` interface records, for every public function, its inferred **panic set** (the catchable panic types it may raise), its **purity**, whether it **may allocate** (R-14-NOALLOC-3), each including … |
| R-12-MULTIFILE-13 | normal | — | — | **Reference list.** Each function and each constant of a package is compiled into its own object-file section, and the package's `.bravai` also records its **reference list**. |
| [R-12-DISK-6](R-12-DISK-6/README.md) | robust | `E_PACKAGE_DIRECTORY_MISMATCH` | `fixture/`, `neg.brava`, `neg_use_spelling.brava`, `pos.brava` | **Exact names.** Each directory segment of a package's path is spelt exactly as the package identifier, case included. |
| [R-12-DISK-7](R-12-DISK-7/README.md) | robust | `E_SOURCE_FILE_NAME` | `fixture/`, `neg.brava`, `neg_capital.brava`, `pos.brava` | Files inside a package directory are named `lower_snake.brava` (lowercase letters, digits and underscores, starting with a letter. |
| [R-12-DISK-8](R-12-DISK-8/README.md) | robust | `E_PACKAGE_DIRECTORY_MISMATCH` | `fixture/`, `neg_library_root.brava`, `neg_program_in_package.brava`, `pos.brava`, `prog/` | **The root holds programs.** The program's source root (R-14-MANIFEST-13) contains the manifest and program files — files containing `function main` — only. |
| [R-12-DISK-9](R-12-DISK-9/README.md) | robust | `E_PACKAGE_AMBIGUOUS` | `fixture/`, `neg.brava`, `neg_shadow_stdlib.brava`, `neg_unused.brava`, `pos.brava` | **Roots are a set, not a path.** The roots of a build are the program's source root, the standard library's root, and each library root the manifest lists in its `roots` field (§14.3.2), in no order. |
| [R-12-DISK-10](R-12-DISK-10/README.md) | robust | `E_PACKAGE_AMBIGUOUS` | `fixture/`, `neg.brava`, `neg_stdlib_subtree.brava`, `pos.brava` | **Sealed subtrees.** A package and all its descendants come from the same root. |
| R-12-DISK-11 | normal | — | — | **Library builds.** A build invoked on a source root rather than on an entry-point file is a *library build*. |
| R-12-DISK-5 | normal | — | — | The build manifest `manifest.brava` sits directly in the program's source root, beside the entry-point file (R-14-MANIFEST-13). |
| [R-12-FILE-1](R-12-FILE-1/README.md) | robust | `E_PACKAGE_FREE_DECL` | `fixture/`, `neg.brava`, `pos.brava` | A package source file (any `.brava` file inside a package directory, R-12-HIER-4) contains exactly one `package_decl` at top level. |
| [R-12-FILE-2](R-12-FILE-2/README.md) | robust | `E_PACKAGE_END_MISMATCH` | `fixture/`, `neg.brava`, `pos.brava` | The closing `end Name` of a `package_decl` must repeat the package name declared at the header. |
| [R-12-FILE-3](R-12-FILE-3/README.md) | robust | `E_PACKAGE_NO_ZONE` | `fixture/`, `neg.brava`, `pos.brava` | Every declaration inside a `package_decl` sits inside one of the three zones `public`, `internal`, or `private`. |
| [R-12-PRELUDE-1](R-12-PRELUDE-1/README.md) | normal | — | `pos.brava` | The `Core` package is the **implicit prelude**. |
| [R-12-PRELUDE-2](R-12-PRELUDE-2/README.md) | normal | — | `pos.brava`, `pos_core_refs_without_memory.brava` | `Core` contains only items whose absence would make the language surface itself unusable. |
| [R-12-PRELUDE-3](R-12-PRELUDE-3/README.md) | normal | — | `neg_io_input_without_use.brava`, `neg_io_without_use.brava`, `neg_memory_without_use.brava`, `neg_panic_names_without_use.brava`, `neg_panic_without_use.brava`, `pos.brava` | Everything else — including the collection classes (`List`, `Set`, `Map`, `PriorityQueue`. |
| [R-12-PRELUDE-4](R-12-PRELUDE-4/README.md) | normal | — | `pos.brava` | `Core` itself is not extensible by user code. |
| [R-12-PRELUDE-5](R-12-PRELUDE-5/README.md) | robust | `E_USE_HARDWARE_OUTSIDE_GATEWAY` | `gateway/`, `neg.brava`, `neg_names_without_use.brava` | `Hardware` (§17.21) is not implicit and may be imported only by a gateway (§16). |
| [R-12-SUGGEST-1](R-12-SUGGEST-1/README.md) | normal | — | `pos.brava` | When a name is unresolved at its use site, the compiler consults a **canonical suggestion table** that maps each public symbol exported by a standard-library package to its home package. |
| [R-12-SUGGEST-2](R-12-SUGGEST-2/README.md) | normal | — | `pos.brava` | The same diagnostic applies to dotted references whose head is a stdlib package not currently imported. |
| [R-12-SUGGEST-3](R-12-SUGGEST-3/README.md) | normal | — | `pos.brava` | The canonical suggestion table is generated from the `.bravai` interface files of the standard library at compiler build time, so it cannot drift from the actual exports. |
| [R-12-SUGGEST-4](R-12-SUGGEST-4/README.md) | normal | — | `pos.brava` | The suggestion is a hint, not part of the language's name resolution. |
| [R-12-SUGGEST-5](R-12-SUGGEST-5/README.md) | normal | — | `pos.brava` | If two or more stdlib packages export the same symbol (which the standard library avoids by policy, but the rule covers the case), the diagnostic lists every candidate and asks the user to pick one. |
| [R-12-IMPL-1](R-12-IMPL-1/README.md) | normal | — | `fixture/`, `manifest.brava`, `pos.brava` | A **provider unit** is a gateway or a package whose header carries a `provides` clause naming the consumer package it fills. |
| [R-12-IMPL-2](R-12-IMPL-2/README.md) | robust | `E_SEPARATE_MISMATCH` | `fixture/`, `fixture_effects/`, `fixture_ensure/`, `fixture_mode/`, `fixture_require/`, `fixture_type/`, `mockclock.brava`, `mockeffects.brava`, `mockensure.brava`, `mockmode.brava`, `mockrequire.brava`, `mocktype.brava`, `restated.brava` | A provider's public surface must be **exactly** the consumer's `is separate` set — no more, no less. |
| [R-12-IMPL-7](R-12-IMPL-7/README.md) | robust | `E_SEPARATE_MISMATCH` | `fixture/`, `manifest.brava`, `mismatch_gw.brava`, `neg_panics_gw.brava`, `pos.brava` | A provider function may raise only a subset of its slot's declared `panics` clause (R-11-SEPARATE-3). |
| [R-12-IMPL-8](R-12-IMPL-8/README.md) | robust | `E_SEPARATE_GENERIC` | `neg.brava`, `pos.brava` | **Slots are monomorphic.** An `is separate` declaration takes no type parameters. |
| [R-12-IMPL-3](R-12-IMPL-3/README.md) | robust | `E_SEPARATE_MISMATCH` | `fixture/`, `mockclock.brava` | The extra-function half of R-12-IMPL-2 keeps a provider honest. |
| [R-12-IMPL-4](R-12-IMPL-4/README.md) | robust | `E_SEPARATE_IMPORT` | `fixture/`, `neg.brava` | A provider unit is **bindable but not independently importable**. |
| [R-12-IMPL-5](R-12-IMPL-5/README.md) | normal | — | `fixture/`, `manifest.brava`, `pos.brava` | The build binds exactly one provider per consumer through an explicit consumer→provider map in the build manifest (§14.3). |
| [R-12-IMPL-6](R-12-IMPL-6/README.md) | robust | `E_SEPARATE_UNBOUND` | `fixture/`, `manifest.brava`, `neg.brava`, `neg_clock_unbound.brava`, `neg_random_unbound.brava`, `pure_side_links.brava` | An `is separate` slot reachable in the final build that has no resolved body — because the manifest binds no provider for its consumer, or the bound provider's object is absent — is `E_SEPARATE_UNBOUND`, reported at … |
| R-12-NAME-1 | normal | — | — | A package is named for its **domain or capability**, and each type it declares is named for **what a value of that type is**. |
| R-12-NAME-2 | normal | — | — | A package whose public surface is **one type** may give the type the package's name. |

## Further fixture directories

These directories are named for a rule id that is not, or is no longer, a rule comment in the specification (the rule was renumbered, merged or retired, or the directory groups extra cases). The rule each one tests is the `#@spec` line of its fixtures.

| Directory | Tests (`#@spec`) | Fixtures |
|---|---|---|
| [R-12-COV-CONST-XPKG](R-12-COV-CONST-XPKG/README.md) | R-12-CONST-5 | `fixture/`, `pos.brava` |
| [R-12-COV-CTE-ATTRS](R-12-COV-CTE-ATTRS/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-CTE-COMPOSITE](R-12-COV-CTE-COMPOSITE/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-CTE-CONTROL](R-12-COV-CTE-CONTROL/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-CTE-FALLBACK](R-12-COV-CTE-FALLBACK/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-CTE-FLOW](R-12-COV-CTE-FLOW/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-CTE-OPERATORS](R-12-COV-CTE-OPERATORS/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-CTE-REALS](R-12-COV-CTE-REALS/README.md) | R-12-CONST-5 | `pos.brava` |
| [R-12-COV-DRV-XCONST](R-12-COV-DRV-XCONST/README.md) | R-12-CONST-1 | `fixture/`, `pos.brava` |
| [R-12-COV-RES-HIDDEN-BARE](R-12-COV-RES-HIDDEN-BARE/README.md) | R-12-VIS-INTERNAL | `fixture/`, `neg_internal_bare.brava`, `neg_private_bare.brava` |
| [R-12-COV-RES-USE-BROKEN](R-12-COV-RES-USE-BROKEN/README.md) | R-12-USE-4 | `fixture/`, `neg_use_broken.brava` |
| [R-12-COV-RES-USE-DOTTED](R-12-COV-RES-USE-DOTTED/README.md) | R-12-USE-4 | `neg_dotted_through_class.brava`, `neg_dotted_through_type.brava` |
| [R-12-DISK-1](R-12-DISK-1/README.md) | R-12-DISK-1 (the directory's own id is retired) | `pos.brava` |
| [R-12-DISK-3](R-12-DISK-3/README.md) | R-12-DISK-3 (the directory's own id is retired) | `pos.brava` |
| [R-12-DISK-4](R-12-DISK-4/README.md) | — (the directory's own id is retired) | `Disk4Dir/` |
| [R-12-DISK-CASEFOLD](R-12-DISK-CASEFOLD/README.md) | R-12-DISK-CASEFOLD | `pos.brava` |
| [R-12-FIX-CONSTCALL](R-12-FIX-CONSTCALL/README.md) | R-12-CONST-1 | `fixture/`, `pos.brava` |
| [R-12-FIX-PROVIDERCHECK](R-12-FIX-PROVIDERCHECK/README.md) | R-12-IMPL-5, R-00-IMMUT-1 | `fixture/`, `manifest.brava`, `neg.brava` |
| [R-12-MULTIFILE-7](R-12-MULTIFILE-7/README.md) | R-12-MULTIFILE-7 (the directory's own id is retired) | `pos.brava` |

## Generated type-matrix fixtures

These directories are generated (their fixtures say so in their header): one program skeleton is expanded across a set of scalar types (integer ranges, `Byte`, `delta`, `digits`, subranges and others) and positions (a constant, a field, a collection element, a constructor argument and others), so that a rule is checked for every type it covers and not only the one a hand-written fixture happens to use. Each generated program computes its own expected output. Their header says not to edit them by hand.

| Family | Tests (`#@spec`) | Directories |
|---|---|---|
| `R-12-RANGEEQ-MX-*` | R-12-CONST-1 | 1 |
