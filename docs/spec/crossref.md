# Cross-reference index

*Non-normative. Generated index of every operator, function, data type, keyword, and rule in the Brava specification. Each entry links to the section(s) where the item is formally defined.*

## How to read this index

- The **Defined at** column lists every section that formally defines the item, as `document §section` links to that section heading. An item with several entries is simply specified in several places (e.g. an operator named in the lexical inventory and given semantics in the expressions chapter) — that is normal, not a defect.
- **⚠ not formally defined** marks an item used or named in the spec that no section formally defines; the place it is referenced is linked instead.
- A section link targets the heading whose body holds the definition (the rule block under it); the spec numbers by heading, not by a running paragraph count.

### Scope notes

- Items are merged across chapters by name + category. Operator and function overloads sharing a section collapse to one entry; the same name in two categories (e.g. `select` the keyword vs `Query.select`) stays distinct.
- The **Html/Xml/Json** packages are specified in both §17.23–§17.25 and chapter 20 (`20_structured_text.md`); they are indexed at their §17 home.
- Appendix A (`18_summary.md`) is a non-normative recap and is not a definition site.

**Totals:** 908 language items (45 operators, 82 keywords, 270 data types, 509 functions, 1 named number, 1 former built-in) + 1815 rules. 153 items are defined in more than one section; 15 are flagged not-formally-defined.

## 1. Operators, functions, data types, and keywords

| Item | Category | Defined at |
|---|---|---|
| ``delta` type` | data type | [02_types.md §2.4](02_types.md#24-real-types) |
| ``digits` type` | data type | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `#` | operator | [01_lexical.md §1.2](01_lexical.md#12-comments) |
| `&` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [03_strings.md §3.3](03_strings.md#33-line-continuation); [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `&=` | operator | [01_lexical.md §1.5.3](01_lexical.md#153-compound-assignment) |
| `'` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `'bits` | operator | [02_types.md §2.9](02_types.md#29-type-attributes); [library/platform.md §17.27](library/platform.md#1727-platform) |
| `'code` | operator | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint); [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'count` | operator | [02_types.md §2.2](02_types.md#22-integral); [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'digits` | operator | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'first` | operator | [02_types.md §2.2](02_types.md#22-integral); [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'last` | operator | [02_types.md §2.2](02_types.md#22-integral); [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'name` | operator | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'old` | operator | [02_types.md §2.9](02_types.md#29-type-attributes); [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `'ordinal` | operator | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'range` | operator | [02_types.md §2.3](02_types.md#23-subtypes--unified-type-x-is--syntax); [02_types.md §2.9](02_types.md#29-type-attributes) |
| `'result` | operator | [02_types.md §2.9](02_types.md#29-type-attributes); [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `'try` | operator | [02_types.md §2.9](02_types.md#29-type-attributes); [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `*` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `**` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `**=` | operator | [01_lexical.md §1.5.3](01_lexical.md#153-compound-assignment) |
| `*=` | operator | [01_lexical.md §1.5.3](01_lexical.md#153-compound-assignment) |
| `+` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `+=` | operator | [01_lexical.md §1.5.3](01_lexical.md#153-compound-assignment) |
| `-` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `-=` | operator | [01_lexical.md §1.5.3](01_lexical.md#153-compound-assignment) |
| `.` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `..` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [02_types.md §2.1](02_types.md#21-integer-types); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `/` | operator | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [02_types.md §2.8](02_types.md#28-arithmetic-operations); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `/=` | operator | [01_lexical.md §1.5.4](01_lexical.md#154-comparison) |
| `:.N` | operator | [03_strings.md §3.4.1](03_strings.md#341-interpolation-expression-grammar) |
| `<` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `<=` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `<>` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.1](01_lexical.md#151-assignment-and-comparison); [02_types.md §2.4.2](02_types.md#242-ieee-float-types); [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `=` | operator | [01_lexical.md §1.5.1](01_lexical.md#151-assignment-and-comparison) |
| `==` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.1](01_lexical.md#151-assignment-and-comparison); [02_types.md §2.4.2](02_types.md#242-ieee-float-types); [06_contracts.md §6.1](06_contracts.md#61-syntax); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `>` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `>=` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `?` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [08_references.md §8.3](08_references.md#83-existence-check); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `@` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [08_references.md §8.1](08_references.md#81-the--operator) |
| `@T` | data type | [04_groups.md §4.1.1](04_groups.md#411-optional-reference-fields); [08_references.md §8.1](08_references.md#81-the--operator) |
| `[]` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [07_classes.md §7.1](07_classes.md#71-structure); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing) |
| `\|` | operator | [01_lexical.md §1.5.6](01_lexical.md#156-other); [05_union_types.md §5.1](05_union_types.md#51-syntax) |
| `_` | operator | [01_lexical.md §1.1.1](01_lexical.md#111-the-discard-sink-_) |
| `a` | keyword | [02_types.md §2.1](02_types.md#21-integer-types) |
| `add` | function | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `all x in xs: p`, `some x in xs: p` | operator | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `AllocationFailure` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `and` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `and` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.5](01_lexical.md#155-logical); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.3](09_expressions.md#93-short-circuit-evaluation) |
| `append` | function | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `Args` | data type | [library/args.md §17.13](library/args.md#1713-args) |
| `Args.arg` | function | [library/args.md §17.13](library/args.md#1713-args) |
| `Args.arg_count` | function | [library/args.md §17.13](library/args.md#1713-args) |
| `Args.args` | function | [library/args.md §17.13](library/args.md#1713-args) |
| `Args.program_name` | function | [library/args.md §17.13](library/args.md#1713-args) |
| `as` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `assert` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [11_functions.md §11.1.2](11_functions.md#1112-assertions) |
| `AssertError` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `at` | function | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing); [library/query.md §17.2](library/query.md#172-query) |
| `bit_and` | function | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits); [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `bit_not` | function | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits); [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `bit_or` | function | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits); [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `bit_xor` | function | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits); [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `Bits` | data type | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.add_with_carry` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.bit_and` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.bit_not` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.bit_or` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.bit_xor` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.CarryBit` | data type | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.leading_zeros` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.multiply_wide` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.shift_left` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.shift_right` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.subtract_with_borrow` | function | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.Word64` | data type | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Bits.Word64BitCount` | data type | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `Boolean` | data type | [00_general.md §0.5.1](00_general.md#051-value-domains); [02_types.md §2.7](02_types.md#27-boolean-type); [17_library.md §17.0](17_library.md#170-core) |
| `BoundedList` | data type | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `BoundedMap` | data type | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `BoundedPriorityQueue` | data type | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `BoundedSet` | data type | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `BoundedString` | data type | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `BuildManifest` | data type | [14_program.md §14.3](14_program.md#143-build-manifest); [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `BuildManifest.CteAllocationUnits` | data type | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `BuildManifest.CteSteps` | data type | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `BuildManifest.FaultExitCode` | data type | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest); [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `BuildManifest.MemoryDiscipline` | data type | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest); [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `BuildManifest.PanicSinkChoice` | data type | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `BuildManifest.ProviderBinding` | data type | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `Byte` | data type | [02_types.md §2.6](02_types.md#26-byte-type); [17_library.md §17.0](17_library.md#170-core) |
| `callback` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [16_gateways.md §16.4](16_gateways.md#164-callbacks) |
| `case` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [02_types.md §2.5](02_types.md#25-enumerations); [10_statements.md §10.2](10_statements.md#102-case) |
| `channel()` | function | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `Channel(T)` | data type | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `ChannelClosed` | data type | [13_concurrency.md §13.8.1](13_concurrency.md#1381-send-to-a-closed-channel); [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `class` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [07_classes.md §7.1](07_classes.md#71-structure) |
| `Clock` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Clock.elapsed` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Clock.local_zone` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Clock.mark` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Clock.monotonic_count` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `Clock.next_deadline` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Clock.now` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.3](library/clock.md#17143-timestamp-and-civil-time) |
| `Clock.rate_bound` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Clock.remaining` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Clock.sleep` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.4](library/clock.md#17144-waiting) |
| `Clock.sleep_until` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.4](library/clock.md#17144-waiting) |
| `Clock.sleep_until_timestamp` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.4](library/clock.md#17144-waiting) |
| `Clock.timer_granularity` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Clock.to_timestamp` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Clock.today` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Clock.wait_until` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.4](library/clock.md#17144-waiting) |
| `Clock.zone` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `ClockControl` | data type | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `ClockControl.advance` | function | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `ClockControl.set_timestamp` | function | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `ClockMocked` | data type | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `code` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint) |
| `CodePoint` | data type | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint); [17_library.md §17.0](17_library.md#170-core) |
| `CollectionIterator` | data type | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Comparable` | data type | [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts); [17_library.md §17.0](17_library.md#170-core) |
| `Concurrent` | data type | [library/concurrency.md §17.8.1](library/concurrency.md#1781-channel-and-concurrent) |
| `constructor` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [07_classes.md §7.4](07_classes.md#74-construction) |
| `contains` | function | [03_strings.md §3.7](03_strings.md#37-string-operations); [08_references.md §8.6.4](08_references.md#864-collections-with-optional-value-types) |
| `contains_key` | function | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `contract` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [06_contracts.md §6.1](06_contracts.md#61-syntax) |
| `Core` | data type | [12_packages.md §12.12](12_packages.md#1212-implicit-prelude) |
| `Count` | former built-in (free name since 2026-10-31) | [02_types.md §2.2](02_types.md#22-integral) |
| `count` | function | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations); [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `Crypto` | data type | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.aes_256_gcm_decrypt` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.aes_256_gcm_encrypt` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.chacha20_poly1305_decrypt` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.chacha20_poly1305_encrypt` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.constant_time_select` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.ed25519_keypair_from_seed` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.ed25519_sign` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.ed25519_verify` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.hkdf_sha256` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.hkdf_sha512` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.x25519_derive` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.x25519_keypair_from_seed` | function | ⚠ not formally defined — referenced in [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `deliver` | function | [15_panic.md §15.8.1](15_panic.md#1581-sink-contract-and-outcome) |
| `delta` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [02_types.md §2.4](02_types.md#24-real-types) |
| `difference` | function | [07_classes.md §7.8.5](07_classes.md#785-merge-and-set-operations) |
| `digits` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `Discrete` | data type | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.code` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.count` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.from_text` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.image` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.ordinal` | function | [02_types.md §2.10](02_types.md#210-type-conversions); [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.parse` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.pred` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.succ` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.to_text` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.try_parse` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.try_val` | function | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `Discrete.val` | function | [02_types.md §2.10](02_types.md#210-type-conversions); [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `DivisionByZero` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `DuplicateKey` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `Duration` | data type | [13_concurrency.md §13.4](13_concurrency.md#134-duration); [library/clock.md §17.14.1](library/clock.md#17141-duration) |
| `else` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [10_statements.md §10.1](10_statements.md#101-if) |
| `elsif` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [10_statements.md §10.1](10_statements.md#101-if) |
| `EmptyCollection` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `end` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [04_groups.md §4.1](04_groups.md#41-definition-and-initialisation); [06_contracts.md §6.1](06_contracts.md#61-syntax); [11_functions.md §11.1](11_functions.md#111-basic-syntax) |
| `end case` | keyword | [10_statements.md §10.2](10_statements.md#102-case) |
| `end for` | keyword | [10_statements.md §10.3](10_statements.md#103-loop) |
| `end if` | keyword | [10_statements.md §10.1](10_statements.md#101-if) |
| `end while` | keyword | [10_statements.md §10.3](10_statements.md#103-loop) |
| `ends_with` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `ensure` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `ensure none` | keyword | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `enumeration` | data type | [02_types.md §2.5](02_types.md#25-enumerations) |
| `Environment` | data type | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `Environment.env` | function | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `Environment.env_all` | function | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `Environment.env_or` | function | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `Environment.EnvEntry` | data type | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `equality_key` | function | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `Equatable` | data type | [06_contracts.md §6.1](06_contracts.md#61-syntax); [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts); [17_library.md §17.0](17_library.md#170-core) |
| `Err` | data type | [library/result.md §17.7](library/result.md#177-result-type) |
| `except` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.5.3](02_types.md#253-exclusion) |
| `exit` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `exit when` | keyword | [10_statements.md §10.3.2](10_statements.md#1032-exit-when) |
| `ExitCode` | data type | [14_program.md §14.1](14_program.md#141-entry-point); [17_library.md §17.0](17_library.md#170-core) |
| `external` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `f"..."` | keyword | [03_strings.md §3.4](03_strings.md#34-format-strings) |
| `FALSE` | keyword | [02_types.md §2.7](02_types.md#27-boolean-type) |
| `File` | data type | [library/file.md §17.11](library/file.md#1711-file) |
| `File.append_text` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.ByteCount` | data type | [library/file.md §17.11](library/file.md#1711-file) |
| `File.copy` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.create_directory` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.delete_file` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.directory_name` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.display_replacing` | function | [library/file.md §17.11.1](library/file.md#17111-operating-system-names) |
| `File.exists` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.extension` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.file_name` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.file_size` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.FileError` | data type | [library/file.md §17.11](library/file.md#1711-file) |
| `File.from_string` | function | [library/file.md §17.11.1](library/file.md#17111-operating-system-names) |
| `File.is_directory` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.is_file` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.join_path` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.list_directory` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.PATH_SEPARATOR` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.read_bytes` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.read_lines` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.read_text` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.rename` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.write_bytes` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `File.write_text` | function | [library/file.md §17.11](library/file.md#1711-file) |
| `fill` | function | [07_classes.md §7.8.3](07_classes.md#783-fill) |
| `find` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `for` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [04_groups.md §4.7](04_groups.md#47-type-annotations); [10_statements.md §10.3](10_statements.md#103-loop) |
| `ForeignFault` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types); [16_gateways.md §16.7](16_gateways.md#167-gateway-error-trapping); [library/result.md §17.7.2](library/result.md#1772-foreignfault) |
| `Format` | data type | [library/format.md §17.5](library/format.md#175-format) |
| `Format.DecimalPlaces` | data type | [library/format.md §17.5](library/format.md#175-format) |
| `Format.fixed` | function | [library/format.md §17.5](library/format.md#175-format) |
| `Format.to_string` | function | [library/format.md §17.5](library/format.md#175-format) |
| `Formattable` | data type | [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts); [17_library.md §17.0](17_library.md#170-core) |
| `from` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `function` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [06_contracts.md §6.1](06_contracts.md#61-syntax); [11_functions.md §11.1](11_functions.md#111-basic-syntax) |
| `gateway` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [12_packages.md §12.11.1](12_packages.md#12111-header-agreement); [13_concurrency.md §13.9](13_concurrency.md#139-implementation) |
| `get` | function | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `group` | data type | [04_groups.md §4](04_groups.md#4-groups) |
| `group` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [04_groups.md §4](04_groups.md#4-groups) |
| `Hardware` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.bit` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.bit_and` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.bit_not` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.bit_or` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.bit_xor` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.CInt` | data type | ⚠ not formally defined — referenced in [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Hardware.clear_bit` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.CLong` | data type | ⚠ not formally defined — referenced in [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Hardware.count_leading_zeros` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.count_ones` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.count_trailing_zeros` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.count_zeros` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.cpu_features` | function | ⚠ not formally defined — referenced in [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Hardware.decode` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Hardware.encode` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Hardware.Float32` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Float64` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Int16` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Int32` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Int64` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Int8` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Pointer` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Raw` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Hardware.rotate_left` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.rotate_right` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.set_bit` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.shift_left` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.shift_right` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Size` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.toggle_bit` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Uint16` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Uint32` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Uint64` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Uint8` | data type | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.Vec` | data type | [16_gateways.md §16.9.3](16_gateways.md#1693-simd-vector-types) |
| `Hardware.WORD_MAX_SIGNED` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.WORD_MAX_UNSIGNED` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.WORD_MIN_SIGNED` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hardware.WORD_SIZE` | function | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `Hash` | data type | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Hash.constant_time_equal` | function | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Hash.Digest` | data type | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Hash.hmac_256` | function | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Hash.sha_256` | function | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Hash.sha_512` | function | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Hash.to_hex` | function | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `Html` | data type | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.Document` | data type | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.find_all_elements` | function | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.find_by_attribute` | function | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.find_by_class` | function | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.find_first` | function | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.HtmlElement` | data type | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.Node` | data type | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.parse` | function | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.ParseResult` | data type | [library/html.md §17.23](library/html.md#1723-html) |
| `Html.text_of` | function | [library/html.md §17.23](library/html.md#1723-html) |
| `if` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [10_statements.md §10.1](10_statements.md#101-if) |
| `implements` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (not a keyword) |
| `implies` | operator | [01_lexical.md §1.5.5](01_lexical.md#155-logical); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.4.1](09_expressions.md#941-implication) |
| `impure` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `in` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `in` | operator | [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `includes` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `index_of` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `IndexOutOfRange` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `Integer` | data type | [00_general.md §0.5.1](00_general.md#051-value-domains) |
| `integer range type` | data type | [02_types.md §2.1](02_types.md#21-integer-types) |
| `Integral` | data type | [02_types.md §2.2](02_types.md#22-integral); [17_library.md §17.0](17_library.md#170-core) |
| `internal` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [12_packages.md §12.2](12_packages.md#122-visibility-zones) |
| `intersect` | function | [07_classes.md §7.8.5](07_classes.md#785-merge-and-set-operations) |
| `invariant` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [10_statements.md §10.3.4](10_statements.md#1034-loop-bounds-and-invariants) |
| `Io` | data type | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.has_input` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.print` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.print_error` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.print_error_line` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.print_line` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.read_char` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `Io.read_line` | function | [library/io.md §17.10](library/io.md#1710-io) |
| `is` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [02_types.md §2.1](02_types.md#21-integer-types); [06_contracts.md §6.1](06_contracts.md#61-syntax); [11_functions.md §11.1](11_functions.md#111-basic-syntax) |
| `is exported` | keyword | [16_gateways.md §16.8](16_gateways.md#168-c-export-gateway-functions) |
| `is external` | keyword | [11_functions.md §11.1](11_functions.md#111-basic-syntax); [13_concurrency.md §13.9](13_concurrency.md#139-implementation) |
| `is external "lib" "sym"` | keyword | [16_gateways.md §16.3.1](16_gateways.md#1631-binding-syntax) |
| `is intrinsic` | keyword | [11_functions.md §11.1](11_functions.md#111-basic-syntax); [16_gateways.md §16.9](16_gateways.md#169-llvm-intrinsics-is-intrinsic) |
| `is separate` | keyword | [11_functions.md §11.1.3](11_functions.md#1113-separate-bodies-is-separate) |
| `is_complete` | function | [13_concurrency.md §13.2.3](13_concurrency.md#1323-joining-and-killing) |
| `Iterable` | data type | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort); [17_library.md §17.0](17_library.md#170-core) |
| `Iterator` | data type | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort); [17_library.md §17.0](17_library.md#170-core) |
| `iterator` | function | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `join` | function | [03_strings.md §3.7](03_strings.md#37-string-operations); [13_concurrency.md §13.2.3](13_concurrency.md#1323-joining-and-killing) |
| `join_all` | function | [13_concurrency.md §13.2.3](13_concurrency.md#1323-joining-and-killing) |
| `Json` | data type | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.get_bool` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.get_element` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.get_member` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.get_number` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.get_string` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.is_null` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.json_count` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.JsonValue` | data type | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.parse` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.ParseResult` | data type | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.to_json` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `Json.to_json_pretty` | function | [library/json.md §17.25](library/json.md#1725-json) |
| `keys` | function | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `KeyValue` | data type | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `kill` | function | [13_concurrency.md §13.2.3](13_concurrency.md#1323-joining-and-killing) |
| `layout` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [16_gateways.md §16.11](16_gateways.md#1611-layouts) |
| `Layout` | data type | [library/layout.md §17.32](library/layout.md#1732-layout) |
| `Layout.decode` | function | [library/layout.md §17.32](library/layout.md#1732-layout); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Layout.encode` | function | [library/layout.md §17.32](library/layout.md#1732-layout); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Layout.LayoutDecodeError` | data type | [library/layout.md §17.32](library/layout.md#1732-layout); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Layout.LayoutEncodeError` | data type | [library/layout.md §17.32](library/layout.md#1732-layout); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `Layout.LayoutFailure` | data type | [library/layout.md §17.32](library/layout.md#1732-layout); [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `LeapSeconds` | data type | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `LeapSeconds.ENTRIES` | function | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `LeapSeconds.LeapEntry` | data type | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `LeapSeconds.TABLE_VERSION` | function | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `LeapSeconds.TaiMinusUtc` | data type | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `LeapSeconds.UtcDayNumber` | data type | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `left` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `List` | data type | [07_classes.md §7.8](07_classes.md#78-collections); [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.append` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.clear` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.contains` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.count` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.first` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.first_position` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.get` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.index_of` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.insert` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.is_empty` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.iterator` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.last` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.last_position` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.merge` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.prepend` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `List.remove` | function | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `ListIterator` | data type | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `main` | keyword | [14_program.md §14.1](14_program.md#141-entry-point) |
| `MANIFEST` | keyword | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `Map` | data type | [07_classes.md §7.8](07_classes.md#78-collections); [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.clear` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.contains_key` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.count` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.get` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.is_empty` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.iterator` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.keys` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.merge` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.put` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.remove` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Map.values` | function | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `Match` | data type | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Match.format` | function | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Match.group` | function | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Match.groups` | function | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Match.length` | function | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Match.matched` | function | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Match.position` | function | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `Math` | data type | [library/math.md §17.4](library/math.md#174-math) |
| `Math.abs` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.acos` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.asin` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.atan` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.atan2` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.cbrt` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.ceil` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.clamp` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.cos` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.EULER` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.exp` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.floor` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.fma` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.ln` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.log10` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.log2` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.max` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.min` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.PI` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.power` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.quotient` | function | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder); [library/math.md §17.4](library/math.md#174-math) |
| `Math.remainder` | function | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic); [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder); [library/math.md §17.4](library/math.md#174-math) |
| `Math.round` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.Rounding` | data type | [library/math.md §17.4](library/math.md#174-math) |
| `Math.sign` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.sin` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.sqrt` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.tan` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.TAU` | function | [library/math.md §17.4](library/math.md#174-math) |
| `Math.truncate` | function | [library/math.md §17.4](library/math.md#174-math) |
| `MAX_LENGTH` | named number | [07_classes.md §7.8](07_classes.md#78-collections); [17_library.md §17.0](17_library.md#170-core) |
| `Memory` | data type | [library/memory.md §17.9](library/memory.md#179-memory) |
| `Memory.ref_equals` | function | [library/memory.md §17.9](library/memory.md#179-memory) |
| `merge` | function | [07_classes.md §7.8.5](07_classes.md#785-merge-and-set-operations) |
| `midpoint` | function | [02_types.md §2.13](02_types.md#213-position-types) |
| `mutable` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [11_functions.md §11.8.3](11_functions.md#1183-mutable-parameters-and-captures-forbidden-on-yield-functions) |
| `named number` | data type | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `NanProduced` | data type | not a Brava type: NaN is proven absent, [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `Net` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.ByteCount` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.connect` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.http_delete` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.http_get` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.http_post` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.http_put` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.HttpResponse` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.HttpStatus` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.NetError` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.Port` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.resolve` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.TcpConnection` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.TcpListener` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.UdpDatagram` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `Net.UdpSocket` | data type | [library/net.md §17.12](library/net.md#1712-net) |
| `next` | function | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort); [02_types.md §2.13](02_types.md#213-position-types) |
| `next` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [10_statements.md §10.3.3](10_statements.md#1033-next-when) |
| `next when` | keyword | [10_statements.md §10.3.3](10_statements.md#1033-next-when) |
| `NONE` | data type | [08_references.md §8.2](08_references.md#82-none) |
| `NONE` | keyword | [04_groups.md §4.1.1](04_groups.md#411-optional-reference-fields); [08_references.md §8.2](08_references.md#82-none) |
| `not` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.5](01_lexical.md#155-logical); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.4](09_expressions.md#94-mixing-boolean-operators) |
| `Ok` | data type | [library/result.md §17.7](library/result.md#177-result-type) |
| `or` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.5](01_lexical.md#155-logical); [05_union_types.md §5.5](05_union_types.md#55-distinction-of--and-or); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.3](09_expressions.md#93-short-circuit-evaluation) |
| `order_key` | function | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `OsName` | data type | [16_gateways.md §16.3.2](16_gateways.md#1632-type-marshalling); [library/file.md §17.11.1](library/file.md#17111-operating-system-names) |
| `others` | keyword | [10_statements.md §10.2](10_statements.md#102-case) |
| `overflow` | keyword | [16_gateways.md §16.4.6](16_gateways.md#1646-callback-overflow-policy) |
| `package` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [12_packages.md §12.1](12_packages.md#121-structure) |
| `pad_left` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `pad_right` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `Panic` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `panic` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [15_panic.md §15.1](15_panic.md#151-panic) |
| `Panic.AllocationFailure` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.AssertError` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.AssertKind` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.ChannelClosed` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.ChannelDirection` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.console_sink` | function | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.crash_dump_sink` | function | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.CrashDumpConfig` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.DivisionByZero` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.EmptyCollection` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.event_log_sink` | function | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.ForeignFault` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.IndexOutOfRange` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.mail_sink` | function | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.MailSinkConfig` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.PanicIndex` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.PanicInfo` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.PanicRecord` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.PlatformCode` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.RangeOverflow` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.register` | function | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle); [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.silent_sink` | function | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkHandle` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkOptions` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkOutcome` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkPriority` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkReleaseFailed` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkResult` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SinkTimeout` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.SmtpPort` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.StackExhausted` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `Panic.StepZero` | data type | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `panic_to` | keyword | [13_concurrency.md §13.2.4](13_concurrency.md#1324-panic-propagation-panic_to) |
| `PanicInfo` | data type | [15_panic.md §15.2](15_panic.md#152-panicinfo) |
| `PanicRecord` | data type | [13_concurrency.md §13.2.4](13_concurrency.md#1324-panic-propagation-panic_to); [15_panic.md §15.8.2](15_panic.md#1582-the-panicrecord) |
| `panics` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [11_functions.md §11.1.3](11_functions.md#1113-separate-bodies-is-separate); [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `PanicSinkChoice` | data type | [14_program.md §14.3.1](14_program.md#1431-panic-sink-selection) |
| `Parse` | data type | [library/parse.md §17.22](library/parse.md#1722-parse) |
| `Parse.build` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.BuiltParser` | data type | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parse.contains` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.DECIMAL` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.DIGITS` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.find` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.find_after` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.find_all` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.format_error` | function | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `Parse.INTEGER` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.LINE` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.matches` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.parse` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.ParseBuildError` | data type | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `Parse.ParseBuildErrorKind` | data type | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `Parse.replace_all` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.replace_first` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.sample` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.SPACES` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.split` | function | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `Parse.TextOffset` | data type | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `ParseError` | data type | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `Parser` | data type | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.any_char` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.any_char_all` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.between` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.boundary_of` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.capture` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.char` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.char_range` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.choice` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.combine` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.either` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.finish` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.format` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.line_end` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.line_start` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.map` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.member_of` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.none_of` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.one_of` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.one_or_more` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.optional` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.repeat` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.rule` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert); [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `Parser.separated_by` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.skip_left` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.skip_right` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.start` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.text` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.whitespace` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `Parser.zero_or_more` | function | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `pi` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.14.1](02_types.md#2141-units) |
| `Platform` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.Architecture` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.ARCHITECTURE` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.ByteSize` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.CACHE_LINE_BYTES` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.DMA_COHERENT` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.Endian` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.ENDIAN` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.FILENAME_CASE_SENSITIVE` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.HAS_AES_NI` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.HAS_AVX2` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.HAS_AVX512` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.HAS_NEON` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.LINE_ENDING` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.MAX_PATH_BYTES` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.OperatingSystem` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.OS` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.PAGE_BYTES` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Platform.PATH_SEPARATOR` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Position` | data type | [02_types.md §2.13](02_types.md#213-position-types) |
| `previous` | function | [02_types.md §2.13](02_types.md#213-position-types) |
| `PriorityQueue` | data type | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `PriorityQueue.count` | function | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `PriorityQueue.dequeue` | function | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `PriorityQueue.enqueue` | function | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `PriorityQueue.is_empty` | function | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `PriorityQueue.peek` | function | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `PriorityQueue.priority_queue` | function | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `private` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [07_classes.md §7.1](07_classes.md#71-structure); [12_packages.md §12.2](12_packages.md#122-visibility-zones) |
| `provides` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `Pseudorandom.Generator` | data type | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Pseudorandom.generator` | function | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Pseudorandom.next_boolean` | function | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Pseudorandom.next_count` | function | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Pseudorandom.next_real` | function | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Pseudorandom.next_u64` | function | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `public` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [07_classes.md §7.1](07_classes.md#71-structure); [12_packages.md §12.2](12_packages.md#122-visibility-zones) |
| `put` | function | [00_general.md §0.3.1](00_general.md#031-mutable-bindings); [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `Query` | data type | [library/query.md §17.2](library/query.md#172-query) |
| `Query.all` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.any` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.average` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.chunk` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.contains` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.count` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.difference` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.distinct` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.distinct_by` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.first` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.first_or` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.flat_map` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.group_by` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.indexed` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.intersect` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.last` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.last_or` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.max` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.max_by` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.min` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.min_by` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.order_by` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.pairs` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.reduce` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.reverse` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.select` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.single` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.single_or` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.skip` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.skip_while` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.sum` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.take` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.take_while` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.then_by` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.to_collection` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.to_list` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.to_set` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.union` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.where` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.windows` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Query.zip` | function | [library/query.md §17.2](library/query.md#172-query) |
| `Random` | data type | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Random.EntropyUnavailable` | data type | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Random.system_entropy` | function | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `Range` | data type | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `RangeOverflow` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `Real` | data type | [17_library.md §17.0](17_library.md#170-core) |
| `Real.is_close` | function | [01_lexical.md §1.5.4](01_lexical.md#154-comparison) |
| `receive` | function | [13_concurrency.md §13.1](13_concurrency.md#131-channels); [13_concurrency.md §13.8.2](13_concurrency.md#1382-receive-from-a-closed-channel) |
| `Releasable` | data type | [06_contracts.md §6.1](06_contracts.md#61-syntax); [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts); [15_panic.md §15.4](15_panic.md#154-with); [17_library.md §17.0](17_library.md#170-core) |
| `release` | function | [06_contracts.md §6.1](06_contracts.md#61-syntax); [15_panic.md §15.4](15_panic.md#154-with) |
| `remove` | function | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `repeat` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `replace` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `require` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `require none` | keyword | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `respond` | function | [16_gateways.md §16.4.3.1](16_gateways.md#16431-the-respond-built-in) |
| `respond` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `Result` | data type | [library/result.md §17.7](library/result.md#177-result-type) |
| `Result(T, E)` | data type | [15_panic.md §15.7](15_panic.md#157-result-type-and-the-panicresult-distinction) |
| `return` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [06_contracts.md §6.2](06_contracts.md#62-default-implementations); [11_functions.md §11.10](11_functions.md#1110-return-and-panic-on-all-paths) |
| `right` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `scale` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.15.1](02_types.md#2151-points-and-scales) |
| `select` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [13_concurrency.md §13.3](13_concurrency.md#133-select) |
| `send` | function | [13_concurrency.md §13.1](13_concurrency.md#131-channels); [13_concurrency.md §13.8.1](13_concurrency.md#1381-send-to-a-closed-channel) |
| `Sendable` | data type | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `Set` | data type | [07_classes.md §7.8](07_classes.md#78-collections); [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.add` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.clear` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.contains` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.count` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.difference` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.intersect` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.is_empty` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.iterator` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.merge` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Set.remove` | function | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `SetIterator` | data type | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `Severity` | data type | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `shift_left` | function | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits); [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `shift_right` | function | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits); [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `SinkHandle` | data type | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle) |
| `SinkHandle.release` | function | [15_panic.md §15.9.4](15_panic.md#1594-release-semantics); [library/panic.md §17.26](library/panic.md#1726-panic) |
| `SinkOptions` | data type | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle) |
| `SinkOutcome` | data type | [15_panic.md §15.8.1](15_panic.md#1581-sink-contract-and-outcome) |
| `SinkReleaseFailed` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types); [15_panic.md §15.9.4](15_panic.md#1594-release-semantics) |
| `SinkResult` | data type | [15_panic.md §15.8.1](15_panic.md#1581-sink-contract-and-outcome) |
| `SinkTimeout` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types); [15_panic.md §15.8.5](15_panic.md#1585-sink-panic-and-timeout) |
| `sleep` | function | [13_concurrency.md §13.6](13_concurrency.md#136-sleep) |
| `slice` | function | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing); [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `split` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `StackExhausted` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `starts_with` | function | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `step` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [10_statements.md §10.3.1](10_statements.md#1031-step) |
| `StepZero` | data type | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `String` | data type | [00_general.md §0.5.1](00_general.md#051-value-domains); [01_lexical.md §1.4](01_lexical.md#14-character-values); [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points); [17_library.md §17.0](17_library.md#170-core) |
| `StringOps` | data type | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `subtype` | data type | [02_types.md §2.3](02_types.md#23-subtypes--unified-type-x-is--syntax) |
| `Task` | data type | [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task(T)` | data type | [13_concurrency.md §13.2.2](13_concurrency.md#1322-starting-a-task) |
| `Task.detach` | function | [13_concurrency.md §13.2.2](13_concurrency.md#1322-starting-a-task); [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task.is_complete` | function | [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task.join` | function | [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task.join_all` | function | [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task.kill` | function | [13_concurrency.md §13.5](13_concurrency.md#135-kill-mechanism); [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task.scope` | function | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation); [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `Task.start` | function | [13_concurrency.md §13.2.2](13_concurrency.md#1322-starting-a-task); [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `TaskCancelled` | data type | [13_concurrency.md §13.5.2](13_concurrency.md#1352-taskcancelled); [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `TaskScope` | data type | [13_concurrency.md §13.2](13_concurrency.md#132-task-package) |
| `TcpConnection.receive` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `TcpConnection.release` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `TcpConnection.send` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `TcpListener.accept` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `TcpListener.listen` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `TcpListener.release` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `Testing` | data type | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert_equal` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert_false` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert_near` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert_not_equal` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert_panics` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.assert_true` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.fail` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `Testing.skip` | function | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `TextPosition` | data type | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `Time.add_days` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.convert` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Date` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.date` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.day_of_week` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.DayOffset` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.DayOfMonth` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.DayOfWeek` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.days` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.days_between` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.days_in_month` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Duration` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.1](library/clock.md#17141-duration) |
| `Time.DurationCount` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.from_seconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.from_tai_microseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.from_tai_seconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.from_utc` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.from_utc_microseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.HourOfDay` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.hours` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.in_civil_range` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Instant` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Time.InstantCount` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.is_dst` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.is_leap_year` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.is_negative` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.is_reading` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `Time.is_valid_utc` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.magnitude` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.MicrosecondOfSecond` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.microseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.milliseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.MinuteOfHour` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.minutes` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Month` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.offset` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.parse_date` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.parse_time` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.parse_timestamp` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.RatePpm` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.SecondOfMinute` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.seconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.signed_microseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.SignedDuration` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.1](library/clock.md#17141-duration) |
| `Time.SignedDurationCount` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.tai_microseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.tai_seconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.tai_subsecond` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.TaiSecondCount` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.time` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.TimeOfDay` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Timestamp` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock); [library/clock.md §17.14.3](library/clock.md#17143-timestamp-and-civil-time) |
| `Time.timestamp` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.TimestampCount` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.to_utc` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.total_microseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.utc` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.UtcOffset` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.whole_milliseconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.whole_seconds` | function | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Year` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.Zone` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.ZoneRule` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.ZoneSecond` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `Time.ZoneShift` | data type | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `timeout` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `timeout()` | function | [13_concurrency.md §13.3.2](13_concurrency.md#1332-timeout) |
| `to` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.14.4](02_types.md#2144-conversion-between-units); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `to_list` | function | [09_expressions.md §9.6.4](09_expressions.md#964-lazy-evaluation) |
| `to_string` | function | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `TRUE` | keyword | [02_types.md §2.7](02_types.md#27-boolean-type) |
| `try` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [15_panic.md §15.3](15_panic.md#153-try) |
| `try_receive` | function | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `try_send` | function | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `type` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [02_types.md §2.1](02_types.md#21-integer-types) |
| `UdpSocket.bind` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `UdpSocket.open` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `UdpSocket.receive_from` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `UdpSocket.release` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `UdpSocket.send_to` | function | [library/net.md §17.12](library/net.md#1712-net) |
| `union type` | data type | [05_union_types.md §5](05_union_types.md#5-union-types) |
| `unit` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) (contextual); [02_types.md §2.14.1](02_types.md#2141-units); [02_types.md §2.14.2](02_types.md#2142-quantity-types) |
| `UniversalInteger` | data type | [02_types.md §2.2](02_types.md#22-integral); [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `use` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [12_packages.md §12.4](12_packages.md#124-importing) |
| `Utf8` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.ACCEPT` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.byte_length` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.ByteOffset` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.ByteWidth` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.char_count` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.decode` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.decode_at` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.decode_replacing` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.Decoded` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.DecodeError` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.DecodeErrorKind` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.encode` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.encode_code_point` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.encoded_length` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.INITIAL_STATE` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.is_noncharacter` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.iterate` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.iterate_lossy` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.REJECT` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.try_char_count` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.try_decode_at` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.validate` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.validate_streaming` | function | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Utf8.ValidatorState` | data type | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `Uuid` | data type | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `Uuid.NIL` | function | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `Uuid.parse` | function | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `Uuid.to_string` | function | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `Uuid.uuid` | function | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `values` | function | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `when` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [02_types.md §2.5](02_types.md#25-enumerations); [10_statements.md §10.2](10_statements.md#102-case) |
| `when others` | keyword | [02_types.md §2.5](02_types.md#25-enumerations); [15_panic.md §15.3](15_panic.md#153-try) |
| `when panic` | keyword | [15_panic.md §15.3](15_panic.md#153-try) |
| `when timeout` | keyword | [13_concurrency.md §13.3.2](13_concurrency.md#1332-timeout) |
| `where` | function | [09_expressions.md §9.6](09_expressions.md#96-query-chains) |
| `while` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [10_statements.md §10.3](10_statements.md#103-loop) |
| `with` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [15_panic.md §15.4](15_panic.md#154-with) |
| `all x in xs: p`, `some x in xs: p` | operator | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `Xml` | data type | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.find_all_elements` | function | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.find_by_attribute` | function | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.find_first` | function | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.Node` | data type | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.parse` | function | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.ParseResult` | data type | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.Prolog` | data type | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.text_of` | function | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.XmlDocument` | data type | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `Xml.XmlElement` | data type | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `xor` | operator | [00_general.md §0.5.2](00_general.md#052-operator-denotation); [01_lexical.md §1.5.5](01_lexical.md#155-logical); [09_expressions.md §9.1](09_expressions.md#91-operator-precedence); [09_expressions.md §9.3](09_expressions.md#93-short-circuit-evaluation) |
| `yield` | keyword | [01_lexical.md §1.6](01_lexical.md#16-reserved-words); [11_functions.md §11.8](11_functions.md#118-yield) |
| `yield from` | keyword | [11_functions.md §11.8.2](11_functions.md#1182-yield-from) |

## 2. Not formally defined

Items used or named in the spec with no formal definition site.

| Item | Category | Referenced in |
|---|---|---|
| `Crypto.aes_256_gcm_decrypt` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.aes_256_gcm_encrypt` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.chacha20_poly1305_decrypt` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.chacha20_poly1305_encrypt` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.constant_time_select` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.ed25519_keypair_from_seed` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.ed25519_sign` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.ed25519_verify` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.hkdf_sha256` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.hkdf_sha512` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.x25519_derive` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Crypto.x25519_keypair_from_seed` | function | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `Hardware.CInt` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Hardware.CLong` | data type | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `Hardware.cpu_features` | function | [library/platform.md §17.27](library/platform.md#1727-platform) |

## 3. Rules

Generated from 1815 rule markers by `python tools/crossref_gen.py`.
Each rule links to its defining section.

| Rule | Defined at |
|---|---|
| `R-00-DECIMAL-1` | [00_general.md §0.6](00_general.md#06-decimal-and-approximate-arithmetic) |
| `R-00-DECIMAL-2` | [00_general.md §0.6](00_general.md#06-decimal-and-approximate-arithmetic) |
| `R-00-DECIMAL-3` | [00_general.md §0.6](00_general.md#06-decimal-and-approximate-arithmetic) |
| `R-00-DOMAIN-1` | [00_general.md §0.5.1](00_general.md#051-value-domains) |
| `R-00-EXAMPLES-1` | [00_general.md §0.9](00_general.md#09-examples-in-this-specification) |
| `R-00-IMMUT-1` | [00_general.md §0.3](00_general.md#03-immutability) |
| `R-00-IMMUT-2` | [00_general.md §0.3](00_general.md#03-immutability) |
| `R-00-IMMUT-3` | [00_general.md §0.3](00_general.md#03-immutability) |
| `R-00-INDEX-1` | [00_general.md §0.5.4](00_general.md#054-positions-and-indexing) |
| `R-00-INDEX-2` | [00_general.md §0.5.4](00_general.md#054-positions-and-indexing) |
| `R-00-INPUT-1` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-INPUT-2` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-INPUT-3` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-INPUT-4` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-INPUT-5` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-INPUT-6` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-INPUT-7` | [00_general.md §0.10](00_general.md#010-hostile-input) |
| `R-00-MUTABLE-11` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-13` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-15` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-16` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-17` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-18` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-19` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-20` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-21` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-22` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-23` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-4` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-5` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-6` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-7` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-8` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-MUTABLE-9` | [00_general.md §0.3.1](00_general.md#031-mutable-bindings) |
| `R-00-NOC-1` | [00_general.md §0.8](00_general.md#08-native-code-in-the-brava-process) |
| `R-00-PERF-1` | [00_general.md §0.4](00_general.md#04-performance-as-a-compiler-responsibility) |
| `R-00-PERF-2` | [00_general.md §0.4.1](00_general.md#041-cpu-parallelism) |
| `R-00-PERF-3` | [00_general.md §0.4](00_general.md#04-performance-as-a-compiler-responsibility) |
| `R-00-PERF-4` | [00_general.md §0.4](00_general.md#04-performance-as-a-compiler-responsibility) |
| `R-00-PERF-5` | [00_general.md §0.4](00_general.md#04-performance-as-a-compiler-responsibility) |
| `R-00-PERF-6` | [00_general.md §0.4](00_general.md#04-performance-as-a-compiler-responsibility) |
| `R-00-PURITY-1` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-PURITY-2` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-PURITY-3` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-PURITY-4` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-PURITY-5` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-PURITY-6` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-PURITY-7` | [00_general.md §0.2](00_general.md#02-purity-boundary) |
| `R-00-REALPOW-1` | [00_general.md §0.6](00_general.md#06-decimal-and-approximate-arithmetic) |
| `R-00-REALPOW-2` | [00_general.md §0.6](00_general.md#06-decimal-and-approximate-arithmetic) |
| `R-00-REPR-1` | [00_general.md §0.5.3](00_general.md#053-representation-correctness) |
| `R-00-REPR-2` | [00_general.md §0.5.3](00_general.md#053-representation-correctness) |
| `R-00-SEM_ARITH-1` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-SEM_BOOL-1` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-SEM_COMPOSE-1` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-SEM_EQ-1` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-SEM_EQ-2` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-SEM_ORDER-1` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-SEM_ORDER-2` | [00_general.md §0.5.2](00_general.md#052-operator-denotation) |
| `R-00-STMT_BOUND-1` | [00_general.md §0.7](00_general.md#07-statement-boundaries) |
| `R-00-STMT_BOUND-2` | [00_general.md §0.7](00_general.md#07-statement-boundaries) |
| `R-00-TIER-1` | [00_general.md §0.2.2](00_general.md#022-tiers-core-and-gateway) |
| `R-00-TIER-2` | [00_general.md §0.2.2](00_general.md#022-tiers-core-and-gateway) |
| `R-00-TIER-3` | [00_general.md §0.2.2](00_general.md#022-tiers-core-and-gateway) |
| `R-00-TIER-4` | [00_general.md §0.2.2](00_general.md#022-tiers-core-and-gateway) |
| `R-00-TIER-5` | [00_general.md §0.2.2](00_general.md#022-tiers-core-and-gateway) |
| `R-00-VERIFY-1` | [00_general.md §0.1](00_general.md#01-verifiability) |
| `R-00-VERIFY-10` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-11` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-2` | [00_general.md §0.1](00_general.md#01-verifiability) |
| `R-00-VERIFY-3` | [00_general.md §0.1](00_general.md#01-verifiability) |
| `R-00-VERIFY-4` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-5` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-6` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-7` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-8` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-00-VERIFY-9` | [00_general.md §0.1.1](00_general.md#011-proof-of-absence-of-logic-panics) |
| `R-01-BITS_PKG-1` | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits) |
| `R-01-BITS_PKG-2` | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits) |
| `R-01-BITS_PKG-3` | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits) |
| `R-01-BITS_PKG-4` | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits) |
| `R-01-BITS_PKG-5` | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits) |
| `R-01-BITS_PKG-6` | [01_lexical.md §1.5.7](01_lexical.md#157-bitwise-operations-package-bits) |
| `R-01-CHAR_STR-2` | [01_lexical.md §1.4](01_lexical.md#14-character-values) |
| `R-01-CHAR_STR-5` | [01_lexical.md §1.4](01_lexical.md#14-character-values) |
| `R-01-CHAR_STR-6` | [01_lexical.md §1.4](01_lexical.md#14-character-values) |
| `R-01-COMMENT-1` | [01_lexical.md §1.2](01_lexical.md#12-comments) |
| `R-01-COMMENT-2` | [01_lexical.md §1.2](01_lexical.md#12-comments) |
| `R-01-COMMENT-3` | [01_lexical.md §1.2](01_lexical.md#12-comments) |
| `R-01-CONTEXTUAL-1` | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `R-01-DISCARD-1` | [01_lexical.md §1.1.1](01_lexical.md#111-the-discard-sink-_) |
| `R-01-DISCARD-2` | [01_lexical.md §1.1.1](01_lexical.md#111-the-discard-sink-_) |
| `R-01-DISCARD-3` | [01_lexical.md §1.1.1](01_lexical.md#111-the-discard-sink-_) |
| `R-01-DISCARD-4` | [01_lexical.md §1.1.1](01_lexical.md#111-the-discard-sink-_) |
| `R-01-DISCARD-5` | [01_lexical.md §1.1.1](01_lexical.md#111-the-discard-sink-_) |
| `R-01-IDENT_CASE-1` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-10` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-11` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-12` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-13` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-2` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-7` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-IDENT_CASE-8` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-NEQ-1` | [01_lexical.md §1.5.1](01_lexical.md#151-assignment-and-comparison) |
| `R-01-NUMLIT_BIN-1` | [01_lexical.md §1.3.3](01_lexical.md#133-binary-literals) |
| `R-01-NUMLIT_DEC-1` | [01_lexical.md §1.3.1](01_lexical.md#131-decimal-literals) |
| `R-01-NUMLIT_DEC-2` | [01_lexical.md §1.3.1](01_lexical.md#131-decimal-literals) |
| `R-01-NUMLIT_DEC-3` | [01_lexical.md §1.3.1](01_lexical.md#131-decimal-literals) |
| `R-01-NUMLIT_DEC-4` | [01_lexical.md §1.3.1](01_lexical.md#131-decimal-literals) |
| `R-01-NUMLIT_GROUP-1` | [01_lexical.md §1.3](01_lexical.md#13-numeric-literals) |
| `R-01-NUMLIT_GROUP-2` | [01_lexical.md §1.3](01_lexical.md#13-numeric-literals) |
| `R-01-NUMLIT_HEX-1` | [01_lexical.md §1.3.2](01_lexical.md#132-hexadecimal-literals) |
| `R-01-NUMLIT_HEX-2` | [01_lexical.md §1.3.2](01_lexical.md#132-hexadecimal-literals) |
| `R-01-NUMLIT_HEX-3` | [01_lexical.md §1.3.2](01_lexical.md#132-hexadecimal-literals) |
| `R-01-NUMLIT_HEX-4` | [01_lexical.md §1.3.2](01_lexical.md#132-hexadecimal-literals) |
| `R-01-NUMLIT_OCT-1` | [01_lexical.md §1.3.4](01_lexical.md#134-octal-literals) |
| `R-01-NUMLIT_TYPE-1` | [01_lexical.md §1.3.5](01_lexical.md#135-literal-typing) |
| `R-01-NUMLIT_TYPE-2` | [01_lexical.md §1.3.5](01_lexical.md#135-literal-typing) |
| `R-01-NUMLIT_TYPE-3` | [01_lexical.md §1.3.5](01_lexical.md#135-literal-typing) |
| `R-01-NUMLIT_TYPE-4` | [01_lexical.md §1.3.5](01_lexical.md#135-literal-typing) |
| `R-01-NUMLIT_TYPE-5` | [01_lexical.md §1.3.5](01_lexical.md#135-literal-typing) |
| `R-01-NUMLIT_TYPE-6` | [01_lexical.md §1.3.5](01_lexical.md#135-literal-typing) |
| `R-01-OP_ARITH-1` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ARITH-2` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ARITH-3` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ARITH-4` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ARITH-5` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ARITH-6` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ARITH-7` | [01_lexical.md §1.5.2](01_lexical.md#152-arithmetic) |
| `R-01-OP_ASSIGN-1` | [01_lexical.md §1.5.1](01_lexical.md#151-assignment-and-comparison) |
| `R-01-OP_BOOL-1` | [01_lexical.md §1.5.5](01_lexical.md#155-logical) |
| `R-01-OP_BOOL-2` | [01_lexical.md §1.5.5](01_lexical.md#155-logical) |
| `R-01-OP_BOOL-3` | [01_lexical.md §1.5.5](01_lexical.md#155-logical) |
| `R-01-OP_BOOL-4` | [01_lexical.md §1.5.5](01_lexical.md#155-logical) |
| `R-01-OP_CHAIN-1` | [01_lexical.md §1.5.4](01_lexical.md#154-comparison) |
| `R-01-OP_COMPOUND-6` | [01_lexical.md §1.5.3](01_lexical.md#153-compound-assignment) |
| `R-01-OP_FLOAT_EQ-1` | [01_lexical.md §1.5.4](01_lexical.md#154-comparison) |
| `R-01-OP_OVERLOAD-1` | [01_lexical.md §1.5.8](01_lexical.md#158-overloadable-operators) |
| `R-01-OP_OVERLOAD-2` | [01_lexical.md §1.5.8](01_lexical.md#158-overloadable-operators) |
| `R-01-OP_SYMBOL-1` | [01_lexical.md §1.5.6](01_lexical.md#156-other) |
| `R-01-REMOVED-1` | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `R-01-RESERVED-1` | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `R-01-RESERVED-2` | [01_lexical.md §1.6](01_lexical.md#16-reserved-words) |
| `R-01-SHORT_NAME-1` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-SHORT_NAME-2` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-01-SKELETON-1` | [01_lexical.md §1.1.2](01_lexical.md#112-name-skeletons) |
| `R-01-SKELETON-2` | [01_lexical.md §1.1.2](01_lexical.md#112-name-skeletons) |
| `R-01-SKELETON-3` | [01_lexical.md §1.1.2](01_lexical.md#112-name-skeletons) |
| `R-01-SKELETON-4` | [01_lexical.md §1.1.2](01_lexical.md#112-name-skeletons) |
| `R-01-STMT_BOUND-1` | [01_lexical.md §1.7](01_lexical.md#17-statement-boundaries) |
| `R-01-STMT_BOUND-2` | [01_lexical.md §1.7](01_lexical.md#17-statement-boundaries) |
| `R-01-STMT_BOUND-3` | [01_lexical.md §1.7](01_lexical.md#17-statement-boundaries) |
| `R-01-STMT_BOUND-4` | [01_lexical.md §1.7](01_lexical.md#17-statement-boundaries) |
| `R-01-UNDERSCORE-1` | [01_lexical.md §1.1](01_lexical.md#11-naming-conventions) |
| `R-02-ARITH-1` | [02_types.md §2.8](02_types.md#28-arithmetic-operations) |
| `R-02-ARITH-2` | [02_types.md §2.8](02_types.md#28-arithmetic-operations) |
| `R-02-ARITH-3` | [02_types.md §2.8](02_types.md#28-arithmetic-operations) |
| `R-02-ARITH-4` | [02_types.md §2.8](02_types.md#28-arithmetic-operations) |
| `R-02-ARITH-5` | [02_types.md §2.8](02_types.md#28-arithmetic-operations) |
| `R-02-ATTR-1` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-10` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-11` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-12` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-13` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-2` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-3` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-4` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-5` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-6` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-7` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-8` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-ATTR-9` | [02_types.md §2.9](02_types.md#29-type-attributes) |
| `R-02-BOOL-1` | [02_types.md §2.7](02_types.md#27-boolean-type) |
| `R-02-BOOL-2` | [02_types.md §2.7](02_types.md#27-boolean-type) |
| `R-02-BYTE-1` | [02_types.md §2.6](02_types.md#26-byte-type) |
| `R-02-BYTE-2` | [02_types.md §2.6](02_types.md#26-byte-type) |
| `R-02-BYTE-3` | [02_types.md §2.6](02_types.md#26-byte-type) |
| `R-02-CODE-1` | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint) |
| `R-02-CODE-2` | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint) |
| `R-02-CODE-3` | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint) |
| `R-02-CODE-4` | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint) |
| `R-02-CODE-5` | [02_types.md §2.5.2](02_types.md#252-code-enumerations-and-codepoint) |
| `R-02-CONV-1` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-2` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-3` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-4` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-5` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-6` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-7` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-8` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-CONV-9` | [02_types.md §2.10](02_types.md#210-type-conversions) |
| `R-02-COUNT-1` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-12` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-13` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-14` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-15` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-16` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-17` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-4` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-5` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-7` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-8` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-COUNT-9` | [02_types.md §2.2](02_types.md#22-integral) |
| `R-02-CYCLIC-1` | [02_types.md §2.5.5](02_types.md#255-cyclic-enumerations) |
| `R-02-DELTA-1` | [02_types.md §2.4](02_types.md#24-real-types) |
| `R-02-DELTA-2` | [02_types.md §2.4](02_types.md#24-real-types) |
| `R-02-DELTA-3` | [02_types.md §2.4.1](02_types.md#241-multiplication-division-and-rounding) |
| `R-02-DELTA-4` | [02_types.md §2.4.1](02_types.md#241-multiplication-division-and-rounding) |
| `R-02-DELTA-CONV-INT-2` | [02_types.md §2.4.1](02_types.md#241-multiplication-division-and-rounding) |
| `R-02-ENUM-1` | [02_types.md §2.5](02_types.md#25-enumerations) |
| `R-02-ENUM-2` | [02_types.md §2.5](02_types.md#25-enumerations) |
| `R-02-ENUM-3` | [02_types.md §2.5](02_types.md#25-enumerations) |
| `R-02-ENUM-4` | [02_types.md §2.5](02_types.md#25-enumerations) |
| `R-02-ENUM-5` | [02_types.md §2.5](02_types.md#25-enumerations) |
| `R-02-ENUM-6` | [02_types.md §2.5](02_types.md#25-enumerations) |
| `R-02-EXCEPT-1` | [02_types.md §2.5.3](02_types.md#253-exclusion) |
| `R-02-EXCEPT-2` | [02_types.md §2.5.3](02_types.md#253-exclusion) |
| `R-02-EXCEPT-3` | [02_types.md §2.5.3](02_types.md#253-exclusion) |
| `R-02-FLOAT-1` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-2` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-3` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-4` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-CONV-1` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-CONV-2` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-DELTA-CONV-2` | [02_types.md §2.4.1](02_types.md#241-multiplication-division-and-rounding) |
| `R-02-FLOAT-REAL-1` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-REPRO-1` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-REPRO-2` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-ZERO-1` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-FLOAT-ZERO-2` | [02_types.md §2.4.2](02_types.md#242-ieee-float-types) |
| `R-02-GLYPH-1` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-GLYPH-2` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-GLYPH-3` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-GLYPH-4` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-GLYPH-5` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-GLYPH-6` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-GLYPH-7` | [02_types.md §2.5.1](02_types.md#251-glyph-variants) |
| `R-02-INT_RANGE-1` | [02_types.md §2.1](02_types.md#21-integer-types) |
| `R-02-INT_RANGE-2` | [02_types.md §2.1](02_types.md#21-integer-types) |
| `R-02-INT_RANGE-3` | [02_types.md §2.1](02_types.md#21-integer-types) |
| `R-02-INT_RANGE-5` | [02_types.md §2.1](02_types.md#21-integer-types) |
| `R-02-INT_RANGE-6` | [02_types.md §2.1](02_types.md#21-integer-types) |
| `R-02-INT_RANGE-7` | [02_types.md §2.1](02_types.md#21-integer-types) |
| `R-02-MOD-1` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-2` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-3` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-4` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-5` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-6` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-7` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-MOD-8` | [02_types.md §2.15.2](02_types.md#2152-modular-scales) |
| `R-02-NAMEDNUM-1` | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `R-02-NAMEDNUM-2` | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `R-02-NAMEDNUM-3` | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `R-02-NAMEDNUM-4` | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `R-02-NAMEDNUM-5` | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `R-02-NAMEDNUM-6` | [02_types.md §2.12](02_types.md#212-named-numbers-universal-numerics) |
| `R-02-NO_ANON-1` | [02_types.md §2.3.2](02_types.md#232-no-anonymous-types-in-type-positions) |
| `R-02-NUMERIC-1` | [02_types.md §2](02_types.md#2-types) |
| `R-02-POS-1` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-POS-2` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-POS-3` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-POS-4` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-POS-5` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-POS-6` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-POS-7` | [02_types.md §2.13](02_types.md#213-position-types) |
| `R-02-REAL-1` | [02_types.md §2.4](02_types.md#24-real-types) |
| `R-02-SCALE-1` | [02_types.md §2.15.1](02_types.md#2151-points-and-scales) |
| `R-02-SCALE-2` | [02_types.md §2.15.1](02_types.md#2151-points-and-scales) |
| `R-02-SCALE-3` | [02_types.md §2.15.1](02_types.md#2151-points-and-scales) |
| `R-02-SCALE-4` | [02_types.md §2.15.1](02_types.md#2151-points-and-scales) |
| `R-02-SUBSET-1` | [02_types.md §2.5.4](02_types.md#254-subsets) |
| `R-02-SUBSET-2` | [02_types.md §2.5.4](02_types.md#254-subsets) |
| `R-02-SUBSET-3` | [02_types.md §2.5.4](02_types.md#254-subsets) |
| `R-02-SUBSET-4` | [02_types.md §2.5.4](02_types.md#254-subsets) |
| `R-02-SUBTYPE-1` | [02_types.md §2.3](02_types.md#23-subtypes--unified-type-x-is--syntax) |
| `R-02-SUBTYPE-2` | [02_types.md §2.3](02_types.md#23-subtypes--unified-type-x-is--syntax) |
| `R-02-SUBTYPE-3` | [02_types.md §2.3](02_types.md#23-subtypes--unified-type-x-is--syntax) |
| `R-02-SUBTYPE-4` | [02_types.md §2.3](02_types.md#23-subtypes--unified-type-x-is--syntax) |
| `R-02-SUBTYPE_ASSIGN-1` | [02_types.md §2.3.1](02_types.md#231-subtype-of-subtype-assignment) |
| `R-02-SUBTYPE_ASSIGN-2` | [02_types.md §2.3.1](02_types.md#231-subtype-of-subtype-assignment) |
| `R-02-SUBTYPE_ASSIGN-3` | [02_types.md §2.3.1](02_types.md#231-subtype-of-subtype-assignment) |
| `R-02-SUBTYPE_ASSIGN-4` | [02_types.md §2.3.1](02_types.md#231-subtype-of-subtype-assignment) |
| `R-02-SUBTYPE_ASSIGN-5` | [02_types.md §2.3.1](02_types.md#231-subtype-of-subtype-assignment) |
| `R-02-UNIT-1` | [02_types.md §2.14.1](02_types.md#2141-units) |
| `R-02-UNIT-10` | [02_types.md §2.14.4](02_types.md#2144-conversion-between-units) |
| `R-02-UNIT-11` | [02_types.md §2.14.2](02_types.md#2142-quantity-types) |
| `R-02-UNIT-12` | [02_types.md §2.14.3](02_types.md#2143-arithmetic-on-quantities) |
| `R-02-UNIT-2` | [02_types.md §2.14.1](02_types.md#2141-units) |
| `R-02-UNIT-3` | [02_types.md §2.14.1](02_types.md#2141-units) |
| `R-02-UNIT-4` | [02_types.md §2.14.2](02_types.md#2142-quantity-types) |
| `R-02-UNIT-5` | [02_types.md §2.14.3](02_types.md#2143-arithmetic-on-quantities) |
| `R-02-UNIT-6` | [02_types.md §2.14.3](02_types.md#2143-arithmetic-on-quantities) |
| `R-02-UNIT-7` | [02_types.md §2.14.3](02_types.md#2143-arithmetic-on-quantities) |
| `R-02-UNIT-8` | [02_types.md §2.14.3](02_types.md#2143-arithmetic-on-quantities) |
| `R-02-UNIT-9` | [02_types.md §2.14.4](02_types.md#2144-conversion-between-units) |
| `R-02-VAR-1` | [02_types.md §2.11](02_types.md#211-parameterised-types--variance) |
| `R-02-VAR-2` | [02_types.md §2.11](02_types.md#211-parameterised-types--variance) |
| `R-02-VAR-3` | [02_types.md §2.11](02_types.md#211-parameterised-types--variance) |
| `R-03-CLASS-2` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CLASS-3` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CLASS-4` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CLASS-5` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CLASS-6` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CLASS-8` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CLASS-9` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-CONCAT-1` | [03_strings.md §3.3](03_strings.md#33-line-continuation) |
| `R-03-CONCAT-2` | [03_strings.md §3.3](03_strings.md#33-line-continuation) |
| `R-03-CONTROL-1` | [03_strings.md §3.2](03_strings.md#32-control-characters) |
| `R-03-CONTROL-2` | [03_strings.md §3.2](03_strings.md#32-control-characters) |
| `R-03-FSTR-1` | [03_strings.md §3.4](03_strings.md#34-format-strings) |
| `R-03-FSTR-2` | [03_strings.md §3.4](03_strings.md#34-format-strings) |
| `R-03-FSTR-3` | [03_strings.md §3.4](03_strings.md#34-format-strings) |
| `R-03-FSTR-4` | [03_strings.md §3.4.1](03_strings.md#341-interpolation-expression-grammar) |
| `R-03-FSTR_GRAM-1` | [03_strings.md §3.4.1](03_strings.md#341-interpolation-expression-grammar) |
| `R-03-FSTR_GRAM-2` | [03_strings.md §3.4.1](03_strings.md#341-interpolation-expression-grammar) |
| `R-03-FSTR_GRAM-6` | [03_strings.md §3.4.1](03_strings.md#341-interpolation-expression-grammar) |
| `R-03-ITER_CHARS-3` | [03_strings.md §3.6.1](03_strings.md#361-string-iteration) |
| `R-03-LITERAL-1` | [03_strings.md §3.1](03_strings.md#31-string-literals) |
| `R-03-LITERAL-2` | [03_strings.md §3.1](03_strings.md#31-string-literals) |
| `R-03-LITERAL-3` | [03_strings.md §3.1](03_strings.md#31-string-literals) |
| `R-03-LITERAL-4` | [03_strings.md §3.1](03_strings.md#31-string-literals) |
| `R-03-LITERAL-5` | [03_strings.md §3.1](03_strings.md#31-string-literals) |
| `R-03-LITERAL-6` | [03_strings.md §3.1](03_strings.md#31-string-literals) |
| `R-03-MULTI-1` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-2` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-3` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-4` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-5` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-6` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-7` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-8` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-MULTI-9` | [03_strings.md §3.5](03_strings.md#35-multi-line-strings) |
| `R-03-OPS_BOUND-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_BUILDER-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_GLYPH-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_INDEX-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_LR-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_NAMES-1` | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `R-03-OPS_PAD-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_PREDICATE-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_PURE-1` | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `R-03-OPS_PURE-2` | [03_strings.md §3.7](03_strings.md#37-string-operations) |
| `R-03-OPS_REPLACE-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_REPLACE-2` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_SPLIT-1` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_SPLIT-2` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-OPS_SPLIT-3` | [03_strings.md §3.7.1](03_strings.md#371-behavioural-notes) |
| `R-03-STRING-1` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-STRING-2` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-STRING-3` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-03-STRING-4` | [03_strings.md §3.6](03_strings.md#36-string-is-a-list-of-code-points) |
| `R-04-ANNOT-1` | [04_groups.md §4.7](04_groups.md#47-type-annotations) |
| `R-04-ANNOT-2` | [04_groups.md §4.7](04_groups.md#47-type-annotations) |
| `R-04-CONTRACT-1` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-10` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-2` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-3` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-4` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-5` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-6` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-7` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-8` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-CONTRACT-9` | [04_groups.md §4.5](04_groups.md#45-compiler-generated-contracts) |
| `R-04-DEF-1` | [04_groups.md §4](04_groups.md#4-groups) |
| `R-04-DEF-2` | [04_groups.md §4.1](04_groups.md#41-definition-and-initialisation) |
| `R-04-DEF-3` | [04_groups.md §4.1](04_groups.md#41-definition-and-initialisation) |
| `R-04-INIT-1` | [04_groups.md §4.6](04_groups.md#46-initialisation) |
| `R-04-INV-1` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-INV-2` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-INV-3` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-INV-4` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-INV-5` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-INV-6` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-INV-7` | [04_groups.md §4.8](04_groups.md#48-group-invariants) |
| `R-04-NAMED-1` | [04_groups.md §4.1](04_groups.md#41-definition-and-initialisation) |
| `R-04-NEST-1` | [04_groups.md §4.2](04_groups.md#42-nesting) |
| `R-04-NEST-2` | [04_groups.md §4.2](04_groups.md#42-nesting) |
| `R-04-NEST-3` | [04_groups.md §4.2](04_groups.md#42-nesting) |
| `R-04-OPT_NONE-1` | [04_groups.md §4.1.1](04_groups.md#411-optional-reference-fields) |
| `R-04-OPT_NONE-2` | [04_groups.md §4.1.1](04_groups.md#411-optional-reference-fields) |
| `R-04-PARAM-1` | [04_groups.md §4.4](04_groups.md#44-parameterised-groups) |
| `R-04-PARAM-2` | [04_groups.md §4.4](04_groups.md#44-parameterised-groups) |
| `R-04-PARAM-3` | [04_groups.md §4.4](04_groups.md#44-parameterised-groups) |
| `R-04-PARAM-4` | [04_groups.md §4.4](04_groups.md#44-parameterised-groups) |
| `R-04-PROP-1` | [04_groups.md §4.3](04_groups.md#43-properties) |
| `R-04-TEMPLATE-1` | [04_groups.md §4.1.2](04_groups.md#412-copy-with-changes) |
| `R-04-TEMPLATE-2` | [04_groups.md §4.1.2](04_groups.md#412-copy-with-changes) |
| `R-04-TEMPLATE-3` | [04_groups.md §4.1.2](04_groups.md#412-copy-with-changes) |
| `R-05-BARE-1` | [05_union_types.md §5.2.1](05_union_types.md#521-bare-variant-names) |
| `R-05-BARE-2` | [05_union_types.md §5.2.1](05_union_types.md#521-bare-variant-names) |
| `R-05-COMPOSE-1` | [05_union_types.md §5.6](05_union_types.md#56-union-composition) |
| `R-05-COMPOSE-2` | [05_union_types.md §5.6](05_union_types.md#56-union-composition) |
| `R-05-COMPOSE-3` | [05_union_types.md §5.6](05_union_types.md#56-union-composition) |
| `R-05-CONTRACT-1` | [05_union_types.md §5.7](05_union_types.md#57-union-types-and-contracts) |
| `R-05-CONTRACT-2` | [05_union_types.md §5.7](05_union_types.md#57-union-types-and-contracts) |
| `R-05-CONTRACT-3` | [05_union_types.md §5.7](05_union_types.md#57-union-types-and-contracts) |
| `R-05-DEF-1` | [05_union_types.md §5](05_union_types.md#5-union-types) |
| `R-05-DEF-2` | [05_union_types.md §5](05_union_types.md#5-union-types) |
| `R-05-DISJOINT-1` | [05_union_types.md §5.1](05_union_types.md#51-syntax) |
| `R-05-DISPATCH-1` | [05_union_types.md §5.4](05_union_types.md#54-type-dispatch) |
| `R-05-DISPATCH-2` | [05_union_types.md §5.4](05_union_types.md#54-type-dispatch) |
| `R-05-DISPATCH-3` | [05_union_types.md §5.4](05_union_types.md#54-type-dispatch) |
| `R-05-DISPATCH-4` | [05_union_types.md §5.4](05_union_types.md#54-type-dispatch) |
| `R-05-INJECT-1` | [05_union_types.md §5.1](05_union_types.md#51-syntax) |
| `R-05-INLINE-1` | [05_union_types.md §5.2](05_union_types.md#52-variant-lists) |
| `R-05-INLINE-2` | [05_union_types.md §5.2](05_union_types.md#52-variant-lists) |
| `R-05-INLINE-3` | [05_union_types.md §5.2](05_union_types.md#52-variant-lists) |
| `R-05-INLINE-5` | [05_union_types.md §5.2](05_union_types.md#52-variant-lists) |
| `R-05-INLINE-6` | [05_union_types.md §5.2](05_union_types.md#52-variant-lists) |
| `R-05-INLINE-7` | [05_union_types.md §5.2](05_union_types.md#52-variant-lists) |
| `R-05-NARROW-1` | [05_union_types.md §5.3.1](05_union_types.md#531-operations-and-type-narrowing) |
| `R-05-NARROW-2` | [05_union_types.md §5.3.1](05_union_types.md#531-operations-and-type-narrowing) |
| `R-05-NARROW-3` | [05_union_types.md §5.3.1](05_union_types.md#531-operations-and-type-narrowing) |
| `R-05-PIPE_OR-1` | [05_union_types.md §5.5](05_union_types.md#55-distinction-of--and-or) |
| `R-05-SYNTAX-1` | [05_union_types.md §5.1](05_union_types.md#51-syntax) |
| `R-05-SYNTAX-2` | [05_union_types.md §5.1](05_union_types.md#51-syntax) |
| `R-05-USAGE-1` | [05_union_types.md §5.3](05_union_types.md#53-usage-in-functions) |
| `R-06-BUILTIN-1` | [06_contracts.md §6.4.4](06_contracts.md#644-built-in-type-contracts) |
| `R-06-BUILTIN-2` | [06_contracts.md §6.4.4](06_contracts.md#644-built-in-type-contracts) |
| `R-06-BUILTIN-3` | [06_contracts.md §6.4.4](06_contracts.md#644-built-in-type-contracts) |
| `R-06-BUILTIN-4` | [06_contracts.md §6.4.4](06_contracts.md#644-built-in-type-contracts) |
| `R-06-COMPOSE-1` | [06_contracts.md §6.3](06_contracts.md#63-composition) |
| `R-06-COMPOSE-2` | [06_contracts.md §6.3](06_contracts.md#63-composition) |
| `R-06-COMPOSE-3` | [06_contracts.md §6.3](06_contracts.md#63-composition) |
| `R-06-COMPOSE-4` | [06_contracts.md §6.3](06_contracts.md#63-composition) |
| `R-06-DEF-1` | [06_contracts.md §6](06_contracts.md#6-contracts) |
| `R-06-DEFAULT-1` | [06_contracts.md §6.2](06_contracts.md#62-default-implementations) |
| `R-06-DEFAULT-2` | [06_contracts.md §6.2](06_contracts.md#62-default-implementations) |
| `R-06-DIAMOND-1` | [06_contracts.md §6.3.1](06_contracts.md#631-diamond-ambiguity-with-independent-contracts) |
| `R-06-HASH-1` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-2` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-3` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-4` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-5` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-6` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-7` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-HASH-8` | [06_contracts.md §6.4.2](06_contracts.md#642-equality-and-ordering-by-key) |
| `R-06-ITER-1` | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `R-06-ITER-2` | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `R-06-ITER-3` | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `R-06-ITER-4` | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `R-06-ITER-5` | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `R-06-ITER-EFFECT-1` | [06_contracts.md §6.4.1](06_contracts.md#641-iterablet-and-iteratort) |
| `R-06-RETRO-1` | [06_contracts.md §6.5](06_contracts.md#65-no-retroactive-contract-implementation) |
| `R-06-STD-1` | [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts) |
| `R-06-STD-2` | [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts) |
| `R-06-STD-3` | [06_contracts.md §6.4.3](06_contracts.md#643-other-standard-contracts) |
| `R-06-SYNTAX-1` | [06_contracts.md §6.1](06_contracts.md#61-syntax) |
| `R-07-BACKING-1` | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `R-07-BACKING-3` | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `R-07-BACKING-4` | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `R-07-BACKING-6` | [07_classes.md §7.8.2](07_classes.md#782-backing-store-and-ordered-operations) |
| `R-07-COLL-1` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-2` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-3` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-4` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-5` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-6` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-KEY-1` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COLL-ORDER-1` | [07_classes.md §7.8](07_classes.md#78-collections) |
| `R-07-COMPARE-1` | [07_classes.md §7.6](07_classes.md#76-group-vs-class) |
| `R-07-CONTRACT-1` | [07_classes.md §7.2](07_classes.md#72-contracts) |
| `R-07-CONTRACT-2` | [07_classes.md §7.2](07_classes.md#72-contracts) |
| `R-07-CONTRACT-3` | [07_classes.md §7.2](07_classes.md#72-contracts) |
| `R-07-CTOR-1` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-10` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-11` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-12` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-2` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-3` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-4` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-5` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-6` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-7` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-8` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-CTOR-9` | [07_classes.md §7.4](07_classes.md#74-construction) |
| `R-07-DEF-1` | [07_classes.md §7](07_classes.md#7-classes) |
| `R-07-DEF-2` | [07_classes.md §7](07_classes.md#7-classes) |
| `R-07-FILL-1` | [07_classes.md §7.8.3](07_classes.md#783-fill) |
| `R-07-FILL-2` | [07_classes.md §7.8.3](07_classes.md#783-fill) |
| `R-07-FILL-3` | [07_classes.md §7.8.3](07_classes.md#783-fill) |
| `R-07-HIDE-1` | [07_classes.md §7.3](07_classes.md#73-data-hiding) |
| `R-07-IMMUT-1` | [07_classes.md §7.4.1](07_classes.md#741-field-immutability) |
| `R-07-IMMUT-2` | [07_classes.md §7.4.1](07_classes.md#741-field-immutability) |
| `R-07-IMMUT-3` | [07_classes.md §7.4.1](07_classes.md#741-field-immutability) |
| `R-07-LIT-1` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-10` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-11` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-12` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-13` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-14` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-2` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-3` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-4` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-5` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-6` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-7` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-8` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-LIT-9` | [07_classes.md §7.8.1](07_classes.md#781-collection-literals) |
| `R-07-MERGE-1` | [07_classes.md §7.8.5](07_classes.md#785-merge-and-set-operations) |
| `R-07-MERGE-2` | [07_classes.md §7.8.5](07_classes.md#785-merge-and-set-operations) |
| `R-07-MERGE-3` | [07_classes.md §7.8.5](07_classes.md#785-merge-and-set-operations) |
| `R-07-NOINHERIT-1` | [07_classes.md §7.5](07_classes.md#75-no-inheritance) |
| `R-07-PARAM-1` | [07_classes.md §7.7](07_classes.md#77-parameterised-types) |
| `R-07-PARAM-2` | [07_classes.md §7.7.1](07_classes.md#771-type-constraints) |
| `R-07-PARAM-3` | [07_classes.md §7.7.1](07_classes.md#771-type-constraints) |
| `R-07-PARAM-4` | [07_classes.md §7.7.1](07_classes.md#771-type-constraints) |
| `R-07-PARAM-5` | [07_classes.md §7.7.1](07_classes.md#771-type-constraints) |
| `R-07-SLICE-1` | [07_classes.md §7.8.4](07_classes.md#784-slices-and-selections) |
| `R-07-STRUCT-1` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-10` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-2` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-3` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-4` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-5` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-6` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-7` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-8` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-STRUCT-9` | [07_classes.md §7.1](07_classes.md#71-structure) |
| `R-07-TEMPLATE-1` | [07_classes.md §7.4.2](07_classes.md#742-template-constructors) |
| `R-07-TEMPLATE-2` | [07_classes.md §7.4.2](07_classes.md#742-template-constructors) |
| `R-07-TEMPLATE-3` | [07_classes.md §7.4.2](07_classes.md#742-template-constructors) |
| `R-08-AT-1` | [08_references.md §8.1](08_references.md#81-the--operator) |
| `R-08-CHECK-1` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CHECK-2` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CHECK-3` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CHECK-4` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CHECK-5` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CHECK-6` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CHECK-7` | [08_references.md §8.3](08_references.md#83-existence-check) |
| `R-08-CYCLE-1` | [08_references.md §8.6.1](08_references.md#861-references-cannot-form-cycles) |
| `R-08-CYCLE-2` | [08_references.md §8.6.2](08_references.md#862-cyclic-and-graph-structures-use-the-id-pattern) |
| `R-08-DEF-1` | [08_references.md §8](08_references.md#8-references) |
| `R-08-IMMUT-1` | [08_references.md §8.6](08_references.md#86-limitations) |
| `R-08-IMMUT-2` | [08_references.md §8.6](08_references.md#86-limitations) |
| `R-08-MAP_OPT-1` | [08_references.md §8.6.4](08_references.md#864-collections-with-optional-value-types) |
| `R-08-MAP_OPT-2` | [08_references.md §8.6.4](08_references.md#864-collections-with-optional-value-types) |
| `R-08-MAP_OPT-3` | [08_references.md §8.6.4](08_references.md#864-collections-with-optional-value-types) |
| `R-08-NONE-1` | [08_references.md §8.2](08_references.md#82-none) |
| `R-08-NONE-2` | [08_references.md §8.2](08_references.md#82-none) |
| `R-08-NONE-3` | [08_references.md §8.2](08_references.md#82-none) |
| `R-08-NONE-4` | [08_references.md §8.2](08_references.md#82-none) |
| `R-08-ONE-1` | [08_references.md §8.4](08_references.md#84-one-mechanism-for-absent-values) |
| `R-08-PROMOTE-1` | [08_references.md §8.2.1](08_references.md#821-implicit-t-to-t-promotion) |
| `R-08-PROMOTE-2` | [08_references.md §8.2.1](08_references.md#821-implicit-t-to-t-promotion) |
| `R-08-RESULT-1` | [08_references.md §8.6.3](08_references.md#863-structural-vs-computational-optionality) |
| `R-08-RESULT-2` | [08_references.md §8.6.3](08_references.md#863-structural-vs-computational-optionality) |
| `R-09-BITS-1` | [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `R-09-BITS-2` | [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `R-09-BITS-3` | [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `R-09-BITS-4` | [09_expressions.md §9.8](09_expressions.md#98-bitwise-operations) |
| `R-09-DIV-1` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-DIV-2` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-DIV-3` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-DIV-4` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-DIV-5` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-DIV-6` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-DIV-7` | [09_expressions.md §9.7](09_expressions.md#97-integer-division-and-remainder) |
| `R-09-IDX-1` | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing) |
| `R-09-IDX-11` | [09_expressions.md §9.6.4](09_expressions.md#964-lazy-evaluation) |
| `R-09-IDX-12` | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing) |
| `R-09-IDX-13` | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing) |
| `R-09-IDX-7` | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing) |
| `R-09-IDX-8` | [09_expressions.md §9.6.4](09_expressions.md#964-lazy-evaluation) |
| `R-09-IDX-9` | [09_expressions.md §9.5.1](09_expressions.md#951-indexing-and-slicing) |
| `R-09-IMPLIES-1` | [09_expressions.md §9.4.1](09_expressions.md#941-implication) |
| `R-09-IMPLIES-2` | [09_expressions.md §9.4.1](09_expressions.md#941-implication) |
| `R-09-IMPLIES-3` | [09_expressions.md §9.4.1](09_expressions.md#941-implication) |
| `R-09-IMPLIES-4` | [09_expressions.md §9.4.1](09_expressions.md#941-implication) |
| `R-09-MIX-1` | [09_expressions.md §9.4](09_expressions.md#94-mixing-boolean-operators) |
| `R-09-MIX-2` | [09_expressions.md §9.4](09_expressions.md#94-mixing-boolean-operators) |
| `R-09-PREC-1` | [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `R-09-PREC-2` | [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `R-09-PREC-3` | [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `R-09-PREC-4` | [09_expressions.md §9.1](09_expressions.md#91-operator-precedence) |
| `R-09-QUANT-1` | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `R-09-QUANT-2` | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `R-09-QUANT-3` | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `R-09-QUANT-4` | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `R-09-QUANT-5` | [09_expressions.md §9.4.2](09_expressions.md#942-quantifiers) |
| `R-09-QUERY-1` | [09_expressions.md §9.6](09_expressions.md#96-query-chains) |
| `R-09-QUERY-10` | [09_expressions.md §9.6.2](09_expressions.md#962-implicit-element-access) |
| `R-09-QUERY-11` | [09_expressions.md §9.6.7](09_expressions.md#967-first--and-second-class-pipelines) |
| `R-09-QUERY-12` | [09_expressions.md §9.6.7](09_expressions.md#967-first--and-second-class-pipelines) |
| `R-09-QUERY-13` | [09_expressions.md §9.6.7](09_expressions.md#967-first--and-second-class-pipelines) |
| `R-09-QUERY-14` | [09_expressions.md §9.6.6](09_expressions.md#966-parallelisation) |
| `R-09-QUERY-15` | [09_expressions.md §9.6.6](09_expressions.md#966-parallelisation) |
| `R-09-QUERY-16` | [09_expressions.md §9.6.6](09_expressions.md#966-parallelisation) |
| `R-09-QUERY-17` | [09_expressions.md §9.6.6](09_expressions.md#966-parallelisation) |
| `R-09-QUERY-2` | [09_expressions.md §9.6.2](09_expressions.md#962-implicit-element-access) |
| `R-09-QUERY-3` | [09_expressions.md §9.6.3](09_expressions.md#963-element-binding) |
| `R-09-QUERY-4` | [09_expressions.md §9.6.3](09_expressions.md#963-element-binding) |
| `R-09-QUERY-5` | [09_expressions.md §9.6.4](09_expressions.md#964-lazy-evaluation) |
| `R-09-QUERY-7` | [09_expressions.md §9.6.4](09_expressions.md#964-lazy-evaluation) |
| `R-09-QUERY-8` | [09_expressions.md §9.6.6](09_expressions.md#966-parallelisation) |
| `R-09-QUERY-9` | [09_expressions.md §9.6.3](09_expressions.md#963-element-binding) |
| `R-09-RANGE-1` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-2` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-3` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-4` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-5` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-6` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-7` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-8` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-RANGE-9` | [09_expressions.md §9.5](09_expressions.md#95-ranges-as-values) |
| `R-09-SHORT-1` | [09_expressions.md §9.3](09_expressions.md#93-short-circuit-evaluation) |
| `R-09-SHORT-2` | [09_expressions.md §9.3](09_expressions.md#93-short-circuit-evaluation) |
| `R-09-SHORT-3` | [09_expressions.md §9.3](09_expressions.md#93-short-circuit-evaluation) |
| `R-10-CASE-1` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-CASE-2` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-CASE-3` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-CASE-4` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-CASE-5` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-CASE-6` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-CASE-7` | [10_statements.md §10.2](10_statements.md#102-case) |
| `R-10-EXIT-1` | [10_statements.md §10.3.2](10_statements.md#1032-exit-when) |
| `R-10-EXIT-2` | [10_statements.md §10.3.3](10_statements.md#1033-next-when) |
| `R-10-GOTO-1` | [10_statements.md §10.4](10_statements.md#104-no-goto) |
| `R-10-IF-1` | [10_statements.md §10.1](10_statements.md#101-if) |
| `R-10-IF-2` | [10_statements.md §10.1](10_statements.md#101-if) |
| `R-10-IF-3` | [10_statements.md §10.1](10_statements.md#101-if) |
| `R-10-IF-4` | [10_statements.md §10.1](10_statements.md#101-if) |
| `R-10-IF-5` | [10_statements.md §10.1](10_statements.md#101-if) |
| `R-10-IF-6` | [10_statements.md §10.1](10_statements.md#101-if) |
| `R-10-INVARIANT-1` | [10_statements.md §10.3.4](10_statements.md#1034-loop-bounds-and-invariants) |
| `R-10-INVARIANT-2` | [10_statements.md §10.3.4](10_statements.md#1034-loop-bounds-and-invariants) |
| `R-10-INVARIANT-3` | [10_statements.md §10.3.4](10_statements.md#1034-loop-bounds-and-invariants) |
| `R-10-LOOP-1` | [10_statements.md §10.3](10_statements.md#103-loop) |
| `R-10-LOOP-2` | [10_statements.md §10.3](10_statements.md#103-loop) |
| `R-10-LOOP-3` | [10_statements.md §10.3](10_statements.md#103-loop) |
| `R-10-LOOP-4` | [10_statements.md §10.3](10_statements.md#103-loop) |
| `R-10-LOOP-5` | [10_statements.md §10.3](10_statements.md#103-loop) |
| `R-10-NEXT-1` | [10_statements.md §10.3.3](10_statements.md#1033-next-when) |
| `R-10-NEXT-2` | [10_statements.md §10.3.3](10_statements.md#1033-next-when) |
| `R-10-NEXT-3` | [10_statements.md §10.3.3](10_statements.md#1033-next-when) |
| `R-10-STEP-1` | [10_statements.md §10.3.1](10_statements.md#1031-step) |
| `R-10-STEP-2` | [10_statements.md §10.3.1](10_statements.md#1031-step) |
| `R-10-STEP-3` | [10_statements.md §10.3.1](10_statements.md#1031-step) |
| `R-10-STEP-4` | [10_statements.md §10.3.1](10_statements.md#1031-step) |
| `R-10-STEP-5` | [10_statements.md §10.3.1](10_statements.md#1031-step) |
| `R-11-ANNOT-1` | [11_functions.md §11.3.2](11_functions.md#1132-type-annotations-on-declarations) |
| `R-11-ANNOT-2` | [11_functions.md §11.3.2](11_functions.md#1132-type-annotations-on-declarations) |
| `R-11-ANNOT-3` | [11_functions.md §11.3.2](11_functions.md#1132-type-annotations-on-declarations) |
| `R-11-ARGORDER-1` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-ARITY-1` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-ASSERT-1` | [11_functions.md §11.1.2](11_functions.md#1112-assertions) |
| `R-11-ASSERT-2` | [11_functions.md §11.1.2](11_functions.md#1112-assertions) |
| `R-11-CONTRACT-1` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-DISCARD-2` | [11_functions.md §11.11](11_functions.md#1111-discarding-return-values) |
| `R-11-ENSURE-1` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-ENSURE-2` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-ENSURE-3` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-ENSURE-4` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-ENSURE-5` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-ENSURE-6` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-ENSURE-7` | [11_functions.md §11.1.4](11_functions.md#1114-postconditions) |
| `R-11-FNARG-1` | [11_functions.md §11.7](11_functions.md#117-functions-as-arguments) |
| `R-11-FNARG-2` | [11_functions.md §11.7](11_functions.md#117-functions-as-arguments) |
| `R-11-FNTYPE-1` | [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `R-11-FNTYPE-2` | [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `R-11-FNTYPE-3` | [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `R-11-FNTYPE-4` | [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `R-11-FNTYPE-5` | [11_functions.md §11.7.1](11_functions.md#1171-effects-in-function-types) |
| `R-11-KERNEL-1` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL-2` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL-3` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL-4` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL-5` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL-6` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL-7` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL_ACYCLIC-4` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-KERNEL_WORK-6` | [11_functions.md §11.13](11_functions.md#1113-kernels) |
| `R-11-LOCAL-1` | [11_functions.md §11.3](11_functions.md#113-local-constants-and-variables) |
| `R-11-LOCAL-2` | [11_functions.md §11.3](11_functions.md#113-local-constants-and-variables) |
| `R-11-NAMED-1` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-NEST-1` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-2` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-3` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-4` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-5` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-6` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-7` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NEST-8` | [11_functions.md §11.6](11_functions.md#116-nested-functions) |
| `R-11-NODEFAULT-1` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-NOLAMBDA-1` | [11_functions.md §11.12](11_functions.md#1112-no-lambdas) |
| `R-11-OVERLOAD-1` | [11_functions.md §11.9](11_functions.md#119-function-overloading) |
| `R-11-OVERLOAD-2` | [11_functions.md §11.9](11_functions.md#119-function-overloading) |
| `R-11-OVERLOAD-3` | [11_functions.md §11.9](11_functions.md#119-function-overloading) |
| `R-11-POSPARAM-1` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-PURITY-1` | [11_functions.md §11](11_functions.md#11-functions) |
| `R-11-PURITY-2` | [11_functions.md §11](11_functions.md#11-functions) |
| `R-11-RECUR-1` | [11_functions.md §11.5](11_functions.md#115-recursion) |
| `R-11-RECUR-2` | [11_functions.md §11.5](11_functions.md#115-recursion) |
| `R-11-REQUIRE-1` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-10` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-REQUIRE-2` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-3` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-4` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-5` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-6` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-7` | [11_functions.md §11.1.1](11_functions.md#1111-preconditions) |
| `R-11-REQUIRE-8` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-REQUIRE-9` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-RET-1` | [11_functions.md §11.2](11_functions.md#112-multiple-return-values) |
| `R-11-RET-2` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-RET-3` | [11_functions.md §11.2.2](11_functions.md#1122-returning-multiple-values) |
| `R-11-RET-4` | [11_functions.md §11.2.2](11_functions.md#1122-returning-multiple-values) |
| `R-11-RET-5` | [11_functions.md §11.2.2](11_functions.md#1122-returning-multiple-values) |
| `R-11-RET-6` | [11_functions.md §11.2.2](11_functions.md#1122-returning-multiple-values) |
| `R-11-RET-7` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-RET-8` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-RET-9` | [11_functions.md §11.2.1](11_functions.md#1121-returning-a-group) |
| `R-11-RETPATH-1` | [11_functions.md §11.10](11_functions.md#1110-return-and-panic-on-all-paths) |
| `R-11-RETPATH-2` | [11_functions.md §11.10](11_functions.md#1110-return-and-panic-on-all-paths) |
| `R-11-SEPARATE-1` | [11_functions.md §11.1.3](11_functions.md#1113-separate-bodies-is-separate) |
| `R-11-SEPARATE-2` | [11_functions.md §11.1.3](11_functions.md#1113-separate-bodies-is-separate) |
| `R-11-SEPARATE-3` | [11_functions.md §11.1.3](11_functions.md#1113-separate-bodies-is-separate) |
| `R-11-SEPARATE-4` | [11_functions.md §11.1.3](11_functions.md#1113-separate-bodies-is-separate) |
| `R-11-SHADOW-1` | [11_functions.md §11.3.1](11_functions.md#1131-no-shadowing) |
| `R-11-SHADOW-2` | [11_functions.md §11.3.1](11_functions.md#1131-no-shadowing) |
| `R-11-SYN-1` | [11_functions.md §11.1](11_functions.md#111-basic-syntax) |
| `R-11-SYN-2` | [11_functions.md §11.1](11_functions.md#111-basic-syntax) |
| `R-11-TYPEPARAM-1` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-TYPEPARAM-3` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-TYPEPARAM-4` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-TYPEPARAM-5` | [11_functions.md §11.4](11_functions.md#114-named-arguments) |
| `R-11-YIELD-1` | [11_functions.md §11.8](11_functions.md#118-yield) |
| `R-11-YIELD-10` | [11_functions.md §11.8.4](11_functions.md#1184-cleanup-on-early-termination) |
| `R-11-YIELD-11` | [11_functions.md §11.8.2](11_functions.md#1182-yield-from) |
| `R-11-YIELD-12` | [11_functions.md §11.8](11_functions.md#118-yield) |
| `R-11-YIELD-13` | [11_functions.md §11.8.4](11_functions.md#1184-cleanup-on-early-termination) |
| `R-11-YIELD-14` | [11_functions.md §11.8.4](11_functions.md#1184-cleanup-on-early-termination) |
| `R-11-YIELD-2` | [11_functions.md §11.8.1](11_functions.md#1181-multi-value-yield) |
| `R-11-YIELD-3` | [11_functions.md §11.8.1](11_functions.md#1181-multi-value-yield) |
| `R-11-YIELD-4` | [11_functions.md §11.8.2](11_functions.md#1182-yield-from) |
| `R-11-YIELD-5` | [11_functions.md §11.8.2](11_functions.md#1182-yield-from) |
| `R-11-YIELD-6` | [11_functions.md §11.8.2](11_functions.md#1182-yield-from) |
| `R-11-YIELD-7` | [11_functions.md §11.8.3](11_functions.md#1183-mutable-parameters-and-captures-forbidden-on-yield-functions) |
| `R-11-YIELD-8` | [11_functions.md §11.8.3](11_functions.md#1183-mutable-parameters-and-captures-forbidden-on-yield-functions) |
| `R-11-YIELD-9` | [11_functions.md §11.8.3](11_functions.md#1183-mutable-parameters-and-captures-forbidden-on-yield-functions) |
| `R-12-COLL-1` | [12_packages.md §12.5](12_packages.md#125-name-collisions) |
| `R-12-COLL-2` | [12_packages.md §12.5](12_packages.md#125-name-collisions) |
| `R-12-CONST-1` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-10` | [12_packages.md §12.9.1](12_packages.md#1291-evaluation-budget) |
| `R-12-CONST-11` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-12` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-13` | [12_packages.md §12.9.2](12_packages.md#1292-same-semantics-as-run-time) |
| `R-12-CONST-2` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-3` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-4` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-5` | [12_packages.md §12.9.1](12_packages.md#1291-evaluation-budget) |
| `R-12-CONST-6` | [12_packages.md §12.9.2](12_packages.md#1292-same-semantics-as-run-time) |
| `R-12-CONST-7` | [12_packages.md §12.9.1](12_packages.md#1291-evaluation-budget) |
| `R-12-CONST-8` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-CONST-9` | [12_packages.md §12.9](12_packages.md#129-package-level-constants) |
| `R-12-DEF-1` | [12_packages.md §12](12_packages.md#12-packages) |
| `R-12-DISK-10` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-DISK-11` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-DISK-5` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-DISK-6` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-DISK-7` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-DISK-8` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-DISK-9` | [12_packages.md §12.11.7](12_packages.md#12117-source-roots-and-disk-layout) |
| `R-12-FILE-1` | [12_packages.md §12.11.8](12_packages.md#12118-source-file-structure) |
| `R-12-FILE-2` | [12_packages.md §12.11.8](12_packages.md#12118-source-file-structure) |
| `R-12-FILE-3` | [12_packages.md §12.11.8](12_packages.md#12118-source-file-structure) |
| `R-12-GATEWAY-1` | [12_packages.md §12.8](12_packages.md#128-packages-built-on-gateways) |
| `R-12-HIER-1` | [12_packages.md §12.6](12_packages.md#126-hierarchical-packages) |
| `R-12-HIER-2` | [12_packages.md §12.6](12_packages.md#126-hierarchical-packages) |
| `R-12-HIER-3` | [12_packages.md §12.6](12_packages.md#126-hierarchical-packages) |
| `R-12-HIER-4` | [12_packages.md §12.6](12_packages.md#126-hierarchical-packages) |
| `R-12-HIER-5` | [12_packages.md §12.6](12_packages.md#126-hierarchical-packages) |
| `R-12-IMPL-1` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-2` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-3` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-4` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-5` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-6` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-7` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-IMPL-8` | [12_packages.md §12.14](12_packages.md#1214-separate-body-packages-and-providers-provides) |
| `R-12-MULTIFILE-1` | [12_packages.md §12.11](12_packages.md#1211-multi-file-packages) |
| `R-12-MULTIFILE-10` | [12_packages.md §12.11.5](12_packages.md#12115-file-ordering) |
| `R-12-MULTIFILE-11` | [12_packages.md §12.11.4](12_packages.md#12114-visibility-within-the-package) |
| `R-12-MULTIFILE-12` | [12_packages.md §12.11.4](12_packages.md#12114-visibility-within-the-package) |
| `R-12-MULTIFILE-13` | [12_packages.md §12.11.6](12_packages.md#12116-compilation-unit) |
| `R-12-MULTIFILE-2` | [12_packages.md §12.11.1](12_packages.md#12111-header-agreement) |
| `R-12-MULTIFILE-3` | [12_packages.md §12.11.1](12_packages.md#12111-header-agreement) |
| `R-12-MULTIFILE-4` | [12_packages.md §12.11.2](12_packages.md#12112-zones-across-files) |
| `R-12-MULTIFILE-5` | [12_packages.md §12.11.3](12_packages.md#12113-imports-are-file-local) |
| `R-12-MULTIFILE-6` | [12_packages.md §12.11.4](12_packages.md#12114-visibility-within-the-package) |
| `R-12-MULTIFILE-8` | [12_packages.md §12.11.6](12_packages.md#12116-compilation-unit) |
| `R-12-MULTIFILE-9` | [12_packages.md §12.11.6](12_packages.md#12116-compilation-unit) |
| `R-12-NAME-1` | [12_packages.md §12.15](12_packages.md#1215-naming-packages-and-types) |
| `R-12-NAME-2` | [12_packages.md §12.15](12_packages.md#1215-naming-packages-and-types) |
| `R-12-ORDER-1` | [12_packages.md §12.7](12_packages.md#127-declaration-order) |
| `R-12-PRELUDE-1` | [12_packages.md §12.12](12_packages.md#1212-implicit-prelude) |
| `R-12-PRELUDE-2` | [12_packages.md §12.12](12_packages.md#1212-implicit-prelude) |
| `R-12-PRELUDE-3` | [12_packages.md §12.12](12_packages.md#1212-implicit-prelude) |
| `R-12-PRELUDE-4` | [12_packages.md §12.12](12_packages.md#1212-implicit-prelude) |
| `R-12-PRELUDE-5` | [12_packages.md §12.12](12_packages.md#1212-implicit-prelude) |
| `R-12-PROVIDED-1` | [12_packages.md §12.5](12_packages.md#125-name-collisions) |
| `R-12-PROVIDED-2` | [12_packages.md §12.5](12_packages.md#125-name-collisions) |
| `R-12-PUBCONT-1` | [12_packages.md §12.3](12_packages.md#123-public-zone-contents) |
| `R-12-PUBCONT-2` | [12_packages.md §12.3](12_packages.md#123-public-zone-contents) |
| `R-12-PUBCONT-3` | [12_packages.md §12.3](12_packages.md#123-public-zone-contents) |
| `R-12-RESOLVE-IDENT-1` | [12_packages.md §12.7.1](12_packages.md#1271-resolution-failure) |
| `R-12-RESOLVE-QUALIFIED-1` | [12_packages.md §12.7.1](12_packages.md#1271-resolution-failure) |
| `R-12-STRUCT-1` | [12_packages.md §12.1](12_packages.md#121-structure) |
| `R-12-SUGGEST-1` | [12_packages.md §12.13](12_packages.md#1213-suggested-import-diagnostic) |
| `R-12-SUGGEST-2` | [12_packages.md §12.13](12_packages.md#1213-suggested-import-diagnostic) |
| `R-12-SUGGEST-3` | [12_packages.md §12.13](12_packages.md#1213-suggested-import-diagnostic) |
| `R-12-SUGGEST-4` | [12_packages.md §12.13](12_packages.md#1213-suggested-import-diagnostic) |
| `R-12-SUGGEST-5` | [12_packages.md §12.13](12_packages.md#1213-suggested-import-diagnostic) |
| `R-12-USE-1` | [12_packages.md §12.4](12_packages.md#124-importing) |
| `R-12-USE-2` | [12_packages.md §12.4](12_packages.md#124-importing) |
| `R-12-USE-3` | [12_packages.md §12.4](12_packages.md#124-importing) |
| `R-12-USE-4` | [12_packages.md §12.7.1](12_packages.md#1271-resolution-failure) |
| `R-12-USE-5` | [12_packages.md §12.7.1](12_packages.md#1271-resolution-failure) |
| `R-12-USE-6` | [12_packages.md §12.4](12_packages.md#124-importing) |
| `R-12-ZONE-1` | [12_packages.md §12.2](12_packages.md#122-visibility-zones) |
| `R-12-ZONE-2` | [12_packages.md §12.2](12_packages.md#122-visibility-zones) |
| `R-12-ZONE-3` | [12_packages.md §12.2](12_packages.md#122-visibility-zones) |
| `R-13-CHAN-1` | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `R-13-CHAN-2` | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `R-13-CHAN-3` | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `R-13-CHAN-4` | [13_concurrency.md §13.1](13_concurrency.md#131-channels) |
| `R-13-CLIFE-1` | [13_concurrency.md §13.8](13_concurrency.md#138-channel-lifecycle) |
| `R-13-CLIFE-2` | [13_concurrency.md §13.8.1](13_concurrency.md#1381-send-to-a-closed-channel) |
| `R-13-CLIFE-3` | [13_concurrency.md §13.8.1](13_concurrency.md#1381-send-to-a-closed-channel) |
| `R-13-CLIFE-4` | [13_concurrency.md §13.8.2](13_concurrency.md#1382-receive-from-a-closed-channel) |
| `R-13-CLIFE-5` | [13_concurrency.md §13.8.3](13_concurrency.md#1383-graceful-shutdown) |
| `R-13-CLIFE-6` | [13_concurrency.md §13.8.4](13_concurrency.md#1384-channel-ends-inside-channels) |
| `R-13-CLIFE-7` | [13_concurrency.md §13.8.4](13_concurrency.md#1384-channel-ends-inside-channels) |
| `R-13-DET-1` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DET-2` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DET-3` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DET-4` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DET-5` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DET-6` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DET-7` | [13_concurrency.md §13.0](13_concurrency.md#130-concurrency-and-core) |
| `R-13-DURATION-1` | [13_concurrency.md §13.4](13_concurrency.md#134-duration) |
| `R-13-FIBER-1` | [13_concurrency.md §13.2.6](13_concurrency.md#1326-the-stack-of-a-task) |
| `R-13-FIBER-2` | [13_concurrency.md §13.2.6](13_concurrency.md#1326-the-stack-of-a-task) |
| `R-13-FIBER-3` | [13_concurrency.md §13.2.6](13_concurrency.md#1326-the-stack-of-a-task) |
| `R-13-FIBER-4` | [13_concurrency.md §13.2.6](13_concurrency.md#1326-the-stack-of-a-task) |
| `R-13-IMPL-1` | [13_concurrency.md §13.9](13_concurrency.md#139-implementation) |
| `R-13-IMPL-2` | [13_concurrency.md §13.9](13_concurrency.md#139-implementation) |
| `R-13-JOIN-1` | [13_concurrency.md §13.2.3](13_concurrency.md#1323-joining-and-killing) |
| `R-13-JOIN-2` | [13_concurrency.md §13.2.3](13_concurrency.md#1323-joining-and-killing) |
| `R-13-KILL-1` | [13_concurrency.md §13.5](13_concurrency.md#135-kill-mechanism) |
| `R-13-KILL-2` | [13_concurrency.md §13.5.1](13_concurrency.md#1351-metadata-signal-pc-rewrite-trampoline) |
| `R-13-KILL-3` | [13_concurrency.md §13.5.1](13_concurrency.md#1351-metadata-signal-pc-rewrite-trampoline) |
| `R-13-KILL-4` | [13_concurrency.md §13.5.2](13_concurrency.md#1352-taskcancelled) |
| `R-13-KILL-5` | [13_concurrency.md §13.5.2](13_concurrency.md#1352-taskcancelled) |
| `R-13-KILL-6` | [13_concurrency.md §13.5.1](13_concurrency.md#1351-metadata-signal-pc-rewrite-trampoline) |
| `R-13-PANICTO-1` | [13_concurrency.md §13.2.4](13_concurrency.md#1324-panic-propagation-panic_to) |
| `R-13-PANICTO-2` | [13_concurrency.md §13.2.4](13_concurrency.md#1324-panic-propagation-panic_to) |
| `R-13-PANICTO-3` | [13_concurrency.md §13.2.4](13_concurrency.md#1324-panic-propagation-panic_to) |
| `R-13-PANICTO-4` | [13_concurrency.md §13.2.4](13_concurrency.md#1324-panic-propagation-panic_to) |
| `R-13-SCHED-1` | [13_concurrency.md §13.10](13_concurrency.md#1310-scheduling-and-preemption) |
| `R-13-SCHED-2` | [13_concurrency.md §13.10](13_concurrency.md#1310-scheduling-and-preemption) |
| `R-13-SCHED-3` | [13_concurrency.md §13.10.1](13_concurrency.md#13101-preemption-points) |
| `R-13-SCHED-4` | [13_concurrency.md §13.10.1](13_concurrency.md#13101-preemption-points) |
| `R-13-SCHED-5` | [13_concurrency.md §13.10.2](13_concurrency.md#13102-scheduling-guarantees) |
| `R-13-SCHED-6` | [13_concurrency.md §13.10.3](13_concurrency.md#13103-hard-real-time) |
| `R-13-SCOPE-1` | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation) |
| `R-13-SCOPE-2` | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation) |
| `R-13-SCOPE-3` | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation) |
| `R-13-SCOPE-4` | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation) |
| `R-13-SCOPE-5` | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation) |
| `R-13-SCOPE-6` | [13_concurrency.md §13.2.1](13_concurrency.md#1321-scope-creation) |
| `R-13-SELECT-1` | [13_concurrency.md §13.3](13_concurrency.md#133-select) |
| `R-13-SELECT-2` | [13_concurrency.md §13.3.1](13_concurrency.md#1331-priority-handling) |
| `R-13-SELECT-3` | [13_concurrency.md §13.3.1](13_concurrency.md#1331-priority-handling) |
| `R-13-SELECT-4` | [13_concurrency.md §13.3.2](13_concurrency.md#1332-timeout) |
| `R-13-SELECT-5` | [13_concurrency.md §13.3.2](13_concurrency.md#1332-timeout) |
| `R-13-SELECT-6` | [13_concurrency.md §13.3](13_concurrency.md#133-select) |
| `R-13-SEND-1` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-2` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-3` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-4` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-5` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-6` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-7` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SEND-8` | [13_concurrency.md §13.1.1](13_concurrency.md#1311-sendable-types-and-message-types) |
| `R-13-SLEEP-1` | [13_concurrency.md §13.6](13_concurrency.md#136-sleep) |
| `R-13-SLEEP-2` | [13_concurrency.md §13.6](13_concurrency.md#136-sleep) |
| `R-13-SLEEP-3` | [13_concurrency.md §13.6](13_concurrency.md#136-sleep) |
| `R-13-START-1` | [13_concurrency.md §13.2.2](13_concurrency.md#1322-starting-a-task) |
| `R-13-START-2` | [13_concurrency.md §13.2.2](13_concurrency.md#1322-starting-a-task) |
| `R-13-START-3` | [13_concurrency.md §13.2.2](13_concurrency.md#1322-starting-a-task) |
| `R-13-TASK-1` | [13_concurrency.md §13.2](13_concurrency.md#132-task-package) |
| `R-13-TASK-2` | [13_concurrency.md §13.2](13_concurrency.md#132-task-package) |
| `R-13-TCS-1` | [13_concurrency.md §13.2.5](13_concurrency.md#1325-task-current-state-and-scope-snapshot) |
| `R-13-TCS-2` | [13_concurrency.md §13.2.5](13_concurrency.md#1325-task-current-state-and-scope-snapshot) |
| `R-13-TCS-3` | [13_concurrency.md §13.2.5](13_concurrency.md#1325-task-current-state-and-scope-snapshot) |
| `R-13-TCS-4` | [13_concurrency.md §13.2.5](13_concurrency.md#1325-task-current-state-and-scope-snapshot) |
| `R-13-TCS-5` | [13_concurrency.md §13.2.5](13_concurrency.md#1325-task-current-state-and-scope-snapshot) |
| `R-13-TCS-6` | [13_concurrency.md §13.2.5](13_concurrency.md#1325-task-current-state-and-scope-snapshot) |
| `R-14-ARGS-1` | [14_program.md §14.2](14_program.md#142-command-line-arguments) |
| `R-14-MAIN-1` | [14_program.md §14.1](14_program.md#141-entry-point) |
| `R-14-MAIN-2` | [14_program.md §14.1](14_program.md#141-entry-point) |
| `R-14-MAIN-3` | [14_program.md §14.1](14_program.md#141-entry-point) |
| `R-14-MAIN-4` | [14_program.md §14.1](14_program.md#141-entry-point) |
| `R-14-MAIN-5` | [14_program.md §14.1](14_program.md#141-entry-point) |
| `R-14-MANIFEST-1` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-10` | [14_program.md §14.3.1](14_program.md#1431-panic-sink-selection) |
| `R-14-MANIFEST-11` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-12` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-13` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-14` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-15` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-16` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-17` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-18` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-19` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-2` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-20` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-21` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-22` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-23` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-24` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-25` | [14_program.md §14.3.2](14_program.md#1432-manifest-fields) |
| `R-14-MANIFEST-3` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-4` | [14_program.md §14.3.1](14_program.md#1431-panic-sink-selection) |
| `R-14-MANIFEST-5` | [14_program.md §14.3.1](14_program.md#1431-panic-sink-selection) |
| `R-14-MANIFEST-7` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-8` | [14_program.md §14.3](14_program.md#143-build-manifest) |
| `R-14-MANIFEST-9` | [14_program.md §14.3.1](14_program.md#1431-panic-sink-selection) |
| `R-14-NOALLOC-1` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-10` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-2` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-3` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-4` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-5` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-6` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-7` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-8` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOALLOC-9` | [14_program.md §14.5](14_program.md#145-the-certified-no-allocation-profile) |
| `R-14-NOAXIOM-1` | [14_program.md §14.6](14_program.md#146-the-no-library-axiom-profile) |
| `R-14-NOAXIOM-2` | [14_program.md §14.6](14_program.md#146-the-no-library-axiom-profile) |
| `R-14-REACH-1` | [14_program.md §14.4](14_program.md#144-only-reachable-code-in-the-executable) |
| `R-14-REACH-2` | [14_program.md §14.4](14_program.md#144-only-reachable-code-in-the-executable) |
| `R-14-REACH-3` | [14_program.md §14.4](14_program.md#144-only-reachable-code-in-the-executable) |
| `R-15-CAT-1` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-2` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-3` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-4` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-5` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-6` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-7` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-8` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-CAT-9` | [15_panic.md §15.6](15_panic.md#156-standard-panic-types) |
| `R-15-EXIT-1` | [15_panic.md §15.1.1](15_panic.md#1511-process-exit-code) |
| `R-15-EXIT-2` | [15_panic.md §15.1.1](15_panic.md#1511-process-exit-code) |
| `R-15-EXIT-3` | [15_panic.md §15.1.1](15_panic.md#1511-process-exit-code) |
| `R-15-EXIT-4` | [15_panic.md §15.1.1](15_panic.md#1511-process-exit-code) |
| `R-15-FLOOR-1` | [15_panic.md §15.8.6](15_panic.md#1586-floor-sink) |
| `R-15-FLOOR-2` | [15_panic.md §15.8.6](15_panic.md#1586-floor-sink) |
| `R-15-FLOOR-3` | [15_panic.md §15.8.6](15_panic.md#1586-floor-sink) |
| `R-15-FLOOR-4` | [15_panic.md §15.8.6](15_panic.md#1586-floor-sink) |
| `R-15-INFO-1` | [15_panic.md §15.2](15_panic.md#152-panicinfo) |
| `R-15-INFO-2` | [15_panic.md §15.2](15_panic.md#152-panicinfo) |
| `R-15-INFO-3` | [15_panic.md §15.2](15_panic.md#152-panicinfo) |
| `R-15-PANIC-1` | [15_panic.md §15.1](15_panic.md#151-panic) |
| `R-15-PANIC-2` | [15_panic.md §15.1](15_panic.md#151-panic) |
| `R-15-PANIC-3` | [15_panic.md §15.1](15_panic.md#151-panic) |
| `R-15-PANIC-4` | [15_panic.md §15.1](15_panic.md#151-panic) |
| `R-15-PANIC-5` | [15_panic.md §15.1](15_panic.md#151-panic) |
| `R-15-PANIC-6` | [15_panic.md §15.1](15_panic.md#151-panic) |
| `R-15-REG-1` | [15_panic.md §15.9](15_panic.md#159-panic-registration) |
| `R-15-REG-11` | [15_panic.md §15.9.6](15_panic.md#1596-library-restriction) |
| `R-15-REG-12` | [15_panic.md §15.9.6](15_panic.md#1596-library-restriction) |
| `R-15-REG-13` | [15_panic.md §15.9.7](15_panic.md#1597-purity) |
| `R-15-REG-14` | [15_panic.md §15.9.7](15_panic.md#1597-purity) |
| `R-15-REG-15` | [15_panic.md §15.9.8](15_panic.md#1598-sinks-are-written-in-brava) |
| `R-15-REG-16` | [15_panic.md §15.9.8](15_panic.md#1598-sinks-are-written-in-brava) |
| `R-15-REG-2` | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle) |
| `R-15-REG-3` | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle) |
| `R-15-REG-4` | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle) |
| `R-15-REG-5` | [15_panic.md §15.9.2](15_panic.md#1592-stack-representation) |
| `R-15-REG-6` | [15_panic.md §15.9.3](15_panic.md#1593-priority) |
| `R-15-REG-7` | [15_panic.md §15.9.3](15_panic.md#1593-priority) |
| `R-15-REG-8` | [15_panic.md §15.9.4](15_panic.md#1594-release-semantics) |
| `R-15-RESULT-1` | [15_panic.md §15.7](15_panic.md#157-result-type-and-the-panicresult-distinction) |
| `R-15-RET-OWN-1` | [15_panic.md §15.4.4](15_panic.md#1544-panic-during-release) |
| `R-15-SINK-1` | [15_panic.md §15.8](15_panic.md#158-panic-delivery) |
| `R-15-SINK-10` | [15_panic.md §15.8.3](15_panic.md#1583-the-sink-stack) |
| `R-15-SINK-11` | [15_panic.md §15.8.4](15_panic.md#1584-walk-semantics) |
| `R-15-SINK-12` | [15_panic.md §15.8.4](15_panic.md#1584-walk-semantics) |
| `R-15-SINK-13` | [15_panic.md §15.8.5](15_panic.md#1585-sink-panic-and-timeout) |
| `R-15-SINK-14` | [15_panic.md §15.8.5](15_panic.md#1585-sink-panic-and-timeout) |
| `R-15-SINK-15` | [15_panic.md §15.8.5](15_panic.md#1585-sink-panic-and-timeout) |
| `R-15-SINK-16` | [15_panic.md §15.8.5](15_panic.md#1585-sink-panic-and-timeout) |
| `R-15-SINK-17` | [15_panic.md §15.8](15_panic.md#158-panic-delivery) |
| `R-15-SINK-18` | [15_panic.md §15.8.5](15_panic.md#1585-sink-panic-and-timeout) |
| `R-15-SINK-19` | [15_panic.md §15.9.1](15_panic.md#1591-register-and-sinkhandle) |
| `R-15-SINK-2` | [15_panic.md §15.8](15_panic.md#158-panic-delivery) |
| `R-15-SINK-20` | [15_panic.md §15.8.2](15_panic.md#1582-the-panicrecord) |
| `R-15-SINK-21` | [15_panic.md §15.8.2](15_panic.md#1582-the-panicrecord) |
| `R-15-SINK-3` | [15_panic.md §15.8.1](15_panic.md#1581-sink-contract-and-outcome) |
| `R-15-SINK-4` | [15_panic.md §15.8.1](15_panic.md#1581-sink-contract-and-outcome) |
| `R-15-SINK-5` | [15_panic.md §15.8.2](15_panic.md#1582-the-panicrecord) |
| `R-15-SINK-6` | [15_panic.md §15.8.2](15_panic.md#1582-the-panicrecord) |
| `R-15-SINK-7` | [15_panic.md §15.8.3](15_panic.md#1583-the-sink-stack) |
| `R-15-SINK-8` | [15_panic.md §15.8.3](15_panic.md#1583-the-sink-stack) |
| `R-15-SINK-9` | [15_panic.md §15.8.3](15_panic.md#1583-the-sink-stack) |
| `R-15-TERM-1` | [15_panic.md §15.8.7](15_panic.md#1587-termination) |
| `R-15-TERM-2` | [15_panic.md §15.8.7](15_panic.md#1587-termination) |
| `R-15-TRY-1` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-10` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-2` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-3` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-4` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-5` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-6` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-7` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-8` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-TRY-9` | [15_panic.md §15.3](15_panic.md#153-try) |
| `R-15-WITH-1` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-10` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-11` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-12` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-13` | [15_panic.md §15.4.4](15_panic.md#1544-panic-during-release) |
| `R-15-WITH-14` | [15_panic.md §15.4.4](15_panic.md#1544-panic-during-release) |
| `R-15-WITH-15` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-16` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-17` | [15_panic.md §15.4.1](15_panic.md#1541-ownership-of-releasable-values) |
| `R-15-WITH-18` | [15_panic.md §15.4.2](15_panic.md#1542-releasable-members-in-groups-and-classes) |
| `R-15-WITH-2` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-20` | [15_panic.md §15.4.4](15_panic.md#1544-panic-during-release) |
| `R-15-WITH-21` | [15_panic.md §15.4.1](15_panic.md#1541-ownership-of-releasable-values) |
| `R-15-WITH-22` | [15_panic.md §15.4.2](15_panic.md#1542-releasable-members-in-groups-and-classes) |
| `R-15-WITH-23` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-24` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-25` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-26` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-27` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-28` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-29` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-3` | [15_panic.md §15.4.1](15_panic.md#1541-ownership-of-releasable-values) |
| `R-15-WITH-30` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-31` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-32` | [15_panic.md §15.4.3](15_panic.md#1543-collections-of-releasable-types) |
| `R-15-WITH-33` | [15_panic.md §15.4](15_panic.md#154-with) |
| `R-15-WITH-4` | [15_panic.md §15.4.1](15_panic.md#1541-ownership-of-releasable-values) |
| `R-15-WITH-6` | [15_panic.md §15.4.2](15_panic.md#1542-releasable-members-in-groups-and-classes) |
| `R-15-WITH-7` | [15_panic.md §15.4.2](15_panic.md#1542-releasable-members-in-groups-and-classes) |
| `R-15-WITH-8` | [15_panic.md §15.4.2](15_panic.md#1542-releasable-members-in-groups-and-classes) |
| `R-15-WITH-9` | [15_panic.md §15.4.2](15_panic.md#1542-releasable-members-in-groups-and-classes) |
| `R-16-ADDR-1` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-CB-1` | [16_gateways.md §16.4](16_gateways.md#164-callbacks) |
| `R-16-CB-10` | [16_gateways.md §16.4.4](16_gateways.md#1644-callback-safety) |
| `R-16-CB-11` | [16_gateways.md §16.4.4](16_gateways.md#1644-callback-safety) |
| `R-16-CB-12` | [16_gateways.md §16.4.4](16_gateways.md#1644-callback-safety) |
| `R-16-CB-13` | [16_gateways.md §16.4.5](16_gateways.md#1645-compiler-responsibility) |
| `R-16-CB-14` | [16_gateways.md §16.4.6](16_gateways.md#1646-callback-overflow-policy) |
| `R-16-CB-15` | [16_gateways.md §16.4.6](16_gateways.md#1646-callback-overflow-policy) |
| `R-16-CB-16` | [16_gateways.md §16.4.5](16_gateways.md#1645-compiler-responsibility) |
| `R-16-CB-17` | [16_gateways.md §16.4.2](16_gateways.md#1642-pull-callbacks-brava-supplies-data-to-c) |
| `R-16-CB-18` | [16_gateways.md §16.4.7](16_gateways.md#1647-the-callback-entry-points) |
| `R-16-CB-2` | [16_gateways.md §16.4.1](16_gateways.md#1641-push-callbacks-c-delivers-data-to-brava) |
| `R-16-CB-3` | [16_gateways.md §16.4.2](16_gateways.md#1642-pull-callbacks-brava-supplies-data-to-c) |
| `R-16-CB-4` | [16_gateways.md §16.4.2](16_gateways.md#1642-pull-callbacks-brava-supplies-data-to-c) |
| `R-16-CB-5` | [16_gateways.md §16.4.3](16_gateways.md#1643-request-response-callbacks) |
| `R-16-CB-6` | [16_gateways.md §16.4.3.1](16_gateways.md#16431-the-respond-built-in) |
| `R-16-CB-7` | [16_gateways.md §16.4.3.1](16_gateways.md#16431-the-respond-built-in) |
| `R-16-CB-8` | [16_gateways.md §16.4.3.1](16_gateways.md#16431-the-respond-built-in) |
| `R-16-CB-9` | [16_gateways.md §16.4.3.1](16_gateways.md#16431-the-respond-built-in) |
| `R-16-CEXP-1` | [16_gateways.md §16.8](16_gateways.md#168-c-export-gateway-functions) |
| `R-16-CEXP-2` | [16_gateways.md §16.8](16_gateways.md#168-c-export-gateway-functions) |
| `R-16-CEXP-4` | [16_gateways.md §16.8.2](16_gateways.md#1682-reachable-call-graph-constraint) |
| `R-16-CEXP-5` | [16_gateways.md §16.8.2](16_gateways.md#1682-reachable-call-graph-constraint) |
| `R-16-CEXP-6` | [16_gateways.md §16.8](16_gateways.md#168-c-export-gateway-functions) |
| `R-16-CEXP-7` | [16_gateways.md §16.8](16_gateways.md#168-c-export-gateway-functions) |
| `R-16-CIF-1` | [16_gateways.md §16.3](16_gateways.md#163-c-interop-and-foreign-function-binding) |
| `R-16-CIF-10` | [16_gateways.md §16.3.1](16_gateways.md#1631-binding-syntax) |
| `R-16-CIF-2` | [16_gateways.md §16.3.1](16_gateways.md#1631-binding-syntax) |
| `R-16-CIF-3` | [16_gateways.md §16.3.1](16_gateways.md#1631-binding-syntax) |
| `R-16-CIF-4` | [16_gateways.md §16.3.2](16_gateways.md#1632-type-marshalling) |
| `R-16-CIF-5` | [16_gateways.md §16.3.3](16_gateways.md#1633-short-form-and-full-form-coexistence) |
| `R-16-CIF-6` | [16_gateways.md §16.3.4](16_gateways.md#1634-supported-c-types) |
| `R-16-CIF-7` | [16_gateways.md §16.3.4](16_gateways.md#1634-supported-c-types) |
| `R-16-CIF-8` | [16_gateways.md §16.3.4](16_gateways.md#1634-supported-c-types) |
| `R-16-CIF-9` | [16_gateways.md §16.3.1](16_gateways.md#1631-binding-syntax) |
| `R-16-DEF-1` | [16_gateways.md §16](16_gateways.md#16-gateways) |
| `R-16-DEF-2` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-DISC-1` | [16_gateways.md §16.6](16_gateways.md#166-gateway-discipline) |
| `R-16-DISC-2` | [16_gateways.md §16.6.1](16_gateways.md#1661-aliasing-through-opaque-handles) |
| `R-16-EXT-1` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-EXT-2` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-EXT-3` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-EXT-4` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-EXT-5` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-FORM-1` | [16_gateways.md §16.9.8](16_gateways.md#1698-gateway-function-table) |
| `R-16-HWTYPE-1` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-HWTYPE-2` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-HWTYPE-3` | [16_gateways.md §16.1](16_gateways.md#161-external-functions) |
| `R-16-INTR-1` | [16_gateways.md §16.9.1](16_gateways.md#1691-purpose) |
| `R-16-INTR-10` | [16_gateways.md §16.9.6](16_gateways.md#1696-constraint-intrinsics-are-always-impure) |
| `R-16-INTR-11` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-INTR-12` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-INTR-13` | [16_gateways.md §16.9.2](16_gateways.md#1692-type-rules) |
| `R-16-INTR-14` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-INTR-15` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-INTR-16` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-INTR-17` | [16_gateways.md §16.9.7](16_gateways.md#1697-platform-portability) |
| `R-16-INTR-2` | [16_gateways.md §16.9.1](16_gateways.md#1691-purpose) |
| `R-16-INTR-3` | [16_gateways.md §16.9.2](16_gateways.md#1692-type-rules) |
| `R-16-INTR-4` | [16_gateways.md §16.9.2](16_gateways.md#1692-type-rules) |
| `R-16-INTR-5` | [16_gateways.md §16.9.2](16_gateways.md#1692-type-rules) |
| `R-16-INTR-6` | [16_gateways.md §16.9.3](16_gateways.md#1693-simd-vector-types) |
| `R-16-INTR-7` | [16_gateways.md §16.9.3](16_gateways.md#1693-simd-vector-types) |
| `R-16-INTR-8` | [16_gateways.md §16.9.4](16_gateways.md#1694-cryptographic-intrinsics) |
| `R-16-INTR-9` | [16_gateways.md §16.9.5](16_gateways.md#1695-virtualisation-intrinsics) |
| `R-16-INTR-PURE-1` | [16_gateways.md §16.9.9](16_gateways.md#1699-pure-intrinsics-in-packages) |
| `R-16-INTR-PURE-2` | [16_gateways.md §16.9.9](16_gateways.md#1699-pure-intrinsics-in-packages) |
| `R-16-INTR-PURE-3` | [16_gateways.md §16.9.9](16_gateways.md#1699-pure-intrinsics-in-packages) |
| `R-16-INTR-PURE-4` | [16_gateways.md §16.9.9](16_gateways.md#1699-pure-intrinsics-in-packages) |
| `R-16-KERNEL-10` | [16_gateways.md §16.13](16_gateways.md#1613-kernel-translation) |
| `R-16-LAUNDER-1` | [16_gateways.md §16.10](16_gateways.md#1610-no-laundering-of-globals-through-external-bindings) |
| `R-16-LAUNDER-2` | [16_gateways.md §16.10](16_gateways.md#1610-no-laundering-of-globals-through-external-bindings) |
| `R-16-LAYOUT-1` | [16_gateways.md §16.11.1](16_gateways.md#16111-principles) |
| `R-16-LAYOUT-10` | [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `R-16-LAYOUT-11` | [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `R-16-LAYOUT-12` | [16_gateways.md §16.11.1](16_gateways.md#16111-principles) |
| `R-16-LAYOUT-13` | [16_gateways.md §16.11.2](16_gateways.md#16112-the-three-kinds-of-layout-line) |
| `R-16-LAYOUT-2` | [16_gateways.md §16.11.1](16_gateways.md#16111-principles) |
| `R-16-LAYOUT-3` | [16_gateways.md §16.11.2](16_gateways.md#16112-the-three-kinds-of-layout-line) |
| `R-16-LAYOUT-4` | [16_gateways.md §16.11.3](16_gateways.md#16113-static-checks) |
| `R-16-LAYOUT-5` | [16_gateways.md §16.11.3](16_gateways.md#16113-static-checks) |
| `R-16-LAYOUT-6` | [16_gateways.md §16.11.4](16_gateways.md#16114-guarantees) |
| `R-16-LAYOUT-7` | [16_gateways.md §16.11.5](16_gateways.md#16115-default-layouts) |
| `R-16-LAYOUT-8` | [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `R-16-LAYOUT-9` | [16_gateways.md §16.11.6](16_gateways.md#16116-the-gateway-boundary) |
| `R-16-OSNAME-1` | [16_gateways.md §16.3.2](16_gateways.md#1632-type-marshalling) |
| `R-16-PURITY-1` | [16_gateways.md §16.5](16_gateways.md#165-purity-tracking) |
| `R-16-REGION-1` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-2` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-3` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-4` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-5` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-6` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-7` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-8` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-REGION-9` | [16_gateways.md §16.4.8](16_gateways.md#1648-the-programs-memory) |
| `R-16-STR-1` | [16_gateways.md §16.3.2](16_gateways.md#1632-type-marshalling) |
| `R-16-SVC-1` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-10` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-2` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-3` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-4` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-5` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-6` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-7` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-8` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-SVC-9` | [16_gateways.md §16.12](16_gateways.md#1612-out-of-process-service-adapters) |
| `R-16-TRAP-1` | [16_gateways.md §16.7](16_gateways.md#167-gateway-error-trapping) |
| `R-16-TRAP-2` | [16_gateways.md §16.7](16_gateways.md#167-gateway-error-trapping) |
| `R-16-TRAP-5` | [16_gateways.md §16.7](16_gateways.md#167-gateway-error-trapping) |
| `R-16-TRAP-6` | [16_gateways.md §16.7](16_gateways.md#167-gateway-error-trapping) |
| `R-16-TRAP-7` | [16_gateways.md §16.7](16_gateways.md#167-gateway-error-trapping) |
| `R-16-TRUST-1` | [16_gateways.md §16](16_gateways.md#16-gateways) |
| `R-16-WRAP-1` | [16_gateways.md §16.2](16_gateways.md#162-higher-level-gateways) |
| `R-17-ARGS-1` | [library/args.md §17.13](library/args.md#1713-args) |
| `R-17-ARGS-2` | [library/args.md §17.13](library/args.md#1713-args) |
| `R-17-ARGS-3` | [library/args.md §17.13](library/args.md#1713-args) |
| `R-17-ARGS-4` | [library/args.md §17.13](library/args.md#1713-args) |
| `R-17-ARGS-5` | [library/args.md §17.13](library/args.md#1713-args) |
| `R-17-ARGS-6` | [library/args.md §17.13](library/args.md#1713-args) |
| `R-17-ASCII-1` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-2` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-3` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-4` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-5` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-6` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-7` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-ASCII-8` | [library/ascii.md §17.34](library/ascii.md#1734-ascii) |
| `R-17-BASE64-1` | [library/base64.md §17.43](library/base64.md#1743-base64) |
| `R-17-BASE64-2` | [library/base64.md §17.43](library/base64.md#1743-base64) |
| `R-17-BITS-1` | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `R-17-BITS-2` | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `R-17-BITS-3` | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `R-17-BITS-4` | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `R-17-BITS-5` | [library/bits.md §17.4a](library/bits.md#174a-bits) |
| `R-17-BOUNDED-1` | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `R-17-BOUNDED-2` | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `R-17-BOUNDED-3` | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `R-17-BOUNDED-4` | [library/collections.md §17.1.5](library/collections.md#1715-bounded-collections) |
| `R-17-BUILDMANIFEST-1` | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `R-17-BUILDMANIFEST-2` | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `R-17-BUILDMANIFEST-3` | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `R-17-BUILDMANIFEST-4` | [library/buildmanifest.md §17.31](library/buildmanifest.md#1731-buildmanifest) |
| `R-17-CANCEL-1` | [library/concurrency.md §17.8.1](library/concurrency.md#1781-channel-and-concurrent) |
| `R-17-CANCEL-2` | [library/concurrency.md §17.8.1](library/concurrency.md#1781-channel-and-concurrent) |
| `R-17-CLOCK-10` | [library/clock.md §17.14.1](library/clock.md#17141-duration) |
| `R-17-CLOCK-11` | [library/clock.md §17.14.1](library/clock.md#17141-duration) |
| `R-17-CLOCK-12` | [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `R-17-CLOCK-13` | [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `R-17-CLOCK-14` | [library/clock.md §17.14.2](library/clock.md#17142-instant) |
| `R-17-CLOCK-15` | [library/clock.md §17.14.3](library/clock.md#17143-timestamp-and-civil-time) |
| `R-17-CLOCK-16` | [library/clock.md §17.14.3](library/clock.md#17143-timestamp-and-civil-time) |
| `R-17-CLOCK-17` | [library/clock.md §17.14.3](library/clock.md#17143-timestamp-and-civil-time) |
| `R-17-CLOCK-18` | [library/clock.md §17.14.4](library/clock.md#17144-waiting) |
| `R-17-CLOCK-19` | [library/clock.md §17.14.5](library/clock.md#17145-the-leap-second-table) |
| `R-17-CLOCK-20` | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `R-17-CLOCK-21` | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `R-17-CLOCK-22` | [library/clock.md §17.14.6](library/clock.md#17146-providers-and-mock-time) |
| `R-17-CLOCK-23` | [library/clock.md §17.14.8](library/clock.md#17148-recurring-time-of-day) |
| `R-17-CLOCK-24` | [library/clock.md §17.14.8](library/clock.md#17148-recurring-time-of-day) |
| `R-17-CLOCK-6` | [library/clock.md §17.14.7](library/clock.md#17147-time-zones) |
| `R-17-CLOCK-7` | [library/clock.md §17.14.7](library/clock.md#17147-time-zones) |
| `R-17-CLOCK-8` | [library/clock.md §17.14.7](library/clock.md#17147-time-zones) |
| `R-17-CODATA2022-1` | [library/codata2022.md §17.55](library/codata2022.md#1755-codata2022) |
| `R-17-CODATA2022-2` | [library/codata2022.md §17.55](library/codata2022.md#1755-codata2022) |
| `R-17-CODATA2022-3` | [library/codata2022.md §17.55](library/codata2022.md#1755-codata2022) |
| `R-17-CODATA2022-4` | [library/codata2022.md §17.55](library/codata2022.md#1755-codata2022) |
| `R-17-CODATA2022-5` | [library/codata2022.md §17.55](library/codata2022.md#1755-codata2022) |
| `R-17-CODATA2022-6` | [library/codata2022.md §17.55](library/codata2022.md#1755-codata2022) |
| `R-17-CODEC-1` | [library/imagecodec.md §17.45](library/imagecodec.md#1745-imagecodec) |
| `R-17-CODEC-2` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-3` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-4` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-5` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-6` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-7` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-8` | [library/imagecodec.md §17.45.2](library/imagecodec.md#17452-rules-for-every-decoder) |
| `R-17-CODEC-BMP-1` | [library/imagecodec.md §17.45.6](library/imagecodec.md#17456-bmp) |
| `R-17-CODEC-BMP-2` | [library/imagecodec.md §17.45.6](library/imagecodec.md#17456-bmp) |
| `R-17-CODEC-JPEG-1` | [library/imagecodec.md §17.45.7](library/imagecodec.md#17457-jpeg-baseline) |
| `R-17-CODEC-JPEG-2` | [library/imagecodec.md §17.45.7](library/imagecodec.md#17457-jpeg-baseline) |
| `R-17-CODEC-JPEG-3` | [library/imagecodec.md §17.45.7](library/imagecodec.md#17457-jpeg-baseline) |
| `R-17-CODEC-JPEG-4` | [library/imagecodec.md §17.45.7](library/imagecodec.md#17457-jpeg-baseline) |
| `R-17-CODEC-NETPBM-1` | [library/imagecodec.md §17.45.5](library/imagecodec.md#17455-netpbm-pbm-pgm-ppm-pam) |
| `R-17-CODEC-NETPBM-2` | [library/imagecodec.md §17.45.5](library/imagecodec.md#17455-netpbm-pbm-pgm-ppm-pam) |
| `R-17-CODEC-PNG-1` | [library/imagecodec.md §17.45.3](library/imagecodec.md#17453-png) |
| `R-17-CODEC-PNG-2` | [library/imagecodec.md §17.45.3](library/imagecodec.md#17453-png) |
| `R-17-CODEC-PNG-3` | [library/imagecodec.md §17.45.3](library/imagecodec.md#17453-png) |
| `R-17-CODEC-PNG-4` | [library/imagecodec.md §17.45.3](library/imagecodec.md#17453-png) |
| `R-17-CODEC-PNG-5` | [library/imagecodec.md §17.45.3](library/imagecodec.md#17453-png) |
| `R-17-CODEC-PNG-6` | [library/imagecodec.md §17.45.3](library/imagecodec.md#17453-png) |
| `R-17-CODEC-QOI-1` | [library/imagecodec.md §17.45.4](library/imagecodec.md#17454-qoi) |
| `R-17-CODEC-QOI-2` | [library/imagecodec.md §17.45.4](library/imagecodec.md#17454-qoi) |
| `R-17-COLL-1` | [library/collections.md §17.1](library/collections.md#171-collections) |
| `R-17-COLL-2` | [library/collections.md §17.1](library/collections.md#171-collections) |
| `R-17-COLL-3` | [library/collections.md §17.1](library/collections.md#171-collections) |
| `R-17-COLL-4` | [library/collections.md §17.1](library/collections.md#171-collections) |
| `R-17-CRYPTO-1` | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `R-17-CRYPTO-2` | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `R-17-CRYPTO-3` | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `R-17-CRYPTO-4` | [library/crypto.md §17.28](library/crypto.md#1728-crypto) |
| `R-17-CUSTOMARY-1` | [library/customary.md §17.52](library/customary.md#1752-customary) |
| `R-17-CUSTOMARY-2` | [library/customary.md §17.52](library/customary.md#1752-customary) |
| `R-17-CUSTOMARY-3` | [library/customary.md §17.52](library/customary.md#1752-customary) |
| `R-17-CUSTOMARY-4` | [library/customary.md §17.52](library/customary.md#1752-customary) |
| `R-17-DISC-1` | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `R-17-DISC-2` | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `R-17-DISC-3` | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `R-17-DISC-4` | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `R-17-DISC-5` | [library/discrete.md §17.6](library/discrete.md#176-discrete) |
| `R-17-DISPLAY-1` | [library/display.md §17.49](library/display.md#1749-display) |
| `R-17-DISPLAY-10` | [library/display.md §17.49.5](library/display.md#17495-events) |
| `R-17-DISPLAY-11` | [library/display.md §17.49.5](library/display.md#17495-events) |
| `R-17-DISPLAY-13` | [library/display.md §17.49.4](library/display.md#17494-frames-on-the-channel) |
| `R-17-DISPLAY-14` | [library/display.md §17.49.7](library/display.md#17497-displayhostscripted) |
| `R-17-DISPLAY-15` | [library/display.md §17.49.5](library/display.md#17495-events) |
| `R-17-DISPLAY-2` | [library/display.md §17.49.2](library/display.md#17492-windows-and-their-ends) |
| `R-17-DISPLAY-3` | [library/display.md §17.49.2](library/display.md#17492-windows-and-their-ends) |
| `R-17-DISPLAY-4` | [library/display.md §17.49.2](library/display.md#17492-windows-and-their-ends) |
| `R-17-DISPLAY-5` | [library/display.md §17.49.3](library/display.md#17493-frames) |
| `R-17-DISPLAY-6` | [library/display.md §17.49.3](library/display.md#17493-frames) |
| `R-17-DISPLAY-8` | [library/display.md §17.49.5](library/display.md#17495-events) |
| `R-17-DISPLAY-9` | [library/display.md §17.49.5](library/display.md#17495-events) |
| `R-17-DISPLAY-TERM-1` | [library/display.md §17.49.6](library/display.md#17496-displayhostterminal) |
| `R-17-DISPLAY-TERM-2` | [library/display.md §17.49.6](library/display.md#17496-displayhostterminal) |
| `R-17-DISPLAY-TEST-1` | [library/display.md §17.49.7](library/display.md#17497-displayhostscripted) |
| `R-17-DISPLAY-WEB-1` | [library/display.md §17.49.8](library/display.md#17498-displayhostbrowser) |
| `R-17-DISPLAY-WEB-2` | [library/display.md §17.49.8](library/display.md#17498-displayhostbrowser) |
| `R-17-DISPLAY-WEB-3` | [library/display.md §17.49.8](library/display.md#17498-displayhostbrowser) |
| `R-17-DISPLAY-WEB-4` | [library/display.md §17.49.8](library/display.md#17498-displayhostbrowser) |
| `R-17-DISPLAY-WIN-0` | [library/display.md §17.49.10](library/display.md#174910-displayhostwindows) |
| `R-17-DISPLAY-WIN-1` | [library/display.md §17.49.10](library/display.md#174910-displayhostwindows) |
| `R-17-DISPLAY-WIN-2` | [library/display.md §17.49.10](library/display.md#174910-displayhostwindows) |
| `R-17-DISPLAY-WIN-3` | [library/display.md §17.49.10](library/display.md#174910-displayhostwindows) |
| `R-17-DISPLAY-X11-0` | [library/display.md §17.49.9](library/display.md#17499-displayhostx11) |
| `R-17-DISPLAY-X11-1` | [library/display.md §17.49.9](library/display.md#17499-displayhostx11) |
| `R-17-DISPLAY-X11-2` | [library/display.md §17.49.9](library/display.md#17499-displayhostx11) |
| `R-17-DISPLAY-X11-3` | [library/display.md §17.49.9](library/display.md#17499-displayhostx11) |
| `R-17-DRAW-1` | [library/drawing.md §17.46](library/drawing.md#1746-drawing) |
| `R-17-DRAW-10` | [library/drawing.md §17.46.5](library/drawing.md#17465-errors-hit-testing-and-display) |
| `R-17-DRAW-11` | [library/drawing.md §17.46.5](library/drawing.md#17465-errors-hit-testing-and-display) |
| `R-17-DRAW-2` | [library/drawing.md §17.46.1](library/drawing.md#17461-geometry) |
| `R-17-DRAW-3` | [library/drawing.md §17.46.2](library/drawing.md#17462-paths) |
| `R-17-DRAW-4` | [library/drawing.md §17.46.2](library/drawing.md#17462-paths) |
| `R-17-DRAW-5` | [library/drawing.md §17.46.2](library/drawing.md#17462-paths) |
| `R-17-DRAW-6` | [library/drawing.md §17.46.3](library/drawing.md#17463-paint-and-strokes) |
| `R-17-DRAW-7` | [library/drawing.md §17.46.3](library/drawing.md#17463-paint-and-strokes) |
| `R-17-DRAW-8` | [library/drawing.md §17.46.4](library/drawing.md#17464-items-and-pictures) |
| `R-17-DRAW-9` | [library/drawing.md §17.46.4](library/drawing.md#17464-items-and-pictures) |
| `R-17-ENV-1` | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `R-17-ENV-2` | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `R-17-ENV-3` | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `R-17-ENV-4` | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `R-17-ENV-5` | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `R-17-ENV-6` | [library/environment.md §17.17](library/environment.md#1717-environment) |
| `R-17-FILE-1` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-10` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-11` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-12` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-13` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-14` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-15` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-16` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-17` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-18` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-19` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-2` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-20` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-3` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-4` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-5` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-6` | [library/file.md §17.11.1](library/file.md#17111-operating-system-names) |
| `R-17-FILE-7` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-8` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FILE-9` | [library/file.md §17.11](library/file.md#1711-file) |
| `R-17-FONT-1` | [library/drawing.md §17.46.12](library/drawing.md#174612-text-and-fonts) |
| `R-17-FONT-2` | [library/drawing.md §17.46.12](library/drawing.md#174612-text-and-fonts) |
| `R-17-FONT-3` | [library/drawing.md §17.46.12](library/drawing.md#174612-text-and-fonts) |
| `R-17-FORMAT-1` | [library/format.md §17.5](library/format.md#175-format) |
| `R-17-FORMAT-2` | [library/format.md §17.5](library/format.md#175-format) |
| `R-17-FORMAT-3` | [library/format.md §17.5](library/format.md#175-format) |
| `R-17-FORMAT-4` | [library/format.md §17.5](library/format.md#175-format) |
| `R-17-FORMAT-5` | [library/format.md §17.5](library/format.md#175-format) |
| `R-17-FORMAT-6` | [library/format.md §17.5](library/format.md#175-format) |
| `R-17-GRAMMAR-1` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-2` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-3` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-4` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-5` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-6` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-7` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-8` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-GRAMMAR-9` | [library/parse.md §17.22.3](library/parse.md#17223-grammars) |
| `R-17-HASH-1` | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `R-17-HASH-2` | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `R-17-HASH-3` | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `R-17-HASH-4` | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `R-17-HASH-5` | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `R-17-HASH-SHA1-1` | [library/hash.md §17.20](library/hash.md#1720-hash) |
| `R-17-HTML-1` | [library/html.md §17.23](library/html.md#1723-html) |
| `R-17-HTML-2` | [library/html.md §17.23](library/html.md#1723-html) |
| `R-17-HTML-3` | [library/html.md §17.23](library/html.md#1723-html) |
| `R-17-HTML-4` | [library/html.md §17.23](library/html.md#1723-html) |
| `R-17-HTTPD-1` | [library/httpserver.md §17.50](library/httpserver.md#1750-httpserver) |
| `R-17-HTTPD-10` | [library/httpserver.md §17.50.5](library/httpserver.md#17505-policies-in-the-front-end) |
| `R-17-HTTPD-11` | [library/httpserver.md §17.50.5](library/httpserver.md#17505-policies-in-the-front-end) |
| `R-17-HTTPD-12` | [library/httpserver.md §17.50.5](library/httpserver.md#17505-policies-in-the-front-end) |
| `R-17-HTTPD-13` | [library/httpserver.md §17.50.6](library/httpserver.md#17506-connections-and-limits) |
| `R-17-HTTPD-14` | [library/httpserver.md §17.50.6](library/httpserver.md#17506-connections-and-limits) |
| `R-17-HTTPD-15` | [library/httpserver.md §17.50.6](library/httpserver.md#17506-connections-and-limits) |
| `R-17-HTTPD-16` | [library/httpserver.md §17.50.7](library/httpserver.md#17507-deployment) |
| `R-17-HTTPD-17` | [library/httpserver.md §17.50.8](library/httpserver.md#17508-status-codes) |
| `R-17-HTTPD-18` | [library/httpserver.md §17.50.9](library/httpserver.md#17509-the-scripted-front-end) |
| `R-17-HTTPD-2` | [library/httpserver.md §17.50](library/httpserver.md#1750-httpserver) |
| `R-17-HTTPD-3` | [library/httpserver.md §17.50.1](library/httpserver.md#17501-configuration) |
| `R-17-HTTPD-4` | [library/httpserver.md §17.50.1](library/httpserver.md#17501-configuration) |
| `R-17-HTTPD-5` | [library/httpserver.md §17.50.2](library/httpserver.md#17502-services-and-workers) |
| `R-17-HTTPD-6` | [library/httpserver.md §17.50.2](library/httpserver.md#17502-services-and-workers) |
| `R-17-HTTPD-7` | [library/httpserver.md §17.50.3](library/httpserver.md#17503-requests) |
| `R-17-HTTPD-8` | [library/httpserver.md §17.50.3](library/httpserver.md#17503-requests) |
| `R-17-HTTPD-9` | [library/httpserver.md §17.50.4](library/httpserver.md#17504-replies) |
| `R-17-HW-1` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-10` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-12` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-13` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-14` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-2` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-3` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-4` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-5` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-6` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-7` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-8` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-HW-9` | [library/hardware.md §17.21](library/hardware.md#1721-hardware) |
| `R-17-IMAGE-1` | [library/image.md §17.44](library/image.md#1744-image) |
| `R-17-IMAGE-10` | [library/image.md §17.44.5](library/image.md#17445-compositing) |
| `R-17-IMAGE-11` | [library/image.md §17.44.5](library/image.md#17445-compositing) |
| `R-17-IMAGE-12` | [library/image.md §17.44.6](library/image.md#17446-resizing-and-conversion) |
| `R-17-IMAGE-13` | [library/image.md §17.44.6](library/image.md#17446-resizing-and-conversion) |
| `R-17-IMAGE-14` | [library/image.md §17.44.6](library/image.md#17446-resizing-and-conversion) |
| `R-17-IMAGE-15` | [library/image.md §17.44.6](library/image.md#17446-resizing-and-conversion) |
| `R-17-IMAGE-16` | [library/image.md §17.44.7](library/image.md#17447-srgb-tables) |
| `R-17-IMAGE-17` | [library/image.md §17.44.8](library/image.md#17448-errors) |
| `R-17-IMAGE-18` | [library/image.md §17.44.9](library/image.md#17449-performance-contract) |
| `R-17-IMAGE-19` | [library/image.md §17.44.2](library/image.md#17442-the-raster-class) |
| `R-17-IMAGE-2` | [library/image.md §17.44.1](library/image.md#17441-pixels-and-coordinates) |
| `R-17-IMAGE-20` | [library/image.md §17.44.2](library/image.md#17442-the-raster-class) |
| `R-17-IMAGE-3` | [library/image.md §17.44.1](library/image.md#17441-pixels-and-coordinates) |
| `R-17-IMAGE-4` | [library/image.md §17.44.2](library/image.md#17442-the-raster-class) |
| `R-17-IMAGE-5` | [library/image.md §17.44.2](library/image.md#17442-the-raster-class) |
| `R-17-IMAGE-6` | [library/image.md §17.44.2](library/image.md#17442-the-raster-class) |
| `R-17-IMAGE-7` | [library/image.md §17.44.3](library/image.md#17443-per-pixel-functions) |
| `R-17-IMAGE-8` | [library/image.md §17.44.3](library/image.md#17443-per-pixel-functions) |
| `R-17-IMAGE-9` | [library/image.md §17.44.4](library/image.md#17444-geometry-operations) |
| `R-17-INFLATE-1` | [library/inflate.md §17.42](library/inflate.md#1742-inflate) |
| `R-17-INFLATE-10` | [library/inflate.md §17.42.2](library/inflate.md#17422-encoding-rules) |
| `R-17-INFLATE-11` | [library/inflate.md §17.42.3](library/inflate.md#17423-checksums) |
| `R-17-INFLATE-2` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-3` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-4` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-5` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-6` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-7` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-8` | [library/inflate.md §17.42.1](library/inflate.md#17421-decoding-rules) |
| `R-17-INFLATE-9` | [library/inflate.md §17.42.2](library/inflate.md#17422-encoding-rules) |
| `R-17-INFORMATION-1` | [library/information.md §17.53](library/information.md#1753-information) |
| `R-17-INFORMATION-2` | [library/information.md §17.53](library/information.md#1753-information) |
| `R-17-INFORMATION-3` | [library/information.md §17.53](library/information.md#1753-information) |
| `R-17-IO-1` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-IO-2` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-IO-3` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-IO-4` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-IO-5` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-IO-6` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-IO-7` | [library/io.md §17.10](library/io.md#1710-io) |
| `R-17-JSON-1` | [library/json.md §17.25](library/json.md#1725-json) |
| `R-17-JSON-10` | [library/json.md §17.25.1](library/json.md#17251-the-json-mapping-of-a-bounded-type) |
| `R-17-JSON-11` | [library/json.md §17.25.1](library/json.md#17251-the-json-mapping-of-a-bounded-type) |
| `R-17-JSON-12` | [library/json.md §17.25.1](library/json.md#17251-the-json-mapping-of-a-bounded-type) |
| `R-17-JSON-2` | [library/json.md §17.25](library/json.md#1725-json) |
| `R-17-JSON-3` | [library/json.md §17.25](library/json.md#1725-json) |
| `R-17-JSON-4` | [library/json.md §17.25](library/json.md#1725-json) |
| `R-17-JSON-5` | [library/json.md §17.25](library/json.md#1725-json) |
| `R-17-JSON-6` | [library/json.md §17.25](library/json.md#1725-json) |
| `R-17-JSON-7` | [library/json.md §17.25.1](library/json.md#17251-the-json-mapping-of-a-bounded-type) |
| `R-17-JSON-8` | [library/json.md §17.25.1](library/json.md#17251-the-json-mapping-of-a-bounded-type) |
| `R-17-JSON-9` | [library/json.md §17.25.1](library/json.md#17251-the-json-mapping-of-a-bounded-type) |
| `R-17-KERNEL-11` | [library/kernel.md §17.48.4](library/kernel.md#17484-equivalence) |
| `R-17-KERNEL-8` | [library/kernel.md §17.48.2](library/kernel.md#17482-kernel-library) |
| `R-17-KERNEL-9` | [library/kernel.md §17.48.3](library/kernel.md#17483-input-words) |
| `R-17-LAYOUT-1` | [library/layout.md §17.32](library/layout.md#1732-layout) |
| `R-17-LAYOUT-2` | [library/layout.md §17.32](library/layout.md#1732-layout) |
| `R-17-LEVEL-1` | [library/level.md §17.54](library/level.md#1754-level) |
| `R-17-LEVEL-2` | [library/level.md §17.54](library/level.md#1754-level) |
| `R-17-LEVEL-3` | [library/level.md §17.54](library/level.md#1754-level) |
| `R-17-LEVEL-4` | [library/level.md §17.54](library/level.md#1754-level) |
| `R-17-LEVEL-5` | [library/level.md §17.54](library/level.md#1754-level) |
| `R-17-LINK-1` | [library/concurrency.md §17.8.3](library/concurrency.md#1783-remote-links) |
| `R-17-LINK-2` | [library/concurrency.md §17.8.3](library/concurrency.md#1783-remote-links) |
| `R-17-LINK-3` | [library/concurrency.md §17.8.3](library/concurrency.md#1783-remote-links) |
| `R-17-LINK-4` | [library/concurrency.md §17.8.3](library/concurrency.md#1783-remote-links) |
| `R-17-LINK-5` | [library/concurrency.md §17.8.3](library/concurrency.md#1783-remote-links) |
| `R-17-LINK-6` | [library/concurrency.md §17.8.3](library/concurrency.md#1783-remote-links) |
| `R-17-LIST-1` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-10` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-11` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-12` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-13` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-14` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-15` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-2` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-3` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-4` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-5` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-6` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-7` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-8` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LIST-9` | [library/collections.md §17.1.1](library/collections.md#1711-list) |
| `R-17-LOCALE-1` | [library/locale.md §17.36](library/locale.md#1736-locale) |
| `R-17-LOCALE-2` | [library/locale.md §17.36](library/locale.md#1736-locale) |
| `R-17-LOG-1` | [library/logging.md §17.37](library/logging.md#1737-logging) |
| `R-17-LOG-2` | [library/logging.md §17.37](library/logging.md#1737-logging) |
| `R-17-MAP-1` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-10` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-11` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-12` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-2` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-3` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-4` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-5` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-6` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-7` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-8` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MAP-9` | [library/collections.md §17.1.3](library/collections.md#1713-map) |
| `R-17-MATCH-1` | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `R-17-MATCH-2` | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `R-17-MATCH-3` | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `R-17-MATCH-4` | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `R-17-MATCH-5` | [library/parse.md §17.22.4](library/parse.md#17224-match) |
| `R-17-MATH-1` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-10` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-11` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-12` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-13` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-14` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-15` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-16` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-2` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-3` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-4` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-5` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-6` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-7` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-8` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-MATH-9` | [library/math.md §17.4](library/math.md#174-math) |
| `R-17-NET-1` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-10` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-11` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-12` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-13` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-14` | [library/net.md §17.12.1](library/net.md#17121-smtp-submission) |
| `R-17-NET-15` | [library/net.md §17.12.2](library/net.md#17122-tls-server-role) |
| `R-17-NET-16` | [library/net.md §17.12.2](library/net.md#17122-tls-server-role) |
| `R-17-NET-17` | [library/net.md §17.12.2](library/net.md#17122-tls-server-role) |
| `R-17-NET-18` | [library/net.md §17.12.2](library/net.md#17122-tls-server-role) |
| `R-17-NET-19` | [library/net.md §17.12.2](library/net.md#17122-tls-server-role) |
| `R-17-NET-2` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-3` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-4` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-5` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-6` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-7` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-8` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NET-9` | [library/net.md §17.12](library/net.md#1712-net) |
| `R-17-NUMBER-1` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-2` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-3` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-4` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-5` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-6` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-7` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-8` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-NUMBER-9` | [library/number.md §17.56](library/number.md#1756-number) |
| `R-17-PANIC-1` | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `R-17-PANIC-2` | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `R-17-PANIC-3` | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `R-17-PANIC-4` | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `R-17-PANIC-5` | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `R-17-PANIC-6` | [library/panic.md §17.26](library/panic.md#1726-panic) |
| `R-17-PARSE-1` | [library/parse.md §17.22](library/parse.md#1722-parse) |
| `R-17-PARSE-10` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-11` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-12` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-13` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-14` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-15` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-16` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-17` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-18` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-19` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-2` | [library/parse.md §17.22](library/parse.md#1722-parse) |
| `R-17-PARSE-21` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-22` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-23` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-24` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-25` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-26` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-27` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-28` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-3` | [library/parse.md §17.22](library/parse.md#1722-parse) |
| `R-17-PARSE-4` | [library/parse.md §17.22](library/parse.md#1722-parse) |
| `R-17-PARSE-5` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-6` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-7` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSE-9` | [library/parse.md §17.22.1](library/parse.md#17221-parsert) |
| `R-17-PARSEBEH-1` | [library/parse.md §17.22.2](library/parse.md#17222-matching) |
| `R-17-PARSEBEH-2` | [library/parse.md §17.22.7](library/parse.md#17227-behavioural-notes) |
| `R-17-PARSEBEH-3` | [library/parse.md §17.22.7](library/parse.md#17227-behavioural-notes) |
| `R-17-PARSEBEH-5` | [library/parse.md §17.22.7](library/parse.md#17227-behavioural-notes) |
| `R-17-PARSEBEH-6` | [library/parse.md §17.22.7](library/parse.md#17227-behavioural-notes) |
| `R-17-PARSEERR-1` | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `R-17-PARSEERR-2` | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `R-17-PARSEERR-3` | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `R-17-PARSEERR-4` | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `R-17-PARSEERR-5` | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `R-17-PARSEERR-6` | [library/parse.md §17.22.5](library/parse.md#17225-parseerror) |
| `R-17-PARSEOP-1` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-2` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-3` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-4` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-5` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-6` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-7` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-8` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSEOP-9` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-PARSESEM-1` | [library/parse.md §17.22.2](library/parse.md#17222-matching) |
| `R-17-PARSESEM-2` | [library/parse.md §17.22.2](library/parse.md#17222-matching) |
| `R-17-PLAT-1` | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `R-17-PLAT-2` | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `R-17-PLAT-3` | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `R-17-PLAT-4` | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `R-17-PLAT-5` | [library/platform.md §17.27](library/platform.md#1727-platform) |
| `R-17-PQ-1` | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `R-17-PQ-2` | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `R-17-PQ-3` | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `R-17-PQ-4` | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `R-17-PQ-5` | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `R-17-PQ-6` | [library/collections.md §17.1.4](library/collections.md#1714-priorityqueue) |
| `R-17-PROC-1` | [library/process.md §17.33](library/process.md#1733-process) |
| `R-17-PROC-10` | [library/process.md §17.33.3](library/process.md#17333-starting-and-owning-a-child) |
| `R-17-PROC-11` | [library/process.md §17.33.3](library/process.md#17333-starting-and-owning-a-child) |
| `R-17-PROC-12` | [library/process.md §17.33.3](library/process.md#17333-starting-and-owning-a-child) |
| `R-17-PROC-13` | [library/process.md §17.33.4](library/process.md#17334-linked-brava-children) |
| `R-17-PROC-14` | [library/process.md §17.33.5](library/process.md#17335-running-to-completion) |
| `R-17-PROC-15` | [library/process.md §17.33.5](library/process.md#17335-running-to-completion) |
| `R-17-PROC-16` | [library/process.md §17.33.6](library/process.md#17336-errors) |
| `R-17-PROC-17` | [library/process.md §17.33.7](library/process.md#17337-the-scripted-provider) |
| `R-17-PROC-18` | [library/process.md §17.33.2](library/process.md#17332-what-a-child-receives) |
| `R-17-PROC-2` | [library/process.md §17.33.1](library/process.md#17331-describing-a-run) |
| `R-17-PROC-3` | [library/process.md §17.33.1](library/process.md#17331-describing-a-run) |
| `R-17-PROC-4` | [library/process.md §17.33.1](library/process.md#17331-describing-a-run) |
| `R-17-PROC-5` | [library/process.md §17.33.1](library/process.md#17331-describing-a-run) |
| `R-17-PROC-6` | [library/process.md §17.33.1](library/process.md#17331-describing-a-run) |
| `R-17-PROC-7` | [library/process.md §17.33.2](library/process.md#17332-what-a-child-receives) |
| `R-17-PROC-8` | [library/process.md §17.33.2](library/process.md#17332-what-a-child-receives) |
| `R-17-PROC-9` | [library/process.md §17.33.3](library/process.md#17333-starting-and-owning-a-child) |
| `R-17-PROTOBUF-FRAME-1` | [library/streams.md §17.35.1](library/streams.md#17351-protobuf-framing) |
| `R-17-PROTOBUF-FRAME-2` | [library/streams.md §17.35.1](library/streams.md#17351-protobuf-framing) |
| `R-17-PROTOBUF-SCHEMA-1` | [library/streams.md §17.35.2](library/streams.md#17352-schema-aware-protobuf-messages) |
| `R-17-PROTOBUF-SCHEMA-2` | [library/streams.md §17.35.2](library/streams.md#17352-schema-aware-protobuf-messages) |
| `R-17-QUERY-1` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-10` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-11` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-12` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-13` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-14` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-15` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-16` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-17` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-18` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-19` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-20` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-21` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-22` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-23` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-24` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-25` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-26` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-27` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-28` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-29` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-3` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-30` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-31` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-32` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-33` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-34` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-35` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-36` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-4` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-5` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-6` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-7` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-8` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-QUERY-9` | [library/query.md §17.2](library/query.md#172-query) |
| `R-17-RANDOM-1` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-10` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-2` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-3` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-4` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-5` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-6` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-7` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RANDOM-8` | [library/random.md §17.16](library/random.md#1716-pseudorandom-and-random) |
| `R-17-RASTER-1` | [library/drawing.md §17.46.6](library/drawing.md#17466-the-rasterizer) |
| `R-17-RASTER-10` | [library/drawing.md §17.46.9](library/drawing.md#17469-strokes) |
| `R-17-RASTER-11` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-12` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-13` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-14` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-15` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-16` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-17` | [library/drawing.md §17.46.10](library/drawing.md#174610-paint-and-compositing) |
| `R-17-RASTER-18` | [library/drawing.md §17.46.11](library/drawing.md#174611-cost) |
| `R-17-RASTER-2` | [library/drawing.md §17.46.6](library/drawing.md#17466-the-rasterizer) |
| `R-17-RASTER-3` | [library/drawing.md §17.46.6](library/drawing.md#17466-the-rasterizer) |
| `R-17-RASTER-4` | [library/drawing.md §17.46.7](library/drawing.md#17467-flattening-curves) |
| `R-17-RASTER-5` | [library/drawing.md §17.46.7](library/drawing.md#17467-flattening-curves) |
| `R-17-RASTER-6` | [library/drawing.md §17.46.7](library/drawing.md#17467-flattening-curves) |
| `R-17-RASTER-7` | [library/drawing.md §17.46.7](library/drawing.md#17467-flattening-curves) |
| `R-17-RASTER-8` | [library/drawing.md §17.46.8](library/drawing.md#17468-coverage-counted-not-estimated) |
| `R-17-RASTER-9` | [library/drawing.md §17.46.8](library/drawing.md#17468-coverage-counted-not-estimated) |
| `R-17-RESULT-1` | [library/result.md §17.7](library/result.md#177-result-type) |
| `R-17-RESULT-2` | [library/result.md §17.7.1](library/result.md#1771-asserterror) |
| `R-17-SAFE-1` | [library/discrete.md §17.6.1](library/discrete.md#1761-safe-alternatives) |
| `R-17-SAMPLE-1` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-SAMPLE-2` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-SAMPLE-3` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-SAMPLE-4` | [library/parse.md §17.22.6](library/parse.md#17226-operations) |
| `R-17-SERVICE-1` | [library/service.md §17.39](library/service.md#1739-service-gateways) |
| `R-17-SERVICE-2` | [library/service.md §17.39](library/service.md#1739-service-gateways) |
| `R-17-SERVICE-3` | [library/service.md §17.39](library/service.md#1739-service-gateways) |
| `R-17-SET-1` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SET-2` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SET-3` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SET-4` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SET-5` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SET-6` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SET-7` | [library/collections.md §17.1.2](library/collections.md#1712-set) |
| `R-17-SHELL-1` | [library/shell.md §17.41](library/shell.md#1741-shell) |
| `R-17-SHELL-2` | [library/shell.md §17.41](library/shell.md#1741-shell) |
| `R-17-SHELL-3` | [library/shell.md §17.41](library/shell.md#1741-shell) |
| `R-17-SI-1` | [library/si.md §17.51](library/si.md#1751-si) |
| `R-17-SI-2` | [library/si.md §17.51](library/si.md#1751-si) |
| `R-17-SI-3` | [library/si.md §17.51](library/si.md#1751-si) |
| `R-17-SI-4` | [library/si.md §17.51](library/si.md#1751-si) |
| `R-17-SI-5` | [library/si.md §17.51](library/si.md#1751-si) |
| `R-17-SI-6` | [library/si.md §17.51](library/si.md#1751-si) |
| `R-17-SQL-1` | [library/sql.md §17.40](library/sql.md#1740-sql) |
| `R-17-SQL-2` | [library/sql.md §17.40](library/sql.md#1740-sql) |
| `R-17-SQL-3` | [library/sql.md §17.40](library/sql.md#1740-sql) |
| `R-17-SQL-4` | [library/sql.md §17.40](library/sql.md#1740-sql) |
| `R-17-SQL-5` | [library/sql.md §17.40](library/sql.md#1740-sql) |
| `R-17-STREAM-1` | [library/streams.md §17.35](library/streams.md#1735-streams) |
| `R-17-STREAM-2` | [library/streams.md §17.35](library/streams.md#1735-streams) |
| `R-17-STREAM-3` | [library/streams.md §17.35](library/streams.md#1735-streams) |
| `R-17-STREAM-4` | [library/streams.md §17.35](library/streams.md#1735-streams) |
| `R-17-STREAM-5` | [library/streams.md §17.35](library/streams.md#1735-streams) |
| `R-17-SVG-1` | [library/svg.md §17.47](library/svg.md#1747-svg) |
| `R-17-SVG-10` | [library/svg.md §17.47.3](library/svg.md#17473-round-trip) |
| `R-17-SVG-11` | [library/svg.md §17.47.2](library/svg.md#17472-reading) |
| `R-17-SVG-2` | [library/svg.md §17.47.1](library/svg.md#17471-writing) |
| `R-17-SVG-3` | [library/svg.md §17.47.1](library/svg.md#17471-writing) |
| `R-17-SVG-4` | [library/svg.md §17.47.1](library/svg.md#17471-writing) |
| `R-17-SVG-5` | [library/svg.md §17.47.2](library/svg.md#17472-reading) |
| `R-17-SVG-6` | [library/svg.md §17.47.2](library/svg.md#17472-reading) |
| `R-17-SVG-7` | [library/svg.md §17.47.2](library/svg.md#17472-reading) |
| `R-17-SVG-8` | [library/svg.md §17.47.2](library/svg.md#17472-reading) |
| `R-17-SVG-9` | [library/svg.md §17.47.2](library/svg.md#17472-reading) |
| `R-17-TASK-1` | [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `R-17-TASK-2` | [library/concurrency.md §17.8.2](library/concurrency.md#1782-task) |
| `R-17-TESTING-1` | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `R-17-TESTING-2` | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `R-17-TESTING-3` | [library/testing.md §17.15](library/testing.md#1715-testing) |
| `R-17-TIME-1` | [library/clock.md §17.14](library/clock.md#1714-time-and-clock) |
| `R-17-TRACE-1` | [library/tracing.md §17.38](library/tracing.md#1738-tracing) |
| `R-17-TZ-1` | [library/timezone.md §17.18](library/timezone.md#1718-timezone) |
| `R-17-TZ-2` | [library/timezone.md §17.18](library/timezone.md#1718-timezone) |
| `R-17-TZ-3` | [library/timezone.md §17.18](library/timezone.md#1718-timezone) |
| `R-17-TZ-4` | [library/timezone.md §17.18](library/timezone.md#1718-timezone) |
| `R-17-TZIF-1` | [library/timezone.md §17.18](library/timezone.md#1718-timezone) |
| `R-17-UTF8-1` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-10` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-11` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-12` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-13` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-14` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-15` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-16` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-3` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-4` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-5` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-6` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-7` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UTF8-9` | [library/utf8.md §17.30](library/utf8.md#1730-utf8) |
| `R-17-UUID-1` | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `R-17-UUID-2` | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `R-17-UUID-3` | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `R-17-UUID-4` | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `R-17-UUID-5` | [library/uuid.md §17.19](library/uuid.md#1719-uuid) |
| `R-17-XML-1` | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `R-17-XML-2` | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `R-17-XML-3` | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `R-17-XML-4` | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `R-17-XML-5` | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `R-17-XML-6` | [library/xml.md §17.24](library/xml.md#1724-xml) |
| `R-20-ARCH-1` | [20_structured_text.md §20.1](20_structured_text.md#201-architecture) |
| `R-20-DEF-1` | [20_structured_text.md §20](20_structured_text.md#20-structured-text-parsing) |
| `R-20-ERROR-1` | [20_structured_text.md §20.2](20_structured_text.md#202-error-model) |
| `R-20-ERROR_TYPES-1` | [20_structured_text.md §20.2](20_structured_text.md#202-error-model) |
| `R-20-HTML-1` | [20_structured_text.md §20.4.1](20_structured_text.md#2041-scope) |
| `R-20-HTML_AUTOCLOSE-1` | [20_structured_text.md §20.4.5](20_structured_text.md#2045-auto-closing) |
| `R-20-HTML_ERRORS-1` | [20_structured_text.md §20.4.6](20_structured_text.md#2046-errors-detected) |
| `R-20-HTML_MODEL-1` | [20_structured_text.md §20.4.2](20_structured_text.md#2042-document-model) |
| `R-20-HTML_QUERY-1` | [20_structured_text.md §20.4.7](20_structured_text.md#2047-query-functions) |
| `R-20-HTML_VOID-1` | [20_structured_text.md §20.4.4](20_structured_text.md#2044-void-elements) |
| `R-20-JSON-1` | [20_structured_text.md §20.6.1](20_structured_text.md#2061-scope) |
| `R-20-JSON-2` | [20_structured_text.md §20.6.2](20_structured_text.md#2062-value-model) |
| `R-20-JSON-8` | [20_structured_text.md §20.6.2](20_structured_text.md#2062-value-model) |
| `R-20-JSON_ACCESS-1` | [20_structured_text.md §20.6.5](20_structured_text.md#2065-access-helpers) |
| `R-20-JSON_ERRORS-1` | [20_structured_text.md §20.6.7](20_structured_text.md#2067-errors-detected) |
| `R-20-JSON_ESCAPE-1` | [20_structured_text.md §20.6.4](20_structured_text.md#2064-string-escaping) |
| `R-20-JSON_ESCAPE-2` | [20_structured_text.md §20.6.4](20_structured_text.md#2064-string-escaping) |
| `R-20-JSON_SERIALISE-1` | [20_structured_text.md §20.6.6](20_structured_text.md#2066-serialisation) |
| `R-20-NOTDO-1` | [20_structured_text.md §20.8](20_structured_text.md#208-what-the-parsers-do-not-do) |
| `R-20-RECOVERY-1` | [20_structured_text.md §20.3](20_structured_text.md#203-recovery-strategies) |
| `R-20-RESULT-1` | [20_structured_text.md §20.2](20_structured_text.md#202-error-model) |
| `R-20-RESULT-2` | [20_structured_text.md §20.2](20_structured_text.md#202-error-model) |
| `R-20-XML-1` | [20_structured_text.md §20.5.1](20_structured_text.md#2051-scope) |
| `R-20-XML_DIFF-1` | [20_structured_text.md §20.5.3](20_structured_text.md#2053-differences-from-html) |
| `R-20-XML_ERRORS-1` | [20_structured_text.md §20.5.6](20_structured_text.md#2056-errors-detected) |
| `R-20-XML_MODEL-1` | [20_structured_text.md §20.5.2](20_structured_text.md#2052-document-model) |
| `R-20-XML_PROLOG-1` | [20_structured_text.md §20.5.5](20_structured_text.md#2055-prolog-parsing) |
