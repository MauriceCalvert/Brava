# FAQ 07 — Why does the compiler enforce naming conventions?

In Brava, `myVariable` is a compile error. `MAX_SIZE` must be a constant.
`Score` must be a type, a package or another type-category name. The naming convention is not a style guide — it
is a language rule the compiler enforces. This FAQ explains why.


## What happens in other languages

### Java and C#

Naming conventions (`camelCase` for variables, `PascalCase` for types,
`UPPER_CASE` for constants) are strong conventions enforced by culture,
code review, and tools like Checkstyle or StyleCop. The compiler itself
does not care. A class named `my_widget` or a variable named
`MAX_SIZE` will compile and run. The conventions are widely followed
because they are productive, but they are not guaranteed.

### Python

PEP 8 defines conventions: `snake_case` for functions and variables,
`PascalCase` for classes, `UPPER_CASE` for constants. Linters enforce
them. The interpreter does not. Python's culture is strong enough that
violations are rare in well-maintained projects, but the language cannot
rely on conventions for semantic purposes.

### Go

Go enforces one convention at the language level: identifiers starting
with an uppercase letter are exported (public); lowercase identifiers
are package-private. This single rule carries semantic weight — it
determines visibility. Beyond this, `gofmt` enforces formatting but
not naming patterns.

### Rust

Rust's compiler warns (but does not error) about naming convention
violations: `snake_case` for functions and variables, `CamelCase` for
types, `SCREAMING_SNAKE_CASE` for constants. The warnings can be
suppressed with `#[allow(non_snake_case)]`. Clippy provides additional
naming checks.


## What Brava does

Brava enforces three naming categories, read from the letters of the
name alone (digits have no case):

```brava
total           # no uppercase letter → variable, parameter or function
half_way_point  # no uppercase letter → variable, parameter or function
PI              # no lowercase letter → constant
MAX_SIZE        # no lowercase letter → constant
Score           # uppercase initial, a lowercase letter, no underscore → type
HalfWayPoint    # MixedCase → type, package, contract, variant
HTTPServer      # consecutive capitals are allowed in MixedCase
```

Words are separated by underscores in value and constant names, and
by capitals in type-category names. A lowercase initial followed by a
capital (`myVector`) and a type-category name with an underscore
(`Half_way_point`) are compile errors.

Single-character names have fixed roles. A single lowercase letter is
allowed only for a `for` loop variable or a function parameter
(`for i in 1..10`, `atan2(y, x)`); every other name has at least two
characters. A single capital letter (`T`, `K`, `V`) is a type parameter
and nothing else. `l`, `I` and `O` are never legal, because they read
as `1`, `l` and `0`:

```brava
i               # loop variable or parameter only
T               # type parameter (a single capital letter)
Score           # type (two or more characters, MixedCase)
myVector        # compile error: lowercase initial with a capital
Half_Way_Point  # compile error: underscore in a type-category name
```

Two names of the same category that differ only in case or
underscores (`Database` and `DataBase`, `half_way` and `halfway`) may
not be visible in the same scope.


## Why the compiler enforces this

### 1. The name tells you what it is

When you see `THRESHOLD` in an expression, you know it is a constant.
When you see `threshold`, you know it is a variable or parameter. When
you see `Threshold`, you know it is a type. No IDE hover, no
jump-to-definition, no context needed. This works because the compiler
guarantees the convention — there is no possibility that someone named
a variable `MAX_SIZE` or a type `count`.

### 2. It resolves parsing ambiguity

Brava's naming conventions help the compiler disambiguate syntax that
would be ambiguous in other languages. For example, `name(argument)` —
is it a function call or a type conversion? In Brava, if the name is
MixedCase, it is a type; if lowercase, a function. This eliminates
ambiguities that C++ parsers struggle with (the "most vexing parse")
without requiring additional syntax.

### 3. Type annotations become lighter

Because type names always start with a capital and variables never do,
the parser can distinguish them without keywords like `let`, `var`, or
`val`. The declaration `total: Score = 0` is unambiguous: `total` is a
variable (lowercase), `Score` is a type (MixedCase).

### 4. One convention, not many

Java has four naming patterns (camelCase, PascalCase, UPPER_CASE,
lowercase packages). Python has five (snake_case, PascalCase,
UPPER_CASE, _private, __mangled). Each must be learned, and violations
must be caught by separate tools. Brava has three patterns determined by
one rule: look at the case of the letters. One rule to learn, zero
configuration, universal enforcement. It summarises as: nouns and
namespaces are MixedCase, verbs and values are lowercase, constants
are SHOUTED.


## What changes in practice

### camelCase programmers adjust their fingers

If you have spent years writing `myVariable`, `firstName`, or
`getScore`, the transition to `my_variable`, `first_name`, `score`
requires retraining muscle memory. This is a genuine adjustment. Type
names carry over unchanged from Java, C#, Rust and Python, which
already write them in MixedCase (`HttpServer`, `Student`). Python and
Rust programmers, who already write `snake_case` values, face the
smallest shift.

The underscore convention has its own readability characteristics,
and there is a small body of empirical research on the question.


## What the research says

Two peer-reviewed studies have investigated camelCase vs underscore
identifiers using controlled experiments.

**Binkley et al. (2009), "To CamelCase or Under_score", ICPC 2009.**
135 subjects (programmers and non-programmers), mostly trained in
camelCase. Used timed response tests. Results: camelCase identifiers
had higher accuracy (odds ratio 1.617, p = 0.013), but subjects took
13.5% longer to recognise them compared to underscore identifiers.
The authors note that subjects were predominantly trained in camelCase,
which may have favoured accuracy for that style.

**Sharif & Maletic (2010), "An Eye Tracking Study on camelCase and
under_score Identifier Styles", ICPC 2010.** 15 programmers, mostly
trained in underscore style. Used eye tracking for quantitative
measurement. Results: no significant difference in accuracy between
the two styles, but subjects recognised underscore identifiers about
20% faster. The eye-tracking data showed that underscore identifiers
required less visual effort to parse.

**What these studies tell us — and what they do not.** Both studies
found that subjects were faster with whichever style they had been
trained in. Binkley's camelCase-trained subjects were more accurate
with camelCase; Sharif's underscore-trained subjects were faster with
underscores. Neither study controlled for training well enough to
isolate the effect of the convention from the effect of familiarity.

The underlying theory, drawn from eye-movement research on natural
language, is that word boundaries aid recognition. Underscores provide
an explicit boundary (like spaces in prose); camelCase requires the
reader to detect word breaks from letter-case transitions, which is
a different visual mechanism. Both work, but the explicit boundary
may have a small edge in recognition speed — consistent with how
spaces work in natural language reading.

**The practical conclusion** is that consistency within a codebase
matters more than which convention is chosen. Both studies support
this, and it is the position Brava takes: the language enforces one
convention universally, eliminating variation. Brava does not claim
that `snake_case` is inherently superior to `camelCase` — only that
enforcing a single convention removes an entire class of style
discussions and ensures that every identifier follows the same visual
pattern. Using underscores for values and capitals for types also
lets the two kinds of name differ at a glance: in
`half_way_point: HalfWayPoint = HALF_WAY_POINT`, each spelling says
what the name is.

### Constants are always visible

In Java, a constant might be `MAX_RETRIES` (field), `MaxRetries`
(enum), or `maxRetries` (static final with team-specific conventions).
In Brava, it is always `MAX_RETRIES`. The reader never wonders whether a
particular name is a constant, a variable, or a type parameter.

### Single-letter type parameters are uppercase

`T`, `K`, `V` are type parameters (single uppercase letter). Because
no other name is spelt that way, writing the letter in a function
signature introduces the parameter; a class lists its letters after
its name:

```brava
class Set(T: Comparable) is Iterable, Formattable
function first(items: List(T)) return T
function sort(items: List(T: Comparable)) return List(T)
```

A misspelt type name such as `Strng` has two or more characters, so it
can only be a type; if no such type exists, it is an undeclared-name
error, never a placeholder that silently makes the function generic.

For the full reasoning, see
[Naming and conventions](../rationale/08_naming_and_conventions.md).


## Summary

| Language | Naming convention | Enforced by | Semantic meaning? |
|----------|------------------|-------------|-------------------|
| Java | camelCase / PascalCase / UPPER_CASE | culture + tools | no |
| Python | PEP 8 (snake_case / PascalCase) | culture + linters | no |
| Go | exported = uppercase initial | compiler (visibility only) | yes (visibility) |
| Rust | snake_case / CamelCase | warnings (suppressible) | no |
| Brava | snake_case / SHOUTED / MixedCase | compiler (hard error) | yes (role) |

Go showed that enforcing one naming rule at the compiler level is
practical and productive. Brava extends this idea: the case pattern of a
name carries semantic meaning, and the compiler guarantees it. The cost
is giving up alternative conventions; the benefit is that every name
is self-describing.
