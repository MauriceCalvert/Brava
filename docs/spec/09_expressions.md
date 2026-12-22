# 9. Expressions

*Normative specification. For design rationale, see [`rationale/06_collections_and_iteration.md`](../rationale/06_collections_and_iteration.md).*

## 9.1 Operator precedence

<!-- R-09-PREC-1, normal -->
Operator precedence has ten tiers, tightest first:

```
14  CALL       function / constructor call
13  POSTFIX    . [] ? '
12  EXP        **                            (right-associative)
11  UNARY      +, - (prefix)
10  MUL        * /                           (no mod, no div, no integer /)
 9  ADD        + -
 8  TO         to                            (unit conversion, §2.14;
                                              non-associative)
 7  CONCAT     &
 6  RANGE      ..                            (non-associative)
 5  COMPARE    == <> < > <= >= in            (non-chaining)
 4  NOT        not                           (cannot mix with binary
                                              boolean without parens)
 3  BOOLEAN    and | or | xor | implies       (single tier; mixing two
                                              requires parens; xor is
                                              non-short-circuit; implies
                                              does not chain)
```

A quantifier expression (`all x in xs: p`, `some x in xs: p`, §9.4.2)
is a prefix form, not a tier: its body extends as far right as the
expression goes, so a quantifier that is an operand of an operator is
written in parentheses (R-09-QUANT-2).

Concatenation has a tier of its own, below the arithmetic operators:
`a & b + c` is `a & (b + c)`. The right operand of `to` is a unit
expression and not an expression (R-02-UNIT-9): `a + b to U` converts
the sum, `U` extends over every `*`, `/` and `**` that follows, and
arithmetic continues only in parentheses, `(a to U) + c`.

*Non-normative status note.* The TO tier is implemented with §2.14, in
an expression and in a unit or named-number definition (fixtures
R-02-UNIT-9, R-02-UNIT-10, R-02-SCALE-4).

<!-- R-09-PREC-2, normal -->
Parentheses override precedence as usual.

<!-- R-09-PREC-3, normal -->
Integer division and modulo are **functions**, not operators —
`Math.quotient(a, b)` and `Math.remainder(a, b)` (§17.4).
Bitwise operations are functions in package `Bits` (§17.4a).
The MUL row of the table holds real division only.

<!-- R-09-PREC-4, robust, E_TYPE -->
`if` and `case` are **statements only**. They have no
expression form. Where C / Rust / Python use a conditional
expression to initialise a variable, Brava uses an `if`
statement plus a plain local, which reassigns freely
(R-00-IMMUT-2):

```brava
label: String = ""
if condition
    label = "v"
else
    label = "^"
end if
```

## 9.2 Compound assignment

`x op= e` is shorthand for `x = x op (e)` (§1.5.3, R-01-OP_COMPOUND-6); `/=` is always `E_NEQ_OPERATOR`.

## 9.3 Short-circuit evaluation

<!-- R-09-SHORT-1, normal -->
`and` and `or` use short-circuit evaluation, left to right.

- `and` stops at the first FALSE operand; the right side is not evaluated.
- `or` stops at the first TRUE operand; the right side is not evaluated.

<!-- R-09-SHORT-2, normal -->
`xor` does NOT short-circuit — both operands always evaluate.
`implies` short-circuits like `or` (R-09-IMPLIES-1): the right
operand is evaluated only when the left is TRUE.

```brava
if index >= 1 and items[index] > THRESHOLD
    ...
end if

if handle? and read(handle) == EXPECTED
    ...
end if
```

<!-- R-09-SHORT-3, normal -->
The compiler implements `and` and `or` as conditional
branches, never as bitwise operations. The second operand is
guaranteed not to be evaluated when the first determines the
result:

```brava
if FALSE and expensive_call()    # expensive_call is never called
    ...
end if

if TRUE  or  expensive_call()    # expensive_call is never called
    ...
end if
```

## 9.4 Mixing boolean operators

<!-- R-09-MIX-1, robust, E_TYPE -->
`and`, `or`, and `xor` share a single precedence tier.
**Mixing** two of them in one expression is a syntax error;
parentheses are mandatory:

```brava
a and b and c                 # legal — same-operator chain
p or q or r                   # legal
x xor y xor z                 # legal

(a and b) or c                # legal — parens force grouping
a or (b and c)                # legal

a and b or c                  # syntax error
p xor q or r                  # syntax error
```

<!-- R-09-MIX-2, robust, E_TYPE -->
`not` is one tier tighter (unary prefix). It applies cleanly
through the comparison level (`not a == b` ≡ `not (a == b)`),
but mixing `not` with a binary boolean operator requires
parentheses:

```brava
not a and b                   # syntax error
(not a) and b                 # legal
not (a and b)                 # legal — applies not to the conjunction
```

### 9.4.1 Implication

<!-- R-09-IMPLIES-1, normal -->
`a implies b` is the Boolean operator *a implies b*. It is defined as
`(not a) or b`: FALSE exactly when `a` is TRUE and `b` is FALSE, TRUE
otherwise. It evaluates left to right and short-circuits: `b` is
evaluated only when `a` is TRUE, so a guard in `a` protects an
operation in `b`:

```brava
ensure result implies index <= count(items)
ensure index <= count(items) implies items[index] > LIMIT   # no read when the guard fails
```

`implies` sits in the BOOLEAN tier (§9.1) beside `and`, `or` and `xor`
and its operands are the comparison-level expressions to its left and
right (`a == b implies c <
d` reads as `(a == b) implies (c < d)`).

<!-- R-09-IMPLIES-2, robust, E_TYPE -->
`implies` mixes with `and`, `or` and `xor` only through parentheses
(R-09-MIX-1), a leading `not` over a bare name needs parentheses as
with the other operators (R-09-MIX-2), and `implies` does not chain:
`a implies b implies c` is rejected, the programmer writes
`(a implies b) implies c` or `a implies (b implies c)`.

```brava
(a and b) implies c           # legal
a implies (b or c)            # legal
(a implies b) implies c       # legal
a implies b or c              # E_TYPE
a implies b implies c         # E_TYPE
```

<!-- R-09-IMPLIES-3, robust, E_TYPE -->
Both operands of `implies` are Boolean. The same holds for the
operands of `not`, `and`, `or` and `xor` (R-01-OP_BOOL-4): a number,
character, string, enumeration or type-parameter value has no
truthiness, and a comparison states the intent.

<!-- R-09-IMPLIES-4, normal -->
`implies` is an ordinary Boolean expression wherever a Boolean
expression is allowed, contracts (`require`, `ensure`, `invariant`)
included. In a contract it is the natural form of "if this, then that"
(`ensure result implies x > 0` for `ensure (not result) or x > 0`).

*Prover note (normative for the proof layer).* The checker and the
proof layer read `a implies b` as the expression `(not a) or b`: the
parser keeps the source form in the `Implies` mark of that `or` node
(`parse.BinaryExpr.Implies`), so every consumer that handles `or` and
`not` handles `implies` with the same meaning, and a contract written
with `implies` is proved exactly when its `or` form is. A proof layer
that models `implies` natively (the Lean core, the Go mirror) states
the same meaning and may use the mark to report the source form.

### 9.4.2 Quantifiers

<!-- R-09-QUANT-1, normal -->
`all x in xs: p` and `some x in xs: p` are Boolean expressions over a
finite collection `xs` (a `List`, `Set`, `String`, range or any other
`Iterable`): `all` is TRUE when the Boolean `p` holds for every element
(TRUE for an empty collection), `some` is TRUE when `p` holds for at
least one element (FALSE for an empty collection). The element name
`x` is a fresh immutable binding scoped to `p`; `p` is a Boolean
expression over `x` and the names in scope. Elements are visited in
iteration order and evaluation stops at the first element that decides
the result (`all` at the first FALSE, `some` at the first TRUE).

```brava
use Query

ensure all item in items: item.weight >= 0
require some slot in slots: slot.free
ensure all x in xs: x > 3 implies x >= 4
```

A quantifier is the query chain it names: `all x in xs: p` is
`xs.from(x).all(p)` and `some x in xs: p` is `xs.from(x).any(p)`
(§9.6.3, §17.1), so the rules of those operations apply to it
(R-09-QUERY-5), including the purity of `p` and the `use Query` that
brings the query operations into scope. The body is a Boolean:
a body whose type is a number, character, string or enumeration is
E_TYPE; so is the predicate of `any` or `all` written as the chain
(`xs.from(x).all(x)`, the binder having the element's type, §9.6.3); so is a value of a declared type parameter, which has no
truthiness (R-01-OP_BOOL-4, R-11-TYPEPARAM-4).

<!-- R-09-QUANT-2, robust, E_TYPE -->
The body of a quantifier extends as far right as the expression goes
(a `)` or `,` or the end of the expression ends it). A quantifier that
is an operand of `not`, `and`, `or`, `xor`, `implies`, a comparison or
any other operator is written in parentheses: `ok and (some x in xs:
x > 1)`. Without them the expression is E_TYPE.

<!-- R-09-QUANT-3, normal -->
`all` and `some` are contextual keywords (R-01-CONTEXTUAL-1): a
quantifier is the word `all` or `some` followed by an identifier and
`in`. Everywhere else they are ordinary names, so a variable or
function called `all` or `some` and the query operation `xs.all(p)`
keep their meaning.

<!-- R-09-QUANT-4, normal -->
A quantifier is allowed wherever a Boolean expression is, contracts
included. The proof layer reads a quantifier whose body cannot raise at
any element (a comparison, `not`, `and`, `or` over variables,
constants and field reads) over a `List` as one pure Boolean fact about
the collection and the variables its body reads: two quantifiers of the
same kind with the same collection and body are the same fact. A
contract that names such a quantifier is therefore discharged by a body
that returns, or branches on, the same quantifier, and a quantified
`require` is met by a caller that has established the same quantifier
(a `require` of its own, an `if` on it). Every other obligation that
depends on a quantifier is undischarged: `E_UNPROVEN`, never a silent
proof.

*Prover note (normative for the proof layer).* A quantifier reaches
the proof layer as a `parse.CallExpr` with `Quant` set to `all` or
`some` (the call is `.from(x).all(p)` / `.from(x).any(p)`). The layer
translates it, when its source is a `List` and its body is total (above),
to the call of a pure external Boolean function (`quant'all'<hash>` /
`quant'some'<hash>`) whose arguments are the collection and the free
variables of the body, in that order; the function has no body and no
contract, so the layer proves no property of one element from the
quantifier and no relation between `all` and `some`, or between two
bodies. That model needs no bound on the collection (an
uninterpreted fact about it assumes none) and takes nothing from the
elements; a `return` of a Boolean call is analysed as `if f(...) return TRUE
end if; return FALSE` (Lean `retSplit`), so the result is known on each side.
A quantifier the layer cannot model this way (a body that can raise, a
source that is not a `List`, a generic instance) stays the opaque,
unprovable call, which is always sound. A model over a bounded collection
(the conjunction of `p` over the elements, short-circuit in iteration
order, for a collection whose length a fact bounds) remains an open gap;
it would have to respect the order of evaluation for a `p`
that can panic (`p` at element `k` is reached only when elements `1..k-1`
did not decide) and never use a `require` of a callee as proved by
anything but a discharge of `p` at every element.

<!-- R-09-QUANT-5, robust, E_QUANTIFIER_NESTED -->
The body of a quantifier holds no other quantifier. A nested
quantification (`all x in xs: some y in ys: ...`) puts the inner one in
a function the body calls: `all x in xs: covers(ys, x)`, with
`covers` a function whose body is `some y in ys: ...`. The enclosing
scan has one element binding and the call passes the outer element
explicitly. The rule is about the quantifier notation: the query chains
it names nest as any chain does (R-09-QUERY-3), so the nested form is
also written `xs.from(x).all(ys.from(y).any(y >= x))`.

## 9.5 Ranges as values

<!-- R-09-RANGE-1, normal -->
A range is a value with a type. Ranges can be stored, passed,
returned, and tested for membership.

```brava
page_range: Range(PageIndex) = first_page..last_page
weekdays:   Range(Day)        = Monday..Friday
```

A range value carries its two bounds wherever it flows — a local, a
parameter, a result, a field, a collection element, an optional — and
every reading of it (`'first`, `'last`, `count`, `in`, iteration) reads
those bounds. `a..b` is a `Range(E)`, `E` the named type of its bounds
(`Integral` when both are untyped; `CodePoint` for one-glyph literals
with no context, R-09-RANGE-4). A range binds to a `Range(T)` slot when
its elements are `T` values: a `Range(U)` of another named type `U` is
`E_TYPE` (R-02-CONV-1); a range of a wider element type (an `Integral`
range such as `1..n`, a `Range(Position(xs))`) binds with its bounds
proven like any binding (R-02-ARITH-4, R-00-VERIFY-4 item 1): when the
range is non-empty, both its bounds must be proven `T` values, or the
binding is `E_UNPROVEN`. An empty range binds whatever its bounds. The
analysis knows the bounds of a literal `a..b` (its ends), of `xs'range`
(1 and `count(xs)`) and of a type's `S'range`; of any other range value it
knows the element type only, so binding one is proven when every value of
that type is a `T`. The remedy for the rest is a range rebuilt from proven
ends: `T(r'first)..T(r'last)` where `count(r)` and the ends are known.

<!-- R-09-RANGE-9, robust, E_UNPROVEN -->
**Endpoints need a non-empty range.** `'first` and `'last` of a `Range(T)`
value require the range to be proven non-empty (`E_UNPROVEN` otherwise): the
bounds an empty range keeps are not `T` values and are not readable as such.
They stay part of its equality (R-09-RANGE-2) but no operation returns them
as a `T`. The analysis proves non-emptiness for a local
declared once from `a..b` or `T'range` and never reassigned (its ends
decide), and for any range value `r` from facts about `count(r)`: a
`require count(r) > 0`, or a condition such as `if count(r) < 1` that ends
the empty path. A range held in a group field is read through a local bound
from it (`held: Range(T) = holder.span`), whose `count` the analysis
follows.

<!-- R-09-RANGE-2, normal -->
`Range` is a built-in parameterised type with compiler-supported
literal syntax. It implements `Iterable`, so it can be used
anywhere an `Iterable` is accepted — including as the argument of
`slice` and `at` (§9.5.1); it is never a `[]` index.

```brava
if current_index in page_range      # membership test
    ...
end if

for index in page_range             # forward iteration
    visit(index)
end for

page_range'first                    # 'first attribute on the value
page_range'last                     # 'last attribute on the value
count(page_range)                   # number of elements; 0 for empty
```

A range value is `Equatable` and `Formattable` (R-06-BUILTIN-1): two
range values are equal when their bounds are (so equal ranges have equal
`'first` and `'last`; two empty ranges of different bounds differ), and a
range formats as `lo..hi`, each bound as a value of its element type. No
order of range values is defined: an ordering of range values is
`E_CONTRACT_MISSING`, and any operator other than `==`, `/=` and the
right of `in` is `E_TYPE`. `count` of a range is an exact `Integral`
carried in 64 bits: a count past `2 ** 63 - 1` (a range over every value
of a 64-bit type) raises the resource panic `AllocationFailure`. It is a
limit of the representation, not a defect in the program's reasoning, so
it is a defined run-time outcome and no proof obligation (R-15-CAT-6).

Rules:

<!-- R-09-RANGE-3, normal -->
`a..b` is inclusive at both ends.

<!-- R-09-RANGE-4, robust, E_TYPE -->
The element type must be discrete (integer ranges and
enumerations, glyph enumerations and `CodePoint` included).
`String` is a `List` (R-03-STRING-1), not a discrete type. A range of
glyph literals takes its element type from context like any literal
(R-02-GLYPH-4), and with none it is a `Range(CodePoint)`:
`c in "0".."9"` tests a code point.

<!-- R-09-RANGE-5, normal -->
Ranges are always ascending, and are not offered on points of a modular
scale or on a cyclic enumeration (R-02-MOD-5, R-02-CYCLIC-1). `a..b` where `a` comes after `b` — by
numeric order, or by declaration order for an enumeration, whether or
not it is `Comparable` — is an empty range (no panic, zero iterations
in either step direction, `in` always returns FALSE, `count` returns
0). There is no bounds-order check: `for i in 1..count(list)` does
nothing on an empty list. It is a loop over integers: the analysis
does not relate `i` to `count(list)`, so a subscript `list[i]` in its body
is unproven unless the length is known (R-00-VERIFY-7). The loop that
indexes its list is `for i in list'range`, whose `i` is a
`Position(list)` (R-09-RANGE-8, R-02-POS-5).

<!-- R-09-RANGE-6, normal -->
`'range` on a type returns a Range value: `Index'range` is a
`Range(Index)`.

<!-- R-09-RANGE-8, normal -->
`'range` on a `List` binding (a `String` included) returns the Range
value of its positions: for a parameter or local `xs`, `xs'range` is the
`Range(Position(xs))` `1..count(xs)`, empty for an empty list
(R-02-POS-3). On any other `List` expression `e`, `e'range` is the
`Range(Integral)` `1..count(e)`, whose elements are plain integers.

```brava
for i in scores'range               # i: Position(scores)
    total = total + scores[i]       # no proof needed
end for
```

<!-- R-09-RANGE-7, normal -->
Range values are intrinsically ordered `lo ≤ hi`. **Reverse
iteration is a for-loop construct**, expressed by a negative
`step`, not a property of the range value itself (§10.3.1). There is
no `reverse` keyword.

### 9.5.1 Indexing and slicing

<!-- R-09-IDX-1, robust, E_INDEX -->
**`[]` means exactly one element, eagerly, everywhere.** `[]` takes one
index (a `List` position, strings included) or one key (a `Map` key) and
returns one element; the index must be proven in range, or the key
present (an `IndexOutOfRange` would be a logic panic), else
`E_UNPROVEN` (R-00-VERIFY-4). An index of type `Position(xs)` on `xs`
needs no proof (R-02-POS-5); a plain integer index is proven from
intervals. There are no Iterable-index
overloads: `items[2..8]` or `items[List(1, 5)]` is rejected with
`E_INDEX`.

```brava
function "[]"(items: List(T), position: Index)  return T
    require none
    ensure  none
function "[]"(table: Map(K, V), key: K)       return V
    require none
    ensure  none
```

<!-- R-09-IDX-12, normal -->
**`slice` is eager.** A contiguous run is taken by the named function
`slice`, which returns a value of the same kind as its source:

```brava
part:    List(Item)   = slice(items, 2..8)            # elements 2 through 8
sub:     String       = slice(name, 2..4)             # "ell"
workday: Map(Day, Hours) = slice(schedule, Monday, Friday)  # entries with keys in range
mid:     Set(Index)   = slice(ids, 10, 20)            # elements in range
```

On a `List` (a `String` included) the range is of positions and must
be proven within `1..count` (an `IndexOutOfRange` would be a logic
panic, so an unproven range is `E_UNPROVEN`); an empty range gives an
empty result. A range `a..b` of two `Position(xs)` values on `xs` needs
no proof (R-02-POS-5). On a `Set` or `Map` the slice takes two keys of the key type,
`slice(m, lo, hi)` (the key type is `Comparable`, R-07-BACKING-4), and
selects the elements or entries whose key `k` satisfies `lo <= k <= hi`, in
ascending order; `lo > hi` gives an empty result and it never panics. A range
written for a `Set` or `Map` (`slice(m, lo..hi)`) and a pair of keys written
for a `List` or `String` are `E_INDEX`.

<!-- R-09-IDX-13, normal -->
**`at` is a query.** An arbitrary selection — positions of a `List`,
keys of a `Map` — is the lazy query operation `at` (§9.6), whose
argument is any `Iterable` of positions or keys:

```brava
picks: List(Item) = items.at(List(1, 5, 7, 9))   # materialised by the target
for score in scores.at(selected_keys)            # lazy
    record(score)
end for
```

<!-- R-09-IDX-7, normal -->
The result of `at` is ordered by the index iterable, not by the
collection's own order. For a `Map`, keys are dropped in the result.
To walk keys and values together, iterate `zip` directly — it yields
two values per step and destructures naturally:

```brava
selected_keys: List(String) = List("fred", "berty")
for key, score in zip(selected_keys, scores.at(selected_keys))
    Io.print_line(f"{key}: {score}")
end for
```

<!-- R-09-IDX-9, robust, E_UNPROVEN -->
**Out-of-range.** Each element access of an `at` pipeline requires the
position or key produced by the index iterable to be in the
collection, as single-element `[]` does. A violation would be an
`IndexOutOfRange`, a logic panic, so a pipeline whose indices are not
proven in range is rejected with `E_UNPROVEN` (R-00-VERIFY-4). Use
`get` for positions or keys that may be absent, or pre-filter the
index iterable with `.where(...)`.

## 9.6 Query chains

<!-- R-09-QUERY-1, normal -->
Query operations are functions on any Iterable type, chained
using dot notation.

### 9.6.1 Dot chaining

```brava
result: Iterable(Student) = students.where(score >= 90)
```

### 9.6.2 Implicit element access

<!-- R-09-QUERY-2, normal -->
In a query chain, field names are resolved from the element
type first, then from the enclosing scope.

```brava
use Query

honours_names: List(String) = students
    .where(score >= 90)
    .order_by(score)
    .reverse()
    .select(name)

average_score: Score = students
    .select(score)
    .average()

any_failures: Boolean = students
    .any(score < 50)
```

<!-- R-09-QUERY-10, robust, E_QUERY_FUNC_PROJECTION -->
A projection or predicate is an element-bound expression — a field of
the element, or an alias bound by `.from` — never a function value:
Brava has no function-valued projection. Passing a bare function name
as the argument (`students.select(promote)`) is rejected with
`E_QUERY_FUNC_PROJECTION`; apply the function to the element
(`select(promote(name))`) or name the element with a field or alias.

### 9.6.3 Element binding

<!-- R-09-QUERY-3, robust, E_QUERY_FROM_BINDER -->
A query chain may name its element with the `.from(name)`
combinator, which binds the element name for the remainder of the
chain:

```brava
honours: List(String) = students.from(student)
    .where(enrollments.any(student_id == student.id))
    .select(student.name)
```

The `.from` argument is a *binding occurrence* — a fresh lowercase
name, not a value expression — and must satisfy:

1. **Binding form** — a single bare `lc_id`; it must not shadow a
   name already visible in an enclosing scope (the no-shadowing
   rule, §11.3.1 — a shadowing name is `E_SHADOW`).
2. **Position** — `.from` is the first operation in the chain (it
   precedes every step that references the name) and appears at
   most once.
3. **Scope** — the name is visible only within its own chain; it
   does not escape past the terminal operation.
4. **Arity** — the binder count matches the source shape: a `Map`
   element is a key/value pair, so a `Map` source takes the
   two-binder form `.from(k, v)` (mirroring `for k, v in map`);
   every other `Iterable` takes a single binder. (Implemented for
   `where` / `select` chains: a `where` over a Map
   preserves key/value pairs in the filtered intermediate; a
   `select` collapses each entry to its projection. The remaining
   combinators over a Map source are a follow-on unit.)

A violation of the binding form, position, or arity is
`E_QUERY_FROM_BINDER`.

The binder has the type of the element it names, wherever the chain's
steps up to the one reading it leave the element unchanged (`where`,
`order_by`, `take`, `reverse` and the like): a field read through it is
checked as any field read is, and a predicate that reads it is judged by
its type (a bare binder of a number as the predicate of `all` is
`E_TYPE`, R-09-QUANT-1). After a step that changes the element
(`select`, an aggregation) the checker names no type for it.

A chain may stand in an argument of another chain and read the outer
binder (`students.from(s).where(enrollments.any(student_id == s.id))`,
`xs.from(x).all(xs.from(y).any(y >= x))`): the inner scan runs for each
outer element with both bindings live, and its binder is a fresh name
that obeys rule 1 against the outer one (`E_SHADOW`). A nested
*quantifier* is the separate matter of R-09-QUANT-5.

<!-- R-09-QUERY-4, normal -->
Inside the chain, `name.field` (via `.from(name)`) and bare
`field` are equivalent:

```brava
result: List(String) = departments.from(department)
    .where(employees.any(dept_id == department.id and active))
    .select(department.name)
```

<!-- R-09-QUERY-9, normal -->
The `.from` binder is optional: the bare-field form (§9.6.2)
resolves the same element without it.

### 9.6.4 Lazy evaluation

<!-- R-09-QUERY-5, normal -->
Query chains are lazily evaluated, left to right, one element at a
time; this sequential order is the only meaning a chain has (and the
only one in the formal core). Elements flow through the
pipeline one at a time. Short-circuiting operations (`take`,
`first`, `any`, `all`) terminate evaluation early. No
intermediate collections are created. Each `for` loop or other
iteration over a pipeline runs the chain afresh (§6.4.1
R-06-ITER-2/-3); pure pipelines are idempotent under
re-evaluation.

<!-- R-09-QUERY-7, normal -->
To amortise repeated traversal of a pipeline, materialise it by
annotating the binding with a concrete `List` — the target type
directs the collect (§9.6); no terminal `.to_list()` is written:

```brava
active_students: List(Student) = students.where(active)
# 'active_students' is now a concrete sequence, safe to traverse repeatedly
active_count:    StudentCount = count(active_students)
active_names:    List(String)  = active_students.select(name)
```

The concrete `List`, backed by an array, may be iterated,
indexed, and queried any number of times.

<!-- R-09-IDX-8, robust, E_TYPE -->
**Type safety.** An `Iterable(T)` expression is assignment-compatible
with a concrete-collection target (`List(T)`, `Set(T)`, …): the
compiler inserts the collect, directed by the target type. Assigning
`Iterable(T)` to a scalar `T` variable is a compile error (`E_TYPE`);
to extract a single element from a lazy result use `.first()` or
`.first_or()` explicitly.

An `Iterable(T)` expression is a lazy one: a pipeline, a yield
function's stream, a range value (R-09-RANGE-2), an object of a class
implementing `Iterable` (R-06-ITER-1), or a value of type `Iterable(T)`.
The collect applies at every binding — a declaration, an assignment, an
argument, a result, a field, a collection element, a generic slot — and
gives a new value owned like any other: a `Set(T)` target holds the
elements ascending without duplicates (R-07-COLL-4), a range's elements
bind to `T` as to a `Range(T)` slot's (R-09-RANGE-1), a bounded target
checks its capacity (R-17-BOUNDED-3), and a collect that would hold
more than `MAX_LENGTH` elements raises `AllocationFailure` before it
allocates (R-07-COLL-6). A concrete collection — a `List`, a `Set`, a
`Map`, a `String` (a `List(CodePoint)`, R-02-SUBSET-3), a bounded
collection — is a value of its own type, not collected: it binds only
its own type (R-02-VAR-1, R-17-BOUNDED-2), and every one of them binds
an `Iterable(T)` of its elements (a `Map`'s are its `KeyValue(K, V)`
entries, R-17-MAP-9).

<!-- R-09-IDX-11, robust, E_REDUNDANT_MATERIALISER -->
**Materialisation is target-directed.** Because the target type directs
the collect, an explicit terminal materialiser — `.to_list()`,
`.to_set()`, `.to_sequence()`, `.to_collection()` — whose result is
bound into a concrete-collection slot is redundant and rejected
(`E_REDUNDANT_MATERIALISER`). This holds for every lazy pipeline —
query chains and `at` selections alike. Annotate `Iterable(T)` for the
lazy form; annotate the concrete collection type for the materialised
form. There is exactly one spelling of each.

### 9.6.5 Query operations

The Query package provides operations on any Iterable type.
See §17.2 for the full set of signatures.

### 9.6.6 Parallelisation

<!-- R-09-QUERY-8, normal -->
**Parallel execution is invisible.** The runtime may execute a query
chain in parallel only where the result is indistinguishable from the
sequential meaning (R-09-QUERY-5), apart from resource exhaustion
(R-09-QUERY-17). These are implementation obligations; the language
contains no parallelism.

<!-- R-09-QUERY-14, normal -->
**Purity gate.** A chain may run in parallel only if every operation
in it — each element expression and every function it calls,
including functions passed as arguments — is pure, as determined by
the analysis that also computes panic sets (R-00-PURITY-5). A chain
that reaches an impure function runs sequentially, so its effects
occur in sequential order.

<!-- R-09-QUERY-15, normal -->
**Speculation is discarded.** Work beyond a short-circuit point
(`take`, `first`, `any`, `all`) has its results and its panics thrown
away: an element that sequential evaluation would never reach never
makes the chain panic.

<!-- R-09-QUERY-16, normal -->
**The first panic in order wins.** If several elements panic, the panic
delivered is the one of the earliest element in sequential order. The
others are discarded, not recorded in `PanicInfo.suppressed`. A
`TaskCancelled` injected into the task while a parallel chain runs
cancels the whole chain and is delivered as the task's panic (§13.5).

<!-- R-09-QUERY-17, normal -->
**Resources are not semantics.** `AllocationFailure` and
`StackExhausted` may occur in a parallel run where a sequential one
would not; this is the one permitted difference. Each worker runs with
the same stack limit as the calling task (R-15-CAT-8).

### 9.6.7 First- and second-class pipelines

<!-- R-09-QUERY-11, normal -->
**First-class pipelines.** A pipeline (a query chain or an `at`
selection) that captures only immutable values and top-level functions
is an ordinary value: it may be stored, passed and returned freely.
Projections are element-bound expressions, never function values
(R-09-QUERY-10), so a pipeline captures a function only by calling it
inside an element expression.

<!-- R-09-QUERY-12, robust, E_PIPELINE_ESCAPE -->
**Second-class pipelines.** A pipeline that captures a `mutable`
binding, or calls a nested function (§11.6), may appear only as the
source of a `for`, as a call argument, or in an immediate
materialisation (`ready: List(Item) = items.where(is_ready)`). Binding it to an
`Iterable` variable, storing it, or returning it is rejected with
`E_PIPELINE_ESCAPE`. A pipeline over a `mutable` local is a second
holder of its value, and one holding a nested function would carry it
out of its frame (R-11-NEST-2); the single-statement confinement reuses
the nested functions' call-argument discipline.

<!-- R-09-QUERY-13, robust, E_PIPELINE_SOURCE_MODIFIED -->
**No modification while running.** For the duration of the `for` loop
or call that consumes a second-class pipeline, a `mutable` binding it
captures may not be modified or lent; doing so is rejected with
`E_PIPELINE_SOURCE_MODIFIED`. A loop therefore never sees its own
source change.

```brava
mutable pending: List(Job) = load_jobs()
for job in pending.where(ready)
    pending = remove(pending, 1)        # compile error: source modified
end for

function ready_jobs(jobs: List(Job)) return Iterable(Job)
    require none
    ensure  none
is
    return jobs.where(ready)            # accepted: captures an immutable parameter
end ready_jobs
```


## 9.7 Integer division and remainder

<!-- R-09-DIV-1, normal -->
Integer quotient and remainder are functions in package `Math`
(§17.4), not operators:

```brava
use Math

quotient_value:  Index = Math.quotient(numerator, denominator)
remainder_value: Index = Math.remainder(numerator, denominator)
```

<!-- R-09-DIV-2, robust, E_UNPROVEN -->
Both `Math.quotient` and `Math.remainder` require a non-zero divisor
(`require b <> 0`); a zero divisor would be a `DivisionByZero`, a
logic panic, so a call whose divisor is not proven non-zero is
rejected with `E_UNPROVEN` (R-00-VERIFY-4).

<!-- R-09-DIV-3, normal -->
Both define the **Euclidean** semantics:
`Math.remainder(a, b)` is always in `0..|b|-1`, and
`Math.quotient(a, b)` is the unique integer satisfying
`a = Math.quotient(a, b) * b + Math.remainder(a, b)` with that
constraint. The choice is principled — Euclidean remainder
matches cyclic indexing, hash-bucket placement, and periodic
arithmetic without sign correction; see
[`rationale/02_types_and_ranges.md`](../rationale/02_types_and_ranges.md).

<!-- R-09-DIV-4, normal -->
The two functions are pure; the programmer may call both, with
arbitrary unrelated code between, and both results are correct
so long as the operands are SSA-equivalent at both call sites.
The compiler fuses the two calls into a single machine
division when possible (a quality-of-implementation matter). A backend that misses the
fusion produces correct but slower code — not a spec
violation.

<!-- R-09-DIV-5, robust, E_TYPE -->
Real division (`/`) is defined on approximate and exact-decimal
types only. `/` on integer / range operands is a compile error
directing the programmer to `Math`.

<!-- R-09-DIV-6, normal -->
On two exact-decimal operands, `/` is committed to a destination
precision with a named mode, `round(a / b, to = T, mode = m)`
(R-02-DELTA-3); the divisor must be proven non-zero (a zero divisor
would be a `DivisionByZero`, a logic panic), else `E_UNPROVEN`.

<!-- R-09-DIV-7, robust, E_UNPROVEN -->
On approximate operands, `/` performs the underlying IEEE 754
binary-float division subject to Brava's strict-FP rules
(§2.4.2), and every failure IEEE would signal is a compile-time
obligation: a divisor not proven non-zero is rejected with
`E_UNPROVEN` (a zero divisor would be a `DivisionByZero`, never a
silent ±∞, and `0.0 / 0.0` a NaN, R-02-FLOAT-NAN); a quotient that
could overflow to ±∞ is rejected with `E_FLOAT_CEILING`
(R-02-FLOAT-CEILING).

## 9.8 Bitwise operations

<!-- R-09-BITS-1, normal -->
Bit-level operations are functions in package `Bits` (§17.4),
not operators:

```brava
use Bits

low_nibble: Byte  = bit_and(flags, MASK_LOW)
with_flag:  Byte  = bit_or(flags, PRESENT_BIT)
toggled:    Byte  = bit_xor(flags, MASK_ALL)
complement: Byte  = bit_not(flags)

shifted_l:  Word = shift_left(value, 10)
shifted_r:  Word = shift_right(value, 3)
```

<!-- R-09-BITS-2, normal -->
Applicable to `Byte` and bounded integer range types.

<!-- R-09-BITS-3, robust, E_UNPROVEN -->
Shift amount must be a non-negative `Integral` strictly less
than the bit width of the left operand, and a result bound to a
range subtype must fit it. Either violation would be a
`RangeOverflow`, a logic panic, so an unproven call is rejected
with `E_UNPROVEN` (R-00-VERIFY-4). `shift_left(a, n)` is the exact
`a * 2 ** n`, which must lie in the operand's type (R-17-BITS-5).

Common pattern (test, set, clear):

```brava
# Test whether a flag is set.
if bit_and(permissions, READ_BIT) <> Byte(0)
    grant_read()
end if

# Set a flag.
permissions = bit_or(permissions, WRITE_BIT)

# Clear a flag (AND with complement).
permissions = bit_and(permissions, bit_not(READ_BIT))

# Extract a field of bits (bits 4..7).
field: Byte = bit_and(shift_right(byte_value, 4), Byte(0x0F))
```

<!-- R-09-BITS-4, normal -->
There are no compound bitwise-assign forms; rewrite as
`flags = Bits.bit_and(flags, mask)` and friends.
