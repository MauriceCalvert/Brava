# FAQ 02 — Why can't ordinary types be null?

In most mainstream languages, any reference or object variable can be
`null` (or `nil`, or `None`). A `String` might hold a string, or it might
hold nothing. In Brava, a `String` always holds a string. If you want to
express "this value might not exist," you use `@String` — and the compiler
requires you to check before using it. This FAQ explains why Brava makes
this distinction and what it means in practice.


## What happens in other languages

### Java

Every object type is nullable. A `String` variable may hold a reference
to a string or `null`. The language does not distinguish between the two
at the type level. If you call a method on a `null` reference, you get a
`NullPointerException` at runtime. Java programmers develop habits to
guard against this — null checks at method entry, `Optional<T>` for
return values, `@Nullable` and `@NonNull` annotations — but these are
conventions and library features, not language guarantees. The compiler
does not enforce them consistently.

This design made sense when Java was created in the mid-1990s. Nullable
references were the universal default, and the productivity benefit of
garbage collection far outweighed the cost of occasional null pointer
exceptions. Java's `Optional<T>` (added in Java 8) provides a way to
signal that a value may be absent, but it exists alongside nullable
references rather than replacing them.

### Kotlin

Kotlin addressed Java's null experience directly. The type system
distinguishes `String` (never null) from `String?` (nullable). The
compiler tracks nullability and requires a check — `?.`, `!!`, `if`
guard, or `let` — before accessing a nullable value. This is widely
regarded as one of Kotlin's best features. It retrofits null safety onto
the JVM while maintaining full interop with Java code, which is a
considerable engineering achievement.

The `?` suffix on a type is lightweight and familiar. Kotlin programmers
rarely think about it as a separate concept — it feels like a natural
part of the type.

### C#

C# followed a similar path. Originally all reference types were nullable.
C# 8.0 introduced nullable reference types as an opt-in feature: with
`<Nullable>enable</Nullable>`, the compiler warns when you use a
reference type without a null check. `string` becomes non-nullable by
default and `string?` signals that null is possible. This was a pragmatic
choice — millions of lines of existing C# code could not break overnight
— and the gradual migration path has worked well for many teams.

### Rust

Rust has no null at all. The `Option<T>` enum (`Some(value)` or `None`)
serves the same purpose. Pattern matching forces the programmer to handle
both cases. Since `Option` is an ordinary enum, the compiler's
exhaustiveness checking applies — you cannot forget the `None` case.
This is a clean design that has influenced many newer languages.

### Swift

Swift uses `Optional<T>` (written `T?`) in a similar spirit to Kotlin.
A non-optional type cannot be `nil`. Optional binding (`if let`,
`guard let`) provides safe unwrapping, and the compiler rejects access
to an optional without a check. Swift's approach has been well received
and is often cited alongside Kotlin's as a model for null safety.


## What Brava does

Brava separates the concepts of "a value" and "a value that might not
exist" at the type level.

A plain type always holds a value:

```brava
type Score is 0..1_000

name: String = "Alice"          # always a string, cannot be absent
score: Score = 0                # always a number in range
due: Date = invoice_date        # always a valid date
```

The `@` prefix creates a reference type that may hold a value or may
be `NONE`:

```brava
use Memory

found: @String = get(names, key)    # NONE if key is not in the Map
parent: @TreeNode = NONE            # explicitly absent
```

The compiler requires a `?` check before accessing an `@T` value. Inside
the guarded block, the type is narrowed from `@T` to `T`:

```brava
if found?
    # here, 'found' is known to be a String, not @String
    process(found)
end if
```

Attempting to use an `@T` value without a `?` guard is a compile error.
There is no equivalent of Java's `NullPointerException` or Kotlin's
`!!` force-unwrap — the compiler does not allow unguarded access.


## Why Brava makes this distinction

### 1. Most values are not optional

In a typical programme, the vast majority of variables, parameters, and
fields always hold a value. A function that computes a total, formats a
date, or sorts a list has no reason for its locals to be nullable. Making
every type nullable by default — as Java does — means every variable
carries optionality whether it needs it or not.

Kotlin, C#, Swift, and Rust all recognised this and moved toward
non-nullable defaults in their own ways. Brava follows the same insight:
the default should match the common case, and absence should be
explicitly requested.

### 2. The compiler can enforce the check

When optionality is part of the type, the compiler can verify that every
code path handles the absent case. Brava's `?` operator is the only way to
test for `NONE` — there is no `== NONE` comparison, no unchecked cast,
and no force-unwrap. This is more restrictive than Kotlin's `!!` or
Swift's `!`, both of which provide an escape hatch that panics at runtime
if the value is absent. Brava chose not to offer that escape hatch, on the
grounds that if you are confident the value exists, you can prove it to
the compiler with a `?` check rather than asserting it with `!!`.

This is a trade-off. Kotlin's `!!` is occasionally convenient — you know
the value is present, you just want the compiler to accept it. Brava asks
you to write the `if` block. The benefit is that there is no runtime
null-pointer panic from a forgotten or mistaken `!!`.

### 3. `NONE` is restricted to `@T` contexts

In Java, `null` inhabits every reference type. You can assign `null` to
a `String`, a `List`, a `Connection`, or anything else. This universality
is what makes null errors pervasive — any variable could be null, so
every variable might need a check.

In Brava, `NONE` can appear only where the type is `@T`:

```brava
name: String = NONE              # compile error: String is not @T
name: @String = NONE             # valid: @String accepts NONE
items: List(Score) = NONE        # compile error: List is not @T
```

A function parameter typed as `String` is guaranteed to hold a string.
The caller cannot pass `NONE`. The function does not need to check. This
guarantee is structural — it follows from the type, not from a
convention or an annotation.

### 4. `use Memory` makes optionality visible at the package level

Brava requires `use Memory` in a file that writes the `@T` type form,
the `?` test or the `NONE` literal. A file that does not say
`use Memory` declares no optional references of its own (it may still
receive and pass on an `@T` value that Core produces). This is a coarse-grained signal: you can look at
a package's imports and see whether it deals with optionality at all.

The rationale is that many packages (pure computation, data
transformation, formatting) have no need for optional values, and making
the absence of optionality visible reinforces the principle that
non-nullable is the norm.


## How `@T` compares to other approaches

### Kotlin's `T?`

Brava's `@T` and Kotlin's `T?` solve the same problem and work in a
similar way. Both make optionality part of the type, both require a
check before access, and both narrow the type after a successful check.

The differences are:

- Kotlin's `?.` (safe call), `?:` (Elvis), and `!!` (force unwrap) are
  dedicated syntax. Brava has one mechanism, the `?` test with
  narrowing: no safe call, no Elvis operator, no force unwrap.
- Kotlin allows `T?` on any type. Brava's `@T` is a reference — it
  implies indirection, which is relevant for recursive types. Kotlin's
  `Int?` is a boxed nullable integer. Brava's `@Score` is an optional
  reference to a score. The distinction matters mainly to the compiler's
  representation choices.
- Kotlin's null safety coexists with Java's nullable types through
  platform types (`T!`), which is necessary for interop but means the
  guarantee is not absolute when calling Java code. Brava has no
  equivalent of platform types.

### Rust's `Option<T>`

Brava's `@T` is closer to Rust's `Option<T>` than it might first appear.
Both are types that the compiler checks exhaustively. The main
differences:

- Rust uses pattern matching (`match`, `if let`) to unwrap. Brava uses
  the `?` postfix operator with flow-sensitive narrowing — after
  `if value?`, the value is `T` in that scope.
- Rust's `Option` is a generic enum. Brava's `@T` is a built-in type-level
  annotation. The effect is similar, but Brava's syntax is lighter for the
  common case.
- Rust's `unwrap()` panics if the value is `None`. Brava has no equivalent
  — the compiler does not allow unguarded access.

### C#'s `T?`

C# 8.0's nullable reference types work at the warning level by default.
The compiler warns about potential null dereferences but does not reject
the code. This was a pragmatic decision given C#'s large existing
codebase. Brava, starting from a clean slate, makes the check a hard error.

C#'s `T?` for value types (`int?`, `DateTime?`) uses `Nullable<T>`, a
wrapper struct. Brava's `@T` applies uniformly to all types — there is no
distinction between "nullable value type" and "nullable reference type."


## What changes in practice

### Fewer null checks, not more

A common concern is that `@T` will lead to null checks everywhere. In
practice, the opposite tends to happen. Because most function parameters
and locals are plain `T`, they need no checking at all. The `@` appears
only where absence is a genuine possibility — an optional configuration
field, a tree node's child, a lookup that might not find anything. The
number of places where you write `?` is typically smaller than the number
of places where you would write null checks in Java, because you only
check the values that can actually be absent.

### The `?` guard and flow narrowing

After a successful `?` check, the reference is narrowed from `@T` to `T`.
You use the value directly — no unwrapping function, no `.get()`, no
second access:

```brava
customer: @Customer = get(customers, id)
if customer?
    # customer is Customer here, not @Customer
    send_invoice(customer)
end if
```

Early-exit style works too:

```brava
if not customer?
    return default_response()
end if
# customer is Customer from here onward
send_invoice(customer)
```

### Chains are guards joined with `and`

A guard in the left operand of `and` also narrows the right operand, so
a chain through several optional references is one condition:

```brava
if order? and order.customer? and order.customer.address?
    ship_to(order.customer.address)
end if
```

There is no `?.` operator. A safe-navigation chain would still yield an
`@T` that had to be guarded before use, and the `and` chain already
narrows each link; one spelling for one test is enough.

### Providing a default

A default is written with an `if`:

```brava
port: PortNumber = DEFAULT_PORT
if config.port?
    port = config.port
end if
```

There is no `value_or` function. A Brava function always evaluates its
arguments before the call, so a library `value_or` could not skip
computing the default the way Kotlin's `?:` does; written as an ordinary
function, it is a few lines any program can define for itself.

### Structural vs computational optionality

Brava draws a line between `@T` (a field or reference that may be absent
as part of the data's shape) and `Result(T, E)` (an operation that may
succeed or fail). This is a design guideline, not a compiler rule:

```brava
# Structural: the tree might not have a left child
left: @TreeNode

# Computational: the search might not find anything
function find(items: List(T), pred: function(T) return Boolean)
    return Result(T, String)
```

Using `Result` for operations that can fail avoids nesting `@@T` when
`T` is itself optional, and provides an error description that `NONE`
cannot carry. Kotlin and Swift handle this differently — they use `T?`
for both cases — and both approaches work; Brava's distinction is a
stylistic choice that the standard library follows consistently.


## Summary

| Aspect | Java | Kotlin | C# 8+ | Rust | Brava |
|--------|------|--------|-------|------|-----|
| Default nullability | nullable | non-null | non-null (warnings) | non-null | non-null |
| Nullable syntax | implicit | `T?` | `T?` | `Option<T>` | `@T` |
| Absent literal | `null` | `null` | `null` | `None` | `NONE` |
| Check mechanism | `if (x != null)` | `?.`, `!!`, `let` | `?.`, `!` | `match`, `if let` | `?` with narrowing, chained by `and` |
| Force unwrap | N/A (always nullable) | `!!` | `!` (warning) | `unwrap()` | none |
| Compiler enforcement | none | errors | warnings (default) | errors | errors |

Each of these languages arrived at null safety through its own history.
Java's universal nullability was the standard when it launched. Kotlin
and C# retrofitted null safety onto existing ecosystems with impressive
care for backwards compatibility. Rust and Swift designed null safety in
from the start.

Brava follows Kotlin, Rust, and Swift in treating non-null as the default.
Its `@T` notation is a reference type that explicitly carries optionality,
checked by the compiler with no escape hatch. The design reflects a
specific position: if absence is possible, the type should say so; if
it is not, the type should guarantee it.
