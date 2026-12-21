# FAQ 01 — Why is there no `new` operator?

If you have written C++, Java, C#, Kotlin, Swift, Rust, or Dart, you are
accustomed to creating objects with something like `new Widget(...)` or
`Box::new(value)` or `Widget(...)` backed by implicit heap allocation.
In Brava, there is no `new` and no syntax that chooses where a value
lives. This FAQ explains what Brava does instead,
why, and what changes in practice.


## What happens in other languages

### C++

`new Widget()` allocates on the heap and returns a pointer. The programmer
is responsible for calling `delete` (or using a smart pointer). `Widget w;`
allocates on the stack. This explicit control over placement is one of
C++'s strengths — it gives the programmer direct influence over memory
layout and lifetime. The trade-off is that the programmer must manage
deallocation correctly, which requires care to avoid issues like dangling
pointers or mismatched allocation/deallocation. Modern C++ mitigates this
with smart pointers and RAII, which have proven very effective in practice.

### Java and C#

`new Widget()` allocates on the managed heap. The garbage collector handles
deallocation, freeing the programmer from manual memory management — a
significant productivity gain. In these languages, `new` serves as a clear
syntactic marker: it signals "I am creating an instance." Over time, the
keyword has become more about signalling intent than about allocation. In
modern C#, target-typed `new()` can omit the type name, and records use
constructor syntax directly. Java's `record` types work similarly.

### Rust

`Box::new(value)` explicitly allocates on the heap. Plain `let x =
Widget { ... }` creates a value on the stack. The ownership system
determines when deallocation occurs. This gives the programmer precise
control over placement, with the compiler verifying lifetimes at compile
time — a design that has earned Rust a strong reputation for memory safety.
The cost is that the programmer considers placement as part of each
allocation decision.

### Go

Go has no `new` keyword for structs (there is a built-in `new()` function,
but idiomatic Go uses struct literals instead). `Widget{field: value}`
creates a value; `&Widget{field: value}` creates a pointer. The compiler's
escape analysis decides whether the value actually lives on the stack or
the heap. The programmer focuses on the data, and the compiler handles
placement.


## What Brava does

Brava has two construction forms, depending on whether the type is a group
(public data, no operations) or a class (hidden data, public operations).

### Groups: construct by name

A group is constructed using its type name with named members:

```brava
type Year is 1..9_999
type MonthNumber is 1..12
type DayOfMonth is 1..31

group Date is
    year: Year
    month: MonthNumber = 1
    day: DayOfMonth = 1
end Date

release: Date = Date(year = 2025, month = 6, day = 15)
new_year: Date = Date(year = 2025)                 # month = 1, day = 1
later: Date = Date(from release, day = 30)         # copy with one change
```

Arguments are named, never positional. Every member without a default
must be supplied; members with defaults may be overridden or omitted. The result is a fully initialised value.
There is no intermediate state where some fields are set and others are
not.

### Classes: construct with declared constructors

A class hides its data. It is built only by a constructor, declared with
`constructor Name(...)` and called by the class name. The body assigns
every field exactly once and has no `return`; the instance comes into
existence at `end Name`, in one step:

```brava
type Currency is delta 0.01 0.0..1_000_000_000.0

class Account
public
    constructor Account(name: String, opening: Currency)
        require count(name) > 0
    is
        holder = name
        balance = opening
    end Account

    function balance_of(account: Account) return Currency is
        return account.balance
    end balance_of
private
    holder: String
    balance: Currency
end Account

# Usage:
savings: Account = Account("Alice", 1000.00)
```

The `require` clause is a precondition: the compiler must prove it at
every call, so a call that could pass an empty name is rejected at
compile time. A negative opening balance needs no check at all, because
`Currency` cannot hold one.


## Why there is no `new`

### 1. `new` implies an allocation decision Brava does not expose

In C++ and Rust, `new` carries a specific meaning: "allocate on the heap."
The programmer is making a deliberate placement decision, and in both
languages that decision matters for performance and lifetime management.

Brava takes a different approach: it hides memory layout entirely. The
compiler chooses whether a value lives on the stack, inline in a
containing structure, or on the heap. Since the programmer is not making
a placement decision, a keyword that implies one would be misleading.

Go arrived at a similar position. Idiomatic Go uses struct literals
rather than `new`, and the compiler's escape analysis determines
placement behind the scenes. Brava follows the same principle but goes a
step further — there is no syntax that even suggests a placement choice.

### 2. `new` combines two concerns that Brava keeps separate

In Java and C#, `new Widget(x, y)` performs allocation and initialisation
in a single step. This is a reasonable design — it keeps object creation
simple and familiar. Brava separates these concerns differently: the
programmer writes only the initialisation (what values go into the type),
and the compiler handles allocation. The construction syntax reflects this
separation — the programmer's job is to provide the right values, and the
compiler's job is to place them efficiently.

### 3. Constructors and ordinary functions divide the work

In Java, a constructor must return an instance of exactly its class. It
cannot return a cached instance, a subtype, or a `Result`. When
validation can fail on untrusted input, the constructor must throw an
exception. These constraints explain why the "static factory method"
pattern is so widely used — Joshua Bloch recommends it as Item 1 in
Effective Java.

Brava keeps the constructor simple and lets ordinary functions do the
rest:

- A constructor states its preconditions with `require`; callers must
  satisfy them, and the compiler checks that they do.
- A function that may fail on untrusted input returns
  `Result(Account, AccountError)` and builds the instance with a
  constructor, which may be private to the class.
- A class may declare several constructors, distinguished by their
  parameter types, and a template constructor
  `constructor Name(from old: Name, ...)` copies an instance with
  changes, called as `Name(from old, ...)`.

```brava
type PortNumber is 1..65_535

class Connection
public
    ...
    # Parse a connection string from configuration or a user
    function connect(text: String) return Result(Connection, DbError)

    # Connect from parameters already validated
    function connect(host: String, port: PortNumber, database: String)
        return Result(Connection, DbError)
private
    constructor Connection(link: Socket, database: String)
        require none
    is
        ...
    end Connection
    ...
end Connection
```

Java programmers who already prefer static factory methods will find the
division familiar. The difference is that construction itself is always
visible: every instance in the program is made by a `constructor`, and
the class declaration shows each one.


### 4. No partially constructed values

In C++ and Java, an object exists in memory as soon as allocation occurs,
before the constructor body has finished running. If the constructor
throws midway through, the object may be in a state where some fields
are initialised and others are not. Both languages have well-defined rules
for handling this situation — C++ runs destructors for fully constructed
sub-objects, and Java's garbage collector will eventually reclaim the
memory — but reasoning about partially constructed objects requires care.

In Brava, a group value comes into existence only when all members are
supplied, and a class value comes into existence only at the `end` of
its constructor. A field may be read in the body only after the
statement that assigns it, and assignments are top-level statements, so
"every field exactly once" is checked over straight-line text. If the
body panics, no value is produced; the fields already assigned are
released in reverse order.


## What changes in practice

### Constructing a value looks like a function call

If you are coming from Java:

```java
// Java
Account a = new Account("Alice", new BigDecimal("1000.00"));
```

In Brava:

```brava
savings: Account = Account("Alice", 1000.00)
```

No `new`. The call names the class, and the declaration names the type
of the variable: every declaration in Brava carries its type. The
literal `1000.00` binds directly to the exact decimal type `Currency`;
it must lie exactly on that type's grid of cents.

### The compiler handles placement

If you are coming from C++ and accustomed to choosing between
`Account a(...)` (stack) and `auto a = new Account(...)` (heap), Brava
does not ask you to make that choice. Write
`savings: Account = Account(...)` and the compiler places the value
wherever is most efficient. If the value
escapes the function, the compiler moves it to the heap. If it does not,
it stays on the stack. This is the same approach Go takes with escape
analysis, applied uniformly.

### Validation is a precondition or a `Result`

If you are coming from C# and using constructor exceptions for validation:

```csharp
// C#
public Account(string holder, decimal balance) {
    if (balance < 0) throw new ArgumentException("negative balance");
    ...
}
```

In Brava, a value the caller controls is a precondition, proven at
compile time; a value that arrives from outside is checked by a function
that returns `Result`:

```brava
# For callers that can show the name is not empty:
constructor Account(name: String, opening: Currency)
    require count(name) > 0

# For untrusted input (e.g. from a form or API):
function open_account(name: String, opening: Currency)
    return Result(Account, String)
```

The same pairing runs through the standard library: an operation with a
precondition beside a companion that reports failure as a value, such as
`parse(Day, s)` and `try_parse(Day, s)`.

### `@T` references are created implicitly, not with `new`

If you need a reference (for recursive types or optionality), you do not
allocate it explicitly. A plain value is promoted to `@T` when assigned
to a reference variable:

```brava
use Memory

node: @Score = 42                     # implicit promotion, no new
leaf: @TreeNode = NONE                # absence, no allocation
```

In Java, `Integer x = 42` autoboxes — the compiler wraps the primitive
in a heap-allocated object. In Brava, `node: @Score = 42` promotes a
value to a reference. The mechanism is similar, but the purpose is different: Brava's
`@` is about expressing optionality and enabling recursive types, not
about bridging a gap between primitives and objects.


## Summary

| Concern | C++ | Java/C# | Go | Brava |
|---------|-----|---------|-----|-----|
| Heap allocation | `new T(...)` | `new T(...)` | escape analysis | compiler decides |
| Stack allocation | `T x(...)` | value types only (C#) | escape analysis | compiler decides |
| Validation | constructor body | constructor body | factory functions | `require` (proven) or `Result` |
| Partial construction | handled by RAII | handled by GC | not applicable | not applicable |
| Keyword | `new` / `delete` | `new` | none for structs | none |

Each of these languages made a reasonable choice given its design goals.
C++ gives the programmer direct control over placement. Java and C#
simplify memory management with garbage collection and use `new` as a
clear creation marker. Go lets the compiler decide placement while keeping
a familiar construction syntax.

Brava's choice follows from a specific design principle: the programmer
describes *what* a value contains, and the compiler decides *where* it
lives. Since `new` traditionally signals a placement decision, and Brava
does not expose that decision, the keyword has no role to play.
