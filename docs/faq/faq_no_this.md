# FAQ 14 — Why no `this` or `self`?

Brava class functions take the instance as an explicit first parameter.
There is no implicit `this` (Java, C#, C++) and no `self` keyword
(Python, Rust, Swift). The dot form `a.deposit(amount)` exists, but it
is only another spelling of the ordinary call `deposit(a, amount)`.
This FAQ explains why.


## What happens in other languages

### Java and C#

Instance methods have an implicit `this` reference. Inside a method,
`this.name` accesses a field; bare `name` does the same if unambiguous.
The implicit receiver is one of the defining characteristics of
object-oriented programming — it binds a method to the object it
operates on. This model is natural and well understood.

### Python

Methods take `self` as an explicit first parameter, but calls omit it:
`account.deposit(50)` passes `account` as `self` automatically.
Python's approach makes the receiver visible in the definition but
invisible at the call site — a pragmatic compromise that the community
has embraced.

### Rust

Methods take `self`, `&self`, or `&mut self` as the first parameter.
The receiver's ownership and mutability are explicit in the signature,
which integrates naturally with Rust's ownership system. Calls use dot
syntax: `account.deposit(50)`.

### Go

Methods declare a receiver: `func (a Account) Deposit(amount int)`.
The receiver is explicit in the definition and implicit at the call
site. Free functions and methods are syntactically distinct.

### D and Nim

Both offer uniform function call syntax: `x.f(y)` is a call of the
free function `f(x, y)`. There is no separate category of methods; the
dot is a way of writing the first argument first.


## What Brava does

Class functions take the instance as a regular, named parameter:

```brava
class Account
public
    constructor Account(name: String, initial: Currency)
        require initial >= Currency(0.0)
    is
        holder = name
        balance = initial
    end Account

    constructor Account(from old: Account, amount: Currency)
        require old.balance + amount >= Currency(0.0)
    is
        balance = old.balance + amount
    end Account

    function deposit(a: Account, amount: Currency) return Account
        require amount >= Currency(0.0)
    is
        return Account(from a, amount)
    end deposit

    function holder_name(a: Account) return String is
        return a.holder
    end holder_name
private
    holder: String
    balance: Currency
end Account
```

Calls use the function name directly, or the equivalent dot form:

```brava
opening: Account = Account("Alice", Currency(1000.0))
after: Account = deposit(opening, Currency(50.0))
same: Account = opening.deposit(Currency(50.0))    # the same call
name: String = holder_name(opening)
```

The compiler rewrites `x.f(args)` to `f(x, args)`, for any function
whose first parameter accepts `x`, whether it is declared in a class
or as a free function. Inside the function body there is no implicit
receiver: fields are always reached through the named parameter
(`a.holder`). There is also no `Account.deposit(...)` form; class
functions are called by name, like every other function in the
package.


## Why Brava does this

### 1. Functions are functions

In Brava, a public class function and a free function are the same
thing syntactically and semantically. They belong to the same package
and form one overload set. The class groups related functions together
and gives them access to its private data. This uniformity means one
calling convention, one set of rules for overloading, and one way to
pass functions as arguments.

### 2. No special syntax for the receiver

With implicit `this`, the first parameter is invisible — the reader
must know which class the method belongs to in order to understand
what `this` refers to. With an explicit parameter, the reader can
see the name and type directly. This is particularly helpful in code
review, where the reader may be scanning an unfamiliar class.

Python took this position with explicit `self`, and it has worked well.
Brava goes one step further: `self` is not a keyword, the parameter is
named like any other, and the dot at the call site is the same
rewrite for every function, so class functions compose with the rest
of the language (function arguments, overloading, query chains)
without special cases.

### 3. Immutable values, not mutable objects

A class field cannot be assigned after construction.
`deposit(opening, Currency(50.0))` returns a *new* `Account` — it does
not modify `opening`. Without mutation, the concept of "the object
this method operates on" is less central. The function takes a value
and returns a new value, just as a mathematical function does. Making
the input explicit (as a regular parameter) reflects this: there is no
privileged receiver being modified, just inputs and outputs.

### 4. One call rule, everywhere

Query chains (`students.where(score >= 90).select(name)`) and parser
chains (`member_of(Digit).repeat(4)`) are not a special feature: they
are the same rewrite applied to ordinary library functions that take a
collection or a parser as their first parameter. Standard library
functions like `count(items)`, `append(items, element)`, and
`contains(items, value)` follow the same pattern. Class functions use
the same convention, so the programmer learns one pattern, not two.


## What changes in practice

### The receiver is a parameter you name

If you are coming from Java:

```java
BigDecimal newBalance = account.deposit(new BigDecimal("50.00"));
```

In Brava:

```brava
after: Account = deposit(opening, Currency(50.0))
```

`opening` is the account, explicitly. Writing it as
`opening.deposit(Currency(50.0))` is a matter of taste; the meaning is
identical.

### No privileged receiver

Because the instance is a regular parameter, a function can operate on
two instances without either being privileged. A function may return
several values:

```brava
function transfer(source: Account, target: Account,
                  amount: Currency) return Account, Account
    require amount >= Currency(0.0)
is
    return withdraw(source, amount), deposit(target, amount)   # withdraw: like deposit
end transfer
```

Neither `source` nor `target` is special. In a language built around
receivers, you would need to choose one: `source.transfer(target,
amount)` or `target.receive_from(source, amount)`. In Brava the dot
form is available for either reading, and both mean the same call.


## Summary

| Language | Receiver | In definition | At call site |
|----------|----------|---------------|-------------|
| Java/C# | implicit `this` | hidden | `obj.method()` |
| Python | explicit `self` | visible | `obj.method()` |
| Go | explicit receiver | visible | `obj.Method()` |
| Rust | explicit `self` | visible | `obj.method()` |
| Brava | ordinary first parameter | visible | `f(obj, ...)` or `obj.f(...)` |

Brava's approach is closest to languages with uniform function call
syntax: a class is a unit of data hiding with a set of related
functions, not an object with behaviour. The explicit first parameter
makes every function's inputs visible and uniform, and the dot form
keeps the left-to-right reading that programmers find natural.
