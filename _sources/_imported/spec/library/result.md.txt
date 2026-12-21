## 17.7 Result type

<!-- R-17-RESULT-1, normal -->
For functions with expected failure modes, the Result type
provides a structured alternative to panic. `Result` is
provided by the `Core` package and is available without an
explicit `use` clause — it is part of the prelude
automatically imported into every compilation unit.

```brava
type Result(T, E) is
    (Ok(value: T),
     Err(error: E))
```

```brava
function parse(s: String) return Result(Quantity, ParseError)
    require none
    ensure  none

parsed: Result(Quantity, ParseError) = parse(text)
case parsed is
    when Ok
        process(parsed.value)
    when Err
        log(parsed.error)
end case
```

A `Result` whose `Ok` value is `Releasable` is an acquisition that can
fail. It exists only in transit and is taken apart by the `with` that
receives it (R-15-WITH-26, R-15-WITH-33):

```brava
with link: TcpConnection = connect(host, port)
    process(link)
when Err(failure)
    log(failure)
end with
```

Three tiers of outcome:

- **Success** — return a value.
- **Expected failure** — return Result with an error.
- **Bug / impossible state** — panic.

### 17.7.1 AssertError

`AssertError` is the panic type raised by the `assert` statement
(§11.1.2). It is a member of the standard runtime panic catalogue —
its definition is in §17.26.

<!-- R-17-RESULT-2, normal -->
The compiler rewrites `assert condition, "message"` into:

```brava
if not condition
    panic AssertError(kind = Assertion, message = "message", source = ..., line = ...)
end if
```

### 17.7.2 ForeignFault

`ForeignFault` is the panic produced by gateway trampolines when a
platform or foreign-language exception occurs during an `is external`
call (§16.7). It is the catalogue's one *foreign*-class member
(R-15-CAT-7): fatal and uncatchable — no `try` sees it, only the floor
sink runs, and the process exits with the foreign-fault exit code
(default 139, R-15-EXIT-3). Its definition is in
§17.26. (It replaces the catchable `GatewayError` of earlier
versions.)
