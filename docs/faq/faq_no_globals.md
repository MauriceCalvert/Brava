# FAQ 17 — Why is there no global mutable state?

Brava's package-level declarations that bind a value can only be
constants, evaluated by the compiler from pure functions. There are no global variables, no
singletons, no static mutable fields. Configuration must be passed as
parameters. This FAQ explains why.


## What happens in other languages

### Java and C#

Static fields provide global mutable state. Singletons, service
locators, and static registries are common patterns. This is convenient
— `Logger.getInstance().log("message")` works from anywhere. The
trade-offs are well known: hidden dependencies, test contamination
(one test's state leaks into the next), and initialisation order issues
in complex applications. The Java and C# communities have moved toward
dependency injection frameworks (Spring, Guice, ASP.NET DI) which pass
dependencies explicitly — effectively working around global state.

### Python

Module-level variables are global and mutable. `import config;
config.DEBUG = True` changes state visible to every other module. This
is flexible and widely used for configuration, logging, and caching.
Python's test ecosystem provides fixtures and monkeypatching to manage
the resulting state, which works well in practice.

### Go

Package-level variables are global and mutable. `var db *sql.DB` at
package scope is idiomatic for database connections. Go's simplicity
philosophy accepts global state as a pragmatic tool. The Go community
is divided on this — some prefer explicit dependency passing, while
others find package-level variables acceptable for singletons like
database pools and loggers.

### Rust

Mutable global state requires `unsafe` or synchronisation primitives
(`Mutex`, `RwLock`, `AtomicBool`). `lazy_static!` and `once_cell`
provide safe initialisation of global values. Rust makes global mutable
state possible but intentionally inconvenient, steering programmers
toward explicit parameter passing.

### Haskell

There is no mutable global state. Configuration is passed through
function parameters or reader monads. The `IORef` type provides
mutable references within the `IO` monad, but these are not global.
Haskell demonstrates that large applications can be structured without
global state.


## What Brava does

Package-level declarations may only be constants, initialised by pure
functions evaluated at compile time:

```brava
package Physics is
public
    type Acceleration is delta 0.001 0.0..100.0
    type Coordinate is digits 6 -1e38..1e38

    GRAVITY: Acceleration = 9.807
    SIN_TABLE: List(Coordinate) = precompute_sin()

private
    function precompute_sin() return List(Coordinate) is
        ...
    end precompute_sin
end Physics
```

No variables are permitted at package level, in any zone (`public`,
`internal` or `private`): a package may contain types, constants
(SHOUTED names), groups, classes, contracts and functions, and a
lowercase binding is rejected with `E_PACKAGE_VARIABLE`. The value of a
constant is computed by the compiler and stored in the program image, so
a package has no initialisation code that runs at start-up.

Configuration is loaded in `main` and passed as parameters:

```brava
function main() is
    config: Config = load_config("settings.json")
    run_app(config)
end main
```


## Why Brava forbids global mutable state

### 1. Dependencies become visible

When configuration is passed as a parameter, every function that needs
it declares that need in its signature. A reader can look at a
function's parameters and know exactly what external information it
requires. With global state, dependencies are invisible — a function
might read `Config.MAX_RETRIES` deep inside its call chain, and nothing
in the function's signature reveals this.

This visibility is especially valuable for code review and refactoring.
If you change a configuration value, you can trace every function that
receives it through the parameter chain. With global state, you must
search the entire codebase.

### 2. Testing is straightforward

A function that takes its dependencies as parameters is testable with
different values:

```brava
function process(config: Config, data: Data) return Report is ...

# Test with default config:
test_report: Report = process(test_config, test_data)

# Test with edge-case config:
edge_report: Report = process(edge_config, test_data)
```

No mocking frameworks, no monkeypatching, no teardown to restore global
state between tests. Each test creates the configuration it needs and
passes it in. There is no risk of one test contaminating another.

### 3. Concurrency is simpler

Global mutable state shared between concurrent tasks requires
synchronisation — locks, atomics, or transactional memory. Brava's
concurrency model is based on channels and values. Without global
mutable state, there is no shared data to synchronise. Long-lived
mutable state lives in a task's locals, and other tasks reach it by
sending messages over channels; each task receives the values it needs
through channels or function parameters. See
[the concurrency chapter](../spec/13_concurrency.md).

### 4. Initialisation order is determined by dependencies

Package-level constants are computed by the compiler from pure
functions, in the order their data dependencies give. Circular
dependencies are a compile error. There is no equivalent of C++'s
static initialisation order fiasco, where global constructors in
different translation units run in an unpredictable order.


## Common concerns

### "Passing config everywhere is tedious"

This is the most common objection. If `Config` appears in twenty
function signatures, the code feels cluttered. Brava offers two
mitigations:

**Group related functions into a class** that holds the configuration:

```brava
class App
public
    constructor App(settings: Config)
        require none
    is
        config = settings
    end App

    function handle_request(app: App, request: Request) return Response is
        ...
    end handle_request
private
    config: Config
end App
```

Every function of `App` has access to `config` through the `App`
instance. The configuration is passed once (when constructing the
`App`) and available everywhere through the class.

**Use groups to bundle related parameters:**

```brava
group ServiceContext is
    config: Config
    limits: Limits
end ServiceContext

function process(context: ServiceContext, data: Data) return Report
```

One parameter carries multiple dependencies.

### "What about logging?"

The `Logging` package keeps its sinks per task, not per program. A task
registers a sink with `register`, inside a `with` that owns the
registration and restores the previous list when it ends; `write(level,
message)` then delivers to the calling task's sinks. A child task
inherits the registrations present when it starts. A test registers a
sink that collects the records, and nothing leaks into the next test.

For simple diagnostics, `Io.print_error_line` writes to standard error.

### "What about database connection pools?"

A connection pool is a `Releasable` value created in `main` and passed
to the functions that use it:

```brava
function main() is
    with pool: Pool = create_pool(db_config)
        run_server(pool)
    end with
end main
```

The pool's lifetime is the `with` block in `main`. Functions that need
a connection receive the pool as a parameter and obtain connections
from it. This is the same pattern that dependency injection frameworks
provide in Java and C# — Brava just makes it explicit at the language
level.


## Summary

| Language | Global mutable state | DI pattern | Testing approach |
|----------|---------------------|------------|------------------|
| Java | static fields | DI frameworks | mocking + frameworks |
| Python | module variables | manual | monkeypatching |
| Go | package variables | manual | manual setup/teardown |
| Rust | `unsafe` or `Mutex` | parameter passing | parameter passing |
| Haskell | none | reader monad / parameters | parameter passing |
| Brava | none | parameter passing | parameter passing |

Brava follows Haskell and Rust in making global mutable state unavailable.
The Java and C# communities have arrived at a similar destination
through dependency injection frameworks — the difference is that Brava
enforces the pattern at the language level rather than through a
framework convention. The cost is explicitness; the benefit is that
every dependency is visible, every test is isolated, and no concurrent
task can trip over shared global state.
