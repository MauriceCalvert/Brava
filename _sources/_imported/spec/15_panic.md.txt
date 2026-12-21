# 15. Panic and recovery

*Normative specification. For design rationale, see [`rationale/11_error_handling.md`](../rationale/11_error_handling.md).*

## 15.1 Panic

<!-- R-15-PANIC-1, normal -->
`panic` is a reserved word. When an operation cannot produce
a valid result, it panics. Panic is a defined outcome, not
undefined behaviour.

<!-- R-15-PANIC-2, normal -->
Panics arise from arithmetic violations (division by zero,
range overflow), invalid access (collection key not found,
string index out of range), and explicit programmer
decisions.

<!-- R-15-PANIC-3, normal -->
Panic carries a typed value.

```brava
group FileError is Formattable
    path: String
    reason: String
end FileError

function open(path: String) return String
    require none
    ensure  none
is
    ...
    panic FileError(path = path, reason = "not found")
    ...
end open
```

<!-- R-15-PANIC-5, robust, E_RELEASABLE_LEAK -->
A panic payload must not be `Releasable` or contain a `Releasable`
component: a payload is not an owner (R-15-WITH-3), so `panic handle`
with a `Releasable` `handle` would let the resource escape the `with`
that must release it.

<!-- R-15-PANIC-6, robust, E_CONTRACT_MISSING -->
A panic payload's type must be `Formattable` (strings, numbers and
enumerations are; a group or class declares it). When delivery starts the
runtime builds the `PanicRecord` (R-15-SINK-5) from a fallback image that
runs no user code (the payload's type name), as R-15-CAT-3 already does
for catalogue panics; the sinks run on that record. The runtime has no
field metadata of a user type, so the fallback image carries the type name
alone; a payload's fields reach a sink through the formatter's image. The payload's `to_string` then runs, before the first
sink, under a time budget (R-15-SINK-15) that is the smallest budget of the
sinks the walk delivers to (the default budget when it delivers to none) and, if it returns in time, its result replaces
`payload_image`; a formatter that panics or exceeds the budget leaves the
fallback image and is recorded in `info.suppressed` (R-15-SINK-14), so a
non-returning formatter cannot keep a sink or the floor from running.
Typed access to the payload is in `try` handlers
(§15.3); there is no dynamic `Any` type.

<!-- R-15-PANIC-4, normal -->
An unrecovered panic terminates the program with a full
stack trace.

### 15.1.1 Process exit code

<!-- R-15-EXIT-1, normal -->
An unrecovered panic shall cause the host process to
terminate with exit code **134**. This value is normative
and applies on every supported host operating system,
regardless of any local convention the host may otherwise
use for aborted processes.

The choice mirrors the POSIX shell convention `128 + SIGABRT`
(SIGABRT = 6), under which 134 is the de facto exit code for
"the program aborted on purpose". Tools and CI systems that
already treat 134 as "aborted" therefore work without
configuration on Linux, and the same value is used unchanged
on Windows for cross-platform consistency.

<!-- R-15-EXIT-2, normal -->
A program that returns from `main` without panicking exits
with code 0. A program that explicitly panics, or that
fails to recover from a resource panic raised by the runtime
(allocation failure, stack exhaustion, etc.), exits with 134;
a foreign fault exits with the manifest's foreign-fault code, by
default 139 (R-15-EXIT-3), and a task that outlives its kill with the
manifest's kill-timeout code, by default 137 (R-15-EXIT-4). A sink may set
another exit code in its result (R-15-TERM-2); this applies only at
the program-root boundary.

<!-- R-15-EXIT-3, normal -->
A `ForeignFault` (R-15-CAT-7) terminates the host process with the
exit code given by the build manifest's `foreign_fault_exit_code`
field (R-14-MANIFEST-19), by default **139** on every supported host,
mirroring the POSIX convention `128 + SIGSEGV`. The code is fixed when
the program is built: no user sink runs, so no sink result can
change it at run time (R-15-TERM-2). The default
is distinct from 134 so that tools can tell a contained Brava panic
from a fault in foreign code; a program whose environment uses
another convention states it in the manifest.

<!-- R-15-EXIT-4, normal -->
A `KillTimeout` (R-15-CAT-9) terminates the host process with the exit
code given by the build manifest's `kill_timeout_exit_code` field
(R-14-MANIFEST-22), by default **137** on every supported host,
mirroring the POSIX convention `128 + SIGKILL`. Like the foreign-fault
code it is fixed when the program is built, and it is distinct from 134
and 139 so that tools can tell the three ends apart.

## 15.2 PanicInfo

<!-- R-15-INFO-1, normal -->
The runtime automatically captures context for every panic.

```brava
group PanicInfo is
    source: String              # function name
    line: Quantity              # source line
    stack: List(String)         # call chain
    utc_microseconds: Quantity  # when it happened: UTC microseconds since
                                # 0001-01-01 00:00:00 UTC (R-17-CLOCK-16)
    suppressed: List(PanicInfo)  # panics suppressed during unwind
end PanicInfo
```

<!-- R-15-INFO-3, normal -->
Reading `utc_microseconds` or `stack` of a `PanicInfo` is an impure
operation: the fields come from the platform clock and the dynamic call chain,
so a function that reads either is impure (R-00-PURITY-5) and a value of
pure function type cannot do so. The payload, `source`, `line` and
`suppressed` are deterministic functions of the raise and stay pure to read,
so recovering and handling a payload is pure.

The runtime fills `stack` and `suppressed` in storage the task reserved
when it started; they truncate rather than grow (R-15-SINK-20).

<!-- R-15-INFO-2, normal -->
`suppressed` holds two kinds of follow-on panic captured
during the delivery of the original: those raised by
`release` functions during unwind (§15.4.4) and those raised
by panic sinks during delivery (§15.8.5).

## 15.3 Try

<!-- R-15-TRY-1, normal -->
The `try` block recovers from panics. The compiler traces
every function called inside the block, collects every
catchable panic type — resource-class catalogue panics and user
payloads (R-15-CAT-6) — and builds the union automatically.
Logic panics are proven absent and so never enter the union; the
fatal panics, `ForeignFault` and `KillTimeout`, are uncatchable
(R-15-CAT-7, R-15-CAT-9).

**A `try` whose body has a safe point holds `TaskCancelled`.** A kill is
delivered at a safe point of the killed task (R-13-KILL-1): a point step 1
of R-13-KILL-3 lists — a call, an allocation, a channel, sleep or `select`
entry — a preemption point of R-13-SCHED-3, or a wait (R-13-KILL-3, step 5).
A function does not know which task runs it, so the union of a `try`
whose body has one, directly or inside a nested `with`, holds
`TaskCancelled` wherever the function is declared and whether or not the
program starts a task (R-13-KILL-4). A call is a safe point of its own, so a
body that calls a function holds `TaskCancelled` whatever the callee does.
It is a member like any other: a handler's `case` names it, or covers it
with `when others` (R-15-TRY-3).

<!-- R-15-TRY-8, normal -->
**The inferred union is a sound over-approximation.** It is computed
by the analysis of R-00-PURITY-5: a call through a function-typed
parameter contributes the panic set of the function passed at that
call site; an `is separate` slot contributes its declared `panics`
clause (R-11-SEPARATE-3); a call into another package contributes
the panic set recorded in that package's interface
(R-12-MULTIFILE-9); a call through any other function value
contributes the panic set its function type declares (R-11-FNTYPE-3).
Only a function type declaring `panics any` makes the union **open** —
it may hold any catchable panic — and a `case` over an open union is
exhaustive only with `when others` (R-15-TRY-3). A handler's `case` therefore never meets a value
outside the static type of `e`.

<!-- R-15-TRY-9, normal -->
A panic that matches no `when` of a handler without `when others`
propagates unchanged, as if the `try` were absent, with its payload and
its `PanicInfo` as raised (R-15-TRY-10). Under R-15-TRY-8 this cannot
occur; the rule makes the semantics total. An implementation whose
reading of a body misses a safe point (R-15-TRY-1) therefore lets a
`TaskCancelled` delivered there go on to the next handler out: an
unmatched panic never becomes a logic panic.

<!-- R-15-TRY-2, normal -->
The handler receives the typed value. An optional second
parameter provides the runtime's `PanicInfo`.

```brava
try
    content: String = open("data.txt")
    value: Quantity = parse(content)
when panic(e, info: PanicInfo)
    case e is
        when FileError
            log(f"file error: {e.path} at {info.source}:{info.line}")
        when ParseError
            log(f"parse failed at line {e.line}")
    end case
end try
```

<!-- R-15-TRY-3, robust, E_CASE_NONEXHAUSTIVE -->
The type of `e` is inferred from the call graph. The case
must be exhaustive: it names every member of the union, `TaskCancelled`
of a body with a safe point included (R-15-TRY-1), or ends with
`when others`. A handler that passes a cancellation on names it and
re-raises: `when TaskCancelled` then `panic e` (R-15-TRY-10).

<!-- R-15-TRY-4, normal -->
`when others` is permitted in `try`/`when panic` handlers. It
catches failures, never bugs: it matches the resource-class
panics and user payloads in the inferred union that no earlier
`when` names. A logic panic (a bug: `AssertError`, a violated
`require` or `ensure`, an out-of-range binding, …) is never
caught by `when others` or by anything else — it is a proof
obligation (R-15-CAT-6) — and a `when` naming a logic-class or
fatal-class group is not a member of the union (R-15-TRY-3): like any
`when` naming a non-member, it is rejected with
`E_CASE_CHOICE_NOT_MEMBER` (R-10-CASE-5).
There is no `LogicError` group: code that detects an impossible
state says so with an explicit `panic` of its own payload or an
`assert`.

<!-- R-15-TRY-5, normal -->
The `PanicInfo` parameter is optional:

```brava
try
    process_file("data.txt")
when panic(e)
    log("something went wrong")
end try
```

<!-- R-15-TRY-6, normal -->
`try` is the only mechanism that can recover and resume
execution. The sink stack (§15.8) runs after unwind and
cannot resume; for recovery, place a `try` upstream of the
panic site.

<!-- R-15-TRY-7, normal -->
A `try` that recovers a panic inside a function other than
`main` resumes correctly: after the handler runs, the
enclosing function continues past the `try` and returns
normally to its caller.

<!-- R-15-TRY-10, normal -->
**A handler re-raises with `panic e`.** Inside a handler, `panic e`
naming the handler's own payload binder (also inside a `case e is`
arm that narrowed it) raises the caught panic again, unchanged: the
same payload and the same `PanicInfo`, so the source location stays
the original panic site, not the handler's. It propagates as any
panic raised at that point, to an enclosing `try` or to the sink
stack. Any other `panic` expression raises a new panic at its own
site. A handler that handles only some members of the union passes
the rest on with `when others` and `panic e`:

```brava
try
    part = receive(parts)
when panic(e)
    case e is
        when ChannelClosed
            part = NONE
        when others
            panic e
    end case
end try
```

## 15.4 With

<!-- R-15-WITH-1, normal -->
The `with` statement manages a resource requiring
deterministic cleanup. The resource must implement the
`Releasable` contract. Release is guaranteed whether the
block exits normally or by panic.

```brava
with handle: File = open("data.txt")
    content: String = read(handle)
    process(content)
end with
# release(handle) called automatically
```

<!-- R-15-WITH-2, normal -->
Optional panic handler — the resource is released in both
cases:

```brava
with handle: File = open("data.txt")
    content: String = read(handle)
    process(content)
when panic(e)
    log("failed")
end with
```

<!-- R-15-WITH-15, normal -->
Without a `when panic` handler, the resource is released and
the panic propagates upward.

<!-- R-15-WITH-23, robust, E_TYPE -->
A `with` binding is a declaration and carries a type annotation
like every other (R-04-ANNOT-1): `with handle: File = open(path)`.
Omitting it is a compile error, whatever the expression.

<!-- R-15-WITH-31, robust, E_TYPE -->
A `with` may bind every result of a call that returns several `Releasable`
values: `with out: Sender(T), in: Receiver(T) = channel()`. The results are
in transit until the `with` binds them together (R-15-WITH-3), so no
evaluation intervenes. Each binding is owned, borrowed and moved separately,
and the block's end releases what is still owned, in reverse order of the
results. Each binding carries its type annotation (R-15-WITH-23).

<!-- R-15-WITH-33, robust, E_TYPE -->
An acquisition that can fail is taken apart by the `with` that receives
it. When the initialiser of a `with` of one binding has type
`Result(T, E)` and the binding is declared `T`, the statement carries a
`when Err(name)` arm; when the initialiser has type `@T`, it carries a
`when NONE` arm. Either arm comes after the body and before
`when panic`. `T` is or holds a `Releasable` (R-15-WITH-26); a plain
value is taken apart by `case` (R-10-CASE-1).

- On `Ok`, or a present optional, the value moves from transit into the
  binding, the body runs, and the binding is released at the end as
  for every `with`.
- On `Err`, nothing was acquired: the binding does not exist, the body
  does not run, and the `when Err` arm runs with `name` bound to the
  error (`E`). On `NONE`, the `when NONE` arm runs.
- `when panic` covers the body only: its handler sees the binding,
  which the failure arm never has. A panic in the failure arm
  propagates from the `with` with nothing to release.

The failure arm is required: without it the binding's type does not
match its initialiser (R-15-WITH-23). A `with` of several bindings, or
of several results (R-15-WITH-31), takes no failure arm; each fallible
acquisition gets its own `with`.

```brava
with link: TcpConnection = TcpConnection.connect(host, port)
    sent: Result(ByteCount, NetError) = send(link, request)
when Err(failure)
    Io.print_line("cannot connect: " & failure.reason)
end with                                  # releases link when it was made
```

<!-- R-15-WITH-16, robust, E_IMMUTABLE -->
A `with` binding is never rebound: assigning to it in the block
is a compile error. It may be declared `mutable`
(`with mutable b: T = …`, R-00-MUTABLE-9) so that it can be lent
to `mutable` parameters — builders, generator state — which may
rebind it on its behalf (R-00-MUTABLE-5). A rebinding that does not
move the value it replaces into the new one (`w = Lines(w.name, n)`,
not `files = append(files, h)`) releases the replaced value, exactly
once, after the new value is bound, as a store over a present key does
(R-15-WITH-24): a panic of that release leaves the binding holding the
new value. A nested function may
capture a `with` binding as a read-only borrow; it may not move it
(R-11-NEST-8).

A `with mutable` binding is lent to a parameter of exactly its own type,
and a call that lends a handle-carrying value lends only handle carriers:
its other arguments carry no handle (`E_TYPE`). The binding may be lent
anywhere in its block, a loop body included: each iteration's loan is the
straight-line loan repeated, which is how a collection of handles is built
(§15.4.3, `open_all`). A `try` body lends no `with` binding declared
outside it (`E_TYPE`): a panic recovered by the handler would leave the
owner dead in a block that still releases it (R-00-MUTABLE-20).

### 15.4.1 Ownership of Releasable values

A `Releasable` value has exactly one owner at every moment and is
released exactly once. This is linear typing confined to the
`Releasable` contract; every other Brava value remains freely
copyable.

<!-- R-15-WITH-3, robust, E_RELEASABLE_LEAK -->
1. **Owners.** Only five things may own a `Releasable` value: a
   `with` binding, a field of a `Releasable` class value, an
   element of a `Releasable` collection, the argument list of a
   started task (R-13-START-3: a task-movable value, R-13-SEND-8, released
   when the task ends), or a value in transit — being returned, or passed
   directly to the constructor of a `Releasable` class. No plain local, `mutable` local, group
   member, capture, panic payload (R-15-PANIC-5) or channel may
   hold one. A function may create and return a `Releasable`
   value: the value is in transit until the receiving call site
   gives it an owner. An acquisition that can fail returns an owning
   `Result` or optional, also only in transit (R-15-WITH-26), which the
   receiving `with` takes apart (R-15-WITH-33).

   Transit is immediate: between the call that produces the value
   and the constructor or `return` that receives it, no other
   evaluation that can panic may intervene. A constructor call
   therefore takes at most one argument that acquires a
   `Releasable`, and its other arguments are names, literals or
   constants. Two values bound for one composite are acquired in
   nested `with` blocks and then moved into the constructor:

   ```brava
   with handle: File = open("data.txt")        # correct: the with owns it
       ...
   end with

   handle: File = open("data.txt")       # compile error: a plain
                                         # local cannot own a Releasable

   with rig: StereoCamera = stereo(open_camera("A"), open_camera("B"))
                                         # compile error: if the second
                                         # acquisition panics, the first
                                         # is owned by nothing
   with left: Camera = open_camera("A")
       with right: Camera = open_camera("B")
           with rig: StereoCamera = StereoCamera(left, right)
               ...                       # left and right moved into rig
           end with                      # releases rig (and so both)
       end with                          # releases nothing: moved
   end with
   ```

   This applies to all `Releasable` types, including gateway
   wrappers that hold OS handles, locks, file descriptors,
   database connections and GPU resources.

<!-- R-15-WITH-17, robust, E_RELEASABLE_LEAK -->
2. **Borrowing.** An owner may be passed to an ordinary parameter.
   The callee may use it and pass it on as a further borrow, but may
   not store it, return it, move it, or panic with it — the same
   rule as R-11-NEST-3 for nested functions. A nested function that
   captures a borrowed value borrows it again (R-11-NEST-8). The
   value stays owned by the lender throughout.

<!-- R-15-WITH-4, robust, E_RELEASABLE_MOVED -->
3. **Moving.** An owning binding may be moved once: into a
   constructor of a `Releasable` class, into a `Releasable`
   collection by the usual rebinding operation, into the argument
   list of `Task.start` or `Task.detach` (a task-movable value,
   R-13-SEND-8, R-13-START-3; the move takes effect when the task is
   started), or by `return`.
   After a move the binding is dead; any later use is a compile
   error, and a `with` releases only what it still owns.

<!-- R-15-WITH-21, robust, E_RELEASABLE_BRANCH -->
4. **Branches agree.** Where control paths merge, an owning binding
   must be in the same state on all of them: moved on every path or
   on none. Each program point therefore knows statically what a
   `with` must release; there are no run-time flags.

### 15.4.2 Releasable members in groups and classes

<!-- R-15-WITH-6, robust, E_TYPE -->
A group cannot contain a member whose type satisfies
`Releasable`. Groups have no operations and therefore no
`release` function. This is a compile error:

```brava
group CameraPair is
    left: D435Camera      # compile error: D435Camera satisfies
    right: D435Camera     # Releasable; cannot be a group member
end CameraPair
```

<!-- R-15-WITH-7, normal -->
A class may contain Releasable members, but only if the
class itself satisfies `Releasable` and its `release`
function explicitly releases every Releasable member:

```brava
class StereoCamera is Releasable
public
    constructor StereoCamera(first: D435Camera, second: D435Camera)
        require none
    is
        left = first                     # moved into the field
        right = second
    end StereoCamera

    function release(s: StereoCamera)
        require none
        ensure  none
    is
        release(s.left)
        release(s.right)
    end release
private
    left: D435Camera
    right: D435Camera
end StereoCamera
```

<!-- R-15-WITH-8, robust, E_RELEASABLE_LEAK -->
The compiler verifies that every Releasable member is released
exactly once in the class's `release` function. A Releasable
member that is not released is a compile error; one released
twice is `E_RELEASABLE_MOVED` (R-15-WITH-18).

<!-- R-15-WITH-18, robust, E_RELEASABLE_MOVED -->
5. **Release consumes.** `release(x)` is a move. Inside a class's
   `release`, each `Releasable` field is moved into `release`
   exactly once; after `release(s.left)`, `s.left` is dead.

<!-- R-15-WITH-22, normal -->
6. **A panicking constructor releases what it took.** A class with a
   `Releasable` field has no template constructor (R-07-TEMPLATE-3).
   If a constructor body panics, the fields it has already assigned
   are released in reverse order of assignment (R-07-CTOR-9), and a
   `Releasable` argument not yet moved into a field is released by
   the rule for consumed values (R-15-WITH-20).

<!-- R-15-WITH-9, normal -->
For multiple unrelated Releasable values, use nested `with`
blocks. Release order follows nesting: innermost first.

```brava
with left: Camera = open_camera("A")
    with right: Camera = open_camera("B")
        # use both cameras
    end with   # right released first
end with       # left released second
```

### 15.4.3 Collections of Releasable types

<!-- R-15-WITH-10, normal -->
`List(T)` and `Map(K, V)` are automatically `Releasable` when `T`
(or `V`) satisfies `Releasable`. The
compiler generates a `release` function that iterates the
collection and calls `release` on each element. Adding an element
to such a collection moves it (R-15-WITH-4); because a `with`
binding is never rebound (R-15-WITH-16), the collection is built
through a `mutable` loan:

```brava
function add_file(mutable files: List(File), path: String)
    require none
    ensure  none
is
    with handle: File = open(path)
        files = append(files, handle)     # moves handle into the collection
    end with                         # releases nothing: handle was moved
end add_file

function open_all(paths: List(String)) return List(File)
    require none
    ensure  none
is
    with mutable files: List(File) = List()
        for p in paths
            add_file(mutable files, p)   # loan: the builder rebinds files
        end for
        return files                 # move out (R-00-MUTABLE-7, R-15-WITH-4)
    end with
end open_all

with files: List(File) = open_all(my_paths)
    for handle in files
        process(handle)                   # borrow
    end for
end with
# release(files) calls release on each File
```

<!-- R-15-WITH-11, robust, E_RELEASABLE_LEAK -->
The collection must be owned like any other `Releasable` value
(R-15-WITH-3): storing a `Releasable` collection in a plain local
variable outside a `with` block is a compile error.

<!-- R-15-WITH-12, normal -->
Release order within the collection is element order: insertion order
for `List`, ascending key order for `Map` (R-07-COLL-4).

<!-- R-15-WITH-24, normal -->
A store over a key already present in a `Releasable` map — `put`
(R-17-MAP-2) or `m[k] = v` — releases the value it replaces as part
of the operation, exactly once. The new value is stored first, so
the map owns it before the replaced value's `release` runs; a panic
of that release propagates as in §15.4.4 with the map holding the
new value. A store of a key not yet present releases nothing.

```brava
function put_file(mutable files: Map(String, File), key: String, path: String)
    require none
    ensure  none
is
    with handle: File = open(path)
        files = put(files, key, handle)   # moves handle in; a File already
    end with                              # under key is released here
end put_file
```

<!-- R-15-WITH-27, normal -->
`remove(m, k)` on a `Releasable` map releases the value it removes, as
part of the operation, exactly once. The entry leaves the map first,
so a panic of that release propagates as in §15.4.4 with the map no
longer holding it. A remove of an absent key releases nothing
(R-17-MAP-3).

<!-- R-15-WITH-28, normal -->
`clear(m)` on a `Releasable` map releases every value the map held,
in ascending key order (as R-15-WITH-12), after the map is empty.

<!-- R-15-WITH-29, normal -->
`merge(a, b, resolve = f)` on a `Releasable` map moves both `a` and
`b` into its result; a statement `a = merge(a, b, …)` rebinds `a` to
it. The keys in both maps are taken in ascending order; for each, the
result stores `f`'s value, then the two values `f` received (borrowed,
R-15-WITH-17) are released, the value of `a` first. A value that only
one map holds moves into the result unchanged.

<!-- R-15-WITH-30, normal -->
`take(mutable m, k)` (R-17-MAP-10) moves the value under `k` out of
the map to its caller, who owns it in a `with` binding with a
`when NONE` arm (R-15-WITH-33): `with t: File = take(mutable files,
key) … when NONE … end with`. The body runs and releases the value when
`k` was present; the `when NONE` arm runs when it was absent.

```brava
function close_one(mutable files: Map(String, File), key: String)
    require none
    ensure  none
is
    with taken: File = take(mutable files, key)
        Io.print_line("closing " & key)
    when NONE
        Io.print_line("no file under " & key)
    end with                              # the File under key is released here
end close_one
```

<!-- R-15-WITH-32, robust, E_RELEASABLE_LEAK -->
`slice` of a `Releasable` collection (R-09-IDX-12) is rejected. A slice
is a second collection holding the selected elements, and a resource
has exactly one owner (R-15-WITH-3); retaining a representation does
not duplicate a resource. A part of a `Releasable` collection is
reached by iterating it, or by indexing it, and borrowing the
elements (R-15-WITH-17). The same holds for a `Map` and for the
bounded forms.

<!-- R-15-WITH-25, robust, E_RELEASABLE_SET -->
The element type of a `Set` is never `Releasable`: a set orders its
elements and identifies equal ones by value (R-07-COLL-4), and a
handle is identified only by itself. Writing `Set(T)` with a
`Releasable` `T` (or a `T` holding a `Releasable` component), or
constructing a `Set` of `Releasable` values, is a compile error.
Handles are collected in a `List`, or as the values of a `Map` keyed
by an ordinary value.

<!-- R-15-WITH-26, robust, E_RELEASABLE_LEAK -->
An optional (`@T`) or a union holds plain values only, with two
exceptions that exist only in transit (R-15-WITH-3), so that an
acquisition that can fail has a type:

- **Owning `Result`.** `Result(T, E)` where `T` is or holds a
  `Releasable` and `E` holds none. It is written only as a function's
  return type. It is produced by `return Ok(x)` (`x` a `with` binding
  moved by the return, or one acquisition in transit), by
  `return Err(error = …)`, which owns nothing, or by `return f(…)`
  forwarding a call of the same type. It is consumed only by a `with`
  with a `when Err` arm (R-15-WITH-33).
- **Owning optional.** `@T` where `T` is or holds a `Releasable`. It is
  written only as a function's return type (`take`, R-15-WITH-30, is
  one). It is produced by `return x` (`x` a `with` binding moved by the
  return, or one acquisition in transit), by `return NONE`, or by
  `return f(…)` forwarding a call of the same type. It is consumed only
  by a `with` with a `when NONE` arm (R-15-WITH-33).

Every other use is a compile error:

- a local, parameter, field, element or capture of either type;
- a value of either type used as a `case` subject, as an argument, or
  as a discarded call;
- an `Ok`, `Err` or optional construction holding a `Releasable`
  anywhere but as a `return` operand;
- a `Result` whose error type holds a `Releasable`;
- a declared union with a member that is or holds a `Releasable`, since
  no `with` arm takes such a union apart.

The owners of a `Releasable` value are the five of R-15-WITH-3, each of
which releases what it holds on every exit; a value that may be absent
is held in an empty `List` or as a missing `Map` key.

The iterators of a yield function that can be suspended inside a
`with` are `Releasable` values too (R-11-YIELD-13): move-only, owned
by the `for` loop that consumes them.

### 15.4.4 Panic during release

<!-- R-15-WITH-13, normal -->
If a `release` function panics during normal exit from a
`with` block (no active panic), the panic propagates
normally from the `with` statement: the bindings it still owns
are released first (each one's own panic recorded as suppressed,
R-15-WITH-14), then the panic may be caught by a `when panic`
handler of an enclosing `with` block or by an enclosing `try`.
The `with`'s own handler covers its body, not its exit: the
release is the statement's own end, as for any statement whose
panic goes to the context around it.

<!-- R-15-WITH-14, normal -->
During double panic (a `release` function panics while an
existing panic is already unwinding):

1. The original panic propagates.
2. Remaining release functions execute.
3. Suppressed panics are recorded in `PanicInfo.suppressed`.

```brava
group HardwareError is Formattable
    reason: String
end HardwareError

with outer: Camera = open_camera("A")
    with inner: SerialPort = open_port(9600)
        panic HardwareError(reason = "sensor failure")
        # 1. inner.release() runs. If it panics, that panic is
        #    suppressed and recorded in PanicInfo.suppressed.
        # 2. outer.release() runs regardless.
        # 3. HardwareError propagates with any suppressed panics
        #    attached.
    end with
end with
```

<!-- R-15-WITH-20, normal -->
Moved values are their new owner's responsibility: during unwind a
`with` releases only what it still owns (R-15-WITH-4). An operation
that has consumed a `Releasable` argument and then panics releases
it during the unwind, so a moved value is never left without an
owner.

<!-- R-15-RET-OWN-1, normal -->
**A pending return keeps an owner.** A `return` of a `Releasable` value (or
of a value holding one) moves it into transit, and transit is an owner until
the caller receives it. The return keeps ownership through the
postcondition check (made first, before any exit cleanup) and through every exit
cleanup (each enclosing `with` release, in reverse order); on a successful return ownership passes to the caller.
If a release or a postcondition panics first, the return is cancelled and the
unwind releases every undelivered result, several included, exactly once,
in reverse order of the results (as a `with` of several results releases them,
R-15-WITH-31), before the new panic proceeds (the Lean core models this as
abandoned-return cleanup).

## 15.5 Try vs with

| Property       | try                    | with                         |
|----------------|------------------------|------------------------------|
| Resource       | None                   | Required, must be Releasable |
| Cleanup        | None                   | Guaranteed release           |
| Panic handler  | Required               | Optional                     |
| Purpose        | Recover from panics    | Manage resources             |

## 15.6 Standard panic types

<!-- R-15-CAT-1, normal -->
The runtime emits panics from a closed catalogue of named
groups, collected in the `Panic` package (§17). Every
runtime-induced panic site lowers to exactly one of these
types. User code may panic with any value (§15.1); the
catalogue covers only the runtime-induced cases.

<!-- R-15-CAT-2, normal -->
The catalogue is normative. Adding a new runtime-induced
panic kind is a spec change. The fixed set lets the compiler
infer a finite, useful union at every `try` site.

<!-- R-15-CAT-6, normal -->
Every catalogue group belongs to exactly one **class**, which fixes
what a program may do about it:

- **logic** — the panic signals a defect in the program's own
  reasoning. Its absence is a proof obligation: the compiler proves
  every logic panic site unreachable, or rejects the program with
  `E_UNPROVEN` (§0.1.1, R-00-VERIFY-4). A logic panic is therefore
  never raised in an accepted program and never appears in a `try`
  union.
- **resource** — the panic signals that the run-time environment
  could not supply what a correct program asked for (memory, stack,
  a peer, a deadline). It is a defined run-time outcome, raised where
  the resource is acquired — an allocation, a call, a collection's
  growth — and never in arithmetic, and is catchable by `try`.
- **fatal** — the panic signals that the program cannot go on: a
  failure inside foreign code (R-15-CAT-7), or a task that outlives
  its kill (R-15-CAT-9). It is uncatchable: no `try` and no user sink
  sees it, no unwind is performed, the floor sink runs, and the
  process ends with an exit code fixed at build time.

The class of a group fixes this however the panic is raised: an
explicit `panic` of a logic-class group is a logic panic, and so a
proof obligation (R-00-VERIFY-2).

A user payload raised by an explicit `panic` statement (§15.1) is in
no catalogue class; it is catchable like a resource panic.

| Group | Class | Raised when |
|---|---|---|
| `RangeOverflow` | logic | A value bound to a range or real type — by assignment, initialisation, parameter passing, return or an explicit `T(x)` conversion (R-02-ARITH-4, R-02-CONV-2) — lies outside `'first..'last`; a float value rounded to an integer range lies outside it (R-02-FLOAT-CONV-1). An approximate intermediate that could reach ±∞ is rejected at compile time (R-02-FLOAT-CEILING). Never a physical limit. |
| `DivisionByZero` | logic | `Math.quotient`, `Math.remainder`, or `/` (on `Currency` or other exact-decimal / approximate type) where the divisor is zero. |
| `IndexOutOfRange` | logic | List (`String` included), Set, Map index `[]` outside the container's valid range. |
| `EmptyCollection` | logic | Raised by an explicit `panic Panic.EmptyCollection(...)`. A library operation that needs an element states it as a `require` (`first`, `last`, `single`, `average`, `min`, `max`, `min_by`, `max_by`: R-17-LIST-2, R-17-QUERY-3 … R-17-QUERY-6), checked as `AssertError` while proof is optional. |
| `StepZero` | logic | `for ... step 0` reachable at run time (the value was not a compile-time constant). |
| `AssertError` | logic | `assert` statement (§11) violated. |
| `AllocationFailure` | resource | Runtime allocator cannot satisfy a request (collection growth, `&` concat, `to_list()` on a large or infinite iterator), or a collection or `String` would grow past `MAX_LENGTH` (R-07-COLL-6), or the `count` of a range value would pass `2 ** 63 - 1` (R-09-RANGE-2). |
| `StackExhausted` | resource | A call in Brava code would exceed the task's stack (R-15-CAT-8). |
| `DuplicateKey` | resource | A `Map` literal whose computed keys contain two equal keys (§7.8.1, R-07-LIT-13). |
| `ChannelClosed` | resource | `send` or `receive` would block forever because the other end has been dropped (§13.8). |
| `Deadlock` | resource | Every task of the program is blocked in `join`, `send` or `receive`, and no `Concurrent` or external wait is pending (R-13-DET-7). |
| `TaskCancelled` | resource | Runtime injects on `Task.kill` or on `TaskScope` release with live children (§13.5). |
| `SinkTimeout` | resource | A panic sink exceeded its time budget (§15.8.5). |
| `SinkReleaseFailed` | resource | A `SinkHandle` `release` panicked or could not unregister cleanly (§15.9.4). |
| `ForeignFault` | fatal | A platform or foreign-language exception occurred during an `is external` call (§16.7), or inside an exported gateway function entered from foreign code (§16.8). |
| `KillTimeout` | fatal | A task has not ended when the grace period after its kill is over (R-13-KILL-5). |

There is no separate conversion-overflow panic: an explicit
conversion that does not fit is a `RangeOverflow` like any other
out-of-range binding. There is no NaN panic: an operation that could
produce NaN is rejected at compile time (R-02-FLOAT-NAN), and domain
limits of the math functions are `require` clauses (§17.4).

<!-- R-15-CAT-7, normal -->
**Foreign failure is fatal.** Any platform or foreign-language
exception during an `is external` call, or inside an exported gateway
function entered from foreign code (§16.8) — access violation,
SIGSEGV/SIGBUS, illegal instruction, foreign stack overflow, a C++
exception — raises `ForeignFault`. After such a fault the trust
premise (R-16-TRUST-1) no longer holds: memory, Brava's heap
included, may already be corrupt, and foreign cleanup has been
skipped. Therefore:

1. no `try` catches it — `ForeignFault` is never a member of an
   inferred `try` union and `when others` does not match it;
2. no user sink runs and no `with` release runs; the unwind is not
   performed;
3. the floor sink (§15.8.6), which is allocation-free and
   `panics none`, runs once for the faulting task;
4. the process — every task — terminates with the manifest's
   foreign-fault exit code, by default **139** (R-15-EXIT-3).

Error *returns* from foreign code (`errno`, `GetLastError`,
documented error codes) are not failures: they are ordinary values
(R-16-TRAP-5).

<!-- R-15-CAT-8, normal -->
**Stack exhaustion is a defined outcome.** A call in Brava code that
would exceed the task's stack raises `StackExhausted` in the caller
before the callee's frame is entered. Every target guarantees this:
each function prologue whose frame could cross the stack limit
probes the stack (by touching a guard page where the target has an
MMU or MPU, by comparing against the task's stack limit otherwise),
so the limit is never silently overrun. `StackExhausted` is a
resource panic and catchable; the handler of the catching `try` runs
after the unwind, on the stack of the `try`'s own frame. Stack
overflow inside foreign code is a `ForeignFault`, not a
`StackExhausted`. So is one inside an exported gateway function and
what it reaches: they are compiled without the Brava prologue
(R-16-CEXP-2, R-16-CEXP-6), so they carry no probe, and they run on
the foreign caller's stack. A task's stack carries no guard page
(R-13-FIBER-2): foreign code on it has the slack under the limit, and an
overflow within the slack is a `ForeignFault`; foreign code that runs past
the slack has left the task's block, and its fault is outside this
guarantee.

<!-- R-15-CAT-9, normal -->
**A task that outlives its kill is fatal.** When a killed task has
not ended at the end of the grace period (R-13-KILL-5), the runtime
raises `KillTimeout` for it. The task cannot be unwound without its
cooperation, and a stack is never abandoned while the process
continues (R-00-VERIFY-1), so the process ends:

1. no `try` catches it — `KillTimeout` is never a member of an
   inferred `try` union and `when others` does not match it;
2. no user sink runs and no `with` release runs; the unwind is not
   performed;
3. the floor sink (§15.8.6) runs once for the task;
4. the process — every task — terminates with the manifest's
   kill-timeout exit code, by default **137** (R-15-EXIT-4).

<!-- R-15-CAT-3, normal -->
Group definitions are listed in §17.x (Panic package). Each
carries fields adequate for diagnostic reporting; details
that the runtime cannot stringify cheaply (for example, an
offending value of arbitrary type) are rendered to a
`String` image for delivery so the group remains
universal.

<!-- R-15-CAT-4, normal -->
`AllocationFailure` and `StackExhausted` are the only
catalogue types that can occur spontaneously: the first during
any operation that allocates (including growth past `MAX_LENGTH`),
the second at any call. Programs that materialise unbounded
iterators without `take` will trigger `AllocationFailure`. Under the
certified no-allocation profile (§14.5) neither can occur in the
steady state.

<!-- R-15-CAT-5, normal -->
A catalogue group may also be used as a **value form** — an inert
record describing a would-be panic, *distinct from raising it* (the
statement form `panic Panic.<Kind>(...)`, §15.1). Constructing the
value does not raise the panic. The constructible value forms and their
field schemas are those of the groups declared in `Panic` (§17.26):

| Group | Value-form fields |
|---|---|
| `IndexOutOfRange` | `index: PanicIndex`, `valid: Range(PanicIndex)`, `container: String` |
| `EmptyCollection` | `operation: String`, `container: String` |
| `RangeOverflow` | `value: String`, `target_type: String` |
| `DivisionByZero` | `numerator: String`, `divisor_type: String` |

`IndexOutOfRange` records the attempted index, the container's valid
index range at the panic site and the container kind (`"List"`,
`"Map"`, `"String"`, …). Every other field is a `String` descriptor
carrying human-readable context (consistent with R-15-CAT-3: values the
runtime cannot stringify cheaply are rendered to a `String` image). `Panic.<Kind>(field = …)`
constructs the record and the fields read back. Catalogue groups not
listed here have no constructible value-form schema in this version.

`Deadlock` (R-13-DET-7) is raised by the runtime with its §17.26 record
`Deadlock{call: DeadlockCall}` as the payload: a handler's `when Deadlock`
arm reads `e.call` (`Panic.DeadlockCall.Join`, `Panic.DeadlockCall.Send` or
`Panic.DeadlockCall.Receive`, the blocked call of the raising task). The
members of a catalogue enumeration are named through its type: `Panic`
holds no bare `Join`, `Send` or `Receive`, so `ChannelDirection` (`Send`,
`Receive`) can be named `Panic.ChannelDirection.Send` beside them. The
record is the runtime's own; a program does not construct it. Its image is
the derived `Formattable` form, `Deadlock(call = Receive)`, so an
unrecovered Deadlock, and the `payload_image` a sink receives, name the
blocked call.

## 15.7 Result type and the panic/result distinction

<!-- R-15-RESULT-1, normal -->
For functions with expected failure modes, the standard
library provides `Result(T, E)` as an alternative to panic.
See section 17.

Three tiers of outcome:

- **Success** — return a value.
- **Expected failure** — return Result with an error.
- **Bug / impossible state** — panic.

**Use Result when:**
- Input can trigger the failure. All input is hostile (R-00-INPUT-1):
  network data, user input, file contents, arguments, the environment,
  clocks, database results and every gateway answer.
- The caller is expected to handle the failure (retry, fall back, report
  to user).
- The failure is a normal part of the operation (file not found, parse
  error, connection refused, key not in collection).

**Use panic when:**
- The failure indicates a bug in the programme (index computed from
  programme logic is out of range, assertion violated, division by a
  value that should never be zero).
- The caller cannot reasonably recover (corrupted internal state,
  violated invariant).
- The failure should never occur if the programme is correct.

## 15.8 Panic delivery

<!-- R-15-SINK-1, normal -->
When a panic is not caught by any `try` block, it reaches
the **panic boundary** of its task. For the program-root
task this is the top of `main`; for child tasks it is the
top of the function passed to `Task.start` or `Task.detach`
(§13.2.4). At the boundary, the runtime forms a
`PanicRecord{payload, info}` and hands it to a stack of
**panic sinks**.

<!-- R-15-SINK-17, normal -->
A `ForeignFault` (R-15-CAT-7) does not reach a panic boundary and
forms no walk: the runtime does not unwind, does not consult the sink
stack, and invokes only the floor sink, once, with the faulting
task's `PanicRecord`; the process then exits with the foreign-fault
exit code (R-15-EXIT-3). A `KillTimeout` (R-15-CAT-9) is delivered the
same way, for the task that outlived its kill, and the process exits
with the kill-timeout exit code (R-15-EXIT-4).

<!-- R-15-SINK-2, normal -->
User Brava text contains no I/O for unrecovered-panic
delivery and no gateway naming the OS console, the system
log, an SMTP transport, or any other delivery mechanism. The
sink stack is the only path; the identity of its concrete
sinks is decided at link time and through `Panic.register`
(§15.9), never inline at the panic site.

### 15.8.1 Sink contract and outcome

<!-- R-15-SINK-3, normal -->
The sink contract and outcome:

A **sink** is a top-level function from the record to a result: a
function of type `function(PanicRecord) return SinkResult impure panics
any`, or of type `function(PanicRecord, Config) return SinkResult impure
panics any` registered with a
configuration value of type `C` (§15.9.1). It mutates nothing:
annotations and exit codes travel in its result.

```brava
type SinkOutcome is
    (Continue,
     Stop,
     StopSuppressPropagation)

group SinkResult is
    outcome:     SinkOutcome
    annotations: Map(String, String) = Map()  # added to the record
    exit_code:   @ExitCode = NONE            # program-root exit code
end SinkResult
```

*Non-normative status note.* The current compiler registers a class that
implements `PanicSink` (`Panic.register(Sink())`), whose `deliver(sink,
record)` returns either a `SinkOutcome` or a `SinkResult`. A `SinkResult`
construction may leave out `annotations` (an empty `Map`) and `exit_code`
(`NONE`); the runtime applies the exit code and adds the annotations to the
record the next sink gets. A sink may also be a top-level function
(`function(PanicRecord) return SinkResult`, or taking a configuration value
as a second parameter): `register(f)`, `register(f, options)`,
`register(f, config)` and `register(f, config, options)` (R-15-REG-2); the
configuration value is kept with the registration and handed back at each
delivery. `SinkOptions.budget` is a Time `Duration` (a program that sets it
says `use Time`); the runtime stores it as a count of microseconds and
enforces it per sink invocation (R-15-SINK-15).

- `Continue` — the runtime invokes the next sink in the stack.
- `Stop` — the runtime invokes no further sinks; termination policy
  unchanged.
- `StopSuppressPropagation` — as `Stop`, and additionally the panic
  is not propagated to the parent task (§13.2.4). At the program root
  the suppress flag has no effect: the kernel always learns the exit
  code.

<!-- R-15-SINK-4, normal -->
`Stop` is delivery-chain control. It does not resume
execution. At the panic site — before any unwind runs — the
runtime snapshots the task's sink stack; the walk delivers
against the snapshot, not the live stack. This is what
allows `with handle: SinkHandle = register(my_sink) ... panic ... end with`
to deliver to `my_sink`: the `with`'s release would remove
`handle` from the live stack before the walk could see it, but
the snapshot already captured the registration at the moment
of panic. By the time any sink in the walk runs, the unwind
has completed: locals are gone, every `with` release has
fired, and the call frames between the panic site and the
boundary no longer exist. The sink sees the sink-stack
registration state as of the panic site; it does not see
locals, frames, or post-unwind side effects. Recovery is
`try`, placed upstream of the panic.

### 15.8.2 The PanicRecord

<!-- R-15-SINK-5, normal -->
The PanicRecord structure:

```brava
group PanicRecord is Formattable
    payload_type:  PanicText                # name of the payload's type
    payload_image: PanicText                # payload formatted for delivery
    info:          PanicRecordInfo          # the bounded form of §15.2
    annotations:   BoundedMap(PanicText, PanicText, 16)   # from earlier sinks' results
end PanicRecord
```

The record is immutable, like every group value. Its payload is a
formatted image, not the typed value (R-15-PANIC-6). `PanicText` is
`BoundedString(256)`; `PanicRecordInfo` carries the fields of `PanicInfo`
with a call chain of at most 16 `PanicText` and a flat list of at most 8
`PanicSuppressed` (`source`, `line`, `payload_image`), none recursive
(§17.26). A `PanicRecord` is therefore a message type (R-13-SEND-6), as a
`Sender(PanicRecord)` (R-13-PANICTO-3) requires: the runtime cuts every text
at 256 code points, the call chain at 16 names and the suppressed list at
8 entries when it builds the record, and a sink's annotation beyond the
sixteenth distinct key is dropped. A handler's `info` (§15.2) keeps its
unbounded `PanicInfo` form.

<!-- R-15-SINK-20, normal -->
**Raising a panic acquires nothing.** Each task reserves storage for
one `PanicRecord` when it starts, with bounded payload image, trace
and suppressed-panic fields that truncate rather than grow, so raising
a panic allocates nothing in any program. A resource panic is raised
where a resource is acquired (R-00-VERIFY-2), and raising is not such a
place: the panic a program raises is the panic it gets, and none is
replaced by `AllocationFailure` for want of storage to report it. The
bounds are published with the runtime's figures, as the release bound
is (R-00-PERF-4). Under the certified no-allocation profile (§14.5)
the annotation field is bounded as well and delivering a panic
allocates nothing either: this extends the floor sink's preallocated
buffers (§15.8.6) to the whole panic path; registered sinks are
steady-state code and are checked like any other (R-14-NOALLOC-3).

*Non-normative status note.* The current runtime reserves a 2912-byte
block for each task when the task starts (the program's own task uses a
static block): the `PanicInfo`, the payload's formatter and an image
`String` with room for 256 code points (a `List(CodePoint)` in the
block, R-03-STRING-4). Raising a panic takes the block and allocates nothing; the
floor sinks write their line end from a static byte. When delivery
starts, the runtime calls the formatter of a typed payload, which writes
the image into the block, at most 256 code points. A payload whose form is derived all the way down (a scalar, a
code point, a `String`, an enumeration, or a group in its derived form
over such fields) is written piece by piece with nothing allocated; a
payload with a declared `to_string`, or whose derived form covers a
collection, is formatted as an f-string formats it and the text copied
in. If the formatter panics the image stays the fallback (the payload's type
name) and that panic goes into `info.suppressed`, an entry kept in
the block (the walked panic's own raise site and call chain are kept). The console
floor sink and the prefixed variants write the image of a typed panic.
The walk hands each registered sink a `PanicRecord` built in the same
block (with an empty `annotations` map, also in the block: building the
record allocates nothing). A task started with `panic_to` has its
outgoing record reserved by `Task.start`: the whole tree, as counted objects (the
record, its info, the three Lists with their slot buffers, the 16 stack texts,
8 `PanicSuppressed` groups and every text of the tree an empty `String` with room
for 256 code points: 35 texts, about 75 KB per task given `panic_to`). At the panic
the record is filled in place from the block and sent, allocating nothing:
`payload_type`, `payload_image` and `info` (with its call chain and suppressed
entries) are copies of at most 256 code points per text, each text a `String` of
its own (the reserved texts a panic does not use are freed), and
`annotations` are the annotations the sinks attached in the walk, whose
references move into the record. The receiver holds the record and every part
of it by the Store's count (`rec.info` is a counted value of its own), and the
last drop gives the tree back. An unsent record is freed with the task. A payload
without a formatter has its type name as its image. `source` and `line` are the function and line of
the `panic` statement. `utc_microseconds` is the wall clock at the raise, in
UTC microseconds since 0001-01-01 00:00:00 UTC, read from the platform
clock without allocating (a plain count, since the runtime cannot build a
`Time.Timestamp`: `Time.from_utc_microseconds` makes one from it). `stack` is the call chain, innermost first, of up to
16 functions: the raise captures the return addresses of the frames above it,
and the runtime names them when the stack is read (a handler's `info`, a
sink's record) from a table each unit emits of its functions' addresses; the
runtime's own frames and the compiler's helper functions are left out, and a
call the optimizer folded into its caller is not a frame of its own. The raise site of a `panic` statement records the function that holds it, and the chain starts with that function when the optimizer folded it into its caller, so the function that raised is always named. A scalar payload (an integer, boolean,
enumeration or real value) reaches the handler as its value, and `f"{e}"`
formats it by its type (an enumeration prints its name); a 128-bit one (a
`delta` or `digits` value, a wide integer) is kept in a 16-byte slot of the
block, and moves with the block when `join` re-raises it. A handler's `info` is a copy of the
block's, with its call chain and suppressed entry (336 bytes), since every later raise of the task
reuses the block: in the handler's frame when the handler only reads its fields in place, on the
heap when it may keep it. What still allocates when a panic is
delivered: a payload's own `to_string`, or the derived form of a group
holding a collection, while the image is built. Under the certified
no-allocation profile a steady-state `panic` of such a payload is judged
by that code (R-14-NOALLOC-7); every other step of delivery, the sink walk
and the `panic_to` record included, allocates nothing.

<!-- R-15-SINK-6, normal -->
A sink may attach diagnostic data (for example, a crash-dump
file path) so that a later sink in the same walk can
reference it, by returning it in `SinkResult.annotations`. The
runtime adds those annotations to the record it passes to the next
sink (a key already present is replaced); earlier sinks have already
returned and never see later additions.

<!-- R-15-SINK-21, normal -->
**The merge is bounded and ordered.** The record's annotation map holds at
most 16 entries of at most 256 code points per key and value
(§17.26). The runtime merges a result's annotations in ascending key order of
the keys as returned: it truncates the key and the value to 256 code points,
then stores the entry, replacing the entry of an equal (truncated) key, so of
two keys that truncate alike the later one in that order wins; an entry whose
key is new while the map already holds 16 is dropped. Entries already in the
record are never evicted, so the earliest sinks' annotations survive and
the surviving set is the same on every run. The floor sink receives the
record last and may include the annotations in its output.

### 15.8.3 The sink stack

<!-- R-15-SINK-7, normal -->
The sink stack is **per-task** state. It is not a
process-wide singleton; concurrent tasks each have their own
stack. There is no mutex on the stack because no other task
can read or write it.

<!-- R-15-SINK-8, normal -->
At program start, the stack is empty. Every task
additionally has a **floor sink** below the stack. The
floor sink is a static, runtime-provided implementation
selected by the build profile (§15.8.6); it cannot be
unregistered, cannot itself panic, and does not allocate.

<!-- R-15-SINK-9, normal -->
`Panic.register(sink)` (§15.9) prepends `sink` to the current
task's stack and returns a `SinkHandle`. Most-recently-
registered sinks therefore run first.

<!-- R-15-SINK-10, normal -->
When a task calls `Task.start` or `Task.detach`, the
runtime **snapshot-copies** the parent's current sink stack
into the child task before the child's body executes.
After start returns, the parent and child stacks are
independent: subsequent register/release in either task is
local to that task.

### 15.8.4 Walk semantics

<!-- R-15-SINK-11, normal -->
When a panic reaches a task's panic boundary:

1. The runtime forms `PanicRecord(payload_type, payload_image, info,
   annotations = Map())`.
2. Sinks in the task's stack are invoked in order, most-recently-
   registered first. Each sink is called with the current record
   (and its configuration value, if registered with one) and returns
   a `SinkResult`. The runtime adds the result's `annotations` to
   the record passed on and, if its `exit_code` is not `NONE`,
   records that code (R-15-TERM-2).
3. If a sink returns `Stop` or `StopSuppressPropagation`, the walk
   ends. Otherwise it continues to the next sink.
4. If the walk reaches the bottom of the user stack, the floor sink
   runs unconditionally. The floor sink ignores its outcome — it is
   the last delivery, full stop.
5. After the walk, the runtime applies the termination policy
   (§15.8.7).

<!-- R-15-SINK-12, normal -->
The runtime sets a re-entrancy flag on entry to a sink. A
panic that escapes a sink does not start a fresh walk
inside that sink — see §15.8.5.

### 15.8.5 Sink panic and timeout

<!-- R-15-SINK-13, normal -->
A sink may panic. The runtime cannot statically forbid this
for arbitrary user sinks (the floor sink is `panics none`
by construction and therefore exempt).

<!-- R-15-SINK-14, normal -->
On sink panic:

- A panic that escapes a user sink is recorded in
  `PanicRecord.info.suppressed` as a `PanicSuppressed` (source, line and
  an empty `payload_image`) for the new panic.
- The panicking sink does not get to claim `Stop`, and produced no
  result: no annotations are added and no exit code is recorded. The
  walk continues with the next sink down.
- The re-entrancy flag prevents the new panic from starting its own
  walk inside the same sink.

<!-- R-15-SINK-15, normal -->
Each sink invocation runs under a time budget, measured on the
platform's real `Instant` (R-17-CLOCK-22) — never on the bound Clock
provider, so a `ClockMocked` build keeps real budgets. Default
5 seconds; overridable per sink at
registration time (`SinkOptions.budget`). Exceeding the budget is treated as if the
sink had panicked: the runtime synthesises a `SinkTimeout`,
records it in `suppressed`, and continues with the next
sink. The timed-out sink is **killed** through the task-kill
mechanism of §13.5: `TaskCancelled` is injected into it, its own
`with` releases run, and it produced no result (no annotations, no
exit code). The injected panic starts no walk (the re-entrancy flag,
R-15-SINK-12) and is not recorded beyond the `SinkTimeout`. The
payload's formatter (R-15-PANIC-6) runs under the same budget and the same
kill. The deadline is a timer that requests the kill of the task running the
step; the kill is delivered at a preemption point or a wait. A unit that
starts no task has no preemption point, so a step that never returns there
is not reached by it, and the watchdog of the kill ends the process with
`KillTimeout` when the grace period is over. What a timed-out step had
already done (an exit code it set, output it wrote) is not undone by its
kill. No sink
code runs ownerless — in a spawned task nothing of the sink outlives
the walk. A sink that has not ended when the grace period after that
kill is over ends the process like any task (R-13-KILL-5,
`KillTimeout`).

A step's budget bounds the step. A task that runs a step may already carry
a kill from before the walk (the scope it ran in was left by a panic, which
cancelled it): for the duration of the step that kill is set aside — its
request, its delivered mark and its grace period, whose watchdog stops — so
the step starts as a task no kill has touched, and the budget's kill is
requested, delivered and ended like any other. When the step ends the earlier
kill comes back and its grace period resumes with the time it had left. The
outcome of a slow sink is therefore the same whichever task carries the walk
and in whatever order the tasks started.

```brava
group SinkTimeout is Formattable
    sink_name: String
    budget:    Duration
end SinkTimeout
```

<!-- R-15-SINK-18, normal -->
**Stated timing dependence.** Whether a slow sink completes within
its budget can change the annotations later sinks see and the
program-root exit code, and a sink that outlives its kill ends the
process (R-13-KILL-5). These are the only timing-dependent outcomes of
panic delivery.

<!-- R-15-SINK-16, normal -->
`SinkTimeout` is a member of the §15.6 catalogue and is
therefore inferable in `try` blocks (though it can only be
observed by other sinks via `suppressed`, since `try` does
not see panics raised inside sink delivery).

### 15.8.6 Floor sink

<!-- R-15-FLOOR-1, normal -->
The floor sink is the runtime's last-resort delivery. Spec
invariants:

- Implemented in Brava under the C-export discipline of §16.8, applied
  to the floor sink's reachable call graph as to an `is exported`
  function's (R-16-CEXP-6): every function in it is `panics none` and
  uses only Hardware-typed gateway functions for actual I/O.
- **Allocation-free.** No `&` concatenation, no f-string, no query
  chain, no collection growth. Pre-allocated fixed-size buffers sized
  at compile time from the largest representable `PanicRecord`
  formatting.
- Always runs if the user stack walk did not stop the chain, and is
  the only delivery of a fatal panic, `ForeignFault` or `KillTimeout`
  (R-15-SINK-17).
- Concurrent invocations from different tasks are serialised by an
  internal runtime mutex on the floor sink only; output interleaving
  on a shared OS handle is the underlying platform's concern, not
  Brava's.

<!-- R-15-FLOOR-2, normal -->
The build profile selects the floor sink. Standard
implementations provided by the runtime:

| Sink | Behaviour |
|---|---|
| `console` | Writes a formatted record to the OS error handle if one is attached. On targets where no console is attached (Windows GUI subsystem, services, daemons), automatically falls back to `event_log` so the trace is never silently lost. |
| `event_log` | Windows Event Log on Windows. The local syslog service on POSIX. |
| `mail` | SMTP submission of the structured record to a configured recipient through the floor SMTP gateway. |
| `crash_dump` | Writes a structured `PanicRecord` (UTF-8 JSON) to a configured directory. |
| `composite(s1, s2, ...)` | Invokes each child sink in order; child failures are recorded as suppressed but do not stop the composite. |
| `silent` | No-op. For embedded or certified contexts that handle failure differently. |

The Mail floor uses a relay that accepts unauthenticated SMTP. Set
`server` to `localhost` or an IPv4 or IPv6 address literal without a
zone and set `port` to 1 through 65535. Sender and recipient are bare
ASCII dot-atom mailboxes with DNS domains. The relay is responsible
for onward delivery, including authentication or TLS where required.
The floor sends a MIME message with the base64-encoded UTF-8 JSON
record. One three-second deadline covers connection and SMTP
exchange. A connection error, rejection, or timeout before acceptance
records `MailFailed`. The floor makes one attempt.

<!-- R-15-FLOOR-3, normal -->
A custom floor sink is any top-level function of type
`function(PanicRecord) return SinkResult impure` (so `panics none`,
R-11-FNTYPE-1),
selected at build configuration time via the manifest's
`panic_sink` field (§14.3.1). The implementation must
satisfy the floor-sink invariants above; the compiler
verifies the `panics none` and allocation-free constraints
in the same pass that checks C-export functions (§16.8).

Resolution from `manifest.panic_sink` to the runtime
floor-sink symbol:

| `PanicSinkChoice` variant | Linked symbol | Source |
|---|---|---|
| `Console`            | `console_floor_deliver`    | runtime |
| `EventLog`          | `event_log_floor_deliver`  | runtime |
| `Mail(config)`       | `mail_floor_deliver`       | runtime, parameterised by `config` |
| `CrashDump(dir)`    | `crash_dump_floor_deliver` | runtime, parameterised by `dir` |
| `Composite(parts)`   | the manifest floor dispatch | compiler, in the order given by `parts` |
| `Silent`             | `silent_floor_deliver`     | runtime |
| `User(function_name)` | the named top-level sink function | user package graph |

For variants with parameters, the compiler emits a
runtime-side constant table from the manifest values; the
floor sink reads its configuration from this table. The compiler
can expand a composite into calls to its leaves, preserving their
order, including leaves that repeat.

<!-- R-15-FLOOR-4, robust -->
For `User(function_name)`, the link step resolves the
dotted package-qualified name to a top-level function of type
`function(PanicRecord) return SinkResult impure` in the user package
graph; mis-resolution (non-existent name, a name that is not such a
function) is a link-time diagnostic `E_PANIC_SINK_UNRESOLVED`. A
floor sink takes its configuration from the manifest's constant table
(above) or from package-level constants, never from a registration.

### 15.8.7 Termination

<!-- R-15-TERM-1, normal -->
Termination outcomes by boundary:

| Boundary | Outcome of stack walk | Result |
|---|---|---|
| Program root | Any | Process exits with the exit code of the last completed sink result that set one, else 134 (R-15-TERM-2). |
| Any task | `ForeignFault` (no walk; floor sink only) | Process exits with the manifest's foreign-fault code, default 139 (R-15-EXIT-3); every task terminates. |
| Any task | `KillTimeout` (no walk; floor sink only) | Process exits with the manifest's kill-timeout code, default 137 (R-15-EXIT-4); every task terminates. |
| Spawned task | `Continue` to floor, or `Stop` | Task terminates. Parent receives `PanicRecord` on the channel passed via `spawn(...) panic_to: ch` (§13.2.5), if any. |
| Spawned task | `StopSuppressPropagation` | Task terminates. Parent receives nothing on `panic_to`. |

<!-- R-15-TERM-2, normal -->
The program-root exit code is the `exit_code` of the last completed
sink result in the walk whose `exit_code` is not `NONE`; if there is
none, it is 134. A sink that panicked or timed out produced no result
and changes nothing. On spawned tasks `exit_code` is ignored (the
parent already has structured access to the panic via `panic_to`).
There is no `set_exit_code` or `exit_code` function.

## 15.9 Panic registration

<!-- R-15-REG-1, normal -->
The `Panic` package (§17.x) provides the user-facing API
for adding sinks above the floor. Registration is per-task:
a sink registered in the calling task is visible to that
task and to subsequent spawn-snapshots taken from it; it is
invisible to tasks already running and invisible to the
parent if the calling task itself is spawned.

### 15.9.1 register and SinkHandle

<!-- R-15-REG-2, normal -->
`register` takes a sink **function value** (§11.7), never an object:
a top-level function of the sink type (R-15-SINK-3), optionally with a
configuration value and with registration options:

```brava
function register(deliver: function(PanicRecord) return SinkResult impure panics any)
    return SinkHandle
    require none
    ensure  none
function register(deliver: function(PanicRecord) return SinkResult impure panics any,
                  options: SinkOptions) return SinkHandle
    require none
    ensure  none
function register(deliver: function(PanicRecord, C) return SinkResult impure panics any,
                  config: C) return SinkHandle
    require none
    ensure  none
function register(deliver: function(PanicRecord, C) return SinkResult impure panics any,
                  config: C, options: SinkOptions) return SinkHandle
    require none
    ensure  none

type SinkPriority is -1_000..1_000

group SinkOptions is
    priority: SinkPriority = 0                    # §15.9.3
    budget:   Duration      = DEFAULT_SINK_BUDGET  # §15.8.5, 5 s
end SinkOptions
```

<!-- R-15-SINK-19, robust, E_TYPE -->
**Configuration is explicit.** A registered sink carries no state
captured at registration. It obtains configuration only from
package-level constants, from the explicit configuration value passed
to `register` (a non-`Releasable` value of the type `C` its second
parameter names, stored with the registration and passed back at each
delivery), or by reading through a gateway when it is invoked. Only
top-level functions may be registered: a nested function is
downward-only (R-11-NEST-2), so registering one is `E_TYPE`. A stack
of function values is homogeneous and needs no run-time dispatch.

<!-- R-15-REG-3, robust, E_RELEASABLE_LEAK -->
`SinkHandle` satisfies `Releasable`. Construction outside a
`with` binding is a compile error (§15.4.1):

```brava
function main()
    require none
    ensure  none
is
    with panic_mail: Panic.SinkHandle = Panic.register(Panic.mail_sink,
            Panic.MailSinkConfig(server = "smtp.example.com", port = 587,
                                 sender = "app@example.com",
                                 recipient = "ops@example.com"))
        with panic_dump: Panic.SinkHandle = Panic.register(Panic.crash_dump_sink,
                CrashDumpConfig(dir = "/var/log"),
                SinkOptions(priority = -10))
            run_program()
        end with                         # panic_dump removed
    end with                             # panic_mail removed
end main
```

<!-- R-15-REG-4, normal -->
Releasing a `SinkHandle` removes its sink from the task's
stack. The order of release is enforced by `with` nesting
(§15.4.2).

### 15.9.2 Stack representation

<!-- R-15-REG-5, normal -->
The per-task stack is an immutable list of registrations — each a
sink function value with its configuration value, priority and
budget — held
in a runtime slot accessed only by the `Panic` package.
`register` constructs a new list with
the sink prepended (in priority order; see §15.9.3) and
writes the slot. `release` constructs a new list with the
entry removed and writes the slot. There is no shared buffer
between the two operations; readers during a walk see the
snapshot taken when the walk started.

### 15.9.3 Priority

<!-- R-15-REG-6, normal -->
The optional `SinkOptions.priority` orders sinks
within the stack. Lower values run earlier. Default priority
is 0. Within a priority class, ordering is most-recently-
registered first.

<!-- R-15-REG-7, normal -->
The floor sink is conceptually at +infinity and always
last. There is no priority by which a user sink can run
after the floor.

Suggested conventions: `crash_dump` at priority `-10`,
`mail` at `0`, `console`-like user sinks at `+10`. The
convention is rationale, not enforcement; programmes may
choose any integer.

### 15.9.4 release semantics

<!-- R-15-REG-8, normal -->
`SinkHandle.release` is best-effort:

- It must not allocate.
- It must not block on I/O.
- A panic raised by `release` is recorded as `SinkReleaseFailed` in
  `PanicRecord.info.suppressed` if a panic walk is in progress, or
  propagated normally otherwise.

```brava
group SinkReleaseFailed is Formattable
    sink_name: String
    reason:    String
end SinkReleaseFailed
```

### 15.9.5 Exit code

A sink sets the program-root exit code by returning it in
`SinkResult.exit_code` (R-15-TERM-2). There are no exit-code
accessor functions: an exit code set by a side effect depended on
whether the sink beat its timer, and is gone.

### 15.9.6 Library restriction

<!-- R-15-REG-11, robust, E_REGISTER_OUT_OF_REACH -->
`Panic.register` may be called only from `main` and from
functions transitively reachable from `main`'s body. It may
not be called from package-level constants, package
initialisation paths, or as a side-effect of `use`. The
compiler diagnoses violations.

<!-- R-15-REG-12, normal -->
A library that wants to provide a sink exports the sink
function (and, if it takes configuration, the configuration
group) and lets the application register it. This prevents two libraries from
silently fighting for the same delivery hook.

### 15.9.7 Purity

<!-- R-15-REG-13, normal -->
`register` and `release` are impure (they
mutate per-task runtime state). Functions that call them are
impure by the ordinary call-graph rule. Conventional
placement is `main` or a clearly-named impure function
(`install_panic_sinks`, etc.).

<!-- R-15-REG-14, normal -->
A sink function is impure when it does I/O: a sink that writes to a
console, log, or network is by definition crossing a
gateway, and the purity checker classifies any sink that
uses such facilities as impure. A purely-computing sink (for
example, one that only returns annotations) may be pure,
but this is unusual and offers no practical advantage.

### 15.9.8 Sinks are written in Brava

<!-- R-15-REG-15, normal -->
All sinks — the runtime-provided floor implementations and
any user-supplied sinks — are top-level Brava functions. They reach the
operating system only through gateways (the floor SMTP gateway for `mail`,
an EventLog gateway for `event_log`, File for
`crash_dump`, and so on). No sink contains `is external`
directly. The sink discipline is identical to any other
Brava function that happens to be impure.

<!-- R-15-REG-16, normal -->
The walk loop, the snapshot mechanism, the timeout timer,
the re-entrancy flag, and the suppressed-panic accumulation
are all Brava runtime code under the C-export discipline of
§16.8. No C shim is required for panic delivery beyond
what the imported gateways already need.
