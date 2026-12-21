## 17.13 Args

<!-- R-17-ARGS-1, normal -->
Command-line argument access. Built on a gateway.

```brava
gateway Args is
    function arg_count() return Integral
        require none
        ensure arg_count'result >= 0 and arg_count'result <= 9_223_372_036_854_775_807
    function arg(position: Integral) return File.OsName
        require position >= 1 and position <= arg_count()
        ensure  none
    function args() return List(File.OsName)
        require none
        ensure  none
    function program_name() return File.OsName
        require none
        ensure  none
end Args
```

<!-- R-17-ARGS-2, normal -->
`arg(1)` is the first argument after the programme name; positions
are 1-based (R-00-INDEX-1), and `arg(0)` is out of range.

<!-- R-17-ARGS-3, robust, E_UNPROVEN -->
`arg` requires its index in `1..arg_count()`: an index out of range
would be an `IndexOutOfRange` (§15.6), a logic panic, like List / Map /
String out-of-range access, so an unproven index is rejected with
`E_UNPROVEN`. Check `arg_count` before indexing.

<!-- R-17-ARGS-4, normal -->
`args()` returns all arguments as a sequence (not including
the programme name).

<!-- R-17-ARGS-5, normal -->
Arguments are `OsName`s (R-16-OSNAME-1): an argument need not be text.
`to_string(arg(position))` gives the `@String`, `NONE` when the
argument does not decode.

<!-- R-17-ARGS-6, normal -->
**Bounds** (R-00-INPUT-3). The arguments are the process's own, whose
number and size the operating system bounds (Windows 32,767 UTF-16 units
for the command line; Linux `ARG_MAX`, 131,072 bytes per argument), and
the library takes time and space linear in that total. `arg_count()` is
`count(args())` and `arg(position)` is `args()` at `position`, for every
`position` in `1..arg_count()`; an argument may be empty and need not
be text (R-17-ARGS-5). The library imposes no count of its own, so the
two answers cannot disagree.
