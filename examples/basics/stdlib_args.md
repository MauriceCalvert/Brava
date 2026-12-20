# stdlib_args.brava

The `Args` package: the program's name and its command-line arguments.

- `program_name()` is the path the program was started with.
- `arg_count()` is the number of arguments, not counting the program name.
- `args()` yields the arguments in order.

Arguments come from outside the program and need not be valid text, so
each one is printed through `File.display_replacing`, which shows any
undecodable bytes as replacement characters instead of failing.

Run the executable with a few words after its name to see them echoed
back, for example `stdlib_args alpha beta gamma`.

## Expected output

Run with no arguments. The first line shows the path of the executable, so
it differs from machine to machine and CI does not compare it:

```
programme: <path of stdlib_args.exe>
arg count: 0
```

With `alpha beta gamma` the program prints `arg count: 3` and then each
argument on its own indented line.
