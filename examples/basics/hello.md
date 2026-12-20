# hello.brava

The smallest complete program. It shows the shape every Brava program has:

- `use Io` imports the console package; nothing is in scope without a `use`.
- `main` is the entry point. It takes no parameters and returns nothing.
- `Io.print_line` writes one line to standard output. The call is qualified
  with its package name.
- The block closes with `end main`: every block ends with `end` and its name.

Build it like any program in this directory (see "Building" in the
top-level [README](../../README.md)) and run the executable with no
arguments.

## Expected output

```
Hello, Brava!
```
