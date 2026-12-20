# stdlib_io.brava

The `Io` package: standard output and standard error.

- `Io.print` writes text and leaves the cursor on the line;
  `Io.print_line` ends the line. The program builds one line from four
  `print` calls and one `print_line`.
- A format string (`f"... {name} ..."`) interpolates values.
- `Io.print_error` and `Io.print_error_line` write to standard error.

Both streams are unbuffered, so the output interleaves in program order on
a console. To see that the streams are separate, redirect each one:

```
stdlib_io > out.txt 2> err.txt
```

## Expected output

Standard output:

```
=== Io ===

This is one line, written with four print() calls and one print_line().
Hello from Brava! The answer is 42.

Stdout above. Two lines on stderr below:
```

Standard error:

```
[stderr] something has gone slightly awry
[stderr] (this would be a warning in real code)
```
