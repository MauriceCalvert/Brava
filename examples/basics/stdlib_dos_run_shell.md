# stdlib_dos_run_shell.brava

`Dos.run_shell(command)` runs a command line through the platform shell
(`cmd /c` on Windows), so shell features such as `&`, which chains two
commands, work (R-17-DOS-3). Compare
[`stdlib_dos_run.brava`](stdlib_dos_run.md), which starts a program
directly with no shell in between.

The program shows:

- the `Result(RunResult, RunError)` that `run_shell` returns, handled with
  an exhaustive `case` on `Ok` and `Err`;
- the exit code and captured standard output in `RunResult`;
- a small `trim` written in Brava. Core does not decide which code points
  count as blank (R-03-OPS_GLYPH-1), so the program says which ones it
  means;
- `split` with a separator the prover can see is non-empty.

The commands belong to the Windows command interpreter, so the output is
the same on every Windows host. Run the executable with no arguments.

## Expected output

```
=== Dos.run_shell(command) ===

exit: 0
out : hello world
out : second line
```
