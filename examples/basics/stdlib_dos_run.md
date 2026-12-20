# stdlib_dos_run.brava

`Dos.run(args)` starts a program without a shell and captures its output (R-17-DOS-2, R-17-DOS-4): a process that ran is `Ok` whatever its exit code, one that cannot start is `Err`.
The commands are the Windows command interpreter's, so the output is the
same on every Windows host.


## Expected output

```
=== Dos.run(args) ===

-- success path: an executable that exists --
exit_code: 0
stdout   : hello from run

-- a non-zero exit code is still Ok --
exit_code: 3, failed: TRUE

-- error path: an executable that does not exist --
error: executable not found (system error 2)
kind : NotFound (expected)
```
