# stdlib_dos_run_shell_options.brava

`Dos.run_shell(command, options)`: a shell command with a timeout and a working directory; stdout and stderr are captured apart (R-17-DOS-7).
The commands are the Windows command interpreter's, so the output is the
same on every Windows host.


## Expected output

```
=== Dos.run_shell(command, options) ===

exit: 0
out : via shell with options
err : to stderr
```
