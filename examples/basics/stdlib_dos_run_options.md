# stdlib_dos_run_options.brava

`Dos.run(args, options)` with a timeout, data on stdin, a working directory and a replaced environment (R-17-DOS-5), and a timeout that expires (R-17-DOS-6).
The commands are the Windows command interpreter's, so the output is the
same on every Windows host.


## Expected output

```
=== Dos.run(args, options) ===

-- timeout 5 s, defaults otherwise --
exit: 0
out : within the timeout

-- stdin_data + working_dir + Replace env --
exit: 0
out : bonjour C line from stdin

-- timeout 0.2 s on a 3 s wait --
kind : TimedOut (expected)
```
