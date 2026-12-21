## 17.41 Shell

<!-- R-17-SHELL-1, normal -->
`Shell` runs a script through the target's system shell. A script is
text in that shell's language, which differs between targets: POSIX
`sh` on Linux, `cmd.exe` on Windows. A program that uses `Shell` is
therefore portable only as far as its scripts are; `Process` (§17.33)
is the portable way to run a program. `Shell` is an API package over
`Process`; the one platform fact it needs, the location of the system
shell, is the `is separate` slot of its consumer `ShellHost`.

```brava
package Shell is
    use Process
public

    function command(script: String) return Result(Process.Command, Process.ProcessError)
        require none
        ensure  none

end Shell
```

<!-- R-17-SHELL-2, normal -->
`command(script)` returns a `Process.Command` that runs `script`
through the system shell, with the `Command` defaults for every other
field; the caller adjusts the wiring, environment and containment as
for any command and runs it with `Process.run` or `Child.start`. The
shell is the system's own, located from the operating system's
installation and never through `PATH` or the working directory. A
`script` holding U+0000 is `InvalidName`.

*Realisation.* Linux: program `/bin/sh`, arguments `-c` and `script`.
Windows: program `cmd.exe` in the system directory
(`GetSystemDirectoryW`), arguments `/d`, `/s`, `/c` and `script`, which
`ProcessHostWindows` delivers as `cmd.exe` reads them (R-17-PROC-4).
`/d` skips the AutoRun commands, so the script runs as written.

<!-- R-17-SHELL-3, normal -->
A batch file (`.bat`, `.cmd`) runs on Windows as a script:
`command("call " & path & " " & arguments)`, where the caller quotes
the path and arguments by `cmd.exe`'s rules. `Process` refuses batch
files as programs (R-17-PROC-4) because their arguments cannot be
delivered exactly; through `Shell`, the caller writes the `cmd.exe`
syntax and owns its quoting.
