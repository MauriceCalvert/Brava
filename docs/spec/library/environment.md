## 17.17 Environment

<!-- R-17-ENV-1, normal -->
Access to process environment variables. Built on a gateway. All
functions are impure.

```brava
gateway Environment is

    # Return the value of the environment variable, or NONE if not
    # set. Use for configuration, paths, credentials.
    function env(name: File.OsName) return @File.OsName
        require none
        ensure  none

    # Return the value of the environment variable, or the default
    # if not set. The default is only evaluated if the variable is
    # absent (short-circuit).
    function env_or(name: File.OsName, default: File.OsName) return File.OsName
        require none
        ensure  none

    # Return all environment variables as name-value pairs, in
    # platform order (OsName is not Comparable, so not a Map key).
    function env_all() return List(EnvEntry)
        require none
        ensure  none

    group EnvEntry is
        name:  File.OsName
        value: File.OsName
    end EnvEntry

end Environment
```

<!-- R-17-ENV-2, normal -->
- `env` is the safe form — returns `@String` for untrusted lookups.
<!-- R-17-ENV-3, normal -->
- `env_or` is the convenience form for variables with sensible defaults.
<!-- R-17-ENV-5, normal -->
- Names and values are `OsName`s (R-16-OSNAME-1). As for `File`
  (R-17-FILE-7), `env` and `env_or` have overloads taking the name
  (and default) as `String`, converted with `from_string`; a name the
  platform cannot hold is never set (`NONE`, or the default).
<!-- R-17-ENV-6, normal -->
- **Bounds** (R-00-INPUT-3). `env_all` returns at most
  `MAX_ENV_ENTRIES = 65,536` entries, the first ones in platform order;
  a block with more is cut there (it is the block of the operating
  system, which bounds the size of a name and of a value itself: Windows
  32,767 UTF-16 units per entry, Linux 131,072 bytes per entry and the
  stack share of `ARG_MAX` for the block). Duplicate names are listed as
  the system gives them; `env(name)` answers the first one (the POSIX
  `getenv` rule). A value is read when `env` is called: two calls may
  answer differently if the process environment changed between them,
  and a program that needs one value reads it once. A value that does not
  decode is `NONE` from the `String` forms (R-17-ENV-2).
<!-- R-17-ENV-4, normal -->
- Environment variables are read-only. brava does not provide functions to
  set or modify environment variables — that is a deployment concern,
  not a programme concern.
