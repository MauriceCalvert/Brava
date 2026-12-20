# stdlib_env.brava

The `Environment` package: `env_or` reads a variable or returns the default.


## Expected output

The values are the host's, so they differ from machine to machine (CI skips
the comparison). On a Windows host where `HOME`, `USER`, `LANG` and `SHELL`
are not set:

```
=== Environment ===
Selected variables (env_or returns the default when unset):
  HOME = (unset)
  USERPROFILE = C:\Users\<user>
  USER = (unset)
  USERNAME = <user>
  LANG = (unset)
  SHELL = (unset)
  BRAVA_NO_SUCH_VAR = (unset — fallback returned)
```
