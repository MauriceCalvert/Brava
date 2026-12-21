## 17.36 Locale

The `Locale` package describes the conventions used for presentation.
`Locale` is an Equatable group with a decimal separator, a digit-group
separator, a date separator and order, and a currency label and position.
The supplied profiles are `ISO`, `UK`, `US`, `FRANCE`, `GERMANY`,
`SWITZERLAND_FR`, `SWITZERLAND_DE`, and `JAPAN`. A program can
construct its own profile. The date orders are `YEAR_FIRST`,
`MONTH_FIRST`, and `DAY_FIRST`.

<!-- R-17-LOCALE-1, normal -->
`activate(value: Locale) return LocaleScope` installs a locale for the
calling task within a `with` scope. `Locale.current()` returns the
current profile, initially `ISO`. Releasing the scope restores the
previous selection. Child tasks inherit the selected profile according
to §13.2.5. `system_locale()` selects a profile from the first nonempty
value of `LC_ALL`, `LC_NUMERIC`, and `LANG`. Without an environment
override it reads the Windows user locale on Windows. On Linux the
default is `ISO`. Unsupported locale names select `ISO`.

<!-- R-17-LOCALE-2, normal -->
`local_integer(value, locale)`, `local_fixed(value, places, mode,
locale)` and `local_currency(value, places, mode, locale)` write digits
in groups of three, with the specified separators. `local_fixed` and
`local_currency` use `Format.fixed` with the given precision and rounding
mode. `local_currency` places the profile's currency label before or
after the amount as specified. `local_date(date, locale)` writes the
year, month and day in the selected order, with four year digits and two
digits each for month and day. `local_time(time, locale)` writes
24-hour time as two-digit hours, minutes and seconds, separated by
colons. Nonzero microseconds are written as six fractional digits after
the locale's decimal separator. Each formatter takes its locale
explicitly and is pure.
