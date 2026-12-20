## 17.18 TimeZone

Time zone lookup and conversion use the `Clock` surface in §17.14.
`Timestamp` retains its absolute meaning on the TAI timeline. Zone
conversions operate on explicit civil `Date` and `Time` pairs.

<!-- R-17-TZ-1, structural -->
A `Zone` holds its name, database version where available, and an
immutable snapshot of transition rules. Rules give the UTC transition
second on the leap-free Gregorian timeline since 1970-01-01, a signed
whole-second UTC offset and the DST flag. Rules are ordered by UTC time.
An absent snapshot has offset zero and no DST, as in `utc()`.

`zone(name)` takes an IANA name and returns `Err` when the provider cannot
load it. `local_zone()` snapshots the host configuration and falls back
to UTC when the configuration is unavailable. Windows uses the system
ICU database. Linux uses TZif files from `TZDIR` or
`/usr/share/zoneinfo` and uses `TZ` or `/etc/localtime` to select the local
zone. With `/etc/localtime` the name is `"local"`. The test provider
uses a fixed UTC offset for every mock name.

<!-- R-17-TZ-2, normal -->
`offset` reports the UTC offset in minutes and `is_dst` reports whether
DST is active, using the local-noon convention of §17.14.7.

<!-- R-17-TZ-3, normal -->
`convert` converts from the source zone to UTC, then from UTC to the
target zone. `to_utc` and `from_utc` are the corresponding single steps.

<!-- R-17-TZ-4, normal -->
`offset`, `is_dst` and all conversions are pure. Only `local_zone()` and
`zone(name)` consult the platform. An existing `Zone` continues to use
its captured rules after a platform database update.

<!-- R-17-TZIF-1, normal -->
Hostile input (R-00-INPUT-3). `ClockTzif.decode_zone` and `decode_posix`
take their bytes from the file system, so no count in them is trusted:
the data is at most `MAX_TZIF_BYTES = 1,048,576` bytes, each header's
transition count at most `MAX_TZIF_TRANSITIONS = 4096` and its
abbreviation characters at most `MAX_TZIF_CHARS = 1024`, and a POSIX
footer at most `MAX_POSIX_SPEC = 256` characters. A limit is checked
before any size is computed from a count; a violation, a truncation, a
non-increasing transition and an index outside its table are each an `Err`
with a fixed reason. Decoding runs in time linear in the data.
