## 17.19 Uuid

Universally unique 128-bit identifiers (RFC 4122). Used for database
keys, message correlation, distributed system identifiers, and any
context where unique identity must be generated without coordination.

```brava
package Uuid is
public

    # A 128-bit universally unique identifier. Immutable value type.
    # Satisfies Equatable, Comparable (lexicographic), and Formattable.
    # The string representation is the standard 8-4-4-4-12 hex format:
    -"550e8400-e29b-41d4-a716-446655440000"
    class Uuid is Equatable, Comparable, Formattable
    public

        # Generate a new random UUID (version 4).
        # Impure: reads system entropy.
        function uuid() return Uuid
            require none
            ensure  none

        # Parse a UUID from its string representation: 36 characters,
        # the 8-4-4-4-12 hex digits of either case with dashes between
        # the groups. Returns Err otherwise.
        function parse(s: String) return Result(Uuid, String)
            require none
            ensure  none

        # Return the standard string representation (lower case).
        function to_string(u: Uuid) return String
            require none
            ensure  none

        # Format by a pattern (R-17-UUID-4).
        function format(u: Uuid, pattern: String) return String
            require none
            ensure  none

        # The UUID of 16 bytes, and its 16 bytes.
        function from_bytes(bytes: List(Byte)) return Uuid
            require count(bytes) == 16
            ensure  none
        function to_bytes(u: Uuid) return List(Byte)
            require none
            ensure  none

    end Uuid

    # The nil UUID (all zeros). Pure constant.
    # Used as a sentinel or placeholder.
    NIL: Uuid

end Uuid
```

<!-- R-17-UUID-1, normal -->
- `uuid()` generates a version 4 (random) UUID. Impure.
<!-- R-17-UUID-2, normal -->
- `parse` is the safe constructor for UUIDs received from external
  sources (databases, APIs, files).
<!-- R-17-UUID-4, normal -->
- `format(u, pattern)` writes the UUID's 32 hex digits, in order, at the
  placeholders of `pattern`: each `x` is the next digit in lower case,
  each `X` the next in upper case, any other character stands for
  itself. A placeholder after the 32nd digit stands for itself; digits
  without a placeholder are dropped. The empty pattern gives
  `to_string(u)`, which is the pattern `xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`.
<!-- R-17-UUID-5, normal -->
- Hostile input (R-00-INPUT-3, R-00-INPUT-5, R-00-INPUT-7). `parse`
  accepts exactly the 36-character form `8-4-4-4-12`, checks the length
  before it reads a character, so its time does not depend on the length
  of the text, and accepts only the ASCII hexadecimal digits `0-9`, `a-f`
  and `A-F` (a look-alike digit of another script, whitespace and a
  trailing line feed are `Err`). The text of either letter case denotes
  the one UUID with the same 16 bytes. An error reason names a length or
  one position, never a part of the text.
<!-- R-17-UUID-3, structural -->
- UUIDs are comparable for use as Map keys and in sorted
  structures. The ordering is lexicographic on the byte representation.
