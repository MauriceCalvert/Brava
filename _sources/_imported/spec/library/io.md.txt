## 17.10 Io

<!-- R-17-IO-1, normal -->
Console input and output. Built on a gateway.

```brava
package Io is
public

    # Output
    function print(s: String)
        require none
        ensure  none
    function print_line(s: String)
        require none
        ensure  none
    function print_error(s: String)
        require none
        ensure  none
    function print_error_line(s: String)
        require none
        ensure  none

    # Input
    type ReadSize is 1..1_048_576
    function read_bytes(limit: ReadSize) return @List(Byte)
        require none
        ensure  none
    function read_line() return String
        require none
        ensure  none
    function read_char() return @CodePoint
        require none
        ensure  none

    # Testing
    function has_input() return Boolean
        require none
        ensure  none

end Io
```

<!-- R-17-IO-2, normal -->
`print` writes to standard output without a trailing
newline. `print_line` writes to standard output with a
trailing newline. `print_error` and `print_error_line`
write to standard error.

<!-- R-17-IO-3, normal -->
`read_line` blocks until a line is available. Returns the
line without the trailing newline (a line of at most
`MAX_LINE_BYTES`, R-17-IO-6). At end-of-input, returns
an empty string.

<!-- R-17-IO-6, normal -->
**Bounded lines** (R-00-INPUT-3). `Io.MAX_LINE_BYTES = 1,048,576`. A line
longer than that is returned in pieces: each `read_line` returns at most
`MAX_LINE_BYTES` bytes of it and the next `read_line` continues where the
piece ended, so a loop that reads until the empty string at end of input
sees every byte, and the memory of one call is bounded whatever standard
input sends. A line of exactly `MAX_LINE_BYTES` bytes is a piece followed
by one empty read (its newline). A multi-byte character cut by a piece
boundary decodes as U+FFFD in each piece (R-17-IO-4: input that is not
UTF-8 is an ordinary result). Invalid UTF-8 in any line is lossy the same
way, one U+FFFD per maximal subpart; `read_line` has no error channel.

<!-- R-17-IO-4, boundary -->
`read_char` blocks until a code point is available and returns it. At
end of input it returns `NONE`: running out of input is an ordinary
result, not a panic (input-dependent failures return
values). Standard input is decoded as UTF-8; input that is not UTF-8 is
also an ordinary result: each maximal subpart of an ill-formed sequence
reads as one U+FFFD (the Unicode substitution of maximal subparts). A
lead byte no sequence starts with is one subpart; a byte that does not
continue a started sequence ends it and is the first byte of the next
read; end of input inside a sequence ends it. `read_char`, `read_line`,
`read_bytes` and `has_input` share one stream. A byte `read_char` looked
at to find where a sequence ends is still input for each of them.

<!-- R-17-IO-7, normal -->
`read_bytes(limit)` returns a nonempty list of up to `limit` raw octets from
standard input, in order, without UTF-8 decoding or newline handling.
It blocks until it can return input, and returns `NONE` when input is
exhausted or unavailable. It reads at most the requested limit from the
underlying stream in one native transfer and can return fewer bytes
than requested. It returns a pushed-back byte immediately as a one-byte
list. A caller that needs exactly a specified count can repeat the call
with a limit no greater than its remaining count.

<!-- R-17-IO-5, normal -->
`has_input` returns TRUE if input is available without
blocking.
