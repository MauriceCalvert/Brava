## 17.11 File

<!-- R-17-FILE-1, normal -->
File system operations. Built on a gateway. Paths and directory
entries are `OsName`s (§17.11.1, R-16-OSNAME-1): a path is a name as
the operating system holds it, which need not be text. File contents
are `String` or bytes. Operations that input can make fail
return `Result`.

```brava
package File is
public

    # Byte counts and file sizes (R-02-COUNT-17).
    MAX_FILE_BYTES = (2 ** 63 - 1) * Octet
    type ByteCount is 0..MAX_FILE_BYTES unit Octet     # use Information

    # Error type for file operations. `path` is the failing path
    # rendered with `display_replacing` (an OsName is not Formattable).
    group FileError is Equatable, Formattable
        path: String
        reason: String
    end FileError

    # Reading
    function read_text(path: OsName)
        return Result(String, FileError)
        require none
        ensure  none
    function read_bytes(path: OsName)
        return Result(List(Byte), FileError)
        require none
        ensure  none
    function read_lines(path: OsName)
        return Result(List(String), FileError)
        require none
        ensure  none

    # Writing
    function write_text(path: OsName, content: String)
        return Result(ByteCount, FileError)
        require none
        ensure  none
    function write_bytes(path: OsName, data: List(Byte))
        return Result(ByteCount, FileError)
        require none
        ensure  none
    function append_text(path: OsName, content: String)
        return Result(ByteCount, FileError)
        require none
        ensure  none

    # Queries
    function exists(path: OsName) return Boolean
        require none
        ensure  none
    function is_file(path: OsName) return Boolean
        require none
        ensure  none
    function is_directory(path: OsName) return Boolean
        require none
        ensure  none
    function file_size(path: OsName) return Result(ByteCount, FileError)
        require none
        ensure  none

    # Directory
    function list_directory(path: OsName)
        return Result(List(OsName), FileError)
        require none
        ensure  none
    function create_directory(path: OsName)
        return Result(Boolean, FileError)
        require none
        ensure  none

    # Management
    function delete_file(path: OsName)
        return Result(Boolean, FileError)
        require none
        ensure  none
    function rename(old_path: OsName, new_path: OsName)
        return Result(Boolean, FileError)
        require none
        ensure  none
    function copy(source: OsName, destination: OsName)
        return Result(Boolean, FileError)
        require none
        ensure  none
    function delete_tree(path: OsName)
        return Result(Boolean, FileError)
        require none
        ensure  none

    function delete_directory(path: OsName)
        return Result(Boolean, FileError)
        require none
        ensure  none

    # Path operations (pure — no I/O)
    function join_path(parts: List(OsName)) return OsName
        require none
        ensure  none
    function file_name(path: OsName) return OsName
        require none
        ensure  none
    function directory_name(path: OsName) return OsName
        require none
        ensure  none
    function extension(path: OsName) return OsName
        require none
        ensure  none
    PATH_SEPARATOR: OsName

end File
```

<!-- R-17-FILE-2, normal -->
- Write functions return the number of bytes written on success.
<!-- R-17-FILE-3, normal -->
- `create_directory` creates parent directories as needed (R-17-FILE-11).
<!-- R-17-FILE-4, normal -->
- `list_directory` returns file and directory names (not full paths),
  without `.` and `..`, sorted by code unit (R-17-FILE-9).
<!-- R-17-FILE-5, normal -->
- Path operations are pure manipulations of `OsName` values.
<!-- R-17-FILE-7, normal -->
- **Text paths.** Every function above that takes a path also has an
  overload taking each path as a `String`, which converts it with
  `from_string` (§17.11.1). Where the platform cannot hold the string,
  a `Result`-returning function returns `Err` with reason
  `"name not representable"`, and `exists`, `is_file` and
  `is_directory` return `FALSE`. A literal path is therefore written
  directly: `read_text("config.txt")`.

<!-- R-17-FILE-8, normal -->
- **Writing.** `write_text`, `write_bytes` and `append_text` write in
  place: a missing file is created, an existing one is emptied first
  (`append_text`: extended), and the operation is not atomic. A created
  file gets the platform's default permissions (`0666` less the umask on
  Linux, the directory's inheritance on Windows). The result is the number
  of bytes written: the `String`'s UTF-8 length, or the length of the
  `List(Byte)`. A path that is a directory is `Err` with reason
  `"is a directory"`, and a missing parent directory is `Err` with reason
  `"not found"`; neither creates anything.
<!-- R-17-FILE-9, normal -->
- **Listing.** `list_directory` returns the entries of one directory (no
  recursion), each as a name without the directory, in ascending order of
  their code units (the `OsName` form) or of their text (the `String`
  form), so the same directory lists alike on every platform. A path that
  is missing is `Err` with reason `"not found"`, a path that is not a
  directory `"not a directory"`. The `String` form shows each name with
  `display_replacing`, so a name that is not text is lossy there; the
  `OsName` form keeps it.
<!-- R-17-FILE-10, normal -->
- **Queries, delete, links.** `exists`, `is_file`, `is_directory` and
  `file_size` follow symbolic links: a link to a file is a file, a dangling
  link does not exist. A device or socket exists and is neither a file nor
  a directory. `file_size` of a directory is `Err` (`"is a directory"`),
  of a missing path `Err` (`"not found"`). `delete_file` removes a file or
  a symbolic link itself and returns `Ok(TRUE)`; a directory is `Err`
  (`"is a directory"`), a missing path `Err` (`"not found"`).
<!-- R-17-FILE-11, normal -->
- **create_directory.** Creates the directory and every missing parent and
  returns `Ok(TRUE)`; when the directory was already there it returns
  `Ok(FALSE)`; a path that exists and is not a directory is `Err`
  (`"already exists"`), as is a parent that is not a directory
  (`"not a directory"`). Trailing separators are ignored.
<!-- R-17-FILE-12, normal -->
- **Bytes are bytes.** No function changes line endings or normalises
  text. `read_bytes` and `write_bytes` move the bytes unchanged;
  `read_text` decodes them as UTF-8, each invalid sequence becoming one
  U+FFFD; `write_text` encodes UTF-8 without a byte-order mark;
  `read_lines` splits the text at LF and drops one CR before each LF, a
  final line needs no LF, and a text that ends in LF has no empty line
  after it.
<!-- R-17-FILE-13, normal -->
- **rename.** A file replaces an existing file. A directory can move to a
  free name. Linux also atomically replaces an existing empty destination
  directory, and returns `Err` (`"directory not empty"`) for a nonempty
  destination directory. Windows supports the same replacement in
  separate filesystem operations. The old empty directory is moved to a
  free sibling name, with up to sixteen names tried, and removed only
  after the source is installed. A failed installation triggers restoration, without replacing an entry
  that now occupies the destination. When restoration fails, `Err`
  (`"rename rollback failed"`) names the saved directory in
  `FileError.path`. If installation succeeds and cleanup fails, `Err`
  (`"rename cleanup failed"`) likewise names the saved directory and the
  source stays installed. Windows rejects reparse points for directory
  replacement. A directory over a file is `Err` (`"already exists"`); a
  file over a directory is `Err` (`"is a directory"`); a missing source
  is `Err` (`"not found"`); a move to another volume is `Err`
  (`"cross-device"`). No cross-volume copy and deletion occurs.
<!-- R-17-FILE-14, normal -->
- **copy.** Copies one file's bytes and replaces an existing destination
  file. The source is read through symbolic links. The destination
  receives the source's Linux read, write and execute mode bits, or the
  attributes and security resource properties copied by Windows. A
  directory as source or destination is `Err` (`"is a directory"`), a
  missing source is `Err` (`"not found"`), and a copy onto the same file
  is `Err` without changing its contents. Copying a directory tree is
  not provided.
<!-- R-17-FILE-15, normal -->
- **Failure reasons.** `FileError.reason` is one of these texts, the same
  on every platform: `"not found"`, `"access denied"`, `"already exists"`,
  `"not a directory"`, `"is a directory"`, `"directory not empty"`,
  `"cross-device"`, `"invalid name"`, `"no space"`, `"name not
  representable"`, `"in use"` (Windows sharing or lock violation),
  `"rename rollback failed"`, `"rename cleanup failed"`, `"tree changed"`,
  `"tree rollback failed"`, `"protected"`, `"too large"`, and, for any
  other failure, `"io error"`. `FileError.path`
  is the failing path as `display_replacing` shows it.

<!-- R-17-FILE-16, normal -->
- **Canonical conversion.** `from_string` and `to_string` are inverse on
  every name that is text: `to_string(from_string(s))` is `s`, and two
  different Strings never give equal names. A name that is not text has no
  String: `to_string` of it is `NONE`, and `display_replacing` is the only
  (lossy) way to show it. No operation substitutes one name for another:
  every name `list_directory` returns, text or not, opens the entry it
  came from. On Linux the name is the entry's bytes: a byte that is not
  part of a valid UTF-8 sequence is held as the lone surrogate U+DC00 plus
  the byte (U+DC80..U+DCFF), which no String contains, and is passed back
  to the system as that byte.

<!-- R-17-FILE-17, normal -->
- **Bounded reads** (R-00-INPUT-3). `read_bytes`, `read_text` and
  `read_lines` take a file of at most `MAX_READ_BYTES = 16,777,216` bytes;
  a larger file is `Err` with the reason `too large`, decided from the
  size the file system reports before the file is read, and again on the
  bytes that were read (a file that grows during the read). A larger file
  is read in chunks through `File.open_reader`. A line is therefore at most
  `MAX_READ_BYTES` bytes. The read itself stops at `MAX_READ_BYTES` plus
  one chunk (the runtime read loop of both platforms), so a file that
  grows while it is read, or that reports a smaller size than it has,
  allocates at most that and is `Err` `too large`. `MAX_READ_BYTES`,
  `MAX_PATH_TEXT_BYTES` and `MAX_FILE_BYTES` are named quantities in
  `Information.Octet` (`16_777_216 * Octet`), and `ByteCount` a quantity
  type in the same unit: `file_size(path)` is a size, not a bare number.

<!-- R-17-FILE-18, normal -->
- **Bounded paths and listings** (R-00-INPUT-3). A path text of more than
  `MAX_PATH_TEXT_BYTES = 4096` bytes (UTF-8) is not representable:
  `from_string` answers `NONE` and the `String` forms of the operations
  answer `Err` with the reason `name not representable`. A directory
  listing holds at most `MAX_DIRECTORY_ENTRIES = 1,000,000` names: the
  runtime stops one name past that, and `list_directory` answers `Err`
  `too large` (a directory that grows during the listing is bounded the
  same way). A path made by `join` or taken from the system as an
  `OsName` is passed to the system, which answers its own limit as `Err`.

<!-- R-17-FILE-19, normal -->
- **delete_directory.** Removes one empty directory and returns
  `Ok(TRUE)`. A missing path is `Err` (`"not found"`), a path that is not a
  directory or is a symbolic link or junction is `Err` (`"not a directory"`);
  a directory that holds entries is
  `Err` (`"directory not empty"`); nothing is removed in those cases.

<!-- R-17-FILE-20, normal -->
- **delete_tree.** Removes a directory tree and returns `Ok(TRUE)`.
  The caller supplies an `OsName` or text path. A missing path is
  `Err` (`"not found"`); a regular file is `Err` (`"not a directory"`).
  The operation refuses filesystem roots and their immediate children,
  the working directory and home directory and their ancestors, and
  paths containing `.` or `..` components. On Windows the path must resolve
  from a drive letter. A link, junction, mount crossing within the tree,
  hidden or system entry (a leading dot on Linux), or special file is
  `Err` (`"protected"`). Links in path prefixes are rejected.
  A preflight opens and checks each entry before removal starts. A
  caller can remove at most 256 entries including the root, through at
  most 64 directory levels. The supplied native path is limited to 4096
  code units. Exceeding those limits is `Err` (`"too large"`).
  Failures within the tree identify the entry in `FileError.path`; a
  rejected path prefix is reported using the requested path.
  Windows deletes the handles checked in preflight. Linux moves each
  entry into a private sibling staging directory, verifies that it is
  the opened identity, and unlinks it from there. If an entry changes,
  the operation attempts to restore its name without overwriting an
  occupant and may return `"tree changed"`. A failure after removal
  starts can leave a partly removed tree. If restoration or staging
  cleanup fails, `"tree rollback failed"` names the retained staging
  directory. Concurrent processes with the same credentials must leave
  the private staging directory alone.

### 17.11.1 Operating-system names

<!-- R-17-FILE-6, normal -->
`OsName` is a name as the operating system holds it, which need not
be text (R-16-OSNAME-1). It is `Equatable` and nothing else: it is not
`Formattable`, so it cannot be interpolated; a program shows it with
the lossy, named `display_replacing`.

```brava
class OsName is Equatable
public
    function to_string(n: OsName) return @String       # NONE if n does not decode
        require none
        ensure  none
    function from_string(s: String) return @OsName     # NONE if the platform cannot hold s
        require none
        ensure  none
    function display_replacing(n: OsName) return String   # undecodable parts as Replacement
        require none
        ensure  none
end OsName
```

File paths and directory entries (§17.11), command-line arguments
(§17.13) and environment-variable names and values (§17.17) are
`OsName`s. `Args` and `Environment` name the type `File.OsName`; its
home stays `File` until the library places it elsewhere.
