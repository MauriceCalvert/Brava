## 17.49 Display

<!-- R-17-DISPLAY-1, normal -->
`Display` shows images and returns user input. A window is two channel
ends: the program sends a frame's parts on a
`Sender(FramePart)` (R-17-DISPLAY-13; `send_frame` writes them) and
receives `DisplayEvent` values on a `Receiver(DisplayEvent)`. Frames are
ordinary values computed by pure code; only `Display` and its hosts are
impure. Every rule of this section holds on every host; notes headed
*Realisation* are informative.

`Display`'s `is separate` slots are filled by a provider (§12.14); the
manifest binds one:

| Provider | Shows frames in | Input |
|---|---|---|
| `DisplayHostTerminal` | the console, through kitty graphics, sixel or half-block text | none |
| `DisplayHostScripted` | nowhere: records frames as PNG files | from a script |
| `DisplayHostBrowser` | a browser tab, through HTTP and a WebSocket on 127.0.0.1 | keyboard, text, pointer, wheel |
| `DisplayHostX11` | an X11 window, through the X protocol over a socket | keyboard, text (Latin-1 and Unicode keysyms), pointer, wheel |
| `DisplayHostWindows` | a Win32 window drawn by the worker process `brava-display-windows` | keyboard, text, pointer, wheel, focus |

`DisplayHostX11` reaches Unix-domain sockets through the slots of
`DisplayX11Unix`, which a manifest binds to `DisplayX11UnixLinux` on
Linux and to `DisplayX11UnixNone` elsewhere (§17.49.9).

### 17.49.1 Surface

```brava
package Display is
    use Channel
    use Collections
    use Drawing
    use Image
    use Kernel
    use Memory
    use Si
public

    # ---- Opening a window ----------------------------------------------

    type VectorPolicy is (RasterizeVector, NativeVector)
    type EventCapacity is 16..65_536

    # ---- Host settings (R-17-DISPLAY-11) -------------------------------

    type TerminalGraphics is (KittyGraphics, SixelGraphics, HalfblockGraphics)
    type DisplayPort      is 1_024..65_535
    type WaitSeconds      is 1..3_600 unit Second

    # A terminal's character cell: a count of columns or lines, told apart
    # from a count of pixels by its unit.
    unit Cell as "cell"
    type CellCount is 1..Image.MAX_SIDE unit Cell

    group CellExtent is Equatable, Formattable
        width:  CellCount
        height: CellCount
    end CellExtent

    # Each host reads only its own fields; the others are ignored.
    group DisplaySettings is Equatable, Formattable
        port:             DisplayPort      = 47_001             # browser
        connect_seconds:  WaitSeconds      = 120                # browser: wait for the page
        terminal:         TerminalGraphics = HalfblockGraphics  # terminal
        terminal_cells:   CellExtent       = CellExtent(width = 80, height = 24)   # in cells
        x11_display:      String           = ":0"               # X11
        x11_authority:    String           = ""                 # X11: Xauthority file, "" = none
        script_file:      String           = ""                 # scripted: events
        record_directory: String           = ""                 # scripted: frames, "" = none
        windows_worker:   String           = ""                 # Windows: worker, "" = beside the program
    end DisplaySettings

    group WindowSpec is Equatable, Formattable
        title:     String          = "Brava"
        size:      Extent                          # initial client size, physical pixels
        resizable: Boolean         = TRUE
        backdrop:  Pixel           = Image.BLACK   # shown where no frame pixel is
        vector:    VectorPolicy    = RasterizeVector
        events:    EventCapacity   = 256
        settings:  DisplaySettings = DisplaySettings()
    end WindowSpec

    type DisplayErrorKind is
        (Unavailable,      # no display reachable (no X server, no console, ...)
         Refused,          # the host or the user refused
         Protocol,         # the peer broke the host protocol
         Timeout,          # the peer did not answer within its deadline
         TooLarge,         # a size over a host limit
         Closed)           # the window is gone

    # Bounded texts, so that events are message types (R-13-SEND-6).
    type ErrorText is BoundedString(120)
    type EventText is BoundedString(64)

    group DisplayError is Equatable, Formattable
        kind:   DisplayErrorKind
        detail: ErrorText
    end DisplayError

    group Capabilities is Equatable, Formattable
        gpu_kernels:   Boolean
        input:         Boolean
        native_vector: Boolean
        largest:       Extent
    end Capabilities

    # ---- Frames (R-17-DISPLAY-13) -------------------------------------------

    type Frame is (RasterFrame(image: Raster), PictureFrame(picture: Picture, quality: Drawing.Quality),
                   ShaderFrame(shader: BoundShader, size: Extent))

    # TILE_SIDE is Image's (R-17-IMAGE-19): a part is one storage tile.
    TILE_BYTES = 4 * TILE_SIDE * TILE_SIDE
    type TileSide  is 1..TILE_SIDE
    type TileBytes is BoundedList(Byte, TILE_BYTES)

    type FramePart is
        (FrameBegin(size: Extent),
         FrameTile(column: Side, row: Side, columns: TileSide, rows: TileSide, pixels: TileBytes),
         FrameEnd)

    function send_frame(frames: Sender(FramePart), frame: Frame)

    # ---- Events ------------------------------------------------------------

    type ScalePercent is 25..800 unit Percent
    type FrameNumber  is 1..2 ** 63 - 1
    type DropCount    is 1..2 ** 32

    group PointerPosition is Equatable, Formattable
        column: Image.PlacementCoordinate     # may lie outside the window while a button is held
        row:    Image.PlacementCoordinate
    end PointerPosition

    type PointerButton is (Primary, Secondary, Middle, Back, Forward)
    type WheelSteps    is -1_200..1_200          # in 1/120 of a notch

    group Modifiers is Equatable, Formattable
        shift:   Boolean = FALSE
        control: Boolean = FALSE
        alt:     Boolean = FALSE
        super:   Boolean = FALSE
    end Modifiers

    # Physical keys, named by their position on a US layout (as USB HID does).
    type Key is
        (KeyA, KeyB, KeyC, KeyD, KeyE, KeyF, KeyG, KeyH, KeyI, KeyJ, KeyK, KeyL, KeyM,
         KeyN, KeyO, KeyP, KeyQ, KeyR, KeyS, KeyT, KeyU, KeyV, KeyW, KeyX, KeyY, KeyZ,
         Digit0, Digit1, Digit2, Digit3, Digit4, Digit5, Digit6, Digit7, Digit8, Digit9,
         Escape, Enter, Tab, Backspace, Space, Insert, Delete, Home, End,
         PageUp, PageDown, ArrowLeft, ArrowRight, ArrowUp, ArrowDown,
         F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12,
         ShiftLeft, ShiftRight, ControlLeft, ControlRight, AltLeft, AltRight,
         SuperLeft, SuperRight, Minus, Equal, BracketLeft, BracketRight,
         Backslash, Semicolon, Quote, Backquote, Comma, Period, Slash,
         CapsLock, PrintScreen, ScrollLock, Pause, ContextMenu, Unidentified)

    type DisplayEvent is
        (Opened(size: Extent, scale: ScalePercent),
         Resized(size: Extent, scale: ScalePercent),
         FrameShown(number: FrameNumber),
         CloseRequested,
         Lost(error: DisplayError),
         FocusChanged(focused: Boolean),
         KeyPressed(key: Key, modifiers: Modifiers, repeated: Boolean),
         KeyReleased(key: Key, modifiers: Modifiers),
         TextEntered(text: EventText),
         PointerMoved(at: PointerPosition, modifiers: Modifiers),
         PointerPressed(at: PointerPosition, button: PointerButton, modifiers: Modifiers),
         PointerReleased(at: PointerPosition, button: PointerButton, modifiers: Modifiers),
         Wheel(at: PointerPosition, horizontal: WheelSteps, vertical: WheelSteps),
         EventsDropped(dropped: DropCount))

    # The event in Brava constructor syntax, texts quoted: the form a
    # scripted host's script uses (R-17-DISPLAY-TEST-1).
    function describe(event: DisplayEvent) return String

    # ---- Windows -----------------------------------------------------------

    class Window is Releasable
        function open(spec: WindowSpec) return Result(Window, DisplayError)
        function capabilities(window: Window) return Capabilities
        function take_frames(window: Window) return Result(Sender(FramePart), DisplayError)
        function take_events(window: Window) return Result(Receiver(DisplayEvent), DisplayError)
        function release(window: Window)
    end Window

    # Reads the settings from the process environment (R-17-DISPLAY-11).
    function environment_settings() return Result(DisplaySettings, DisplayError)

    # ---- The host contract (R-17-DISPLAY-14) -------------------------------

    type ShownCount is 0..2 ** 63 - 1

    type HostInput is
        (HostReady(size: Extent, scale: ScalePercent, capabilities: Capabilities),
         HostEvent(event: DisplayEvent),
         HostShown(number: FrameNumber),
         HostFailed(error: DisplayError))

    type Assembly is (Assembled(image: Raster), Broken(error: DisplayError), Abandoned)

    function next_frame(frames: Receiver(FramePart)) return Assembly
    function report(input: Sender(HostInput), message: HostInput) return Boolean
    function error_text(text: String) return ErrorText
    function event_text(text: String) return EventText
    function on_backdrop(image: Raster, size: Extent, backdrop: Pixel) return Raster
    function backdrop_rgba(image: Raster, size: Extent, backdrop: Pixel) return List(Byte)
    function backdrop_tiles(image: Raster, size: Extent, backdrop: Pixel) return List(List(Byte))

internal
    # The slot a provider fills (§12.14).
    function host_serve(spec: WindowSpec, frames: Receiver(FramePart), input: Sender(HostInput))
        panics none require none ensure none is separate
end Display
```

A program that shows a picture and redraws it at each resize:

```brava
use Channel
use Display
use Image
use Io

function main() require none ensure none is
    size: Extent = Extent(width = 640, height = 480)
    with window: Window = Display.open(WindowSpec(title = "Gradient", size = size))
        with frames: Sender(FramePart) = take_frames(window)
            with events: Receiver(DisplayEvent) = take_events(window)
                show(frames, events, size)
            when Err(error)
                Io.print_error_line(f"no events: {error}")
            end with
        when Err(error)
            Io.print_error_line(f"no frames: {error}")
        end with
    when Err(error)
        Io.print_error_line(f"no display: {error}")
    end with
end main

function show(frames: Sender(FramePart), events: Receiver(DisplayEvent), initial: Extent)
    require none ensure none
is
    send_frame(frames, Frame.RasterFrame(image = gradient(initial)))
    running: Boolean = TRUE
    while running
        event: DisplayEvent = receive(events)
        case event is
            when CloseRequested | Lost
                running = FALSE
            when Resized
                send_frame(frames, Frame.RasterFrame(image = gradient(event.size)))
            when Opened | FrameShown | FocusChanged | KeyPressed | KeyReleased |
                 TextEntered | PointerMoved | PointerPressed | PointerReleased |
                 Wheel | EventsDropped
                running = TRUE
        end case
    end while
end show
```

`gradient` is any pure function from an `Extent` to a `Raster`.

### 17.49.2 Windows and their ends

<!-- R-17-DISPLAY-2, normal -->
**Opening.** `open` creates the window and shows it; on success the
first event on its event channel is `Opened(size, scale)`. `size` is
the client area actually obtained (a host may give less than asked, for
example a terminal); `scale` is the host's scale factor in percent
(100 on a classic display, 200 on a common high-density one). Sizes are
always physical pixels.

<!-- R-17-DISPLAY-3, normal -->
**Ends.** `take_frames` and `take_events` each move their end out once;
a second call is `Err(Refused)`. The ends are single-holder channel
ends, so either may be moved to another task (R-13-SEND-8). The window
itself is `Releasable` and stays with the task that opened it: it owns
the task scope of its host tasks (§6), and a `TaskScope` is not
task-movable. Releasing the window closes it and drops the host's ends:
the frame channel then behaves as R-13-CLIFE-7 says — a `send` that the
channel can still buffer (one part) succeeds and its part is dropped,
the next one panics `ChannelClosed`, so `send_frame` panics
`ChannelClosed` — and the event `Receiver` drains the events already
queued, then panics `ChannelClosed` (R-13-CLIFE-1..4).

<!-- R-17-DISPLAY-4, normal -->
**Closing by the user** produces `CloseRequested`; the window stays
until the program releases it, so the program can save or ask first.
**Losing the host** (the X server gone, the console closed, a frame the
scripted host cannot record) produces `Lost(error)`. After it the host drops its
frame `Receiver` (so the program's sends end in `ChannelClosed` as
above, never in a wait without end), no other event arrives, and the
window should be released.

### 17.49.3 Frames

<!-- R-17-DISPLAY-5, normal -->
**Pacing.** The frame channel has capacity 1: it holds one part
(R-17-DISPLAY-13). The host takes a frame's first part only when it can
show the frame (after the display's next refresh, the terminal's
completed write, the scripted host's recording of the previous frame).
So a program that sends frames in a loop is paced by the host and never
builds a queue of stale frames. After a frame
appears on screen the host sends `FrameShown(n)`, `n` counting frames
from 1.

<!-- R-17-DISPLAY-6, normal -->
**What a frame shows.** Every frame is first turned into a raster:
`RasterFrame` is its raster; `PictureFrame` is `Drawing.rasterize` of
its picture at its `quality` (§17.46, R-17-RASTER-8);
`ShaderFrame` is `Kernel.run(shader,
size)` (§17.48), computed on the host's GPU when it has one
(R-17-KERNEL-11 makes the two equal). A raster holds at most `MAX_PIXELS`
pixels (§17.44), so a `ShaderFrame` whose `size` holds more is computed
for its first rows that fit; the window pixels below them show
`backdrop`, as for any raster smaller than the window. The
raster is placed with its pixel `(1, 1)` on the window's top-left pixel, without
scaling; parts beyond the window are not shown; window pixels it does not
cover show `backdrop`. Its pixels are blended `SourceOver` onto
`backdrop` (R-17-IMAGE-10), so the screen shows exactly
`composite(blank(window size, backdrop), raster, Placement(column = 1,
row = 1), SourceOver)`. A screenshot of the client area equals that
raster, except where the platform itself alters pixels (colour
management, scaling by the compositor), which no host can prevent. The
one host that scales is the terminal host in `halfblock` mode, whose
cells are coarser than pixels; R-17-DISPLAY-TERM-2 states its reduction
exactly. `backdrop` must be opaque: `open` returns
`Err(Refused)` for a backdrop with alpha below 255.

### 17.49.4 Frames on the channel

<!-- R-17-DISPLAY-13, normal -->
**A frame is a sequence of parts.** A channel element is a message type
(R-13-SEND-6), and a `Raster` holds an unbounded `List`, so a frame
crosses the channel as bounded parts: `FrameBegin(size)` with the
raster's size, then its storage tiles (R-17-IMAGE-19) in row-major
order (left to right within a band of `TILE_SIDE` rows, bands from the
top), each `FrameTile` naming its top-left pixel (`column`, `row`), its
`columns × rows` extent and its pixels as `tile_rgba` gives them, four
bytes each (red, green, blue, alpha), row by row, then `FrameEnd`.
`send_frame(frames, frame)` writes exactly this sequence for `frame`'s
raster. A tile moves as one block: its bytes are copied once into the
part and once out of it, never repacked. The host checks every part as
hostile input: a part out of order, a tile that is not the next one,
whose extent is not the remaining width or height up to `TILE_SIDE`, or
whose byte count is not `4 × columns × rows`, ends the window with
`Lost(Protocol)`; a `FrameBegin` whose size holds more than `MAX_PIXELS`
pixels ends it with `Lost(TooLarge)`. Either way the host drops its
frame end (R-17-DISPLAY-4).

### 17.49.5 Events

<!-- R-17-DISPLAY-8, normal -->
**Order.** Events arrive in the order the host received them from the
platform. Input events report positions in window pixels, `(1, 1)` being
the top-left pixel. `Wheel` steps count 1/120 of a notch: a
positive `vertical` turns the wheel away from the user (the content moves
down), a positive `horizontal` scrolls right.

<!-- R-17-DISPLAY-9, normal -->
**Overflow.** The host keeps its own queue of at most `spec.events`
events in front of the event channel (a channel cannot merge what it
holds). When that queue is full, a new event is merged with the *last*
queued event if both are of one of these kinds, keeping the order of
everything else: `PointerMoved` (the newer replaces the older),
`Wheel` at the same position (steps added, saturating), `Resized`
(newer replaces), `FrameShown` (newer replaces; numbers only grow).
Otherwise the host stops reading the platform's input, and stops taking
frames, until there is room: an animation that never reads its events
is therefore paused, not given an unbounded queue. If the platform
discards input while the host is not reading it, the next event
delivered is `EventsDropped(n)` with their number when the host can
know it. Key, button, text, focus and close events are never merged or
dropped by the host.

<!-- R-17-DISPLAY-15, normal -->
**Hostile peers.** Every number a host receives from outside — a page's
sizes, positions and pixel ratio, the X server's replies, the Windows
worker's messages, environment settings — is narrowed with `'try`
before use. A size or position out of range from a peer ends the window
with `Lost(Protocol)`; a scale outside `ScalePercent` is clamped into
it (a real device can report one); a malformed environment setting
makes `environment_settings` return `Err(Unavailable)` naming the
setting.

<!-- R-17-DISPLAY-11, normal -->
**Settings are values.** Every host takes its settings from
`spec.settings`, as R-16-SVC-1 requires of an adapter; no host reads
the environment. A program that wants the conventional environment
variables calls `environment_settings` (impure: it reads `Environment`)
and passes the result. It reads, each optional, absent meaning the
default: `BRAVA_DISPLAY_PORT` (decimal, in `DisplayPort`),
`BRAVA_TERMINAL_GRAPHICS` (`kitty`, `sixel` or `halfblock`), `COLUMNS`
and `LINES` (decimal, `1..MAX_SIDE` and `1..MAX_SIDE / 2`), `DISPLAY`
(`[host]:n[.screen]`), `XAUTHORITY` (else `$HOME/.Xauthority` when
`HOME` is set), `BRAVA_DISPLAY_SCRIPT`, `BRAVA_DISPLAY_RECORD` and
`BRAVA_DISPLAY_WORKER` (paths). A present value that does not parse is
`Err(Unavailable)` naming the variable.

<!-- R-17-DISPLAY-10, normal -->
**Keys and text** are separate: `KeyPressed` / `KeyReleased` report
physical keys (games, shortcuts); `TextEntered` reports the text the
platform's input method produced (typing, dead keys, composition),
already composed. A host reports composition results only; it does not
report the composition in progress.

### 17.49.6 `DisplayHostTerminal`

<!-- R-17-DISPLAY-TERM-1, normal -->
The host writes frames to standard output with `Io` (no gateway of its
own) in the protocol `settings.terminal`. It reports `input = FALSE`
and delivers only `Opened`, `FrameShown` and `Lost`. The window size is
`spec.size` for `kitty` and `sixel`; for `halfblock` it is
`settings.terminal_cells` with the height doubled (two pixels per
cell), 80 × 48 by default.

<!-- R-17-DISPLAY-TERM-2, normal -->
- **kitty**: the kitty graphics protocol, raw 32-bit RGBA (`f=32`),
  transmitted and displayed at once (`a=T`), Base64 in chunks of 4 096
  bytes (`m=1` / `m=0`), one image number reused for every frame, placed
  at the cursor home, with responses suppressed (`q=2`).
- **sixel**: DEC sixel with raster attributes; the raster (on the
  backdrop) is mapped to a fixed palette of 256 colours. Entry
  `42·i + 6·j + k` (for `i, k` in `0..5`, `j` in `0..6`) has red
  `51·i`, green `round(255·j / 6, HalfEven)` (0, 42, 85, 128, 170, 212,
  255) and blue `51·k`; entries 252–255 are the greys 32, 96, 160, 224.
  Each pixel takes the nearest entry by squared distance in encoded
  values, the lower index on a tie. No dithering.
- **halfblock**: each character cell shows two pixels, the upper as the
  foreground and the lower as the background of `▀` (U+2580), with
  24-bit SGR colours (`38;2;r;g;b`, `48;2;r;g;b`). A frame of `W × H`
  pixels larger than the `Wc × Hc` pixel grid is reduced with
  `Image.resize(…, BoxLinear)` to `W' × H'`: when `W·Hc <= H·Wc`,
  `H' = Hc` and `W' = max(1, ⌊W·Hc / H⌋)`, else `W' = Wc` and
  `H' = max(1, ⌊H·Wc / W⌋)`. A frame that fits is not scaled. Either is
  placed top-left; pixels of the grid it does not cover show the
  backdrop.

The escape character is `CodePoint'code(0x1B)`; nothing else in the
output is a control character except line feeds.

### 17.49.7 `DisplayHostScripted`

<!-- R-17-DISPLAY-TEST-1, normal -->
A deterministic provider for tests, in the program's process (an
ordinary §12.14 provider, R-16-SVC-1). `settings.script_file` names a
UTF-8 text file, read with `File` and parsed as hostile input. Each line
is trimmed; empty lines and lines starting with `#` are skipped (they
still count in line numbers). The first other line declares the
capabilities, in Brava's formatted form:

```text
Capabilities(gpu_kernels = FALSE, input = TRUE, native_vector = FALSE, largest = Extent(width = 64, height = 64))
```

Every later line is either a `DisplayEvent` in the form `describe`
prints (constructor syntax, field names as declared, a group field in
its own constructor form with omitted fields taking their defaults,
texts in double quotes with `""` for a quote), or `wait <n>`, which
holds the lines after it until frame `n` (from 1) has been shown. A file
that cannot be read is `Err(Unavailable)` from `open`; one that is not
UTF-8, whose first line is not the capabilities, or with a line that is
neither an event nor `wait <n>`, is `Err(Protocol)` with the detail
`script line <n>: expected <what>`.

`Opened` is not a script line: `open` sends it first, with the size
asked for and scale 100. A frame is shown at the window size of the last
`Resized` line played before it is taken (the opened size if there is
none): frame `n` at the last `Resized` before the first `wait m` with
`m ≥ n`. When `settings.record_directory` is not
empty, each frame shown is written there as `frame-<n>.png`
(`ImageCodec.encode_png`, `AlwaysRgba`) of the raster on the backdrop at
that size (R-17-DISPLAY-6); a frame that cannot be written loses the
window with `Lost(Unavailable)`. The host plays the lines in order: an
event is reported (waiting while the event queue is full), `wait <n>`
shows frames until frame `n` is shown, and after the last line it shows
frames until the program drops its frame end. When the frames stop
before a `wait` is met, the lines after it are not played. Either way
the event stream then ends: the queued events are delivered, then the
event end closes.

<!-- R-17-DISPLAY-14, normal -->
**The host contract.** A provider fills one slot, `host_serve(spec,
frames, input)`, which `Display` runs in a task of the window for the
window's whole life, so a host keeps what it holds (a connection, a
listener) in its own frames. It first reports `HostReady(size, scale,
capabilities)` with what it opened, or `HostFailed(error)`, which `open`
returns as its `Err`. It then takes each frame with `next_frame` only
when it can show it (R-17-DISPLAY-5), reports `HostShown(n)` once frame
`n` is shown, and reports each event it receives as `HostEvent`. On an
error that loses the window it reports `HostFailed(error)` and returns;
it also returns when `next_frame` gives `Abandoned` (the program dropped
its frame end). `report` waits while the event queue is full
(R-17-DISPLAY-9), which is how a host stops taking input and frames; it
gives `FALSE` once the window is gone. Releasing the window cancels the
host's task (`TaskCancelled`), which unwinds what it holds. `Display`
runs the event queue and its merging for every host. `error_text` and
`event_text` cut a `String` to the bounded texts at a code-point
boundary; `on_backdrop` is the composite of R-17-DISPLAY-6.
`backdrop_rgba(image, size, backdrop)` is `to_rgba(on_backdrop(image,
size, backdrop))`, and `backdrop_tiles` is the list of every
`tile_rgba(on_backdrop(image, size, backdrop), c, n)` in row-major
order (R-17-IMAGE-19), the empty list for a `size` over `MAX_PIXELS`; a
tile of `image` whose pixels are all opaque is shared, not copied, when
`image` fills the window.

### 17.49.8 `DisplayHostBrowser`

<!-- R-17-DISPLAY-WEB-1, normal -->
**Serving one page.** The host listens on `127.0.0.1` at `settings.port`
(a port it cannot listen on is `Err(Unavailable)` from `open`) and draws
a token of 16 bytes from `Random.system_entropy`, written as 32
lowercase hexadecimal digits. It writes the page's address,
`http://127.0.0.1:<port>/<token>/`, as one line to standard error, then
waits at most `settings.connect_seconds` for a page to report `Ready`;
expiry is `Err(Timeout)` from `open`. A request is read under 64 KiB of
head within 10 seconds and answered with the first that applies: a head
that does not parse, `400 Bad Request`; a `Host` other than
`127.0.0.1:<port>`, `421 Misdirected Request`; a method other than
`GET`, `405 Method Not Allowed`; the path `/<token>/`, the page
(`200 OK`, HTML); `/<token>/display.js`, its script (`200 OK`); a valid
WebSocket upgrade of `/<token>/socket` (RFC 6455 version 13, a
`Sec-WebSocket-Key` of 16 bytes in Base64, `Upgrade: websocket`, an
`upgrade` token in `Connection`) with the `Origin`
`http://127.0.0.1:<port>`, `101 Switching Protocols` with its
`Sec-WebSocket-Accept`; that path while another page is connected,
`409 Conflict`; with another `Origin`, `403 Forbidden`; otherwise
`400 Bad Request`; any other path, `404 Not Found`. Every answer but the
upgrade carries `Cache-Control: no-store`, a `Content-Security-Policy`
that allows only the host's own script and its own socket, and closes
the connection. The page and its script are constants of the host; it
runs no program-supplied script.

<!-- R-17-DISPLAY-WEB-2, normal -->
**WebSocket.** The host is the server side of RFC 6455 version 13:
binary messages, no extensions, no subprotocol. A page's frame must be
masked, have no reserved bit set, be a control frame of at most 125
bytes that is final, or a data frame within a message of at most 16 MiB;
fragmented messages are joined. A violation, a malformed message (below)
or a close from the page with code 4002 (the page found the host's
messages malformed) closes with code 1002 and loses the window with
`Lost(Protocol)`. A ping is answered with a pong. When nothing has come
from the page for 10 seconds the host sends a ping; after 30 seconds of
silence it closes with code 1001 and loses the window with
`Lost(Timeout)` (R-16-SVC-3).

<!-- R-17-DISPLAY-WEB-3, normal -->
**The session.** On the upgrade the host sends `Hello`; the page answers
`Ready` within `settings.connect_seconds`, else `Lost(Protocol)`. The
first `Ready` opens the window at the canvas size and device pixel ratio
it reports, with capabilities `input = TRUE`, `gpu_kernels = FALSE`,
`native_vector = FALSE` and `largest` the page's largest texture side,
at most `Image.MAX_SIDE`, in both dimensions. A page that closes or
whose connection ends (the tab closed or reloaded) gives
`CloseRequested`; the host keeps listening, and the next page to connect
is the window again: its `Ready` gives `Resized` when the size or scale
differ, and a frame the closed page had not acknowledged is sent to it.
The host takes a frame from the channel only when a page is ready and
has acknowledged the previous one with `Shown` (R-17-DISPLAY-5); it then
reports `FrameShown`. When the program drops its frame end the host
closes the page with code 1000.

<!-- R-17-DISPLAY-WEB-4, normal -->
**Messages.** Every message is one binary WebSocket message: a 32-bit
type, the message's whole length in bytes, then 32-bit fields (a frame
number is 64-bit), all little-endian. The host checks every length and
value; a page's message that fails a check is malformed.

| Type | Message | Direction | Fields after type and length |
|---|---|---|---|
| 1 | `Hello` | host → page | version 1; backdrop as four bytes R, G, B, 255; resizable 0 or 1; the title's UTF-8 length, then its bytes |
| 2 | `Ready` | page → host | WebGPU 0 or 1; largest texture side; storage-buffer binding size; device pixel ratio in percent (`ScalePercent`); canvas width and height in device pixels (`Extent`) |
| 3 | `Tiles` | host → page | frame number; final 0 or 1; raster width and height; region count; then per region its left, top (from 0), width, height and its pixels as RGBA, row by row |
| 8 | `Shown` | page → host | the number of the frame it has shown, one more than the last |
| 9 | `Input` | page → host | an input event: its kind (1 `KeyPressed`, 2 `KeyReleased`, 3 `TextEntered`, 4 `PointerMoved`, 5 `PointerPressed`, 6 `PointerReleased`, 7 `Wheel`, 8 `FocusChanged`) and its fields: a key as the number `Discrete.try_val(Key, n)` reads; modifiers as bits 1 shift, 2 control, 4 alt, 8 super; a button 1 to 5 in `PointerButton` order; a position as column and row from 1; wheel steps as signed 32-bit values; text as its UTF-8 length and bytes |
| 10 | `Resize` | page → host | canvas width and height, device pixel ratio in percent |
| 11, 12 | `Ping`, `Pong` | either way | a 64-bit token, echoed |

A frame is the raster on the backdrop at the window size
(R-17-DISPLAY-6), sent as the regions that differ from what the page
has: bands of 64 rows across the whole width, every band when the page
has nothing or another size. A frame whose regions exceed 16 MiB is sent
as several `Tiles` of the same number, the last one final.

### 17.49.9 `DisplayHostX11`

<!-- R-17-DISPLAY-X11-0, normal -->
**Reaching the server.** `DisplayHostX11` is a client of the X Window
System protocol (X11R7, protocol 11.0) written in Brava, in the
program's process; it loads no foreign code. `settings.x11_display` has
the form `[host]:n[.s]`: `n` in `0..65_535` is the display, `s` the
screen (0 when absent); any other text is `Err(Unavailable)`. Without
a host, the host connects to the Unix-domain stream socket
`/tmp/.X11-unix/X<n>`; with one, to TCP port `6000 + n` of that host
through `Net` (`n` at most 59 535, else `Err(Unavailable)`). The
Unix-domain connection is the package `DisplayX11Unix`, whose `is
separate` slots connect, wait, send, receive and close one socket. Its
Linux provider, the gateway `DisplayX11UnixLinux`, binds the runtime's
Linux socket entries (`socket`, `connect`, `poll`, `write`, `read`,
`close`) with `AF_UNIX` and `SOCK_STREAM`. It builds the address
from the display number alone, so it connects only to
`/tmp/.X11-unix/X<n>`. It never binds, listens or uses the abstract
namespace, and it adds nothing to `Net`'s public surface (R-16-CIF-1). The
provider `DisplayX11UnixNone`, for targets without Unix-domain sockets,
reports every socket absent. A socket that does not exist, refuses the
connection (no server listens on it) or is not connected within 10
seconds is `Err(Unavailable)` naming its path, and so is a TCP
connection that cannot be made within 10 seconds: no X server is
reachable.

The host authenticates with `MIT-MAGIC-COOKIE-1` when
`settings.x11_authority` names an Xauthority file with a matching
entry. Entries are read as hostile input: family (16 bits), address,
display number as decimal text, protocol name and data, each counted by
a big-endian 16-bit length. The first entry whose protocol is
`MIT-MAGIC-COOKIE-1` with 16 bytes of data and whose display is `n`
matches, when its family is Wild (65 535), or Local (256) for a display
without a host or with host `localhost` or `127.0.0.1`, or Internet (0)
with the four address bytes of a dotted IPv4 host. A file that cannot be
read, or has no matching entry, means no authentication; a truncated
entry is `Err(Unavailable)`. A window side over 32 767 is
`Err(TooLarge)` before connecting.

<!-- R-17-DISPLAY-X11-1, normal -->
**Setup and the window.** The host sends the setup request in
little-endian order (`l`). A refusal is `Err(Refused)` with the
server's reason, and a request for further authentication is
`Err(Refused)` too. The setup reply must satisfy these conditions:
- a maximum request length of at least 4 096 units;
- a minimum keycode of at least 8;
- a resource-id mask of at least two bits that does not overlap its base;
- a pixmap format of depth 24 at 32 bits per pixel, with scanline pad 8, 16 or 32;
- the screen `s`.

A reply that breaks one of these, or whose lengths overrun it, is
`Err(Protocol)`. The host uses the screen's root visual only. That visual
must be TrueColor at depth 24, with red, green and blue masks that are
three distinct whole bytes; otherwise the host returns `Err(Unavailable)`.
The host then sends these requests:
- `InternAtom` for `WM_PROTOCOLS`, `WM_DELETE_WINDOW`, `_NET_WM_NAME` and `UTF8_STRING`;
- `GetKeyboardMapping` of every keycode;
- `GetProperty` of the root window's `RESOURCE_MANAGER`;
- `CreateWindow` at `spec.size`, with the backdrop as background, bit
  gravity NorthWest and the events below;
- `CreateGC` without graphics exposures.

When every reply is in, it sets `WM_NAME` (the title in Latin-1, `?`
for other characters), `_NET_WM_NAME` (`UTF8_STRING`), `WM_PROTOCOLS`
(`WM_DELETE_WINDOW`) and, for a window that is not resizable,
`WM_NORMAL_HINTS` with its size as both minimum and maximum. It then
maps the window. The window opens (`HostReady`) when `MapNotify`
arrives. Its capabilities are `input = TRUE`, `gpu_kernels = FALSE`,
`native_vector = FALSE` and `largest` 32 767 × 32 767. Its scale is
`Xft.dpi` from `RESOURCE_MANAGER` as `dpi · 100 / 96`, rounded half up
and limited to `25..800`, and 100 without it. A setup not done within
10 seconds of connecting, and a window not mapped within 10 seconds of
the setup reply, are `Err(Timeout)`.

<!-- R-17-DISPLAY-X11-2, normal -->
**Frames and events.** The host takes a frame only while the window is
mapped and the previous frame is shown (R-17-DISPLAY-5). It draws the
raster on the backdrop at the window size (R-17-DISPLAY-6), rows beyond
`Image.MAX_PIXELS` cut off, converts each pixel to the visual's byte
positions in the server's image byte order, and sends it as `PutImage`
(`ZPixmap`, depth 24) strips. Each strip is the most whole rows one
request holds within the maximum request length. A row longer than one
request goes as pieces of that row. After the last strip, the host sends
`GetInputFocus`, and its reply marks the frame shown (`HostShown`).
`Expose` with count 0 redraws the last frame. Events:
- `KeyPress` / `KeyRelease` → `KeyPressed` / `KeyReleased`. The `Key` is
  read from the keycode's first keysym, on the US layout (`Unidentified`
  otherwise). A `KeyRelease` followed by a `KeyPress` of the same keycode
  at the same time is a repeated press (autorepeat).
- `TextEntered` with the character of the keysym at the level that
  Shift and Lock select, for keysyms that are Unicode code points: Latin-1
  `0x20..0x7E`, `0xA0..0xFF`, and `0x0100_00A0..0x0110_FFFF`. No text is
  produced while Control, Mod1 (Alt) or Mod4 (Super) is held. There is no
  input method.
- `ButtonPress` / `ButtonRelease` of buttons 1, 2, 3, 8 and 9 →
  `PointerPressed` / `PointerReleased` as Primary, Middle, Secondary,
  Back and Forward.
- A press of button 4 or 5 → `Wheel` with vertical +120 or −120
  (positive is away from the user). A press of button 6 or 7 → `Wheel`
  with horizontal −120 or +120 (positive is right). Their releases are
  not reported.
- `MotionNotify` → `PointerMoved`. Positions count from 1.
- `FocusIn` / `FocusOut` → `FocusChanged`, ignoring grab modes and the
  details Inferior, Pointer and PointerRoot.
- `ConfigureNotify` of a new size → `Resized` (a side of 0 is
  `Lost(Protocol)`).
- `ClientMessage` of `WM_PROTOCOLS` with `WM_DELETE_WINDOW` → `CloseRequested`.
- `MappingNotify` → the keyboard mapping is fetched again.

Any other event is skipped by its fixed 32 bytes. When the program
drops its frame end, the host destroys the window and closes the
connection.

<!-- R-17-DISPLAY-X11-3, normal -->
**Hostile server.** Every reply, event and error is input. The host
reads a reply's length before it allocates anything for the reply.
These conditions end the connection with `Lost(Protocol)`, or with
`Err(Protocol)` from `open` before the window opens:
- a reply whose sequence number matches no awaited request;
- a reply longer than its request allows (4 words for `InternAtom` and
  `GetInputFocus`; the keycodes' keysyms for `GetKeyboardMapping`; the
  asked words for `GetProperty`);
- a malformed field;
- an X error, with detail `the X server reported error <code> for request <opcode>`.

The host awaits no reply for more than the deadlines of R-16-SVC-3. After
10 seconds without anything from the server, it sends `GetInputFocus` as
a probe. If nothing arrives within 20 seconds after the probe (30 seconds
of silence in all), the window is lost with `Lost(Timeout)`. A connection
that the server closes is `Lost(Unavailable)` (`Err(Unavailable)` before
the window opens): the server is gone, which is not a protocol error.

*Realisation.* Fixed-shape records are explicit layouts (§16.11) in
`little_endian` order: the setup reply's records, events, the error
packet and fixed requests. The protocol's unused bytes are declared as
fields, because a `reserved` field must decode as zero and a server may
send anything there. Plain Brava builds and reads the parts whose length
depends on content:
- the setup request;
- each request's length in 4-byte units and its padded tail;
- the Xauthority file;
- reply lengths and sequence numbers.

The host is one task that reads the server's bytes from a
`Receiver(ConnectionEvent)` and writes them to a `Sender(ByteChunk)`.
TCP comes from `Net`; the Unix-domain socket is served by a reader task
and a writer task over the `DisplayX11Unix` slots. Frame pixels are
converted in place in one flat loop and sent in chunks of at most
64 KiB.

### 17.49.10 `DisplayHostWindows`

<!-- R-17-DISPLAY-WIN-0, normal -->
**A worker draws the window.** Windows loads third-party code into
every thread that owns a window (global hooks, input-method and
text-services modules, accessibility clients). So that the program's
process never runs such code (R-00-NOC-1), the host launches a worker
process, `brava-display-windows`, a Brava program shipped with the
toolchain beside `bravac`; only the worker binds Win32. The worker is
`settings.windows_worker`, a path resolved against the working
directory, or, when that is empty, `brava-display-windows.exe` in the
directory of the program's own executable. A worker that is missing or
cannot be started is `Err(Unavailable)` from `open`. The host launches
it contained, with linked standard input and output and the program's
standard error, so a program that binds `Display` to
`DisplayHostWindows` binds `ProcessHost` to `ProcessHostWindows` too.

The two speak the messages of R-17-DISPLAY-WEB-4, each framed by its own
length field, over the worker's standard input and output, with two
additions: the host's `Hello` carries the initial client width and
height after the title, and the worker's `Input` has a kind 9,
`CloseRequested`, with no fields. The worker's `Ready` reports WebGPU 0,
a largest side of 65 535 (the host takes at most `Image.MAX_SIDE`), no
storage buffer, its scale and its client size. The host waits 10
seconds for `Ready`, else `Err(Timeout)` from `open`; it opens the
window with capabilities `input = TRUE`, `gpu_kernels = FALSE` and
`native_vector = FALSE`. It sends frames as `Tiles` messages of at
most 16 MiB, each changed storage tile of the frame on the backdrop
(`backdrop_tiles`) a region of its own, every tile when the worker has
nothing or another size, and takes a frame only when
the worker has acknowledged the previous one with `Shown`. Every worker
message is hostile input (R-17-DISPLAY-15): one that fails a check, a
second `Ready`, a `Shown` for a frame not sent, and a worker that exits
or closes its output each lose the window with `Lost(Protocol)` (before
`Ready`, `Err(Protocol)` from `open`). When nothing has come from the
worker for 10 seconds the host sends `Ping`; after 30 seconds of silence
the window is lost with `Lost(Timeout)`. A `Ping` from the worker is
answered with `Pong`. When the program drops its frame end, the window
is lost, or it is released, the host closes the worker's input, waits 2
seconds for the worker to exit, then terminates and reaps it
(R-16-SVC-2).

<!-- R-17-DISPLAY-WIN-1, normal -->
**The worker** is a gateway over the Win32 window manager and GDI. It
binds these nineteen entry points and no other: from `user32.dll`,
`RegisterClassExW`, `CreateWindowExW`, `DestroyWindow`,
`DefWindowProcW`, `PeekMessageW`, `PostMessageW`, `TranslateMessage`,
`DispatchMessageW`, `MsgWaitForMultipleObjectsEx`, `GetClientRect`,
`ValidateRect`, `GetDC`, `ReleaseDC`, `GetDpiForWindow`,
`SetProcessDpiAwarenessContext`, `LoadCursorW`, `SetWindowTextW`; from
`gdi32.dll`, `SetDIBitsToDevice`; from `kernel32.dll`,
`GetModuleHandleW`. They join R-16-CIF-1's specified interfaces for the
worker program only. Its standard input is read through the runtime,
one overlapped read at a time, whose event the worker waits on with
`MsgWaitForMultipleObjectsEx` beside its message queue
(`QS_ALLINPUT`, `MWMO_INPUTAVAILABLE`); its standard output is the
linked pipe `ProcessHost.take_parent_pipe(1)` gives. The worker checks
the host's messages as the host checks its: a `Tiles` whose regions do
not lie inside its raster and its message, a frame number other than one
more than the last shown, a second `Hello`, or a message outside the
table makes it exit, which the host sees as `Lost(Protocol)`. It exits
when its input ends. Run without a host, it writes one line to standard
error and exits.

<!-- R-17-DISPLAY-WIN-2, normal -->
**No Brava task waits inside the window procedure.** Windows calls a
window procedure synchronously during `DispatchMessageW`,
`PeekMessageW` and `CreateWindowExW`, so the procedure is an
`is exported` gateway function (§16.8: no prologue, `panics none`,
calling only `is external` bindings), registered through
`brava.export_address` (R-16-CEXP-7). It turns each message the worker
needs into a posted one and answers at once: `WM_CLOSE` posts
`WM_APP + 1` and returns 0, so the window is not destroyed; `WM_SIZE`
posts `WM_APP + 2` and returns 0; `WM_DPICHANGED` lets `DefWindowProcW`
apply the suggested rectangle, posts `WM_APP + 2` and returns 0;
`WM_PAINT` calls `ValidateRect`, posts `WM_APP + 3` and returns 0;
`WM_SETFOCUS` and `WM_KILLFOCUS` post `WM_APP + 4` with 1 or 0, then go
to `DefWindowProcW`; every other message goes to `DefWindowProcW`. The
worker's loop reads its thread's queue with `PeekMessageW` and handles
the posted and input messages itself; it ignores a posted message of
another window. Key messages are reported, then passed to
`TranslateMessage` and `DispatchMessageW` like every message the loop
does not handle, so the system's own keys (`Alt+F4`, the window menu)
keep working.

<!-- R-17-DISPLAY-WIN-3, normal -->
**Opening, presenting and input.** The process is per-monitor DPI aware
(v2). The window has the style `WS_OVERLAPPEDWINDOW`, without the
sizing frame and the maximize box when `spec.resizable` is false, and
the arrow cursor. Its client area is the size `Hello` asks for: a hidden
window of the same style measures the frame, then the visible window is
created at that size plus the frame; the title is set with
`SetWindowTextW`. `Opened` reports the client size Windows gave and the
scale, the window's DPI as a percentage of 96 rounded to the nearest and
clamped into `ScalePercent`. Presenting copies the frame, converted
from RGBA to the 32-bit top-down BGRX of a `BITMAPINFOHEADER`, with
`SetDIBitsToDevice` (no stretching) at the client's top-left into the
device context from `GetDC`, and the backdrop into the client area the
frame does not cover; `WM_APP + 3` presents the current frame again
(the backdrop alone before the first). `WM_APP + 2` reads the current
client size and DPI and reports `Resized` when either changed, nothing
while the window is minimized (an empty client area). `WM_APP + 1`
becomes `CloseRequested`, `WM_APP + 4` `FocusChanged`.

A key is named by its position: the scan code (bits 16 to 23 of the
message's `lParam`, bit 24 marking an extended key) maps to `Key`
through a fixed table of US-layout positions, as `Key` is defined;
every other scan code is `Unidentified`. Virtual-key codes are not used
because they follow the keyboard layout. `KeyPressed` (`WM_KEYDOWN`,
`WM_SYSKEYDOWN`) is `repeated` when bit 30 of `lParam` is set;
`KeyReleased` comes from `WM_KEYUP` and `WM_SYSKEYUP`. Modifiers are the
shift, control, alt and Windows keys the worker has seen pressed and not
released, cleared when the window loses focus. `WM_CHAR` gives UTF-16
units: a high surrogate waits for its low one, a surrogate without its
pair is dropped, the C0 and C1 controls and DEL are keys, not text, and
each other character is one `TextEntered`. Pointer messages give the
position as column and row from 1 (`lParam`, signed 16-bit, plus one);
the left, right, middle and the two extra buttons are `Primary`,
`Secondary`, `Middle`, `Back` and `Forward`. `WM_MOUSEWHEEL` and
`WM_MOUSEHWHEEL` give their signed delta as the vertical and horizontal
steps (a positive vertical turns away from the user, a positive
horizontal scrolls right), at the last position a pointer message gave.

### 17.49.11 Realisation

*Realisation.* `Display.open` checks the backdrop and creates a
`TaskScope` that the `Window` owns, the frame channel (capacity 1), the
event channel (capacity `spec.events`), the host's input channel
(capacity 1), and the window's hold on the ends it has not handed out
yet. It starts the host task, waits for its first message, then starts
the event task and returns the window once that task is inside its
handler, so a release always finds both tasks able to end quietly. The
event task keeps the queue of R-17-DISPLAY-9: it offers each event to
the channel without blocking, merges when the queue is full, and holds
back one event it cannot merge, taking no further host message until
there is room. When the host has ended, the queue drains and the event
end closes. Releasing the `Window` releases the scope, which cancels
both tasks, and drops the ends.

*Realisation.* The scripted host's lines are read by a small tokenizer
(names, numbers, quoted texts, `( ) , =`) and one parser per variant;
the terminal host writes with `Io.print`. The browser host is one task:
it accepts connections, parses requests and WebSocket frames from the
bytes `Net` delivers, and between messages from the page polls the
listener so a second visitor gets its answer while a page is connected.
The page draws `Tiles` onto a 2-D canvas and takes keyboard text from a
hidden text field (composition included). The X11 host is
§17.49.9, the Windows host §17.49.10; native vector rendering
is promoted with its host. A `ShaderFrame` reaches every host
as pixels computed by `Kernel.run`; running it on the page's WebGPU
waits for a sendable form of the shader.

*Realisation.* The Windows host and its worker share the message codec,
the package `DisplayWire`, with the browser host. The host is one task:
it reads the worker's output with `ProcessHost.read_pipe`, whose
overlapped read waits a few milliseconds inside the scheduler, takes a
frame with a 1 ms `select`, and while writing a frame reads the
worker's output too, so that neither process waits on the other with a
full pipe. The worker is one thread: it drains its queue with
`PeekMessageW`, takes every whole message from its input buffer, and
waits in `MsgWaitForMultipleObjectsEx` only when both are empty. Its
frame and backdrop are raw memory of its own, converted from RGBA in one
flat loop per row.
