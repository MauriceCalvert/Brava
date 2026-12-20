# vision.brava — RealSense D435 Depth Camera System

## What this example is

A depth camera system built on Intel's RealSense D435. The programme discovers cameras, configures streaming, applies depth filters (decimation, spatial, temporal, hole-filling), aligns depth to colour, and delivers synchronised frame pairs through a channel. A dummy camera replays recorded data through the same interface for testing.

The example reads the centre pixel depth, unprojects it to 3D coordinates, and prints the result.


## Why this example exists

This example is honest about a scenario where most of the heavy lifting happens inside a vendor SDK. Unlike the GPS example (where parsing is pure arithmetic), the depth camera's processing pipeline lives entirely inside Intel's RealSense library. The gateway is fat. The purity boundary is thin.

What brava gives you in this scenario:

1. **Clean concurrency.** The frame loop uses `Task.detach`, a `Channel`, and a `CancelToken`. No threads, no locks, no semaphores, no mutable flags, no callbacks. Back-pressure is structural.

2. **Explicit configuration.** Hardware queries return immutable groups. Format selection is a pure function on that data. The impure query and the pure decision are separate, testable steps.

3. **Testability at the contract boundary.** The `Camera` contract lets you substitute a `DummyCamera` that replays canned frames. Everything downstream — geometry, obstacle detection, path planning — is tested without hardware.

4. **Resource safety.** `with` guarantees deterministic release of SDK handles on all exit paths.


## Structure

The example is a directory, `vision/`: the program file `vision.brava`, a `manifest.brava`, and one directory per package (the namespace is the source tree, §12.6).

| Section | Name | Where | Pure? | Purpose |
|---------|------|-------|-------|---------|
| 1 | `Realsense`, `RealsenseMocked` | `Realsense/`, `RealsenseMocked/` | No (`is separate` slots and their provider) | Mechanical mirror of the RealSense C API (one slot per SDK function) |
| 2 | `VisionTypes` | `VisionTypes/` | Yes (package) | SDK codes as ranges, StreamFormat, SensorOption, Intrinsics, DepthMap, ColourFrame, FramePair, FilterKind, CameraConfig |
| 3 | `CameraContract` | `CameraContract/` | — (contract `Camera`) | Abstraction: start/stop streaming, receive FramePairs via channel |
| 4 | configuration functions | `vision.brava` | Mixed | Hardware queries (impure) + format selection (pure) |
| 5 | `D435Camera`, `frame_loop` | `vision.brava` | No (class + functions) | Real camera: owns SDK handles, runs frame loop, applies filters |
| 6 | `TestCamera` | `TestCamera/` | No (package, class `DummyCamera`) | Test double: replays recorded frames through the same channel |
| 7 | `DepthAccess` | `DepthAccess/` | Yes (package) | Pure pixel access, depth validation, pinhole unprojection |
| 8 | `main`, `consume` | `vision.brava` | No (functions) | Discovers cameras, configures, reads centre depth, prints 3D position |

`Realsense` declares one `is separate` slot per SDK function (§12.14), and code names its members qualified (`Realsense.Handle`, `Realsense.create_context`). The build manifest binds the provider (R-12-IMPL-5): this example binds `RealsenseMocked`, a host with no camera attached, so the program builds and runs without the SDK; a build for the D435 binds a provider gateway over `realsense2.dll` with `is external "lib" "sym"` bindings. The application source is the same in both builds.


## brava features demonstrated

### Contract for testability (§6)

```brava
contract Camera is
    function start(c: Camera, parent: TaskScope, config: CameraConfig)
        return Channel(FramePair)
        require none
        ensure  none
    function stop(c: Camera) require none ensure none
    function fps(c: Camera) return FrameRate require none ensure none
    function depth_intrinsics(c: Camera) return Intrinsics require none ensure none
    function colour_intrinsics(c: Camera) return Intrinsics require none ensure none
end Camera
```

`D435Camera` (`class D435Camera is Camera, Releasable`) and `DummyCamera` (`class DummyCamera is Camera`) both implement `Camera`. The consumer is written once against the contract:

```brava
function consume(cam: T: Camera, root: TaskScope, config: CameraConfig) is
    output: Channel(FramePair) = CameraContract.start(cam, root, config)
    ...
end consume
```

The calls are qualified with the contract's package. The bare name `start` is declared both in the program file (`D435Camera`) and in imported packages (`DummyCamera`, `Task.start`), so a bare use would be ambiguous (R-12-COLL-2).

### Fat gateway, thin wrapping

The `Realsense` package has one slot per SDK function — a direct measure of how much you trust Intel's library. No logic in the gateway. No cleverness.

The provider for the camera binds the SDK with the full form `is external "realsense2.dll" "rs2_..."`; a short-form `is external` names a Brava runtime function and is rejected for an operation the runtime does not provide (R-16-CIF-10). Every slot signature uses Brava types, never `Hardware` types (R-16-HWTYPE-2):

- an SDK object is an opaque `Handle` number (`type Handle is 0..999_999_999_999`);
- SDK codes are ranges such as `PixelFormat` and `OptionId`;
- SDK floats are the `digits` types `OptionValue` and `Pixels`;
- frame data arrives as `List(Byte)`.

### Detached frame loop with channel back-pressure (§13.2)

```brava
Task.detach(parent, frame_loop, c.token, pipeline,
    align, filter_handles, ctx, output)
```

`frame_loop` is the detached task's body:

```brava
while TRUE
    exit when is_cancelled(token)
    raw: Realsense.Handle = Realsense.wait_for_frames(pipeline,
        FRAME_TIMEOUT_MS)
    next when raw == Realsense.INVALID   # timeout, try again
    ...
    send(output, pair)    # blocks if consumer is slow
end while
```

Back-pressure is structural: a bounded channel (`channel(capacity = 2)`) blocks the producer when the consumer is slow. No manual rate limiting.

### CancelToken for cooperative shutdown (§13)

The detached task checks `is_cancelled(token)` each iteration. When cancelled, it cleans up the SDK resources and returns. Returning drops its end of the channel, which closes it (§13.8).

The consumer's `receive` then panics with `ChannelClosed`. The consumer catches it and ends cleanly:

```brava
try
    while TRUE
        pair: FramePair = receive(output)
        ...
    end while
when panic(e)
    Io.print_line("Camera stopped")
end try
```

No semaphores, no mutable flags.

### Pure configuration decisions on impure data

```brava
# Query hardware (impure)
df: List(StreamFormat) = depth_formats(serial)
# Select formats (pure)
ds: StreamFormat = select_depth(df, width, height)
```

The impure query and the pure decision are separate functions. The pure selection is fully testable: hand it a list of formats and a resolution, and check the result. It is a query chain:

```brava
matches: List(StreamFormat) = formats.from(candidate)
    .where(candidate.format == FORMAT_Z16 and
           candidate.width == want_width and
           candidate.height == want_height)
```

### Set for filter configuration (§17)

```brava
type FilterKind is Comparable (Decimation, Spatial, Temporal, HoleFilling)
filters: Set(FilterKind)
```

`contains(filters, FilterKind.Spatial)` reads better than `bit_and(filters, SPATIAL) <> 0`. Sets are for configuration choices; bit-twiddling is for protocols and hardware registers. A `Set` element must be Comparable, hence `is Comparable` on the enumeration.

### Pure depth access

Once `extract_frame_pair` copies SDK data into brava values, everything in `DepthAccess` is pure. Pixel access, validation, and 3D unprojection are arithmetic on immutable byte sequences.

`depth_at` reads the two little-endian Z16 bytes at a 1-based offset into `List(Byte)`. `unproject` computes in the `digits 15` type `Millimetres`.

### Releasable with `with` (§15.4)

```brava
with root: TaskScope = Task.scope()
    with cam: D435Camera = D435Camera(ids[1].serial)
        consume(cam, root, config)
    end with
end with
```

The inner `with` guarantees that `release(cam)` is called, which cancels the frame loop so it releases all SDK handles. The outer `with` owns the task scope the frame loop is attached to. One mechanism for all cleanup — normal return, panic, or cancellation.


## What brava does NOT improve

The filter pipeline (decimation, spatial, temporal, hole-fill) runs inside the SDK. Each filter call is a gateway invocation on an opaque handle. Reimplementing image processing filters in brava would be pointless — Intel's code is hand-optimised for their hardware. The gateway is fat. That's honest.


## Expected output

With `RealsenseMocked` (no camera attached) bound by `manifest.brava`:

```
No cameras detected
```
