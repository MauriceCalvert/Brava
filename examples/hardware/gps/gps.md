# gps.brava — GPS Receiver

## What this example is

A complete GPS receiver application that reads binary position reports from a serial port, decodes bit-packed fields into typed values, converts raw protocol coordinates to decimal degrees, and computes distance from a reference point (Geneva, Pont du Mont-Blanc).

The protocol is a simplified binary format inspired by AIS message type 1 and UBX, packing nine fields into 96 bits (12 bytes).


## Why this example exists

This example demonstrates the full layered architecture of a real brava application:

- Gateway at the bottom (serial port — the trust boundary)
- Pure parsing in the middle (bit extraction and validation)
- Pure mathematics above that (coordinate conversion and distance)
- Impure glue at the top (reads from serial, calls pure functions)

The key insight: the serial port reader is impure, but the parser, validator, and navigator are all pure and fully testable without hardware.


## Structure

| Section | Name | Where | Pure? | Purpose |
|---------|------|-------|-------|---------|
| 1 | `Serial`, `SerialMocked` | `Serial/`, `SerialMocked/` | No (`is separate` slots and their provider) | Opens/reads/writes/closes serial ports |
| 2 | `GpsTypes` | `GpsTypes/` | Yes (package) | Range types matching protocol bit fields exactly |
| 3 | `BitField`, `GpsParse` | `BitField/`, `GpsParse/` | Yes (packages) | Bit-field access; extraction, encoding, and validation |
| 4 | `Navigation` | `Navigation/` | Yes (package) | Decimal degrees, knots, distance calculation |
| 5 | `Receiver`, `open` | `gps.brava` | No | Thin glue: reads bytes, calls parser, validates |
| 6 | `main` | `gps.brava` | No (function) | Opens port, reads positions, prints distances |


## brava features demonstrated

### Range types matching protocol fields exactly (S4.2)

Each type's range matches what the bit field can hold:

| Type | Bits | Range | Physical meaning |
|------|------|-------|-----------------|
| `MsgType` | 3 unsigned | 0..7 | Message type |
| `SatCount` | 6 unsigned | 0..63 | Satellite count |
| `RawLatitude` | 25 signed | -16,777,216..16,777,215 | 1/100,000 degree |
| `RawLongitude` | 26 signed | -33,554,432..33,554,431 | 1/100,000 degree |
| `RawAltitude` | 12 signed | -2,048..2,047 | Metres |
| `RawSpeed` | 10 unsigned | 0..1,023 | 1/10 knot |
| `RawHeading` | 9 unsigned | 0..511 | Degrees |

A field of `n` bits can hold exactly its type's range, so each conversion in the parser fits by construction, and no wider value can be stored by mistake. No silent corruption.

### Bit fields for protocol parsing (`BitField` package)

The `parse_position` function reads fields by bit offset and width,
using the example's own pure `BitField` package (plain Brava over
`List(Byte)` with `Math.quotient` / `Math.remainder`):

```
msg: MsgType = MsgType(read_unsigned(data, 0, 3))
sats: SatCount = SatCount(read_unsigned(data, 3, 6))
lat: RawLatitude = RawLatitude(read_signed(data, 11, 25))
```

This mirrors the protocol documentation directly.

### Physical validation beyond bit validity

A position can be bit-valid but physically impossible (latitude 167 degrees). The `is_valid` function checks Earth-valid ranges separately from type-valid ranges.

### Exact decimal for geographic coordinates (S4.4)

```
type Degrees is delta 0.000_01 -180.0..180.0
```

Five decimal places give ~1.1 metre precision at the equator — matching the 1/100,000 degree resolution of the protocol. A raw value is exactly one `Degrees` step per unit, so `Degrees(0.000_01) * raw` is exact. The distance calculation needs trigonometry, which is approximate: it crosses to `Real64` through an exact integer count of steps and comes back through an integer count of centimetres (there is no direct delta-float conversion).

### Result type for fallible I/O (S9.2)

```
function open(...) return Result(Serial.PortHandle, String)
function read_position(...) return Result(Position, String)
```

The caller must handle both `Ok` and `Err`. No silent error swallowing.

### Releasable with `with` (S10.5)

`with receiver: Receiver = Receiver(result.value) ... end with` guarantees the serial port is closed on all exit paths. `open` returns the plain port handle and the `Ok` arm moves it straight into the `Receiver` the `with` owns: a `Releasable` value is owned only by a `with`, a `Releasable` field or collection, or a value in transit (R-15-WITH-3), never by a `Result` payload.

### Device access through a provider-bound package (S12.14)

`Serial` declares the port operations as `is separate` slots with Brava types only — `String`, named ranges (`PortHandle`, `BaudRate`, `ReadLength`) and `List(Byte)` for the opaque byte stream; `open_port` returns `@PortHandle`, `NONE` on failure. The build manifest binds the provider that supplies their bodies (R-12-IMPL-5). This example binds `SerialMocked`, which replays a recorded receiver on `COM3`, so it builds and runs without a device and its output is deterministic. A hardware build binds a provider gateway over the platform's serial API with `is external "lib" "sym"` bindings (R-16-CIF-2); a short-form `is external` names a Brava runtime function and is rejected for an operation the runtime does not provide (R-16-CIF-10). The application source is the same in both builds.


## Protocol format

96 bits = 12 bytes per message:

| Bits | Width | Type | Field |
|------|-------|------|-------|
| 0-2 | 3 | unsigned | Message type |
| 3-8 | 6 | unsigned | Satellite count |
| 9-10 | 2 | unsigned | Fix quality (0=none, 1=2D, 2=3D, 3=DGPS) |
| 11-35 | 25 | signed | Latitude (1/100,000 degree) |
| 36-61 | 26 | signed | Longitude (1/100,000 degree) |
| 62-73 | 12 | signed | Altitude (metres) |
| 74-83 | 10 | unsigned | Speed (1/10 knot) |
| 84-92 | 9 | unsigned | Heading (degrees true north) |
| 93-95 | 3 | — | Reserved |


## Expected output

With the `SerialMocked` provider bound by `manifest.brava`:

```
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
```

## Expected output

```
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
46.21421,6.15975 alt 402m 12.5kn 1215m from reference
```
