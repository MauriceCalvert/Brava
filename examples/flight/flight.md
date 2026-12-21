# flight.brava — Avionics Flight Data Recorder

## What this example is

A simplified flight data recorder that reads ARINC 429 words from an avionics data bus, decodes them into flight parameters (altitude, airspeed, heading, etc.), and drives a pure state machine that tracks seven flight phases from gate to gate.

The example is realistic enough to illustrate genuine avionics concerns — bit-reversed labels, BNR scaling, odd parity, SSM validation — while remaining small enough to read in one sitting.

> The recorder reads from an ARINC 429 receive channel whose driver operations are `is separate` slots (§12.14). `manifest.brava` binds `ArincBusMocked`, a deterministic simulated channel that replays a short recorded flight, so the program builds and runs without avionics hardware. The vendor's ARINC 429 driver is an application-supplied native library, which a gateway may not load into the program (R-16-CIF-1); a build for real hardware binds instead a provider that talks to the driver running in a separate process. The application source is the same in both builds.


## Why this example exists

The central design claim of brava (§0.1) is that *verifiability* matters more than *purity*. A programme that reads from hardware is necessarily impure, but that does not make it unverifiable. This example demonstrates the distinction:

- The bus reader is impure. It calls the bus driver's slots, whose provider talks to the hardware (or, here, simulates it).
- The ARINC 429 decoder is pure. Given a `RawWord` (a 32-bit named range), it returns a `Word`. No side effects.
- The state machine is pure. Given a `FlightState` and a `FlightParams`, it returns a new `FlightState`. Fully testable with synthetic data.

Every execution path produces a defined outcome. Bad parity? Parameters unchanged. Value out of range? Panic — the programme refuses to record corrupt data. New flight phase added to the enum? Compile error until every `case` branch handles it. The programme is impure *and* verifiable.


## Structure

The example has six sections, arranged from low-level hardware upward. A package is a directory (§12.6), so each section but `main` lives in its own directory, as does the simulated bus provider:

| Section | Name | File | Pure? | Purpose |
|---------|------|------|-------|---------|
| 1 | `ArincBus` | `ArincBus/arinc_bus.brava` | No (separate slots) | Opens/reads/closes the bus channel |
| 1 | `ArincBusMocked` | `ArincBusMocked/arinc_bus_mocked.brava` | No (provider) | Simulated channel bound by `manifest.brava` |
| 2 | `A429` | `A429/a429.brava` | Yes (package) | Decodes 32-bit words into label, SDI, data, SSM, parity (and encodes them back) |
| 3 | `FlightTypes` | `FlightTypes/flight_types.brava` | Yes (package) | Range types for physical quantities; decoder functions |
| 4 | `FlightMonitor` | `FlightMonitor/flight_monitor.brava` | Yes (package) | State machine: `step_state()` and `next_phase_for()` |
| 5 | `FlightRecorder` | `FlightRecorder/flight_recorder.brava` | No (package) | Glue: reads bus, decodes, updates parameter snapshot |
| 6 | `main` | `flight.brava` | No (function) | Opens channel 1, runs the loop, prints transitions |


## brava features demonstrated

### Separate slots and a provider (§12.14, §16.3)

`ArincBus` declares the bus driver's operations — `open_channel`, `read_word`, `close_channel` — as `is separate` slots: signatures without bodies, whose provider the build manifest selects. Every signature takes and returns named ranges (`ChannelNumber`, `BusHandle`, `BusWord`, `WordSerial`), so no `Hardware` type crosses the boundary (R-16-HWTYPE-2). `read_word` takes the word's position in the receive stream, which a driver checks against its own counter so that a word lost to a receiver overrun is noticed rather than silently skipped.

`ArincBusMocked provides ArincBus` is the provider this example binds: ordinary Brava that rotates through the six recorded labels and builds each word with the pure `A429.encode`, odd parity included. Two vertical-speed words arrive damaged — one with bad parity, one flagged No Computed Data — each announcing a 3,000 fpm dive in the middle of the cruise. The recorder declines to believe either, and the cruise continues undisturbed.

A real ARINC 429 card comes with a vendor driver DLL. A gateway may bind only the host-OS interfaces the implementation permits; an application-supplied native library runs in a separate process (R-16-CIF-1). A hardware build therefore binds a provider that exchanges words with the driver process, and the rest of the program does not change.

### Range types (§2)

Each physical quantity is a distinct range type:

```
type Altitude is -2000..60_000
type Airspeed is 0..500
type Heading is 0..359
```

The compiler treats these as distinct types — you cannot pass an `Altitude` where an `Airspeed` is expected. The runtime checks that values stay within bounds on every assignment. An altitude of 100,000 feet is not a runtime surprise; it is a range-check panic.

### Exhaustive case (§10.2)

The `case` statement on `FlightPhase` must handle all seven values. If a maintainer adds an eighth phase to the enum, every `case` in the programme becomes a compile error until the new branch is added. This is how brava prevents forgotten states.

### Groups with derived contracts (§4)

`Word`, `FlightParams`, and `FlightState` are **groups** (brava's record/struct). The `is Equatable, Formattable` clause auto-generates equality comparison and string formatting. Groups are value types — no pointers, no aliasing.

### Functional update with `from` (§4)

When a single parameter changes, `read_and_update` creates a new `FlightParams` by copying the old one and overriding one field:

```
return FlightParams(from current, altitude = decode_altitude(w))
```

This avoids mutation while remaining readable. The original `current` is unchanged.

### The `with` resource block (§15)

`main` uses `with sess: Session = ... end with` for deterministic cleanup. When the block exits — normally or via panic — `release(sess)` is called, which closes the bus channel. This is brava's equivalent of RAII or Python's `with` statement, using the `Releasable` contract.

### Result type for fallible operations (§5)

`start_session()` returns `Result(Session, String)`. The caller must `case` on `Ok` / `Err` — there is no way to silently ignore the error. This is enforced by the type system, not by convention.

### Bits for bit-field extraction (Standard)

ARINC 429 packs fields at odd bit widths. The decoder extracts each field from the 32-bit word as the exact quotient by `2 ** low` reduced modulo `2 ** width`, so the compiler proves each field fits its type, and sign-extends the 19-bit BNR data itself. A decoded value outside its physical range (an altitude past FL600) decodes to `NONE` and is ignored like an invalid word.

### Rebinding, not mutation

Values in brava are immutable; a local that changes — a loop accumulator, the running state in `main` — is rebound to a new value (`state = step_state(state, params)`). Nothing is shared, so every change is local and auditable.


## ARINC 429 in brief

ARINC 429 is the dominant avionics data bus standard for commercial aircraft. Each word is 32 bits:

| Bits | Field | Meaning |
|------|-------|---------|
| 31 | Parity | Odd parity over all 32 bits |
| 30–29 | SSM | Sign/Status Matrix — validity flag |
| 28–10 | Data | 19-bit payload (BNR or BCD encoded) |
| 9–8 | SDI | Source/Destination Identifier |
| 7–0 | Label | Equipment/parameter identifier |

The label field has a quirk: it is transmitted LSB-first, so the bits must be reversed to get the conventional label number. Label 204 octal (= 132 decimal) means barometric altitude. The `reverse_label` function handles this.

BNR (Binary Number Representation) encodes a scaled integer. The scaling depends on the label — altitude is 1 foot/bit, airspeed is 0.0625 knots/bit. The decoder functions in `FlightTypes` apply these scalings.


## The state machine

Seven phases, with simplified transition rules:

```
OnGround ──(speed ≥ 80 kt)──► TakeoffRoll
TakeoffRoll ──(alt ≥ 1500 ft, gear up)──► Climb
Climb ──(alt ≥ 10000 ft, VS near zero)──► Cruise
Cruise ──(VS ≤ -500 fpm)──► Descent
Descent ──(alt ≤ 3000 ft, gear down)──► Approach
Approach ──(alt ≤ 200 ft)──► Landing
Landing ──(speed < 30 kt)──► OnGround
```

There are also recovery transitions: rejected takeoff (back to `OnGround`), go-around from approach or landing (back to `Climb`), and level-off during descent (back to `Cruise`). A real system would use hysteresis and multiple confirming parameters; this example keeps the logic readable.


## What a real system would add

This is a teaching example. A production flight data recorder (per EUROCAE ED-112A / FAA TSO-C124b) would additionally handle:

- Multiple buses and hundreds of labels
- Time-stamped recording to crash-survivable non-volatile memory
- Continuous built-in test (CBIT) and fault logging
- DO-178C certification at Design Assurance Level A
- Analogue and discrete inputs beyond ARINC 429
- Data compression and frame synchronisation
- Independent power supply and underwater locator beacon

The point of the example is not to build a certifiable recorder. It is to show that brava's type system and purity model make the *logic* of such a system amenable to verification, even when the system as a whole is necessarily impure.


## Expected output

With the simulated bus (`ArincBusMocked`) the flight is the same every run:

```
OnGround -> TakeoffRoll  alt=0 spd=80 vs=0 gear=Down
TakeoffRoll -> Climb  alt=1800 spd=180 vs=2400 gear=Up
Climb -> Cruise  alt=11000 spd=280 vs=0 gear=Up
Cruise -> Descent  alt=10600 spd=250 vs=-1500 gear=Up
Descent -> Approach  alt=3000 spd=250 vs=-1500 gear=Down
Approach -> Landing  alt=200 spd=140 vs=-600 gear=Down
Landing -> OnGround  alt=0 spd=20 vs=0 gear=Down
7 phase transitions recorded
```
