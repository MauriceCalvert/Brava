# ccsds.brava — CCSDS Satellite Telemetry

## What this example is

A CCSDS telemetry frame decoder that parses transfer frames from a satellite downlink, demultiplexes virtual channels, extracts space packets, and maps APIDs to instruments. Satellite configuration is loaded from XML matching the XTCE industry standard.


## Why this example exists

This is the feature obligation example for **yield/yield from** (lazy frame iteration), **flat_map** (flattening packets from multiple virtual channels), and the **Xml structured text parser** (configuration loading).

The example pairs with flight.brava as the aerospace duo — flight.brava handles avionics data buses (ARINC 429), ccsds.brava handles space data systems (CCSDS). Both use bit-packed headers parsed with `BitBuffer`, but with different field layouts and protocol layers. `BitBuffer` is the package of the `bit_buffer` example, reached through the library root `roots = Set("../bit_buffer")` in `manifest.brava` (R-14-MANIFEST-18).


## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `CcsdsTypes` | Yes (package, `CcsdsTypes/`) | SpacecraftId, Vcid, Apid, FrameHeader, PacketHeader, SatelliteConfig |
| 2 | `FrameParser` | Yes (package, `FrameParser/`) | Bit extraction for frame and packet headers |
| 3 | `PacketExtractor` | Yes (package, `PacketExtractor/`) | yield/yield from for lazy frame and packet iteration |
| 4 | `VcDemux` | Yes (package, `VcDemux/`) | flat_map for multi-channel packet extraction |
| 5 | `ConfigLoader` | Yes (package, `ConfigLoader/`) | Xml parser for satellite configuration |
| 6 | `main` | No (function, `ccsds.brava`) | Load config, print APID assignments |

Each package is a directory beside the program file (§12.6).


## brava features demonstrated

### yield / yield from for lazy iteration (S11)

```
function read_frames(data: List(Byte))
    yield TransferFrame is
    total: ByteLength = count(data)
    pos: ByteLength = 0
    while pos + TM_FRAME_LENGTH <= total
        frame_bytes: List(Byte) =
            slice(data, pos + 1..pos + TM_FRAME_LENGTH)
        yield parse_frame(frame_bytes)
        pos = pos + TM_FRAME_LENGTH
    end while
end read_frames

function extract_all_packets(raw: List(Byte))
    yield SpacePacket is
    for frame in read_frames(raw)
        yield from extract_packets(frame)
    end for
end extract_all_packets
```

Frames are yielded one at a time from the byte stream. `extract_all_packets` delegates to per-frame extraction via `yield from`, producing a flat stream of packets without materialising intermediate collections.

### flat_map for multi-channel flattening (S14)

```
function channel_packets(v: Vcid) return List(SpacePacket) is
    return packets_by_channel_from(all_frames, v)
end channel_packets
packets: List(SpacePacket) = flat_map(VCIDS, channel_packets)
```

Each virtual channel yields its own packets. `flat_map` combines them into a single list — the standard pattern for demultiplexing. The per-element function is a nested function that captures `all_frames` (§11.6), passed by name; `packets_by_channel` filters with a `.from(f).where(...)` chain (§9.6.3) and flattens the kept frames the same way. The target type `List(SpacePacket)` materialises the lazy pipeline.

### Xml structured text parser (S20.5)

```
result: ParseResult = Xml.parse(xml_source)
root: XmlElement = result.document.root
name: @String = attribute(root, "name")
for child in find_all_elements(root, "apid")
    ...
end for
```

Satellite configuration is loaded from XML, matching the industry-standard XTCE format. The `Xml` parser (§20.5) returns a `ParseResult` whose `errors` list records malformed input (it never panics); `attribute` returns `@String` (`NONE` when absent) and `find_all_elements` searches the subtree — enough to extract structured configuration data. `parse` is written `Xml.parse` because `Parse`, which `ConfigLoader` uses for `format_error`, exports a `parse` too (R-12-COLL-2). The numeric attributes (`scid`, `id`) are data, so they are read with `Discrete.try_parse(SpacecraftId, text)` / `Discrete.try_parse(Apid, text)`, which gives an `Err` for anything that is not a decimal integer of the type (R-17-SAFE-1); `Discrete.parse` serves strings the compiler can see (R-17-DISC-2).

### BitBuffer for protocol parsing

Frame and packet headers are bit-packed at odd widths:

```
scid: SpacecraftId = SpacecraftId(read_unsigned(data, 2, 10))
vc: Vcid = Vcid(read_unsigned(data, 12, 3))
```

Same pattern as flight.brava's ARINC 429 decoder, different protocol.

### Range types matching protocol fields (§2)

```
type SpacecraftId is 0..1023       # 10 bits
type Vcid is 0..7                  # 3 bits
type Apid is 0..2047               # 11 bits
type FrameCount is 0..255          # 8 bits
type SequenceCount is 0..16_383    # 14 bits
```


## CCSDS telemetry in brief

CCSDS (Consultative Committee for Space Data Systems) defines the standard layered protocol for space telemetry:

```
Transfer Frame (1115 bytes)
  +-- Virtual Channel (multiplexed, 0..7)
       +-- Space Packet (application data, variable length)
            +-- APID (instrument identifier, 0..2047)
```

### Transfer Frame Primary Header (6 bytes, 48 bits)

| Bits | Width | Field |
|------|-------|-------|
| 0-1 | 2 | Version (always 00) |
| 2-11 | 10 | Spacecraft ID |
| 12-14 | 3 | Virtual Channel ID |
| 15 | 1 | OCF Flag |
| 16-23 | 8 | Master Channel Frame Count |
| 24-31 | 8 | Virtual Channel Frame Count |
| 32-47 | 16 | First Header Pointer |

### Space Packet Primary Header (6 bytes, 48 bits)

| Bits | Width | Field |
|------|-------|-------|
| 0-2 | 3 | Version (always 000) |
| 3 | 1 | Packet Type (0=TM, 1=TC) |
| 4 | 1 | Secondary Header Flag |
| 5-15 | 11 | APID |
| 16-17 | 2 | Sequence Flags |
| 18-31 | 14 | Sequence Count |
| 32-47 | 16 | Data Length - 1 |


## Expected output

```
Satellite: SAT-1
Spacecraft ID: 42
APID assignments: 3
  APID 100: Camera — Visible imaging
  APID 200: Magnetometer — Magnetic field
  APID 300: GPS — Position and time

(In production, frames arrive from a ground station receiver)
Frame header format: 6 bytes, bit-packed per CCSDS 132.0-B-3
Packet header format: 6 bytes, bit-packed per CCSDS 133.0-B-2
```
