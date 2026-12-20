# modbus.brava — Industrial Automation / SCADA

## What this example is

A Modbus TCP client that connects to a PLC, scans for responding devices, and polls holding registers at a fixed interval (five polls, one second apart). The protocol is simple (request bytes, response bytes), the parsing is pure, and the poll loop uses `sleep` to pace reads.

The example reads temperature, pressure, and flow rate registers from an industrial controller and prints decoded values.


## Why this example exists

Modbus is the lingua franca of industrial automation — simple, ubiquitous, and unchanged since 1979. This example demonstrates brava in a SCADA context: a provider-bound package for TCP sockets, pure packet construction and parsing, `with`/`Releasable` for connection cleanup, and an optional result for device discovery.


## Structure

The example is a directory, `modbus/`: the program file `modbus.brava`, a `manifest.brava`, and one directory per package (the namespace is the source tree, §12.6).

| Section | Name | Where | Pure? | Purpose |
|---------|------|-------|-------|---------|
| 1 | `Tcp`, `TcpMocked` | `Tcp/`, `TcpMocked/` | No (`is separate` slots and their provider) | TCP socket: connect, one request/response exchange, close |
| 2 | `ModbusTypes` | `ModbusTypes/` | Yes (package) | UnitId, RegisterAddress, CoilAddress, FunctionCode, MbapHeader, Request/Response, ErrorCode |
| 3 | `ModbusProtocol` | `ModbusProtocol/` | Yes (package) | Pure packet construction and parsing |
| 4 | `Connection`, `open`, `find_first_device` | `modbus.brava` | No (class + functions) | Typed TCP wrapper with Releasable, device scanning |
| 5 | `ProcessTypes` | `ProcessTypes/` | Yes (package) | Temperature, Pressure, FlowRate — decoded register values |
| 6 | `main`, `monitor` | `modbus.brava` | No (functions) | Connect, scan, poll loop with sleep |

`Tcp` declares the socket operations as `is separate` slots (§12.14), and code names its members qualified (`Tcp.connect`, `Tcp.Socket`). Modbus TCP is request/response, so one slot, `transact`, sends a request frame and returns the reply. Every signature uses Brava types: named ranges (`Socket`, `PortNumber`, `ByteCount`, `TimeoutMs`), `String` and `List(Byte)`, never `Hardware` types (R-16-HWTYPE-2).

The build manifest binds the slots' provider (R-12-IMPL-5). This example binds `TcpMocked`, a simulated PLC that answers as unit 3 at `192.168.1.100:502` and echoes each request's MBAP header, and `ClockMocked`, so `sleep` advances virtual time: the program runs instantly, without a network, and its output is deterministic. A production build binds a provider gateway over the platform socket API with `is external "lib" "sym"` bindings and `ClockWindows`; the application source is the same. A short-form `is external` names a Brava runtime function, and one the runtime does not provide is a compile error (R-16-CIF-10).


## brava features demonstrated

### An optional result for device discovery (§8)

```brava
for unit in candidates
    if responds(conn, unit)
        return unit
    end if
end for
return NONE
```

Scans a list of unit IDs and returns the first that responds to a diagnostic read. The result is an `@UnitId`: present if a device was found, `NONE` if none responds. The caller tests it with `if not device?` and then uses it as a `UnitId`.

### sleep for poll interval (§13)

```brava
sleep(milliseconds(POLL_INTERVAL_MS))
```

The poll loop sleeps between register reads. This is the standard SCADA polling pattern — fixed-interval reads, not event-driven. `sleep` and `milliseconds` are `Clock`'s (§17.14): `milliseconds` takes any integer count, so the `PollInterval` value goes in as it is, and the manifest binds the `ClockWindows` provider that waits in real time.

### with/Releasable for connection cleanup (§15.4)

```brava
with conn: Connection = Connection(result.value, HOST, PORT)
    monitor(conn)
end with
```

The TCP connection is closed on all exit paths. `Connection` implements `Releasable`, and its `release()` calls `Tcp.close()` on the socket. `open` returns a `Result(Tcp.Socket, String)`. The socket is wrapped in a `Connection` only inside the `when Ok` branch, where the `with` binding owns it.

A Releasable class is never copied (R-07-TEMPLATE-3), so the connection does not hold the transaction counter. The poll loop owns the transaction ID and advances it with `next_transaction`. Each request passes its ID to `read_holding_registers(conn, txn, unit, start, quantity)`.

### Distinct range types for register vs. coil addresses (§2)

```brava
type RegisterAddress is 0..65_535
type CoilAddress is 0..65_535
```

Same numeric range, distinct types. You cannot pass a `RegisterAddress` where a `CoilAddress` is expected.

### Pure packet parsing

`build_read_holding` constructs a request byte list. `parse_read_holding_response` decodes the response, and `parse_header` and `validate_response` check the MBAP header. All are pure — fully testable without a PLC. Byte splitting and joining use `Math.quotient` and `Math.remainder` on named ranges. List positions are 1-based: header bytes 1..7, function code at 8, data from 9.

The Modbus exception code on the wire (1..6, 10, 11) maps to the `ErrorCode` enumeration (`IllegalFunction`, `IllegalDataAddress`, …, `GatewayTargetFailed`) through a `case`.

### Result type for fallible operations (§5)

Opening a connection, reading registers and parsing a response all return `Result`. The caller must handle both `Ok` and `Err` in an exhaustive `case`.


## Modbus TCP in brief

Modbus TCP wraps classic Modbus RTU in a TCP envelope:

| Field | Bytes | Purpose |
|-------|-------|---------|
| Transaction ID | 2 | Echoed in response for matching |
| Protocol ID | 2 | Always 0x0000 for Modbus |
| Length | 2 | Remaining byte count |
| Unit ID | 1 | Slave address (1..247) |
| Function Code | 1 | 3 = read holding registers |
| Data | variable | Request/response payload |

Function code 3 (read holding registers) is the most common operation in SCADA: read N 16-bit values starting at a given address.


## Expected output

With `TcpMocked` and `ClockMocked` bound by `manifest.brava`:

```
Found device at unit ID 3
T=21.8 C P=4.5 bar Q=1225
T=22.1 C P=4.5 bar Q=1250
T=22.4 C P=4.5 bar Q=1275
T=22.7 C P=4.5 bar Q=1300
T=23.0 C P=4.5 bar Q=1325
```
