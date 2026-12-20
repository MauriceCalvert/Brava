# power.brava — Smart Grid Meter Aggregator

## What this example is

A smart meter aggregator that monitors multiple electricity meters concurrently, computes demand statistics via pure reductions, and drives a grid state machine through four states: `Normal`, `Peak`, `Curtailment` and `Outage`.

The example detaches five meter reading tasks, collects readings with timeouts, and prints state transitions and periodic status over `ITERATIONS` polling rounds (3 as written).


## Why this example exists

This is the feature obligation example for **reduce** (demand aggregation), **select with timeout** (multi-meter polling), and **Task.detach/Channel** (concurrent meter reads).

The example exercises all three concurrency mechanisms in one system: detached tasks for meter reading, channels for data delivery, and select with timeout for fault-tolerant polling. The pure reduction for demand aggregation contrasts with the mutable-accumulator approach.

It also shows a hardware boundary that speaks only Brava types: the meter operations are `is separate` slots whose provider the manifest selects, and every reading arrives as `@Voltage`, `@Current`, and so on.


## Structure

The example is a directory, `power/`: the program file `power.brava`, a `manifest.brava`, and one directory per package (the namespace is the source tree, §12.6).

| Section | Name | Where | Pure? | Purpose |
|---------|------|-------|-------|---------|
| 1 | `GridTypes` | `GridTypes/` | Yes (package) | Voltage, Current, Power, Frequency, the *Total sum types, MeterReading, DemandSummary, GridState |
| 2 | `DemandAggregation` | `DemandAggregation/` | Yes (package) | Pure reduce for total power, average voltage/frequency |
| 3 | `GridMachine` | `GridMachine/` | Yes (package) | State machine: Normal/Peak/Curtailment/Outage |
| 4 | `MeterHw` | `MeterHw/` | No (separate slots) | Hardware interface for meter reads |
| 4 | `MeterHwMocked` | `MeterHwMocked/` | Yes (provider) | Simulated meters bound by `manifest.brava` |
| 5 | `meter_loop`, `spawn_meter`, `collect_readings` | `power.brava` | No (functions) | Detach meter tasks, collect with select + timeout |
| 6 | `main` | `power.brava` | No (function) | Detach meters, poll loop, state machine |

Code outside `MeterHw` names its members qualified (`MeterHw.open_meter`, `MeterHw.MeterHandle`).


## brava features demonstrated

### reduce for demand aggregation (§17.2)

```brava
total_power: PowerTotal = readings.from(reading)
    .select(reading.power)
    .reduce(PowerTotal(0.0), add_power)
```

Total power demand is computed as a fold over meter readings. There is no mutable accumulator. The reduction function `add_power(acc: PowerTotal, p: Power) return PowerTotal` is a pure two-argument function.

The sum has its own wider type, because five meters at up to 100 kW each exceed one meter's `Power` range. Voltage and frequency are folded the same way into `VoltageTotal` and `FrequencyTotal`. Each average is rounded back to its domain type: `round(total_voltage / VoltageTotal(n), to = Voltage, mode = HalfEven)`.

### select with timeout for multi-meter polling (§13.3)

```brava
select
    when reading: MeterReading = receive(ch)
        readings = append(readings, reading)
    when timeout(deadline)
        # Meter didn't respond in time. Skip it.
end select
```

The aggregator waits for each meter channel with a timeout (`deadline: Duration`). If a meter fails or is slow, the system continues with available data rather than blocking indefinitely.

The current compiler does not implement `select` yet (`E_SELECT_UNIMPLEMENTED`). This is the example's one remaining check error; the rest of the program checks clean.

### Task.detach / Channel for concurrent meter reads (§13.2)

```brava
with root: TaskScope = Task.scope()
    ...
    Task.detach(parent, meter_loop, handle, meter_id,
        interval_ms, output, token)
    ...
end with
```

`meter_loop` runs one meter in its own detached task:

```brava
while TRUE
    exit when is_cancelled(token)
    ...
    send(output, MeterReading(...))
    sleep(milliseconds(interval_ms))
end while
```

Each task reads hardware and sends readings through a channel. The main loop collects readings from all channels. The tasks belong to the `root` scope, which kills and joins them when it is released.

### A hardware boundary of separate slots (§12.14, §16.3)

```brava
package MeterHw is
    ...
    function read_voltage(h: MeterHandle) return @Voltage
        panics  none
        require none
        ensure  none
        is separate
    ...
end MeterHw
```

The meter driver is a native library the application supplies, and such
code runs in a separate process (R-16-CIF-1): no gateway in the program
binds it. Its operations are slots, and `manifest.brava` chooses their
provider. This build binds `MeterHwMocked`, a bus of steady 230 V, 50 Hz
meters drawing 10 A each; a hardware build binds a provider that asks a
driver host process for each reading. The application source is the same
in both builds.

The slots take and return Brava types (R-16-HWTYPE-2). A provider narrows
the device's raw values with the total `T'try(x)` (R-16-EXT-3): a NaN, an
infinity or an out-of-range value becomes `NONE`, and `meter_loop` skips
that sample. `open_meter` returns `@MeterHandle` the same way: the
driver's all-ones "no meter" value never becomes a handle.

### Range types for electrical quantities (§2)

```brava
type Voltage is digits 4 0.0..500.0
type Current is digits 4 0.0..200.0
type Power is digits 6 -100_000.0..100_000.0
type Frequency is digits 4 45.0..65.0
```

Each type's range matches the physical domain. Power can be negative (export to grid from solar panels). The frequency range covers both 50 Hz and 60 Hz grids with tolerance. These are approximate (`digits`) types, so groups holding them derive `Formattable` but not `Equatable`.

### Exhaustive case on grid states (§10)

```brava
case current is
    when Normal
        ...
    when Peak
        ...
    when Curtailment
        ...
    when Outage
        ...
end case
```

Adding a fifth grid state without handling it is a compile error.

### Hysteresis in state transitions

The state machine uses different thresholds for entering and leaving states:

- Enter peak at 50 kW, return to normal below 40 kW (hysteresis prevents oscillation)
- Enter curtailment at 80 kW, return to peak below 50 kW
- Outage on simultaneous undervoltage and underfrequency, recovery when both restore

### CancelToken for shutdown (§13)

All meter tasks check `is_cancelled(token)` each iteration. When the main loop completes, it calls `cancel(token)` and all meter tasks exit cleanly. Leaving the `with root` block then releases the task scope.


## Grid state machine

```
Normal --(demand >= 50kW)--> Peak
Peak --(demand >= 80kW)--> Curtailment
Peak --(demand < 40kW)--> Normal
Curtailment --(demand < 50kW)--> Peak
any --(low V + low Hz)--> Outage
Outage --(V + Hz restored)--> Normal
```
