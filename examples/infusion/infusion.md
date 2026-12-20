# infusion.brava — Medical Device Infusion Pump

## What this example is

An infusion pump rate controller with an alarm state machine. The pump manages drug delivery at a clinician-programmed rate, monitors sensor data (line pressure, air detection, volume, battery), and transitions between operating states (idle, priming, infusing, paused, alarming, completed).

The example configures a Morphine infusion at 3.0 mL/h, simulates a list of sensor readings including an occlusion event, and prints state transitions and alarms.


## Why this example exists

This is flight.brava applied to healthcare. The safety story is the same: range types encode physical limits, exhaustive case prevents forgotten states, pure control logic is fully testable without hardware. The difference is the domain vocabulary — dose rates instead of altitudes, occlusion alarms instead of flight phases.

The example also introduces union types for alarm variants and `require` preconditions for dose rate validation — two features that are natural fits for safety-critical medical software.


## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `DrugLibrary` | Yes (package) | Drug parameters: rate limits, thresholds, concentrations |
| 2 | `AlarmTypes` | Yes (package) | Union type for alarm variants with severity classification |
| 3 | `PumpTypes` | Yes (package) | State machine vocabulary: PumpState, SensorData, InfusionSettings |
| 4 | `RateController` | Yes (package) | Dose rate validation with `require` preconditions |
| 5 | `AlarmMonitor` | Yes (package) | Pure alarm detection from sensor data |
| 6 | `PumpMachine` | Yes (package) | State machine: `advance()` and `next_state_for()` |
| 7 | `main` | Yes (function) | Configure infusion, simulate readings, print transitions |

Each package is a directory beside `infusion.brava` (a package is a
directory, §12.6): `DrugLibrary/drug_library.brava`,
`AlarmTypes/alarm_types.brava`, and so on. `infusion.brava` holds the
`use` clauses and `main`.


## brava features demonstrated

### Union type for alarm variants (S5)

```
type Alarm is
    (Occlusion(line_pressure: Pressure, threshold: Pressure),
     AirInLine(detected_volume: AirVolume, threshold: AirVolume),
     DoseLimitExceeded(requested_rate: DoseRate, max_rate: DoseRate),
     EndOfInfusion(volume_delivered: Volume, volume_target: Volume),
     LowBattery(percent_remaining: Percent),
     UpstreamOcclusion(line_pressure: Pressure),
     DoorOpen)
```

Each alarm variant carries its own diagnostic payload. The `case` statement forces exhaustive handling — adding a new alarm type without updating `severity()` and `describe()` is a compile error.

### Require preconditions on dose rate bounds (S11)

```
function validate_rate(drug: DrugParams, requested: DoseRate) return DoseRate
    # the rate may not be below the drug's minimum
    require requested >= drug.rate_min
    # the rate may not exceed the drug's maximum
    require requested <= drug.rate_max
is
    return requested
end validate_rate
```

The preconditions are declarative, auditable, and impossible to bypass. A rate outside the drug's hard limits is refused at the API boundary.

### Range types as physical safety limits (S4.2)

```
type DoseRate is delta 0.1 0.0..999.9
type Volume is 0..9_999
type Pressure is 0..999
type AirVolume is 0..5_000
```

Each type's bounds encode the safe operating envelope. A dose rate of 2000 mL/h is a type error. A pressure of 1500 mmHg is a type error.

### Exhaustive case on pump states (S7.4)

```
case current is
    when Idle
        ...
    when Priming
        ...
    when Infusing
        ...
    when Paused
        ...
    when Alarming
        ...
    when Completed
        ...
end case
```

Every state is handled. Adding a seventh state without a branch is a compile error.

### Pure control logic

The alarm monitor and state machine are pure functions. `check_alarms` takes sensor data and drug parameters, returns a list of active alarms. `next_state_for` takes the current state, sensors, and alarms, returns the next state. Fully testable without hardware.


## What a real system would add

A production infusion pump (per IEC 60601-2-24) would additionally handle:

- Hardware sensor interfaces via gateway
- Continuous self-test and watchdog monitoring
- Dose error reduction system (DERS)
- Barcode scanning for drug/patient verification
- Wireless drug library updates
- Event logging to non-volatile storage
- Multi-channel concurrent infusions


## Expected output

```
=== Infusion pump controller ===

Programmed infusion:
  drug   : Morphine 1mg/mL
  rate   : 3.0 mL/h
  VTBI   : 100 mL
  occlusion threshold: 400 mmHg
  soft-limit check: OK (rate within clinical envelope)

Initial state: Idle

Operator action: prime line  -> state = priming

Sensor timeline (60-second intervals):
  step | pressure | volume | battery | state         | event
  -----+----------+--------+---------+---------------+-----------------------------
  1    | 60 mmHg | 1 mL   | 99%     | Infusing      | Priming -> Infusing
  2    | 70 mmHg | 2 mL   | 98%     | Infusing      | 
  3    | 80 mmHg | 3 mL   | 97%     | Infusing      | 
  4    | 90 mmHg | 4 mL   | 96%     | Infusing      | 
  5    | 100 mmHg | 5 mL   | 95%     | Infusing      | 
  6    | 450 mmHg | 5 mL   | 94%     | Alarming      | Infusing -> Alarming; ALARM [Critical] OCCLUSION: line pressure 450 mmHg exceeds threshold 400 mmHg
  7    | 80 mmHg | 6 mL   | 93%     | Paused      | Alarming -> Paused

Final state: Paused
```
