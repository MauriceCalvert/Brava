# pid.brava — PID Servo Controller

## What this example is

A PID position controller for a two-axis servo motor. The controller reads encoder position and velocity from hardware, computes a torque command using a pure PID control law, and writes the command as a PWM duty cycle. The control loop runs at 1 kHz for 5 seconds, switching setpoints halfway through.


## Why this example exists

This is the feature obligation example for **contracts** (swappable control laws), **approximate reals** (control loop arithmetic), and a **hardware boundary of `is separate` slots** (encoder read, PWM write).

The purity boundary is clean: the slots read sensors and writes actuators, but the control law between them is pure. A PID controller can be swapped for an LQR or model-predictive controller by implementing the same `Controller` contract — no changes to the servo loop.


## Structure

| Section | Name | Where | Pure? | Purpose |
|---------|------|-------|-------|---------|
| 1 | `ServoHw` | `ServoHw/` | No (separate slots) | Encoder read, PWM write, drive enable/disable |
| 1 | `ServoHwMocked` | `ServoHwMocked/` | Yes (provider) | Simulated drive bound by `manifest.brava` |
| 2 | `ServoTypes` | `ServoTypes/` | Yes (package) | Angle, AngularRate, Torque, PidGains, ControllerState |
| 3 | `Controller` | `ControlLaw/` | — (contract) | Swappable control law interface |
| 4 | `PidController` | `PidController/` | Yes (package) | PID control law with anti-windup |
| 5 | `Axis`, `open` | `pid.brava` | No | Managed axis with Releasable, sensor read, torque write |
| 6 | `main` | `pid.brava` | No (function) | Two-axis control loop at 1 kHz |


## brava features demonstrated

### Contract for swappable control laws (S6.6)

```
contract Controller is
    function compute(ctrl: Controller,
                         state: ControllerState,
                         measured_position: Angle,
                         measured_velocity: AngularRate,
                         setpoint: Setpoint,
                         dt: TimeStep)
            return Torque, ControllerState
end Controller
```

`Pid` implements `Controller`. A different controller (LQR, model-predictive, feedforward) would implement the same contract. The servo loop code doesn't change.

### Approximate reals for control arithmetic (S4.5)

```
type Angle is digits 15 -360.0..360.0
type Torque is digits 15 -1.0..1.0
type Gain is digits 15 -999.0..999.0
```

Control signals are inherently approximate. IEEE double (`digits 15`) is the right representation — exact decimal would be misleading for values that come from noisy sensors and go to PWM outputs.

### Range types as physical limits (S4.2)

```
type Torque is digits 15 -1.0..1.0
```

The torque command is normalised to +/-1.0, matching the motor's physical capability. A torque of 2.0 on a motor that can deliver 1.0 is a type error.

### Hardware boundary as `is separate` slots (§12.14, §16.3)

```
package ServoHw is
    ...
    function read_encoder(handle: ServoHandle) return EncoderCount
        panics  none
        require none
        ensure  none
        is separate
    ...
end ServoHw
```

The servo vendor's driver is a native library the application supplies,
and such code runs in a separate process (R-16-CIF-1): no gateway in the
program binds it. The drive's operations are slots instead, and
`manifest.brava` chooses their provider:

```
providers = List(ProviderBinding(consumer = "Clock", provider = "ClockWindows"),
                 ProviderBinding(consumer = "ServoHw", provider = "ServoHwMocked"))
```

`ServoHwMocked` is a drive whose motor is held at rest by its brake: the
encoder reads zero whatever the loop writes, so the controller sees a
constant error and the anti-windup limit gets a workout. A hardware build
binds a provider that forwards each slot to a driver host process. The
application source is the same in both builds. Every slot takes and
returns Brava ranges (`ServoHandle`, `EncoderCount`, `PwmDuty`,
R-16-HWTYPE-2), and the driver's invalid-handle sentinel is kept out of
`ServoHandle`'s range, so `open_axis` returns `@ServoHandle`. Everything
between `read_encoder` and `write_pwm` is pure brava code.

### Pure PID computation

The PID output is computed without side effects:

```
P = Kp * error
I = Ki * clamp(integral + error * dt)
D = Kd * (error - prev_error) / dt
output = clamp(P + I + D)
```

Anti-windup clamping prevents the integral term from growing unbounded when the output is saturated.

### Functional state threading

Controller state (integral sum, previous error) is passed in and returned from each `compute` call (the `Pid` value itself holds only the immutable gains and the anti-windup limit) — the same pattern as the audio oscillator phase. There is no mutable global and no closure capture.

### Releasable for hardware cleanup (S10.5)

```
with axis: Axis = Axis(result.value, ENCODER)
    ...
end with
```

`open` returns `Result(ServoHandle, String)` — the plain handle — and the
`Ok` arm moves it straight into an `Axis` owned by the `with`: a
`Releasable` value's only owners are a `with` binding, a `Releasable`
field or collection, or a value in transit (R-15-WITH-3), so it is not
carried inside a `Result` payload.

When the block exits, `release(axis)` disables the drive and closes the hardware handle.


## PID control in brief

PID (Proportional-Integral-Derivative) is the most widely used feedback controller:

- **P** (proportional): output proportional to current error. Reduces error but doesn't eliminate steady-state offset.
- **I** (integral): output proportional to accumulated error over time. Eliminates steady-state offset but can cause overshoot.
- **D** (derivative): output proportional to rate of change of error. Dampens oscillations but amplifies noise.

Anti-windup clamps the integral term to prevent it from growing unbounded when the output is saturated (e.g., motor at full torque but still far from setpoint).


## Expected output

With the simulated drive (`ServoHwMocked`) the motor never moves, so the
first log line shows the full error and the torque saturated at 1.0:

```
t=0ms pos=0.00 err=90.00 torque=1.0000
Setpoint changed to -45.0
Control loop complete
```
