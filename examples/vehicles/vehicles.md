# vehicles.brava — Vehicle, MotorVehicle, Car

## What this example is

The textbook hierarchy `Vehicle` ← `MotorVehicle` ← `Car`, written the Brava
way: contracts for the "is-a" relation, classes for the data, composition
for reuse.

| Java | Brava |
|------|-------|
| `class Vehicle` | `contract Vehicle` (function signatures, no data) |
| `class MotorVehicle extends Vehicle` | `contract MotorVehicle is Vehicle` (adds `horsepower`) |
| `class Car extends MotorVehicle` | `class Car is MotorVehicle` |
| `void f(Vehicle v)` | `function f(v: T: Vehicle)` |

## Reading the code

- **Contracts** list signatures only (`require none` / `ensure none` as for
  any function). `contract MotorVehicle is Vehicle` composes: every
  `MotorVehicle` must also provide `wheels` and `name` (§6.3).
- **Classes** declare the contracts they satisfy on the `class … is` line, at
  the definition site (no retroactive conformance). State lives in the
  `private` zone, so a `Car`'s horsepower is a field of `Car`, never a
  superclass field.
- **Polymorphic code** takes `v: T: Vehicle`: the placeholder `T` stands for
  the argument's concrete type, and the compiler checks the body against the
  contract (R-07-PARAM-5). Each call is a direct call to that type's own
  functions: no vtable, no run-time type test.
- `describe_motor(v: T: MotorVehicle)` accepts a `Car` and rejects a
  `Bicycle` at compile time (`E_CONTRACT_MISSING`).
- **Name qualification.** Class functions live in the package's scope beside
  the contract's, so generic bodies write `Vehicles.name(v)`.

## Expected output

```
bicycle with 2 wheels
car with 4 wheels
car with 4 wheels and 150 hp
```

## Status

Builds and runs; the output is the three lines above. Imported classes,
composed contracts and class arguments are all supported, so `main` calls the
generics directly and `Car` lists only `MotorVehicle`.

## Which tool for which job

| Need | Use |
|------|-----|
| One function over many types, open to new types | contract + `T: Contract` |
| A closed set of kinds with a `List` of mixed values | union type + exhaustive `case` |
| Reusing another type's state and behaviour | a field, plus forwarding functions |
