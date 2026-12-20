# game.brava — Game Entity System at 60 FPS

## What this example is

A game engine architecture with 100 entities, three concurrent tasks (physics, rendering, AI), and no shared mutable state. Physics owns the entity state, publishes immutable snapshots through channels at frame boundaries, and rendering and AI consume them independently.

The example runs for 10 seconds at 60 FPS with circle-circle collision detection, enemy AI that chases the player, and attack/damage mechanics.


## Why this example exists

This example confronts the claim that game engines are impossible without shared mutable state. The snapshot pattern — how real game engines (Unreal, Unity, id Tech) actually work — maps directly onto brava's concurrency model:

1. Physics OWNS the entity state as a mutable local. Updates happen in place.
2. At each frame boundary, the game loop PUBLISHES an immutable snapshot through a channel. One copy per frame, not one copy per entity update.
3. Rendering and AI RECEIVE the snapshot and read it. No locks. No races.

The arithmetic: 1000 entities x 64 bytes = 64 KB per snapshot. At 60 FPS = 3.8 MB/second. A modern CPU memcpys at 10-20 GB/second. The copy takes ~3 microseconds — 0.02% of a 16.7 ms frame budget.


## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `EntityTypes` (`EntityTypes/`) | Yes (package) | Entity, Vec2, WorldSnapshot, Command types |
| 2 | `Physics` (`Physics/`) | Yes (package) | Velocity, collision, command application — all mutable local |
| 3 | `Renderer` (`Renderer/`) | No (package, prints) | Reads immutable snapshots, prints frame info |
| 4 | `Ai` (`Ai/`) | Yes (package) | Analyses snapshots, returns command sequences |
| 5 | `GameLoop` (`GameLoop/`) | No (package) | Orchestrates three tasks via channels |
| 6 | `main` (`game.brava`) | No (function) | Creates entities, runs the game |


## brava features demonstrated

### The snapshot pattern (concurrency without shared mutable state)

Physics mutates entities in a mutable local. At frame boundaries, it publishes an immutable `WorldSnapshot` through a channel. Rendering and AI each receive from their own channel. No locks. No shared mutable state. No races.

### Channels as double buffers (S12.2)

```
snapshot_ch: Channel(WorldSnapshot) = channel(capacity = 1)
```

Capacity 1 means physics can be one frame ahead of rendering. If rendering is slow, physics blocks (back-pressure). If physics is slow, rendering waits. The channel IS the double buffer.

### Mutable parameters for in-place physics (S5.4)

```
function tick(mutable entities: List(Entity), ...)
function apply_velocity(mutable entities: List(Entity), ...)
function resolve_collisions(mutable entities: List(Entity))

tick(mutable entities, DT, commands)      # the list is on loan
entities[i] = Entity(from e, position = new_pos)
```

Physics functions take the entity list on loan (`mutable` at all three sites: binding, argument, parameter). Updates are rebindings (`entities[i] = ...`), guaranteed in place — no copies per entity, per collision, or per force application. The snapshot published at the frame boundary is a new list built from the mutable one: a `mutable` binding is never shared (R-00-MUTABLE-4).

### Tasks in a scope (S13.2)

Three concurrent tasks are started with `Task.start` inside one `TaskScope`: physics (producer), rendering (consumer), AI (consumer + command sender). Each runs independently. The only synchronisation is channel send/receive at frame boundaries. Physics marks its final snapshot `last = TRUE`; rendering and AI stop after receiving it, and `run` joins all three before the scope is released.

### Command channel for write-back

AI decisions must reach physics. The AI task sends `List(Command)` through a separate channel with `try_send` (never blocks; a batch is dropped if physics has not consumed the previous one). Physics polls with `try_receive` at the start of each frame. Commands are small groups — no snapshot-sized copies for write-back.

### Exhaustive case on entity commands (S7.4)

```
case cmd.kind is
    when MoveTo
        ...
    when Attack
        ...
    when Stop
        ...
    when Create
        ...
end case
```

Adding a new `CommandKind` without handling it is a compile error.


## Concurrency patterns summary

| Pattern | When to use | Cost |
|---------|-------------|------|
| Snapshot (this example) | One writer, multiple readers, periodic state | One copy per publish |
| Actor (owner task) | Shared resource with infrequent updates | One channel round-trip per op |
| Pipeline | Stream processing (audio, image, ETL) | One channel hop per stage |
| Fan-out / Fan-in | Parallel batch processing | Proportional to granularity |
| Gateway (escape hatch) | Sub-microsecond concurrent access required | Gateway call overhead; purity lost |


## The honest limitation

If you need multiple writers with sub-millisecond concurrent access and read-your-own-writes semantics on the same data structure — a lock-free concurrent hash map, for example — brava cannot express this. The solution is a gateway wrapping a C implementation. For game engines, this case rarely arises.


## Expected output

With `ClockMocked` bound by `manifest.brava` (virtual time: `sleep` advances the clock instantly, so the wall-clock column equals the simulated one):

```
=== Game loop (snapshot pattern) ===

Configuration: 100 entities, 600 frames @ 60 FPS
Three concurrent tasks: physics (writer), renderer (reader), AI (reader).
Renderer samples one line per simulated second of wall-clock time.

Render samples (one per simulated second):
  frame 0 sim=0ms real=0ms: 100 active entities
  frame 60 sim=960ms real=960ms: 100 active entities
  frame 120 sim=1920ms real=1920ms: 100 active entities
  frame 180 sim=2880ms real=2880ms: 100 active entities
  frame 240 sim=3840ms real=3840ms: 100 active entities
  frame 300 sim=4800ms real=4800ms: 99 active entities
  frame 360 sim=5760ms real=5760ms: 99 active entities
  frame 420 sim=6720ms real=6720ms: 99 active entities
  frame 480 sim=7680ms real=7680ms: 99 active entities
  frame 540 sim=8640ms real=8640ms: 99 active entities

Game complete (physics task published its last snapshot cleanly).
```
