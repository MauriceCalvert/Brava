## 17.37 Logging

<!-- R-17-LOG-1, normal -->
`Logging` defines `Level` with `Debug`, `Info`, `Warning`, and
`Error`, and a `LogRecord` with `level` and `message` fields.
`register(deliver: function(LogRecord) impure panics any) return
LogScope` adds a sink to the calling task's registration list.
The function value is retainable under §11.7. A `with` statement owns
the `LogScope`. Its release restores the previous list. A child task
inherits the registrations present at its start (§13.2.5).

<!-- R-17-LOG-2, normal -->
`write(level: Level, message: String)` borrows a snapshot of the
calling task's list and calls each sink in registration order. An
empty list produces no output. If a sink panics, that panic propagates
through `write` and ends that delivery. Each call observes the
registration list present at its own entry.
