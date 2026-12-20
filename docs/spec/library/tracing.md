## 17.38 Tracing

<!-- R-17-TRACE-1, normal -->
`Tracing.start(name: String) return SpanScope` pushes a `Span` with
that name onto the calling task's diagnostic context. A `with`
statement owns the scope. Its release restores the previous context.
`stack() return List(Span)` gives the outermost-to-innermost context
and `current() return @Span` gives its innermost span, or `NONE` for an
empty context. The child snapshot follows §13.2.5.
