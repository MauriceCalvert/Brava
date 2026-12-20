package lower

// defaultSinkBudgetMicroseconds is a sink's time budget when the
// registration names none: 5 seconds (R-15-SINK-15, §15.9.3).
const defaultSinkBudgetMicroseconds = "5000000"

// durationMicroseconds returns the count of microseconds of a Clock
// Duration (a SinkOptions or register budget, R-15-REG-2) through Clock's
// own total_microseconds, so the runtime gets the budget as one integer.
// The checker requires the value to be a Duration, which needs `use Clock`.
func (l *lowerer) durationMicroseconds(v value) string {
	e, ok := l.knownFuncs["Duration_total_microseconds"]
	if !ok || e.mangled == "" {
		panic("sink budget: Clock.total_microseconds is not linked (the checker requires a Clock Duration)")
	}
	d := coerce(l.b, v, "ptr")
	r := l.b.FreshReg()
	l.b.Emit("%s = call i64 %s(ptr %s)", r, e.mangled, d)
	return r
}
