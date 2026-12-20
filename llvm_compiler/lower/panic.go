package lower

import (
	"fmt"
	"strings"
)

// runtimePanicCatalogue is the §15.6 closed set of group names from
// which every compiler-emitted runtime panic site must draw
// (R-15-CAT-1, R-15-CAT-2). Adding an entry is a spec change.
// emitPanicMsg validates against this set so an ad-hoc panic string
// surfaces as a Go-level panic during bravac build / test rather
// than leaking into user-visible compile output. Finding #72 step 1.
var runtimePanicCatalogue = map[string]bool{
	"RangeOverflow":     true,
	"DivisionByZero":    true,
	"IndexOutOfRange":   true,
	"EmptyCollection":   true,
	"StepZero":          true,
	"AllocationFailure": true,
	"AssertError":       true,
	"ChannelClosed":     true,
	"GatewayError":      true,
	"SinkTimeout":       true,
	"SinkReleaseFailed": true,
	"TaskCancelled":     true,
	"Deadlock":          true,
	// Resource-class groups raised by the statement form
	// `panic Panic.StackExhausted()` / `panic Panic.DuplicateKey()`
	// (R-15-CAT-6); a handler `when StackExhausted` dispatches on them.
	"StackExhausted": true,
	"DuplicateKey":   true,
}

// emitPanicMsg emits a runtime panic with the given message. The
// message must be either a §15.6 catalogue group name on its own or
// such a name followed by `:` and a descriptive suffix (for
// compiler-internal stubs whose detail aids debugging). Anything
// else trips a Go-level panic at compile time so the regression
// surfaces during bravac build / test. Finding #72 step 1.
func (l *lowerer) emitPanicMsg(msg string) {
	leading := msg
	if i := strings.Index(msg, ":"); i >= 0 {
		leading = msg[:i]
	}
	if !runtimePanicCatalogue[leading] {
		panic(fmt.Sprintf(
			"lower: panic message %q does not start with a §15.6 catalogue name "+
				"(finding #72; the catalogue is closed — adding a new kind is a spec change)",
			msg))
	}
	r := l.staticString(msg).reg
	l.emitRaise("void @brava_rt_panic(ptr %s, i64 0)", r)
	l.b.Emit("unreachable")
}
