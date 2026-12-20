package lower

import (
	"bravac/parse"
)

// Handler dispatch on the panic payload's type (R-15-TRY-2/3/4/9).
//
// A `try` / `with` handler binds the caught payload to its panic variable
// (`when panic(e)`); `case e is when Oops … when Panic.StackExhausted …
// when others … end case` selects an arm by the payload's *type*, not by
// comparing values. The runtime records each panic's type name
// (brava_rt_panic_typed for a typed payload, brava_rt_panic_user for a
// `panic "msg"` String, the message's leading token for a catalogue
// panic); the handler saves that state at entry (savePanicState) and each
// arm tests it:
//
//   - `when X` / `when Pkg.X` — brava_rt_panic_state_is(state, "X"), on
//     the bare name (the checker keys the union by bare names too);
//   - `when others` — brava_rt_panic_state_catchable(state): a user
//     payload or a resource-class catalogue panic, never a logic panic
//     (R-15-TRY-4: it catches failures, not bugs);
//   - no arm matched — a `try` handler re-raises the saved panic
//     unchanged (R-15-TRY-9); a `with` handler falls through, since the
//     `with` re-raises after its releases anyway (R-15-WITH-15).

// panicStateSize is the byte size of a brava_rt_panic_save_state buffer
// (panic_state.brava: value, info, kind, sink snapshot, type).
const panicStateSize = 1072 // (+1064: owned, panic_state.brava)

// panicPatternName returns the bare type name a handler `when` value
// names: `Oops`, `Panic.StackExhausted` → "StackExhausted".
func panicPatternName(v parse.Expr) string {
	switch x := v.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		return x.Member.Name
	}
	return ""
}

// bravaStringConst materialises a Brava String holding text.
func (l *lowerer) bravaStringConst(text string) string {
	r := l.staticString(text).reg
	return r
}
