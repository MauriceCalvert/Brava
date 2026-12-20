package check

import "bravac/parse"

// ruleStepZero enforces R-10-STEP-3: a literal `step 0` is a
// compile-time error. A zero stride would produce an infinite loop.
// The runtime variant (step value derived at run-time) is left to
// Stage 5; this rule only fires on integer-literal zero.
func (c *checker) ruleStepZero(f *parse.ForStmt) {
	if f.Step == nil {
		return
	}
	lit, ok := f.Step.(*parse.IntLiteral)
	if !ok {
		return
	}
	// Cheap zero detection: strip underscores and any leading sign,
	// then check whether the digits all read as zero.
	text := lit.Text
	if len(text) > 0 && (text[0] == '+' || text[0] == '-') {
		text = text[1:]
	}
	allZero := len(text) > 0
	for i := 0; i < len(text); i++ {
		if text[i] == '_' {
			continue
		}
		if text[i] != '0' {
			allZero = false
			break
		}
	}
	if allZero {
		c.errorf(lit.Span, "E_RANGE",
			"`step 0` is a compile-time error; a zero stride would loop forever")
	}
}
