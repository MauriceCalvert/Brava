package check

import (
	"math/big"

	"bravac/parse"
)

// Default layouts of exact decimals and IEEE floats, and the `ieee`
// layout construct (R-16-LAYOUT-3, -4, -7).

// IeeeLayoutWidth is the width of a digits type's IEEE 754 bit pattern
// (R-16-LAYOUT-7): 32 (binary32) for 1..6 digits, 64 (binary64) for
// 7..15. A Hardware float names no digits type and has none.
func IeeeLayoutWidth(ft *TypeInfo) (int64, bool) {
	if ft == nil || ft.Kind != TkReal || ft.HardwareName != "" || !ft.HasRealBounds || ft.FloatDigits < 1 || ft.FloatDigits > 15 {
		return 0, false
	}
	if ft.FloatDigits <= 6 {
		return 32, true
	}
	return 64, true
}

// LayoutDecimalBounds is the stored span of a delta type's default layout
// (R-16-LAYOUT-7): lo..hi in units of its delta (the scale 10**-K).
func LayoutDecimalBounds(ft *TypeInfo) (*big.Int, *big.Int, bool) {
	if ft == nil || ft.Kind != TkDecimal || !ft.HasRealBounds {
		return nil, nil, false
	}
	lo, hi := ft.DecimalUnits()
	return lo, hi, true
}

// checkIeeeLine checks an `ieee` field (R-16-LAYOUT-4): a digits type,
// 32 bits for 1..6 digits and 64 bits for 7..15, with no other encoding.
func (c *checker) checkIeeeLine(d *parse.LayoutDecl, sp LayoutLineSpec, ft *TypeInfo) {
	if ft.Kind != TkReal {
		c.layoutErr(d, sp.Span, "%s: `ieee` applies to a digits type (R-16-LAYOUT-3)", sp.Name)
		return
	}
	want, ok := IeeeLayoutWidth(ft)
	if !ok {
		c.layoutErr(d, sp.Span, "%s: a Hardware float has no layout; place a digits type (R-16-LAYOUT-7)", sp.Name)
		return
	}
	if !sp.Ieee {
		c.layoutErr(d, sp.Span, "%s is a digits type: place it `%d bits ieee` (R-16-LAYOUT-3)", sp.Name, want)
		return
	}
	if sp.Width != want {
		c.layoutErr(d, sp.Span, "%s: an ieee field of a digits %d type is %d bits, not %d (R-16-LAYOUT-4)", sp.Name, ft.FloatDigits, want, sp.Width)
		return
	}
	if sp.Signed || sp.Offset != nil || sp.Scale != nil || sp.Varint || len(sp.Codes) > 0 {
		c.layoutErr(d, sp.Span, "%s: `ieee` takes no signed, offset, scale, varint or codes (R-16-LAYOUT-3)", sp.Name)
	}
}
