package scan

import (
	"testing"
	"unicode"

	"bravac/nfc"
)

// TestUnicodeEditionPinned keeps the two Unicode tables the compiler
// judges literals by on one edition (§17.3, R-03-OPS_PURE-2): the general
// category behind unicode.IsPrint (R-03-LITERAL-4) comes from the Go
// toolchain, the NFC tables (R-03-LITERAL-5) from package nfc. A
// toolchain upgrade that moves unicode.Version must move the pin (and
// regenerate nfc/tables.go, and update docs/spec/library/stringops.md §17.3).
func TestUnicodeEditionPinned(t *testing.T) {
	if unicode.Version != nfc.UnicodeVersion {
		t.Fatalf("unicode.Version = %s, nfc.UnicodeVersion = %s: the literal checks would judge by two Unicode editions",
			unicode.Version, nfc.UnicodeVersion)
	}
	if nfc.UnicodeVersion != "15.0.0" {
		t.Fatalf("nfc.UnicodeVersion = %s; docs/spec/library/stringops.md §17.3 pins 15.0.0", nfc.UnicodeVersion)
	}
}
