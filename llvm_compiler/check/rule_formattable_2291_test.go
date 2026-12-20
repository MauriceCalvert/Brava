package check

import (
	"strings"
	"testing"

	"bravac/diag"
)

func errorsWith(ds []diag.Diagnostic, code string) []string {
	var out []string
	for _, d := range ds {
		if d.Severity == diag.Error && d.Code == code {
			out = append(out, d.Message)
		}
	}
	return out
}

// TestFormattableDeclaredOnly: a class or group is Formattable only when it
// lists the contract (R-03-FSTR-2, R-06-BUILTIN-3, finding #2291): its
// interpolation and the prelude to_string of it are E_CONTRACT_MISSING
// otherwise; a class that declares it formats through its to_string.
func TestFormattableDeclaredOnly(t *testing.T) {
	const src = `type Small is 0..100

class Vault
public
    constructor Vault(value: Small) require none is
        secret = value
    end Vault
private
    secret: Small
end Vault

class Box is Formattable
public
    constructor Box(value: Small) require none is
        content = value
    end Box
    function to_string(b: Box) return String require none ensure none is
        return f"box{b.content}"
    end to_string
private
    content: Small
end Box

group Pair is
    left:  Small
    right: Small
end Pair

function show(v: Vault, b: Box, p: Pair) return String require none ensure none is
    return f"{v}" & to_string(v) & f"{b}" & to_string(b) & f"{p}"
end show
`
	got := errorsWith(runRecursionCheck(t, src), "E_CONTRACT_MISSING")
	if len(got) != 3 {
		t.Fatalf("want 3 E_CONTRACT_MISSING (Vault twice, Pair once), got %q", got)
	}
	for _, m := range got {
		if strings.Contains(m, "Box") {
			t.Errorf("Box declares Formattable, got %q", m)
		}
	}
}
