package check

import "testing"

// TestGenericModularLiteralPoints: a placeholder of the contract Modular
// that only `n * S` literals are given for has no type on the circle (finding
// #2892, R-02-MOD-8); one typed argument fixes it.
func TestGenericModularLiteralPoints(t *testing.T) {
	const decls = `
unit Packet as "pkt"
scale Serial unit Packet modulo 65_536 * Packet
type Sequence is 0..65_535 scale Serial
function is_news(last: T: Modular, candidate: T) return Boolean require none ensure none is
    return nearest(last, to = candidate) > 0
end is_news
`
	wrap := func(body string) string {
		return decls + "function main() require none ensure none is\n" + body + "end main\n"
	}
	for _, ok := range []string{
		"    last: Sequence = 65_530 * Serial\n    news: Boolean = is_news(last, 4 * Serial)\n",
		"    first: Sequence = 1 * Serial\n    second: Sequence = 2 * Serial\n    news: Boolean = is_news(first, second)\n",
	} {
		if errs, _, _ := modCheck(t, wrap(ok)); len(errs) != 0 {
			t.Errorf("a typed argument fixes the placeholder: %v", errs)
		}
	}
	wantModSrc(t, wrap("    news: Boolean = is_news(0 * Serial, 32_768 * Serial)\n"), "E_CONTRACT_MISSING", "number literal", "bind the point")
}
