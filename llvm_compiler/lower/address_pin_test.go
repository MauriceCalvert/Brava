package lower

import (
	"os"
	"regexp"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// addressPinSource is a gateway of the standard library's shape (finding
// #2157): a packed byte buffer whose address `buffer_data` returns is read
// by native code after the call that yields the address.
const addressPinSource = `use Collections
use Io

gateway AddressPin is
    use Collections
    use Hardware

    function byte_buffer(capacity: Hardware.Int64) return List(Byte)
        is external "" "brava_rt_net_bytes_new"
    function buffer_data(data: List(Byte)) return Hardware.Pointer
        is external "" "brava_rt_net_bytes_data"
    function load_octet(at: Hardware.Pointer) return Hardware.Uint8
        is intrinsic "brava.load_byte"

    function address_as_argument() return Byte require none ensure none is
        payload: List(Byte) = byte_buffer(Hardware.Int64(64))
        return Byte(load_octet(buffer_data(payload)))
    end address_as_argument

    function address_then_read() return Byte require none ensure none is
        payload: List(Byte) = byte_buffer(Hardware.Int64(64))
        raw: Hardware.Pointer = buffer_data(payload)
        other: List(Byte) = byte_buffer(Hardware.Int64(64))
        seen: Hardware.Uint8 = load_octet(raw)
        Io.print_line(f"other {count(other)}")
        return Byte(seen)
    end address_then_read
end AddressPin

function main() require none ensure none is
    Io.print_line(f"{AddressPin.address_as_argument()} {AddressPin.address_then_read()}")
end main
`

// TestAddressPinKeepsBufferPastNativeRead: the buffer whose address a
// binding returned is released after the native read of that address,
// never between the call that yields it and the read (R-16-ADDR-1).
func TestAddressPinKeepsBufferPastNativeRead(t *testing.T) {
	ir := compileStdlibSource(t, addressPinSource)
	if os.Getenv("ADDRESS_PIN_DUMP") != "" {
		t.Log(ir)
	}
	for _, fn := range []string{"address_as_argument", "address_then_read"} {
		body := irFunction(t, ir, fn)
		read := strings.Index(body, "load i8, ptr")
		if read < 0 {
			t.Fatalf("%s: no native read in\n%s", fn, body)
		}
		drop := regexp.MustCompile(`call [^\n]*@brava_held_release`).FindStringIndex(body)
		if drop == nil {
			t.Fatalf("%s: no release of the buffer in\n%s", fn, body)
		}
		if drop[0] < read {
			t.Fatalf("%s: the buffer is released before the native read of its address:\n%s", fn, body)
		}
	}
}

// TestAddressOfTemporaryRefused: the address of a value no binding holds
// would be freed under the native read at once; the compiler refuses it
// (R-16-ADDR-1).
func TestAddressOfTemporaryRefused(t *testing.T) {
	src := strings.Replace(addressPinSource, "        payload: List(Byte) = byte_buffer(Hardware.Int64(64))\n        return Byte(load_octet(buffer_data(payload)))",
		"        return Byte(load_octet(buffer_data(byte_buffer(Hardware.Int64(64)))))", 1)
	if src == addressPinSource {
		t.Fatal("the source did not change")
	}
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	if cd := check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, true); diag.HasErrors(cd) {
		t.Fatalf("check errors:\n%s", diag.Report(cd, []byte(src)))
	}
	out, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", Options{})
	if out != "" || len(errs) != 1 || !strings.Contains(errs[0], "address-of-temporary") {
		t.Fatalf("want the refusal of the temporary's address, got %d bytes and %q", len(out), errs)
	}
}

// irFunction is the text of the definition whose name ends in name.
func irFunction(t *testing.T, ir, name string) string {
	t.Helper()
	re := regexp.MustCompile(`(?m)^define [^\n]*@[\w.]*` + name + `\(`)
	loc := re.FindStringIndex(ir)
	if loc == nil {
		t.Fatalf("no definition of %s", name)
	}
	end := strings.Index(ir[loc[0]:], "\n}\n")
	if end < 0 {
		t.Fatalf("unterminated definition of %s", name)
	}
	return ir[loc[0] : loc[0]+end]
}
