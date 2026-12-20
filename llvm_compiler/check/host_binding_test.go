package check

import (
	"fmt"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

func TestHostBindingPolicy(t *testing.T) {
	const windows = "x86_64-pc-windows-msvc"
	const linux = "x86_64-unknown-linux-gnu"
	tests := []struct {
		name, target, library, entry string
		accept                       bool
	}{
		{"unspecified pair", windows, "l", "r", false},
		{"documented Windows pair", windows, "kernel32.dll", "GetTickCount", true},
		{"provider spelling", windows, "Kernel32.DLL", "GetTickCount64", true},
		{"unknown export on permitted provider", windows, "kernel32.dll", "UndefinedHostQuery", false},
		{"mismatched provider and export", windows, "crypt32.dll", "GetTickCount", false},
		{"Windows provider on Linux", linux, "kernel32.dll", "GetTickCount", false},
		{"Linux without dynamic loader", linux, "libc.so.6", "strlen", false},
		{"explicit runtime name", linux, "", "brava_rt_probe_ticks", true},
		{"unqualified host name", windows, "", "GetTickCount", false},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			src := fmt.Sprintf(`gateway GW is
    function ticks() return Integer is external %q %q
end GW
`, test.library, test.entry)
			file, pd := parse.Parse([]byte(src), "gw.brava")
			if diag.HasErrors(pd) {
				t.Fatal(pd)
			}
			cr := NewCheckResult()
			cr.TargetTriple = test.target
			pkg := parse.ProgramUnitPackage(file, "", "")
			scope, rd := Resolve(pkg, BuildUniverse(), cr)
			if diag.HasErrors(rd) {
				t.Fatal(rd)
			}
			got := CheckWithOptions(pkg, scope, cr, false)
			if test.accept {
				if diag.HasErrors(got) {
					t.Fatal(got)
				}
			} else if len(got) != 1 || got[0].Code != "E_HOST_BINDING" {
				t.Fatalf("want E_HOST_BINDING, got %v", got)
			}
		})
	}
}
