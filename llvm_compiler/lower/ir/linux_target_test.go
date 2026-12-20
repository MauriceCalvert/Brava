package ir

import (
	"strings"
	"testing"
)

// A Linux target is an ELF module: the System V datalayout (`m:e`
// mangling), not the COFF one (`m:w`); the default target is unchanged.
func TestModuleDataLayoutByTarget(t *testing.T) {
	linux := NewModuleWithConfig("m", ModuleConfig{Target: "x86_64-unknown-linux-gnu"})
	if !strings.Contains(linux.DataLayout, "m:e") || strings.Contains(linux.DataLayout, "m:w") {
		t.Errorf("linux datalayout %q: want ELF mangling m:e", linux.DataLayout)
	}
	win := NewModule("m")
	if win.Triple != "x86_64-pc-windows-msvc" || !strings.Contains(win.DataLayout, "m:w") {
		t.Errorf("default module %q %q: want the Windows target", win.Triple, win.DataLayout)
	}
}
