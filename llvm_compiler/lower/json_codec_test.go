package lower

import (
	"os"
	"strings"
	"testing"
)

// TestJsonCodecReadsInline: the JSON codec's lowering (json_codec.go) reads
// the tape's words and counts a list through the inline helpers (seqAt,
// seqCount), never through a runtime accessor (rt_accessors.go). The guard
// in emitRTCallAssign panics on such a call, so a codec that calls one
// aborts the compile of every program that decodes or encodes a type
// (R-17-JSON-8, R-02-MOD-7); this catches it without compiling one.
func TestJsonCodecReadsInline(t *testing.T) {
	src, err := os.ReadFile("json_codec.go")
	if err != nil {
		t.Fatal(err)
	}
	text := string(src)
	for name, what := range runtimeAccessors {
		for _, call := range []string{"@brava_rt_" + name + "(", "@brava_rt_" + name + ".nr("} {
			if strings.Contains(text, call) {
				t.Errorf("json_codec.go calls the runtime accessor brava_rt_%s (%s): emit the inline read", name, what)
			}
		}
	}
}
