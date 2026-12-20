package main

import (
	"path/filepath"
	"testing"
)

func TestProveOptionalUnionMapPayload(t *testing.T) {
	src := filepath.Join(t.TempDir(), "optional_union.brava")
	writeFile(t, src, `use Collections, Memory

type LineCount is 0..MAX_LENGTH
type EnvMode is (Inherit, Extend(extra: Map(String, String)))

function lines(mode: @EnvMode) return LineCount require none ensure none is
    if not mode?
        return 0
    end if
    total: LineCount = 0
    case mode is
        when Extend
            for key, val in mode.extra
                total += 1
            end for
        when Inherit
            return 0
    end case
    return total
end lines

function main() require none ensure none is
end main
`)
	libs := filepath.Join("..", "..", "..", "standard_source")
	if err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: libs}); err != nil {
		t.Fatal(err)
	}
}
