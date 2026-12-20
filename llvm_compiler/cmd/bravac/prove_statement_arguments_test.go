package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestProveStatementCallArgumentFacts(t *testing.T) {
	for _, tc := range []struct {
		name string
		call string
		bad  bool
	}{
		{"value", "consume(arg(position))", false},
		{"loan", "consume_loan(mutable counter, arg(position))", false},
		{"out_of_bounds", "consume(arg(position + 1))", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := filepath.Join(t.TempDir(), "statement_arguments.brava")
			writeFile(t, src, `use Args
use File

type Tally is 0..10

function main() require none ensure none is
    mutable counter: Tally = 0
    for position in 1..arg_count()
        `+tc.call+`
    end for
end main

function consume(path: OsName) require none ensure none is
    _ = path
end consume

function consume_loan(mutable counter: Tally, path: OsName) require none ensure none is
    counter = 0
    _ = path
end consume_loan
`)
			err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
			if tc.bad {
				if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "arg") {
					t.Fatalf("%v, want E_UNPROVEN for arg's precondition", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}
