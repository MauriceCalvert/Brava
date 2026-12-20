package lower

import (
	"fmt"
	"os"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// The shadow build (phase P4 of docs/implement/rc_migration_plan.md): every function of
// the unit (user and standard library, nested functions included) is built
// into the ownership IR, completed by the insertion pass and checked by the
// independent validator, then discarded. The lowering does not read it:
// it feeds -oir-coverage (the per-function census) and -oir-export (the
// W4 agreement test's Lean export), both analysis only.
//
// A builder refusal is recorded with its reason and never raised; an
// inconsistency between insertion and the validator on a built function
// is a compiler defect and panics (the #222 pattern: a lowering
// diagnostic would be dropped). BRAVA_OIR_RECORD=1 records such a failure
// instead, for coverage runs.

// ShadowRecord is one function's record of the shadow build.
type ShadowRecord struct {
	Unit      string   `json:"unit"`
	Func      string   `json:"func"`
	Offset    int      `json:"offset,omitempty"`
	Accepted  bool     `json:"accepted"`
	Refused   string   `json:"refused,omitempty"`
	Instrs    int      `json:"instrs,omitempty"`
	Copies    int      `json:"copies,omitempty"`
	Drops     int      `json:"drops,omitempty"`
	Edges     int      `json:"panic_edges,omitempty"`
	Blocks    int      `json:"blocks,omitempty"`
	Poly      int      `json:"poly,omitempty"`
	Validator []string `json:"validator,omitempty"`
	BuildNs   int64    `json:"build_ns"`
	InsertNs  int64    `json:"insert_ns"`
	ValidNs   int64    `json:"validate_ns"`
}

// ShadowReport is the outcome of one unit's shadow build.
type ShadowReport struct {
	Unit    *oir.Unit
	Records []ShadowRecord
	Funcs   []*oir.Func // the accepted functions, in Records order
}

// BuildShadow builds, completes and validates the OIR of every function
// of pkg. It reads pkg and cr only.
func BuildShadow(pkg *parse.Package, cr *check.CheckResult) *ShadowReport {
	return buildShadow(pkg, cr, os.Getenv("BRAVA_OIR_RECORD") != "")
}

// BuildShadowRecording is BuildShadow recording a validator failure in the
// function's record instead of panicking (-oir-coverage).
func BuildShadowRecording(pkg *parse.Package, cr *check.CheckResult) *ShadowReport {
	return buildShadow(pkg, cr, true)
}

func buildShadow(pkg *parse.Package, cr *check.CheckResult, record bool) *ShadowReport {
	name := pkg.DirPath
	if pkg.IsProgramUnit && len(pkg.Files) > 0 {
		name = pkg.Files[0].Name
	}
	if pkg.Name != "" && !pkg.IsProgramUnit {
		name = pkg.Name
	}
	bl := oir.NewBuilder(name, cr)
	fds := oir.Functions(pkg)
	bl.ComputeCaptures(fds)
	rep := &ShadowReport{Unit: bl.U}
	for _, fd := range fds {
		r := ShadowRecord{Unit: name, Func: fd.Name.Name, Offset: fd.Span.Start}
		t0 := oirClock()
		fn, err := bl.Build(fd, bl.Enclosing(fd))
		r.BuildNs = oirClock() - t0
		if err != nil {
			r.Refused = err.(*oir.Refusal).Reason
			rep.Records = append(rep.Records, r)
			continue
		}
		t1 := oirClock()
		if err := oir.Insert(bl.U, fn); err != nil {
			r.InsertNs = oirClock() - t1
			r.Refused = err.Error()
			rep.Records = append(rep.Records, r)
			continue
		}
		r.InsertNs = oirClock() - t1
		t2 := oirClock()
		vs := oir.Validate(bl.U, fn)
		r.ValidNs = oirClock() - t2
		if len(vs) > 0 {
			for _, v := range vs {
				r.Validator = append(r.Validator, v.String())
			}
			if !record {
				panic(fmt.Sprintf("oir: shadow: the validator rejects %s.%s after insertion (an insertion/validator inconsistency): %s\n%s",
					name, fd.Name.Name, strings.Join(r.Validator, "; "), fn.Dump()))
			}
			if d := os.Getenv("OIR_DUMP"); d != "" && d == fd.Name.Name {
				os.Stderr.WriteString(strings.Join(r.Validator, "\n") + "\n" + fn.Dump())
			}
			r.Refused = "validator"
			rep.Records = append(rep.Records, r)
			continue
		}
		st := fn.Count()
		r.Accepted = true
		r.Instrs, r.Copies, r.Drops, r.Edges, r.Blocks = st.Instrs, st.Copies, st.Drops, st.PanicEdges, st.Blocks
		r.Poly = fn.Poly
		rep.Records = append(rep.Records, r)
		rep.Funcs = append(rep.Funcs, fn)
		bl.U.Funcs = append(bl.U.Funcs, fn)
		if d := os.Getenv("OIR_DUMP"); d != "" && d == fd.Name.Name {
			os.Stderr.WriteString(fn.Dump())
		}
	}
	return rep
}

// exportOIR builds the OIR of the unit being lowered a second time and
// writes its Lean export to -oir-export (the W4 agreement test's input).
func exportOIR(pkg *parse.Package, cr *check.CheckResult, opts Options) {
	rep := BuildShadow(pkg, cr)
	path := strings.ReplaceAll(opts.OIRExport, "{unit}", sanitizeUnit(rep.Unit.Name))
	path = strings.ReplaceAll(path, "{pid}", strconv.Itoa(os.Getpid()))
	if data, n, _ := oir.ExportLean(rep.Unit, rep.Funcs, 3); n > 0 {
		os.WriteFile(path, data, 0o644)
	}
}

func sanitizeUnit(s string) string {
	var sb strings.Builder
	for _, r := range s {
		if r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' {
			sb.WriteRune(r)
		} else {
			sb.WriteByte('_')
		}
	}
	return sb.String()
}
