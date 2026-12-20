package facts

import (
	"fmt"
	"strings"
)

// InstructionSet is the x86-64 instruction set a build targets (B2,
// docs/spec/design/llvm_facts_design.md section 8): the build manifest's `instruction_set`
// (R-14-MANIFEST-23). Every level includes FMA: `llvm.fma` (Math's fused
// multiply-add) is an instruction there, and a level without it would
// make it a call of the C library's fma, which a Brava image never links
// (D-RC-19).
type InstructionSet string

const (
	// Level3 is x86-64 microarchitecture level 3 (the x86-64 psABI's
	// x86-64-v3: AVX2, FMA, BMI1/2, F16C, LZCNT, MOVBE), the default.
	Level3 InstructionSet = "Level3"
	// AvxFma is SSE4.1 with AVX and FMA, without AVX2 or BMI: the set
	// every build targeted before F5, for processors older than level 3.
	AvxFma InstructionSet = "AvxFma"
)

// DefaultInstructionSet is the level a build targets when its manifest
// names none (operator decision 2026-12-17).
const DefaultInstructionSet = Level3

// features are each level's LLVM target features: what llc and opt are
// given and every definition carries as "target-features". Level3 spells
// out x86-64-v3's features (no `target-cpu`: a CPU name brings its
// scheduling model too, which changes code the facts do not ask for,
// design 8).
var features = map[InstructionSet]string{
	Level3: "+64bit,+cmov,+cx8,+fxsr,+mmx,+nopl,+sse,+sse2,+x87," + // level 1
		"+cx16,+sahf,+popcnt,+crc32,+sse3,+ssse3,+sse4.1,+sse4.2," + // level 2
		"+avx,+avx2,+bmi,+bmi2,+f16c,+fma,+lzcnt,+movbe,+xsave", // level 3
	AvxFma: "+sse4.1,+fma", // (+fma implies +avx in LLVM)
}

// ParseInstructionSet reads a level's name ("" is the default).
func ParseInstructionSet(s string) (InstructionSet, error) {
	if s == "" {
		return DefaultInstructionSet, nil
	}
	for k := range features {
		if strings.EqualFold(s, string(k)) {
			return k, nil
		}
	}
	return "", fmt.Errorf("instruction set %q: Level3 or AvxFma", s)
}

// Target is a build's target record (B2): its triple and instruction set,
// and the LLVM features that follow from the set.
type Target struct {
	Triple string
	Set    InstructionSet
}

// Features is the target's LLVM feature string.
func (t Target) Features() string {
	f, ok := features[t.Set]
	if !ok {
		panic("facts: an instruction set with no features: " + string(t.Set))
	}
	return f
}

// Mattr is llc's and opt's `-mattr=` argument for the target.
func (t Target) Mattr() string { return "-mattr=" + t.Features() }
