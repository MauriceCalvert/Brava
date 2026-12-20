package ir

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"

	"bravac/lower/facts"
)

// The validator (docs/spec/design/llvm_facts_design.md 5.3, check 1): each promise a line
// carries is compared with what the line itself shows, independently of
// the lowerer that placed it. It runs, with the lint, in every build
// (Module.Lint) and panics naming the line and the rule broken.
//
// Rules over instructions:
//   - `inbounds` sits on a getelementptr; R1 only in the runtime unit; the
//     static-layout fact (Typed) only on an address inside a global.
//   - an alignment sits on a load, store, atomicrmw or cmpxchg and is at
//     most the ABI alignment of the accessed type (so mode `none`, which
//     keeps it, promises nothing a typed access does not already);
//   - `nuw` from Width sits on an add or mul of iN whose operands' value
//     bits (a zext's source width, or an earlier widened add's or mul's
//     bound) give a result below 2^N: an add needs max(a,b)+1 bits, a mul
//     a+b;
//   - a fact names a row of the design's table (facts.ClassOf knows it).
//   - `!tbaa` names the header or payload tag on an access of that
//     region (tbaa.go), outside the runtime unit.
//   - no line outside the runtime unit names a denied runtime function
//     (Module.Denied: an accessor of a layout the compiler builds, whose
//     read is inline instructions, lower/rt_accessors.go).
// Rules over signatures: the status slot's promises sit on a `ptr`
// parameter named %p6.st; C1 `noalias` on a `ptr` parameter only outside
// the runtime unit; R1 `noalias` only on a `ptr` result.

var (
	vAccess = regexp.MustCompile(`^\s*(?:%[-\w.$]+\s*=\s*)?(load|store|atomicrmw|cmpxchg)\b(?:\s+volatile)?\s+(.*)$`)
	vZext   = regexp.MustCompile(`^\s*(%[-\w.$]+)\s*=\s*zext\s+i(\d+)\s`)
	vArith  = regexp.MustCompile(`^\s*(%[-\w.$]+)\s*=\s*(add|mul)\s+nuw\s+i(\d+)\s+(\S+),\s*(\S+)\s*$`)
)

// abiAlign is the ABI alignment of a first-class type on the targets
// Brava builds for (x86-64 datalayouts), 0 for one the validator does not
// size (an aggregate).
func abiAlign(ty string) int {
	switch ty {
	case "i1", "i8":
		return 1
	case "i16":
		return 2
	case "i32", "float":
		return 4
	case "i64", "ptr", "double":
		return 8
	case "i128", "fp128", "x86_fp80":
		return 16
	}
	return 0
}

// accessType is the type a load, store, atomicrmw or cmpxchg reads or
// writes.
func accessType(op, rest string) string {
	f := strings.Fields(strings.ReplaceAll(rest, ",", " "))
	switch op {
	case "load", "store":
		if len(f) > 0 {
			return f[0]
		}
	case "atomicrmw":
		// atomicrmw <op> ptr %p, <ty> %v
		for i := 0; i+1 < len(f); i++ {
			if f[i] == "ptr" && i+2 < len(f) {
				return f[i+2]
			}
		}
	case "cmpxchg":
		// cmpxchg ptr %p, <ty> %cmp, <ty> %new
		for i := 0; i+1 < len(f); i++ {
			if f[i] == "ptr" && i+2 < len(f) {
				return f[i+2]
			}
		}
	}
	return ""
}

// validateLine checks one line's promise references; zext holds the
// value bits of the function's zero-extensions (register → source width)
// and of the widened adds and muls checked so far.
func (m *Module) validateLine(line string, zext map[string]int) error {
	refs := Refs(line)
	if len(refs) == 0 {
		return nil
	}
	plain := Plain(line)
	code := strings.TrimSpace(plain)
	if i := strings.Index(code, " ; "); i >= 0 {
		code = code[:i]
	}
	for _, r := range refs {
		if !knownFact(r.Why) {
			return fmt.Errorf("promise %q rests on %q, no row of the design's table", r.Text, r.Why)
		}
		switch {
		case r.Text == "inbounds":
			if !strings.Contains(code, "getelementptr inbounds") {
				return fmt.Errorf("inbounds off a getelementptr")
			}
			if r.Why == facts.R1 && !m.Runtime {
				return fmt.Errorf("inbounds on R1 outside the runtime unit")
			}
			if r.Why == facts.Typed && !strings.Contains(code, "ptr @") {
				return fmt.Errorf("inbounds over a static layout on an address not inside a global")
			}
		case strings.HasPrefix(r.Text, "align "):
			n, err := strconv.Atoi(strings.TrimPrefix(r.Text, "align "))
			if err != nil {
				return fmt.Errorf("alignment %q", r.Text)
			}
			mm := vAccess.FindStringSubmatch(code)
			if mm == nil {
				return fmt.Errorf("alignment off an access")
			}
			if r.Why == facts.Typed {
				if a := abiAlign(accessType(mm[1], mm[2])); a != 0 && n > a {
					return fmt.Errorf("align %d above the ABI alignment %d of the accessed type", n, a)
				}
			}
		case strings.HasPrefix(r.Text, "!nonnull "), strings.HasPrefix(r.Text, "!noundef "):
			mm := vAccess.FindStringSubmatch(code)
			if mm == nil || mm[1] != "load" {
				return fmt.Errorf("%s off a load", r.Text)
			}
			if strings.HasPrefix(r.Text, "!nonnull ") && !strings.Contains(code, "= load ptr, ") {
				return fmt.Errorf("!nonnull on a load of no pointer")
			}
			if !strings.HasSuffix(r.Text, " "+m.emptyNode()) {
				return fmt.Errorf("%s names no empty node", r.Text)
			}
		case r.Text == "nuw" && r.Why == facts.Width:
			mm := vArith.FindStringSubmatch(code)
			if mm == nil {
				return fmt.Errorf("widened nuw off an add or mul")
			}
			w, _ := strconv.Atoi(mm[3])
			var bits [2]int
			for i, op := range mm[4:6] {
				if !strings.HasPrefix(op, "%") {
					c, err := strconv.ParseUint(op, 10, 64)
					if err != nil {
						return fmt.Errorf("widened nuw on operand %s", op)
					}
					for c > 0 {
						bits[i]++
						c >>= 1
					}
					continue
				}
				b, ok := zext[op]
				if !ok {
					return fmt.Errorf("widened nuw on %s, whose width is not known", op)
				}
				bits[i] = b
			}
			need := bits[0] + bits[1]
			if mm[2] == "add" {
				need = max(bits[0], bits[1]) + 1
			}
			if need > w {
				return fmt.Errorf("widened nuw needs %d bits, above i%d", need, w)
			}
			// the result's bound, for a later widened add or mul
			zext[mm[1]] = need
		}
	}
	return nil
}

func knownFact(f facts.Fact) bool {
	switch f {
	case facts.L1, facts.L2, facts.L3, facts.L4, facts.L5, facts.L6, facts.I1, facts.C1, facts.C4, facts.C5,
		facts.C6, facts.C7, facts.C8, facts.V1, facts.B1, facts.B2, facts.B3, facts.R1, facts.Typed, facts.Width, facts.Naked, facts.CountedLoop:
		return true
	}
	return false
}

// validateSig checks a signature's promises.
func (m *Module) validateSig(s Signature) error {
	for i, p := range s.Params {
		for _, pr := range p.Promises {
			switch {
			case pr.Why() == facts.L5 && (p.Type != "ptr" || (p.Name != "" && p.Name != "%p6.st") || i != 0):
				return fmt.Errorf("the status slot's %s on parameter %d (%s %s)", pr.Text(), i, p.Type, p.Name)
			case pr.Why() == facts.C1 && (p.Type != "ptr" || m.Runtime):
				return fmt.Errorf("C1 noalias on parameter %d (%s) of a unit where C1 does not hold", i, p.Type)
			}
		}
	}
	for _, pr := range s.RetPromises {
		if pr.Text() == "noalias" && s.Ret != "ptr" {
			return fmt.Errorf("noalias on a %s result", s.Ret)
		}
	}
	return nil
}

// validateFn runs the validator over a function, panicking on the first
// broken rule.
func (m *Module) validateFn(fn *Function) {
	if err := m.validateSig(fn.Sig); err != nil {
		panic(fmt.Sprintf("ir: validator: %s: %v", fn.Sig.Name, err))
	}
	zext := map[string]int{}
	for _, blk := range fn.Blocks {
		for _, ln := range blk.Lines {
			if mm := vZext.FindStringSubmatch(ln); mm != nil {
				w, _ := strconv.Atoi(mm[2])
				zext[mm[1]] = w
			}
		}
	}
	allocas := map[string]bool{}
	defs := map[string]string{}
	for _, blk := range fn.Blocks {
		for _, ln := range blk.Lines {
			if mm := vAlloca.FindStringSubmatch(ln); mm != nil {
				allocas[mm[1]] = true
			}
			tbaaDefs(defs, ln)
		}
	}
	var labels []string
	var blocks [][]string
	for _, blk := range fn.Blocks {
		for _, ln := range blk.Lines {
			if err := m.validateLoadSource(ln, allocas); err != nil {
				panic(fmt.Sprintf("ir: validator: %s: %v: %s", fn.Sig.Name, err, strings.TrimSpace(Plain(ln))))
			}
			if err := m.validateLine(ln, zext); err != nil {
				panic(fmt.Sprintf("ir: validator: %s: %v: %s", fn.Sig.Name, err, strings.TrimSpace(Plain(ln))))
			}
			if err := m.validateTbaa(ln, defs); err != nil {
				panic(fmt.Sprintf("ir: validator: %s: %v: %s", fn.Sig.Name, err, strings.TrimSpace(Plain(ln))))
			}
			if err := m.validateDenied(ln); err != nil {
				panic(fmt.Sprintf("ir: validator: %s: %v: %s", fn.Sig.Name, err, strings.TrimSpace(Plain(ln))))
			}
		}
		labels, blocks = append(labels, blk.Label), append(blocks, blk.Lines)
	}
	if err := m.validateUnreachable(fn.Sig.Name, isNaked(fn), labels, blocks); err != nil {
		panic(fmt.Sprintf("ir: validator: %s: %v", fn.Sig.Name, err))
	}
	if err := m.validateChecks(labels, blocks); err != nil {
		panic(fmt.Sprintf("ir: validator: %s: %v", fn.Sig.Name, err))
	}
	if err := validateCounters(labels, blocks); err != nil {
		panic(fmt.Sprintf("ir: validator: %s: %v", fn.Sig.Name, err))
	}
}

// RaiseMark ends a call the lowerer makes as a raise (a runtime raise
// entry, C5), through every pass to the printed text.
const RaiseMark = "; p6.raise"

// CheckPassesKey and CheckFailsKey are the metadata keys of the
// failure-weight hints of a check branch (5.2) whose true edge passes, or
// fails: only the check emitter writes them.
const (
	CheckPassesKey = "check.passes"
	CheckFailsKey  = "check.fails"
)

// validateChecks checks each check branch (5.2): its failure edge fails,
// a block that raises, ends the process, or reads @brava.proven (a
// ProofGuarded check, 7.3).
func (m *Module) validateChecks(labels []string, blocks [][]string) error {
	pass, fail := m.Meta.keyed[CheckPassesKey], m.Meta.keyed[CheckFailsKey]
	if pass == "" && fail == "" {
		return nil
	}
	at := map[string]int{}
	for i, l := range labels {
		at[l] = i
	}
	hinted := func(t, node string) bool {
		if node == "" {
			return false
		}
		i := strings.Index(t, "!prof "+node)
		if i < 0 {
			return false
		}
		rest := t[i+len("!prof "+node):]
		return rest == "" || rest[0] == ','
	}
	failing := func(lines []string) bool {
		for _, ln := range lines {
			t := strings.TrimSpace(ln)
			if strings.HasSuffix(t, RaiseMark) || strings.Contains(t, "@brava_rt_fatal") ||
				strings.Contains(Plain(t), "load i1, ptr @brava.proven") {
				return true
			}
		}
		return false
	}
	for i, lines := range blocks {
		for _, ln := range lines {
			t := strings.TrimSpace(Plain(ln))
			if !strings.HasPrefix(t, "br i1 ") {
				continue
			}
			side := -1
			switch {
			case hinted(t, pass):
				side = 1
			case hinted(t, fail):
				side = 0
			default:
				continue
			}
			ls := labelsIn(t)
			if len(ls) != 2 {
				return fmt.Errorf("a check branch that is not two-way (block %s): %s", labels[i], t)
			}
			j, ok := at[ls[side]]
			if !ok || !failing(blocks[j]) {
				return fmt.Errorf("a check branch whose failure edge %s fails nowhere (block %s): %s", ls[side], labels[i], t)
			}
		}
	}
	return nil
}

// validateUnreachable checks each `unreachable` of one function (its
// blocks' labels and lines) by the fact it cites (3.3): C6 right after a
// call of a function that never returns (m.NoReturn: the runtime's C6
// functions, the unit's own, the C8 entries), or first in a block whose
// one way in is a `br` right after such a call; C8 in a C8 entry's own
// definition; Naked in a naked function; C7 anywhere (modes none and
// check make it a fatal call). An `unreachable` citing nothing is the
// lint's.
func (m *Module) validateUnreachable(name string, naked bool, labels []string, blocks [][]string) error {
	plain := make([][]string, len(blocks))
	preds := map[string][]int{}
	for i, lines := range blocks {
		for _, ln := range lines {
			if t := strings.TrimSpace(Plain(ln)); t != "" && !strings.HasPrefix(t, ";") {
				plain[i] = append(plain[i], t)
			}
		}
		if n := len(plain[i]); n > 0 {
			for _, s := range labelsIn(plain[i][n-1]) {
				preds[s] = append(preds[s], i)
			}
		}
	}
	afterNoReturn := func(prev string) bool {
		c := calleeOf(prev)
		return c != "" && m.NoReturn[c]
	}
	for i, lines := range blocks {
		k := -1
		for _, ln := range lines {
			if t := strings.TrimSpace(Plain(ln)); t != "" && !strings.HasPrefix(t, ";") {
				k++
			}
			for _, r := range Refs(ln) {
				if r.Text != "unreachable" {
					continue
				}
				switch r.Why {
				case facts.V1:
					// first in a block every way into which is a branch
					// on @brava.proven (a ProofGuarded check, 7.3)
					p := preds[labels[i]]
					ok := k == 0 && len(p) > 0
					for _, q := range p {
						ok = ok && provenBranch(plain[q], labels[i])
					}
					if !ok {
						return fmt.Errorf("an unreachable resting on V1 that no branch on @brava.proven guards (block %s)", labels[i])
					}
				case facts.C7:
				case facts.Naked:
					if !naked {
						return fmt.Errorf("an unreachable resting on a naked body in a function that is not naked")
					}
				case facts.C8:
					if !facts.ForeignNoReturn[name] {
						return fmt.Errorf("an unreachable resting on C8 outside a C8 entry's definition")
					}
				case facts.C6:
					ok := k > 0 && afterNoReturn(plain[i][k-1])
					if !ok && k == 0 {
						if p := preds[labels[i]]; len(p) == 1 {
							pl := plain[p[0]]
							n := len(pl)
							ok = n >= 2 && strings.HasPrefix(pl[n-1], "br label %") && afterNoReturn(pl[n-2])
						}
					}
					if !ok {
						prev := "(first in its block)"
						if k > 0 {
							prev = plain[i][k-1]
						}
						return fmt.Errorf("an unreachable resting on C6 that follows no call of a function that never returns (block %s, after %s)", labels[i], prev)
					}
				default:
					return fmt.Errorf("an unreachable resting on %s", r.Why)
				}
			}
		}
	}
	return nil
}

// provenBranch reports whether a block's plain lines end with a branch on
// a value loaded from @brava.proven whose true edge is label.
func provenBranch(lines []string, label string) bool {
	n := len(lines)
	if n < 2 {
		return false
	}
	var cond, to string
	if _, err := fmt.Sscanf(lines[n-1], "br i1 %s label %%%s", &cond, &to); err != nil {
		return false
	}
	cond, to = strings.TrimSuffix(cond, ","), strings.TrimSuffix(to, ",")
	if to != label {
		return false
	}
	for _, l := range lines[:n-1] {
		if l == cond+" = load i1, ptr @brava.proven" {
			return true
		}
	}
	return false
}

// labelsIn are the labels a terminator names.
func labelsIn(t string) []string {
	var out []string
	for rest := t; ; {
		i := strings.Index(rest, "label %")
		if i < 0 {
			return out
		}
		rest = rest[i+len("label %"):]
		j := 0
		for j < len(rest) && rest[j] != ',' && rest[j] != ' ' && rest[j] != ']' {
			j++
		}
		out = append(out, strings.Trim(rest[:j], `"`))
		rest = rest[j:]
	}
}

// calleeOf is the direct callee of a call line ("" for none).
func calleeOf(t string) string {
	if i := strings.Index(t, " = "); i > 0 && strings.HasPrefix(t, "%") {
		t = t[i+3:]
	}
	for _, p := range []string{"tail ", "musttail ", "notail "} {
		t = strings.TrimPrefix(t, p)
	}
	if !strings.HasPrefix(t, "call ") {
		return ""
	}
	at := strings.Index(t, " @")
	if at < 0 {
		return ""
	}
	rest := t[at+1:]
	if strings.HasPrefix(rest, `@"`) {
		if k := strings.Index(rest[2:], `"`); k >= 0 {
			return rest[:k+3]
		}
		return ""
	}
	if k := strings.IndexByte(rest, '('); k > 0 {
		return rest[:k]
	}
	return ""
}

// vAlloca is a register an `alloca` defines.
var vAlloca = regexp.MustCompile(`^\s*(%[-\w.$]+) = alloca `)

// validateLoadSource checks a load's metadata promises against where its
// address comes from (design 5.3): never a frame slot (an alloca of the
// function), whose contents start unset and are nulled after a move
// (L1's scope).
func (m *Module) validateLoadSource(line string, allocas map[string]bool) error {
	for _, r := range Refs(line) {
		if !strings.HasPrefix(r.Text, "!nonnull ") && !strings.HasPrefix(r.Text, "!noundef ") {
			continue
		}
		if p := accessPointer(Plain(line)); p == "" || allocas[p] {
			return fmt.Errorf("%s on a load from a frame slot or an unknown address", r.Text)
		}
	}
	return nil
}

// emptyNode is the module's `!{}` node a load's !nonnull and !noundef name
// ("" when none is registered).
func (m *Module) emptyNode() string {
	return m.Meta.keyed["empty"]
}

// vSymbol is a global symbol a line names.
var vSymbol = regexp.MustCompile(`@[-\w.$]+`)

// validateDenied refuses, outside the runtime unit, a line that names a
// denied runtime function (Module.Denied): a call of it, or its address.
func (m *Module) validateDenied(line string) error {
	if m.Runtime || len(m.Denied) == 0 || !strings.Contains(line, "@brava_rt_") {
		return nil
	}
	for _, sym := range vSymbol.FindAllString(Plain(line), -1) {
		if what, ok := m.Denied[sym]; ok {
			return fmt.Errorf("%s reads a layout the compiler builds (%s): its read is inline, never a runtime call", sym, what)
		}
	}
	return nil
}

// A counted loop's increment (K1, design 2.2): an `add nsw` or `add nuw`
// that carries a CountedLoop promise sits in a block whose only
// predecessor ends with `br i1 %last, label %done, label <this block>`,
// where `%last = icmp eq iN %x, %y` is a line of that predecessor and the
// add's first operand is %x or %y, or a sibling add of the block (the
// trip counter's) has it as its first operand. So the add is never
// reached with the counter at its last value.
var (
	vCounterAdd = regexp.MustCompile(`^\s*(%[-\w.$]+)\s*=\s*add\s+(?:nsw|nuw|nsw nuw|nuw nsw)\s+i\d+\s+(%[-\w.$]+),\s*(\S+)\s*$`)
	vIcmpEq     = regexp.MustCompile(`^\s*(%[-\w.$]+)\s*=\s*icmp\s+eq\s+i\d+\s+(%[-\w.$]+),\s*(%[-\w.$]+)\s*$`)
	vBrCond     = regexp.MustCompile(`^\s*br\s+i1\s+(%[-\w.$]+),\s*label\s+%([-\w.$]+),\s*label\s+%([-\w.$]+)`)
	vLabelRef   = regexp.MustCompile(`label\s+%([-\w.$]+)`)
	vBrUncond   = regexp.MustCompile(`^\s*br\s+label\s+%([-\w.$]+)`)
)

func validateCounters(labels []string, blocks [][]string) error {
	any := false
	for _, lines := range blocks {
		for _, ln := range lines {
			for _, r := range Refs(ln) {
				if r.Why == facts.CountedLoop {
					any = true
				}
			}
		}
	}
	if !any {
		return nil
	}
	at := map[string]int{}
	for i, l := range labels {
		at[l] = i
	}
	// the predecessors of each block, and the icmp eq each defines
	preds := map[int][]int{}
	for i, lines := range blocks {
		for _, ln := range lines {
			t := Plain(ln)
			if mm := vBrCond.FindStringSubmatch(t); mm != nil {
				for _, l := range mm[2:4] {
					if j, ok := at[l]; ok {
						preds[j] = append(preds[j], i)
					}
				}
			} else if mm := vBrUncond.FindStringSubmatch(t); mm != nil {
				if j, ok := at[mm[1]]; ok {
					preds[j] = append(preds[j], i)
				}
			} else if tt := strings.TrimSpace(t); strings.HasPrefix(tt, "switch ") || strings.HasPrefix(tt, "indirectbr ") {
				// every target of a switch is one more predecessor
				for _, m := range vLabelRef.FindAllStringSubmatch(tt, -1) {
					if j, ok := at[m[1]]; ok {
						preds[j] = append(preds[j], i)
					}
				}
			}
		}
	}
	for i, lines := range blocks {
		var adds [][3]string // dst, counter, text of the K1 adds of the block
		for _, ln := range lines {
			k1 := false
			for _, r := range Refs(ln) {
				if r.Why == facts.CountedLoop {
					if r.Text != "nsw" && r.Text != "nuw" {
						return fmt.Errorf("K1 promise %q: only nsw and nuw", r.Text)
					}
					k1 = true
				}
			}
			if !k1 {
				continue
			}
			mm := vCounterAdd.FindStringSubmatch(Plain(ln))
			if mm == nil {
				return fmt.Errorf("K1 flag off an `add` of a register: %s", strings.TrimSpace(Plain(ln)))
			}
			adds = append(adds, [3]string{mm[1], mm[2], mm[3]})
		}
		if len(adds) == 0 {
			continue
		}
		if len(preds[i]) != 1 {
			return fmt.Errorf("K1: the block %s of a counter's increment has %d predecessors, want 1", labels[i], len(preds[i]))
		}
		p := preds[i][0]
		// the predecessor's last conditional branch names this block as its false edge
		var last string
		for _, ln := range blocks[p] {
			if mm := vBrCond.FindStringSubmatch(Plain(ln)); mm != nil && mm[3] == labels[i] {
				last = mm[1]
			}
		}
		if last == "" {
			return fmt.Errorf("K1: the predecessor %s of block %s does not branch to it on the false edge of an icmp", labels[p], labels[i])
		}
		var x, y string
		for _, ln := range blocks[p] {
			if mm := vIcmpEq.FindStringSubmatch(Plain(ln)); mm != nil && mm[1] == last {
				x, y = mm[2], mm[3]
			}
		}
		if x == "" {
			return fmt.Errorf("K1: %s is not an `icmp eq` of two registers in block %s", last, labels[p])
		}
		guarded := false
		for _, a := range adds {
			if a[1] == x || a[1] == y {
				guarded = true
			}
		}
		if !guarded {
			return fmt.Errorf("K1: no increment in block %s adds to a counter compared by `icmp eq %s, %s`", labels[i], x, y)
		}
	}
	return nil
}
