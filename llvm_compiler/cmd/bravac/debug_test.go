package main

import (
	"bytes"
	"debug/dwarf"
	"debug/pe"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestDriverDebugExpressionScope(t *testing.T) {
	src := filepath.Join(t.TempDir(), "probe.brava")
	writeFile(t, src, "function probe(value: Byte) return Byte is\n"+
		"    if value == 0\n        inner: Byte = 1\n        return inner\n    end if\n    return value\nend probe\n")
	f := flags{checkOnly: true}
	ctx := &compileContext{
		flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		expression string
		line       int
		want       string
	}{
		{"FALSE", 4, "\"value\":\"0\""},
		{"f\"value={inner}\"", 4, "\"op\":\"format\""},
		{"inner + value == 2", 4, "\"type\":\"Boolean\""},
		{"inner in value..2", 4, "\"op\":\"in-range\""},
		{"inner", 2, "E_UNRESOLVED_IDENTIFIER"},
		{"inner", 6, "E_UNRESOLVED_IDENTIFIER"},
		{"inner = 2", 4, "expected EOF"},
		{"1 / 0", 4, "error"},
	} {
		var out bytes.Buffer
		f.debugExpression, f.debugLine, f.debugColumn = tc.expression, tc.line, 1
		err := emitDebugExpression(unit, f, &out)
		got := out.String()
		if err != nil {
			got = err.Error()
		}
		if !strings.Contains(got, tc.want) {
			t.Errorf("%q at line %d: %s, want %q", tc.expression, tc.line, got, tc.want)
		}
	}
}

func TestDriverDebugExpressionCollectionReads(t *testing.T) {
	src := filepath.Join(t.TempDir(), "collections.brava")
	writeFile(t, src, "use Collections\n\nfunction probe(numbers: List(Byte), flags: Set(Byte), table: Map(String, Byte)) return Count is\n"+
		"    return count(flags) + count(table)\nend probe\n")
	f := flags{checkOnly: true, debugLine: 4, debugColumn: 1, stdlibPath: filepath.Join("..", "..", "..", "standard_source")}
	ctx := &compileContext{
		flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
		stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for expression, operation := range map[string]string{
		"count(flags)": "count", "count(table)": "count-map", `count("abc")`: "count",
		`table["alpha"]`:  "map-subscript",
		"numbers.first()": "list-first", "numbers.last()": "list-last",
		"numbers.is_empty()": "is_empty", "table.is_empty()": "is_empty-map",
		"first(numbers)": "list-first", "last(numbers)": "list-last", "is_empty(table)": "is_empty-map",
	} {
		f.debugExpression = expression
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Errorf("%s: %v", expression, err)
			continue
		}
		if want := `"op":"` + operation + `"`; !strings.Contains(out.String(), want) {
			t.Errorf("%s: %s, want %s", expression, &out, want)
		}
	}
}

// Forms the debugger's reads do not cover are planned as op "cte" and
// evaluated by the constant evaluator over the frame values the debugger
// read (--debug-values).
func TestDriverDebugExpressionConstantEvaluator(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "evaluator.brava")
	writeFile(t, src, "use Collections\n\ntype Offset is -10..10\n\ngroup Point is\n    across: Offset\n    down: Offset\nend Point\n\n"+
		"function probe(names: List(String), scores: Map(String, Byte), corner: Point, wide: Count) return Count is\n"+
		"    return count(names) + wide\nend probe\n")
	f := flags{checkOnly: true, debugLine: 11, debugColumn: 1, stdlibPath: filepath.Join("..", "..", "..", "standard_source")}
	ctx := &compileContext{
		flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
		stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	values := filepath.Join(dir, "values.json")
	writeFile(t, values, `{"names": ["ada", "bo"], "scores": [["ada", "3"], ["bo", "9"]], "corner": {"across": "4", "down": "-6"}, "wide": "300"}`)
	for _, tc := range []struct{ expression, plan, result string }{
		{`contains(names, "bo")`, `"op":"cte"`, `"image":"TRUE"`},
		{`get(scores, "zed")`, `"op":"cte"`, `"image":"NONE"`},
		{"Offset'try(wide)", `"type":"@Offset"`, `"image":"NONE"`},
		{"abs(corner.down)", `"op":"cte"`, `"image":"6"`},
		{`append(names, "cy")`, `"type":"List(String)"`, `"image":"List(\"ada\", \"bo\", \"cy\")"`},
		{"Point(across = corner.down, down = corner.across)", `"op":"cte"`, `"image":"Point(across = -6, down = 4)"`},
		{"Byte(wide)", `"op":"cte"`, "RangeOverflow: 300 is outside Byte"},
	} {
		f.debugExpression, f.debugValues = tc.expression, ""
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Errorf("%s: %v", tc.expression, err)
			continue
		}
		if !strings.Contains(out.String(), tc.plan) {
			t.Errorf("%s: plan %s, want %s", tc.expression, &out, tc.plan)
		}
		f.debugValues = values
		out.Reset()
		got := ""
		if err := emitDebugExpression(unit, f, &out); err != nil {
			got = err.Error()
		} else {
			got = out.String()
		}
		if !strings.Contains(got, tc.result) {
			t.Errorf("%s: %s, want %s", tc.expression, got, tc.result)
		}
	}
	f.debugExpression, f.debugValues = "sort(mutable names)", ""
	if err := emitDebugExpression(unit, f, &bytes.Buffer{}); err == nil || !strings.Contains(err.Error(), "E_DEBUG_EXPRESSION") {
		t.Errorf("a mutable argument was accepted: %v", err)
	}
}

func TestDriverDebugExpressionPriorityQueueReads(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "priority_queue_watches.brava")
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	if err := compile(src, flags{
		out: t.TempDir(), stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
		optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: true, optLevel: "0", prove: true,
	}); err != nil {
		t.Fatal(err)
	}
	f := flags{checkOnly: true, debugLine: 11, debugColumn: 1, stdlibPath: filepath.Join(root, "standard_source")}
	ctx := &compileContext{
		flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
		stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for expression, operation := range map[string]string{
		"count(populated)": "queue-count", "is_empty(empty_queue)": "queue-is_empty",
		"peek(populated)": "queue-peek", "bounded.peek()": "queue-peek", "bounded.count()": "queue-count",
	} {
		f.debugExpression = expression
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Errorf("%s: %v", expression, err)
			continue
		}
		if want := `"op":"` + operation + `"`; !strings.Contains(out.String(), want) {
			t.Errorf("%s: %s, want %s", expression, &out, want)
		}
	}
}

func TestDriverDebugExpressionKeepsCollectionOverride(t *testing.T) {
	src := filepath.Join(t.TempDir(), "collection_override.brava")
	writeFile(t, src, "function first(numbers: List(Byte)) return Byte is\n    return 99\nend first\n\n"+
		"function probe(numbers: List(Byte)) return Byte is\n    return first(numbers)\nend probe\n")
	f := flags{checkOnly: true, debugLine: 6, debugColumn: 1, debugExpression: "first(numbers)"}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	// The program's own `first` is never read as Core's List endpoint: the
	// constant evaluator runs the function the call names.
	var plan bytes.Buffer
	if err := emitDebugExpression(unit, f, &plan); err != nil || !strings.Contains(plan.String(), `"op":"cte"`) {
		t.Fatalf("watch for a user-defined first function: %s %v", &plan, err)
	}
	values := filepath.Join(t.TempDir(), "values.json")
	writeFile(t, values, `{"numbers": ["7", "12"]}`)
	f.debugValues = values
	var result bytes.Buffer
	if err := emitDebugExpression(unit, f, &result); err != nil || !strings.Contains(result.String(), `"image":"99"`) {
		t.Fatalf("user-defined first evaluated to %s %v, want 99", &result, err)
	}
}

func TestDriverDebugExpressionVariantScope(t *testing.T) {
	src := filepath.Join(t.TempDir(), "variant.brava")
	writeFile(t, src, `type Message is (Data(length: Byte), End)

TITLE: String = "message"

function probe(message: Message) return Byte is
    case message is
        when Data
            return message.length
        when End
            return 0
    end case
end probe

function rebound(message: Message) return Byte is
    current: Message = message
    case current is
        when Data
            current = End
            return 1
        when End
            return 0
    end case
end rebound
`)
	f := flags{checkOnly: true, debugColumn: 1}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		line             int
		expression, want string
	}{
		{6, "message.length", "E_UNION_OP_INCOMPLETE"},
		{8, "message.length", `"op":"field"`},
		{10, "message.length", "E_UNION_OP_INCOMPLETE"},
		{8, "count(TITLE)", `"value":"message"`},
		{19, "current.length", "E_UNION_OP_INCOMPLETE"},
	} {
		f.debugLine, f.debugExpression = tc.line, tc.expression
		var out bytes.Buffer
		err := emitDebugExpression(unit, f, &out)
		got := out.String()
		if err != nil {
			got = err.Error()
		}
		if !strings.Contains(got, tc.want) {
			t.Errorf("%s at line %d: %s, want %s", tc.expression, tc.line, got, tc.want)
		}
	}
}

func TestDriverDebugExpressionTypedPanicArm(t *testing.T) {
	stdlib := filepath.Join("..", "..", "..", "standard_source")
	flags := flags{checkOnly: true, stdlibPath: stdlib, debugColumn: 17}
	ctx := &compileContext{flags: flags, stdlibPath: stdlib, stdlibRoots: buildStdlibRoots(flags),
		compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(filepath.Join("testdata", "iterable_handler_payload.brava"), ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	flags.debugLine = 22
	for expression, field := range map[string]string{"payload.message": "message", "info.line": "line"} {
		flags.debugExpression = expression
		var out bytes.Buffer
		if err := emitDebugExpression(unit, flags, &out); err != nil {
			t.Fatalf("%s: %v", expression, err)
		}
		if !strings.Contains(out.String(), `"op":"field"`) || !strings.Contains(out.String(), `"value":"`+field+`"`) {
			t.Fatalf("%s produced %s", expression, &out)
		}
	}
	flags.debugLine, flags.debugColumn, flags.debugExpression = 19, 9, "payload.message"
	if err := emitDebugExpression(unit, flags, &bytes.Buffer{}); err == nil {
		t.Fatal("payload field was available before the typed arm")
	}
}

func TestDriverDebugInfoAndObjectCache(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "probe.brava")
	writeFile(t, src, "function probe(value: Byte) return Byte is\n"+
		"    if value == 0 and count(VALUES) == 1\n        return 1\n    end if\n    return value\nend probe\n"+
		"VALUES: List(Byte) = List(9)\n")
	out := filepath.Join(dir, "out")
	build := func(debug bool, level string, wantCalls int) string {
		t.Helper()
		fake := &fakeRunner{
			succeed:       map[string]bool{"opt": true, "llc": true},
			produceOutput: true,
		}
		err := compile(src, flags{
			out: out, runner: fake.run, optPath: "opt", llcPath: "llc",
			debugInfo: debug, optLevel: level,
		})
		if err != nil {
			t.Fatal(err)
		}
		if len(fake.calls) != wantCalls {
			t.Fatalf("-g=%t -O%s: tool calls %v, want %d", debug, level, fake.calls, wantCalls)
		}
		buf, err := os.ReadFile(filepath.Join(out, "probe.ll"))
		if err != nil {
			t.Fatal(err)
		}
		return string(buf)
	}
	// one tool call per fresh unit: opt to its pre-link bitcode (the code
	// is generated by the whole-program link)
	release := build(false, "0", 1)
	debug := build(true, "0", 1)
	build(true, "0", 0)
	build(true, "2", 1)
	build(false, "0", 1)
	for _, want := range []string{
		"!llvm.dbg.cu", "!DIFile(filename: \"probe.brava\"", "!DISubprogram(name: \"probe\"",
		"!DILexicalBlock(", "!DILocation(line: 3, column:", "!DILocalVariable(name: \"value\", arg: 1",
		"#dbg_declare(", "!\"Dwarf Version\", i32 5", "!DIGlobalVariable(name: \"VALUES\"",
	} {
		if !strings.Contains(debug, want) {
			t.Errorf("debug module is missing %q", want)
		}
	}
	if stripDebugIR(debug) != stripDebugIR(release) {
		a, b := strings.Split(stripDebugIR(release), "\n"), strings.Split(stripDebugIR(debug), "\n")
		for i := 0; i < len(a) && i < len(b); i++ {
			if a[i] != b[i] {
				t.Logf("first difference at line %d:\n  release %s\n  debug   %s", i+1, a[i], b[i])
				break
			}
		}
		t.Error("-g changed the LLVM IR outside debug information")
	}
	if opt, err := exec.LookPath("opt"); err == nil {
		input := filepath.Join(dir, "debug.ll")
		writeFile(t, input, debug)
		output, err := exec.Command(opt, "-passes=verify", "-disable-output", input).CombinedOutput()
		if err != nil || len(output) > 0 {
			t.Fatalf("LLVM verification: %v\n%s", err, output)
		}
		llc, llcErr := exec.LookPath("llc")
		dwarfdump, dwarfErr := exec.LookPath("llvm-dwarfdump")
		if llcErr == nil && dwarfErr == nil {
			object := filepath.Join(dir, "debug.obj")
			if output, err := exec.Command(llc, "-filetype=obj", "-o", object, input).CombinedOutput(); err != nil {
				t.Fatalf("LLVM debug object: %v\n%s", err, output)
			}
			if output, err := exec.Command(dwarfdump, "--verify", object).CombinedOutput(); err != nil {
				t.Fatalf("DWARF verification: %v\n%s", err, output)
			}
		}
	}
}

func TestDriverDebugAssignment(t *testing.T) {
	src := filepath.Join(t.TempDir(), "assignment.brava")
	writeFile(t, src, "function probe(input: Byte) return Byte is\n"+
		"    value: Byte = input\n    return value\nend probe\n")
	f := flags{checkOnly: true, debugLine: 3, debugColumn: 1}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ input, want string }{
		{"value = input + 1", `"target":{"op":"read","type":"Byte"`},
		{"input = 1", "E_IMMUTABLE"},
		{"value = 999", "outside the range"},
		{`value = "wrong"`, "E_TYPE"},
		{"other = 1", "existing binding"},
		{"value + 1", "one Brava assignment"},
		{"value = 1\nvalue = 2", "expected EOF"},
	} {
		f.debugAssignment = tc.input
		var out bytes.Buffer
		err := emitDebugExpression(unit, f, &out)
		got := out.String()
		if err != nil {
			got = err.Error()
		}
		if !strings.Contains(got, tc.want) {
			t.Errorf("%s: %s, want %s", tc.input, got, tc.want)
		}
	}
	if len(unit.cr.ReassignedLocals) != 0 {
		t.Fatal("a debugger assignment marked a source variable as reassigned")
	}
}

func TestDriverDebugEnumAssignment(t *testing.T) {
	src := filepath.Join("..", "..", "..", "verification", "scenarios", "debugging", "live_enum_edits.brava")
	f := flags{checkOnly: true, debugLine: 5, debugColumn: 5}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, input := range []string{"current = Blue", "current = Colour.Blue"} {
		f.debugAssignment = input
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Fatal(err)
		}
		for _, want := range []string{`"type":"Colour"`, `"enum":["Red","Green","Blue"]`, `"value":"2"`, `"bounds":{"low":"0","high":"2"}`} {
			if !strings.Contains(out.String(), want) {
				t.Errorf("%s: %s, want %s", input, out.String(), want)
			}
		}
	}
	f.debugAssignment = "current = 3"
	if err := emitDebugExpression(unit, f, &bytes.Buffer{}); err == nil {
		t.Fatal("the checker accepted a number in place of an enumeration member")
	}
}

func TestDriverDebugSetAssignment(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "live_set_edits.brava")
	f := flags{checkOnly: true, debugLine: 7, debugColumn: 5, stdlibPath: filepath.Join(root, "standard_source")}
	ctx := &compileContext{
		flags: f, stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
		compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, action := range []string{"add", "remove"} {
		f.debugAssignment = "elements = " + action + "(elements, 7)"
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(out.String(), `"setChange":"`+action+`"`) {
			t.Fatalf("expected a checked Set %s: %s", action, out.String())
		}
	}
}

func TestDriverDebugMapAssignment(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "live_map_edits.brava")
	f := flags{checkOnly: true, debugLine: 7, debugColumn: 5, stdlibPath: filepath.Join(root, "standard_source")}
	ctx := &compileContext{
		flags: f, stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
		compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ text, op string }{
		{"entries[5] = 7", "put"},
		{"entries[2] = 8", "put"},
		{"entries = remove(entries, 1)", "remove"},
	} {
		f.debugAssignment = tc.text
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(out.String(), `"mapChange":"`+tc.op+`"`) {
			t.Fatalf("expected a checked Map %s: %s", tc.op, out.String())
		}
	}
}

func TestDriverDebugBoundedListAssignment(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "live_bounded_list_edits.brava")
	f := flags{checkOnly: true, debugLine: 7, debugColumn: 5, stdlibPath: filepath.Join(root, "standard_source")}
	ctx := &compileContext{
		flags: f, stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
		compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, input := range []string{"active[1] = 8", "active = append(active, 7)", "active = remove(active, 1)"} {
		f.debugAssignment = input
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(out.String(), `"capacity":3`) {
			t.Fatalf("expected a checked capacity for %s: %s", input, out.String())
		}
	}
}

func TestDriverDebugStructuredInvariantAssignment(t *testing.T) {
	src := filepath.Join("..", "..", "..", "verification", "scenarios", "debugging", "live_structured_invariant_edits.brava")
	f := flags{checkOnly: true, debugLine: 20, debugColumn: 5}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, input := range []string{"current.lower = 9", "current.upper = higher"} {
		f.debugAssignment = input
		var out bytes.Buffer
		if err := emitDebugExpression(unit, f, &out); err != nil {
			t.Fatal(err)
		}
		// The writer evaluates the compiled invariant; the plan names the record writer.
		if !strings.Contains(out.String(), `"record":"Limits"`) {
			t.Fatalf("no checked record writer for %s: %s", input, out.String())
		}
	}
}

func TestDriverDebugPredicateStopAssignment(t *testing.T) {
	src := filepath.Join("..", "..", "..", "verification", "scenarios", "debugging", "live_rich_invariant_edits.brava")
	f := flags{checkOnly: true, debugLine: 11, debugColumn: 5, debugAssignment: "minimum = 3",
		stdlibPath: filepath.Join("..", "..", "..", "standard_source")}
	ctx := &compileContext{
		flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
		stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := emitDebugExpression(unit, f, &out); err == nil || !strings.Contains(err.Error(), "E_DEBUG_PREDICATE") {
		t.Fatalf("a stop inside an invariant predicate accepted an edit: %v %s", err, out.String())
	}
}

func TestDriverDebugRuntimeIdentityAssignment(t *testing.T) {
	src := filepath.Join("..", "..", "..", "verification", "scenarios", "debugging", "live_runtime_identity_edits.brava")
	f := flags{checkOnly: true, debugLine: 25, debugColumn: 9}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	for input, want := range map[string]string{
		"step = double":     "a function reference selects compiled code",
		"numbers = numbers": "an Iterable is a suspended producer",
		"device = device":   "a Releasable resource has exactly one owner",
	} {
		f.debugAssignment = input
		var out bytes.Buffer
		err := emitDebugExpression(unit, f, &out)
		if err == nil || !strings.Contains(err.Error(), "E_DEBUG_RUNTIME_IDENTITY: "+want) {
			t.Errorf("%s: %v, want %s", input, err, want)
		}
	}
}

func TestDriverDebugRecordLoanAssignment(t *testing.T) {
	src := filepath.Join("..", "..", "..", "verification", "scenarios", "debugging", "live_record_loan_edits.brava")
	f := flags{checkOnly: true, debugLine: 6, debugColumn: 5, debugAssignment: "value.level = 9"}
	ctx := &compileContext{flags: f, compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := emitDebugExpression(unit, f, &out); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(out.String(), `"record":"Reading"`) {
		t.Fatalf("missing checked loaned-record field: %s", out.String())
	}
}

func TestDriverDebugNestedVariantAssignment(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "live_variant_field_edits.brava")
	f := flags{checkOnly: true, debugLine: 18, debugColumn: 13, stdlibPath: filepath.Join(root, "standard_source"),
		debugAssignment: "current.reading.levels = saved_levels"}
	ctx := &compileContext{
		flags: f, stdlibPath: f.stdlibPath, stdlibRoots: buildStdlibRoots(f),
		compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{},
	}
	unit, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := emitDebugExpression(unit, f, &out); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(out.String(), `"record":"variant_Notice_Seen","member":256,"owned":true`) {
		t.Fatalf("missing checked nested variant path: %s", out.String())
	}
}

func TestDriverDebugModeRetainsChecksAndSlots(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "probe.brava")
	writeFile(t, src, `function main() return ExitCode is
    value: Byte = 7
    while FALSE invariant value == 7
        return 1
    end while
    return 0
end main
`)
	for _, debugMode := range []bool{false, true} {
		fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
		if err := compile(src, flags{out: dir, runner: fake.run, optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: debugMode, optLevel: "0"}); err != nil {
			t.Fatal(err)
		}
		if len(fake.calls) != 1 {
			t.Fatalf("debug-mode=%t: want fresh bitcode, got %v", debugMode, fake.calls)
		}
		ll, err := os.ReadFile(filepath.Join(dir, "probe.ll"))
		if err != nil {
			t.Fatal(err)
		}
		// a release build evaluates the invariant too: the lowerer sees no
		// proof record (R-00-VERIFY-11)
		if !bytes.Contains(ll, []byte("loop invariant violated")) {
			t.Errorf("debug-mode=%t: the loop invariant is not checked", debugMode)
		}
		for _, text := range []string{"load volatile i8", "@brava_debug_scalar_source", "@brava_debug_option_presence"} {
			if bytes.Contains(ll, []byte(text)) != debugMode {
				t.Errorf("debug-mode=%t: unexpected presence of %q", debugMode, text)
			}
		}
	}
}

// TestDriverDebugModeReleasesList: a --debug-mode build of a program that
// releases a List of a range type lowers (finding #2283). The held walk's
// free is RuntimeCollections' seq_free_typed instance, the trusted base:
// it gets no binding checks, so it raises nothing, as a drop must
// (R-00-RC-3). The range excludes 0, the instance's witness word.
func TestDriverDebugModeReleasesList(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(dir, "release_list.brava")
	writeFile(t, src, `use Collections
use Io

type Small is 1..100

function main() return ExitCode
    require none
    ensure  none
is
    xs: List(Small) = List()
    xs = append(xs, 1)
    xs = append(xs, 2)
    print_line(f"{count(xs)}")
    return 0
end main
`)
	for _, debugMode := range []bool{false, true} {
		fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
		err := compile(src, flags{
			out: dir, stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
			optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: debugMode, optLevel: "0",
		})
		if err != nil {
			t.Fatalf("debug-mode=%t: %v", debugMode, err)
		}
		ll, err := os.ReadFile(filepath.Join(dir, "release_list.ll"))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Contains(ll, []byte("seq_free_typed")) {
			t.Errorf("debug-mode=%t: the List is not released by its typed free", debugMode)
		}
	}
}

func TestDriverDebugModeChecksContractOptionReads(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "preserved_contract_options.brava")
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	err := compile(src, flags{
		out: dir, stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
		optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: true, optLevel: "0",
	})
	if err != nil {
		t.Fatal(err)
	}
	ll, err := os.ReadFile(filepath.Join(dir, "preserved_contract_options.ll"))
	if err != nil {
		t.Fatal(err)
	}
	for _, check := range []string{"read of an absent Option", "require precondition violated", "ensure postcondition violated"} {
		if !bytes.Contains(ll, []byte(check)) {
			t.Errorf("missing %q in the debug IR", check)
		}
	}
}

func TestDriverDebugModeQualifiesStructuredOwners(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	for _, fixture := range []string{
		"live_owning_record_edits", "live_owning_union_edits", "live_generic_union_edits",
		"live_recursive_union_edits", "live_member_union_edits", "live_optional_union_edits", "live_owning_field_edits",
		"live_generic_field_edits", "live_variant_field_edits", "live_structured_list_edits", "live_structured_map_edits",
		"live_record_set_edits", "live_record_key_map_edits",
	} {
		t.Run(fixture, func(t *testing.T) {
			dir := t.TempDir()
			fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
			src := filepath.Join(root, "verification", "scenarios", "debugging", fixture+".brava")
			err := compile(src, flags{
				out: dir, stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
				optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: true, optLevel: "0",
				prove: fixture == "live_record_contract_loan_edits",
			})
			if err != nil {
				t.Fatal(err)
			}
			ll, err := os.ReadFile(filepath.Join(dir, fixture+".ll"))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Contains(ll, []byte("@brava_debug_owner_writer")) {
				t.Fatal("no whole-value writer in the debug IR")
			}
			if strings.Contains(fixture, "union") && !bytes.Contains(ll, []byte("union variant changed before payload read")) {
				t.Fatal("no variant tag recheck in the debug IR")
			}
			if fixture == "live_owning_field_edits" && !bytes.Contains(ll, []byte("@brava_debug_record_writer_Reading")) {
				t.Fatal("no owning field writer in the debug IR")
			}
			if fixture == "live_generic_field_edits" && !bytes.Contains(ll, []byte("@brava_debug_record_writer_local_")) {
				t.Fatal("no specialised field writer in the debug IR")
			}
			if fixture == "live_variant_field_edits" && !bytes.Contains(ll, []byte("@brava_debug_record_writer_variant_Notice_Seen")) {
				t.Fatal("no active variant field writer in the debug IR")
			}
			if fixture == "live_generic_union_edits" && !bytes.Contains(ll, []byte("__BravaVariant Result(Reading, Byte)")) {
				t.Fatal("no concrete Result variant description in the debug IR")
			}
			if fixture == "live_structured_list_edits" && !bytes.Contains(ll, []byte("@brava_debug_list_owned_writer")) {
				t.Fatal("no borrowed-element List writer in the debug IR")
			}
			if fixture == "live_structured_map_edits" && !bytes.Contains(ll, []byte("@brava_debug_map_put_owned_writer")) {
				t.Fatal("no borrowed-value Map writer in the debug IR")
			}
			if fixture == "live_record_set_edits" && !bytes.Contains(ll, []byte("@brava_debug_set_add_record_")) {
				t.Fatal("no Comparable record Set writer in the debug IR")
			}
			if fixture == "live_record_key_map_edits" && !bytes.Contains(ll, []byte("@brava_debug_map_put_record_key_writer")) {
				t.Fatal("no ordered record-key Map writer in the debug IR")
			}
		})
	}
}

func TestDriverDebugModeChecksReturningLoanContract(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join("..", "..", "..", "verification", "scenarios", "debugging", "preserved_contract_loan.brava")
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	err := compile(src, flags{
		out: dir, runner: fake.run, optPath: "opt", llcPath: "llc",
		debugInfo: true, debugMode: true, optLevel: "0",
	})
	if err != nil {
		t.Fatal(err)
	}
	ll, err := os.ReadFile(filepath.Join(dir, "preserved_contract_loan.ll"))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Contains(ll, []byte("ensure postcondition violated")) {
		t.Fatal("no postcondition check after rebinding the loan")
	}
}

func stripDebugIR(ll string) string {
	// The module's one metadata registry numbers the debug nodes with the
	// rest, so a node's number differs between the two builds: each
	// reference outside debug information is compared by the node it
	// names, spelled out.
	attachment := regexp.MustCompile(",? !dbg ![0-9]+")
	ref := regexp.MustCompile(`![0-9]+`)
	nodes := map[string]string{}
	for _, line := range strings.Split(ll, "\n") {
		if id, def, ok := strings.Cut(line, " = "); ok && ref.MatchString(id) && ref.FindString(id) == id {
			nodes[id] = def
		}
	}
	var spell func(string, int) string
	spell = func(text string, depth int) string {
		return ref.ReplaceAllStringFunc(text, func(id string) string {
			def, ok := nodes[id]
			if !ok || depth > 8 {
				return "!?"
			}
			return "<" + spell(def, depth+1) + ">"
		})
	}
	var code strings.Builder
	for _, line := range strings.Split(ll, "\n") {
		if strings.HasPrefix(line, "; brava-seal ") || strings.HasPrefix(line, "  #dbg_") || strings.HasPrefix(line, "!") {
			continue
		}
		code.WriteString(spell(attachment.ReplaceAllString(line, ""), 0))
		code.WriteByte('\n')
	}
	return code.String()
}

func TestDriverDebugModeCollectionContractsAndForwarding(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	for _, fixture := range []string{
		"preserved_iterable_collections", "preserved_contract_collections",
		"preserved_contract_ranges", "preserved_contract_map_range", "preserved_contract_subscripts", "preserved_lazy_at",
		"preserved_at_measures", "preserved_contract_at_first", "preserved_contract_at_first_selectors",
		"preserved_contract_at_last", "preserved_contract_at_contains",
	} {
		t.Run(fixture, func(t *testing.T) {
			fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
			src := filepath.Join(root, "verification", "scenarios", "debugging", fixture+".brava")
			if err := compile(src, flags{
				out: t.TempDir(), stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
				optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: true, optLevel: "0",
				prove: fixture == "preserved_contract_at_last" || fixture == "preserved_contract_at_contains",
			}); err != nil {
				t.Fatal(err)
			}
		})
	}
}

// TestDriverDebugProofResultsNeverReachLowering pins the structural half of
// DD-6: the checker, the OIR builder and the lowerer import neither the
// proof layer nor its translation, so no run-time check is ever omitted on
// the ground that the prover discharged it (R-00-VERIFY-11 status note).
// The omissions that remain rest on contract and refinement facts, which a
// debug build retains (TestDriverDebugModeRetainsRefinementChecks).
func TestDriverDebugProofResultsNeverReachLowering(t *testing.T) {
	for _, dir := range []string{"check", "oir", "lower", "lower/ir"} {
		files, err := filepath.Glob(filepath.Join("..", "..", dir, "*.go"))
		if err != nil || len(files) == 0 {
			t.Fatalf("%s: no sources (%v)", dir, err)
		}
		for _, file := range files {
			if strings.HasSuffix(file, "_test.go") {
				continue
			}
			parsed, err := parser.ParseFile(token.NewFileSet(), file, nil, parser.ImportsOnly)
			if err != nil {
				t.Fatal(err)
			}
			for _, imp := range parsed.Imports {
				if path := strings.Trim(imp.Path.Value, `"`); path == "bravac/prove" || path == "bravac/core" {
					t.Errorf("%s imports %s: a proof result could elide a run-time check", file, path)
				}
			}
		}
	}
}

// TestDriverDebugModeRetainsRefinementChecks compiles refinement shapes the
// debugger does not qualify for edits: an inline Option of a digits type,
// Option Strings and records, a union with a real payload and an
// exhaustive enumeration dispatch. A release build relies on the guards; a
// debug build keeps every presence and tag check and traps an exhaustive
// dispatch that matches no arm.
func TestDriverDebugModeRetainsRefinementChecks(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	src := filepath.Join(root, "verification", "scenarios", "debugging", "preserved_refinements.brava")
	checks := []string{"read of an absent Option", "union variant changed before payload read", "no matching union variant"}
	panics := map[bool]int{}
	for _, debugMode := range []bool{false, true} {
		dir := t.TempDir()
		fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
		if err := compile(src, flags{
			out: dir, stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
			optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: debugMode, optLevel: "0",
		}); err != nil {
			t.Fatal(err)
		}
		ll, err := os.ReadFile(filepath.Join(dir, "preserved_refinements.ll"))
		if err != nil {
			t.Fatal(err)
		}
		for _, check := range checks {
			if bytes.Contains(ll, []byte(check)) != debugMode {
				t.Errorf("debug-mode=%t: unexpected presence of %q", debugMode, check)
			}
		}
		panics[debugMode] = bytes.Count(ll, []byte("@brava_rt_panic(ptr"))
	}
	// grade's unmatched trap, size's tag check and trap, and the presence
	// checks of the narrowed ratio, title and label reads
	if panics[true] < panics[false]+5 {
		t.Errorf("debug build has %d panic sites, release %d: refinement checks are missing", panics[true], panics[false])
	}
}

func TestDriverDebugModeEditCapabilities(t *testing.T) {
	root := filepath.Join("..", "..", "..")
	for _, fixture := range []string{
		"live_group_invariant_edits", "live_structured_invariant_edits", "live_scalar_loan_edits",
		"live_record_loan_edits", "live_contract_loan_edits", "live_void_loan_edits", "live_collection_owner_edits",
		"live_record_contract_loan_edits", "live_nested_contract_loan_edits", "live_old_list_field_loan_edits",
		"live_set_edits", "live_map_edits", "live_bounded_list_edits", "live_heap_bounded_list_edits",
		"live_owning_collection_edits", "live_owning_collection_removal", "live_owning_collection_put",
		"live_bounded_keyed_edits", "live_heap_bounded_keyed_edits", "live_priority_queue_edits", "live_priority_queue_guard", "live_bounded_priority_queue_edits", "live_queue_dequeue", "live_heap_bounded_queue", "live_frame_queue_dequeue", "live_helper_contract_guard", "live_string_list_edits", "live_bounded_owned_edits", "live_collection_option_edits",
		"live_string_field_edits", "live_string_variant_edits", "live_option_loop_invariant",
		"live_list_index_loop_invariant",
		"live_generator_count_precondition",
		"live_old_nested_list_field_loan_edits", "live_nested_collection_edits", "live_rich_invariant_edits",
		"live_old_structured_loan_edits", "live_old_keyed_loan_edits", "live_wide_scalar_edits", "live_real_scalar_edits",
		"live_list_first_guard", "live_list_insert_guard", "live_optional_union_case_guard",
	} {
		t.Run(fixture, func(t *testing.T) {
			dir := t.TempDir()
			fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
			src := filepath.Join(root, "verification", "scenarios", "debugging", fixture+".brava")
			err := compile(src, flags{
				out: dir, stdlibPath: filepath.Join(root, "standard_source"), runner: fake.run,
				optPath: "opt", llcPath: "llc", debugInfo: true, debugMode: true, optLevel: "0",
				prove: fixture == "live_old_list_field_loan_edits" || fixture == "live_old_structured_loan_edits" || fixture == "live_old_nested_list_field_loan_edits" ||
					strings.HasSuffix(fixture, "_guard") && strings.HasPrefix(fixture, "live_list_") ||
					fixture == "live_generator_count_precondition" || fixture == "live_list_index_loop_invariant",
			})
			if err != nil {
				t.Fatal(err)
			}
			ll, err := os.ReadFile(filepath.Join(dir, fixture+".ll"))
			if err != nil {
				t.Fatal(err)
			}
			if !bytes.Contains(ll, []byte("@brava_debug_scalar_source")) {
				t.Fatal("no source certificate for live edits in the debug IR")
			}
			if fixture == "live_heap_bounded_list_edits" && (!bytes.Contains(ll, []byte("@brava_debug_heap_bounded_list_writer_")) ||
				!bytes.Contains(ll, []byte("i64 %value, i64 4097"))) {
				t.Fatal("no checked heap BoundedList writer with the declared capacity")
			}
			if fixture == "live_priority_queue_edits" && (!bytes.Contains(ll, []byte("@brava_debug_queue_enqueue_writer_")) ||
				!bytes.Contains(ll, []byte("call ptr @brava_Collections_enqueue__T_Reading(ptr %status"))) {
				t.Fatal("no checked PriorityQueue enqueue writer")
			}
			if fixture == "live_bounded_priority_queue_edits" &&
				!bytes.Contains(ll, []byte("@brava_debug_bounded_queue_enqueue_writer_")) {
				t.Fatal("no checked BoundedPriorityQueue enqueue writer")
			}
			if fixture == "live_queue_dequeue" && (!bytes.Contains(ll, []byte("@brava_debug_queue_dequeue_writer_")) ||
				!bytes.Contains(ll, []byte("call i64 @brava_Collections_dequeue__T_Reading(ptr %status, ptr %slot)"))) {
				t.Fatal("no checked PriorityQueue dequeue writer")
			}
			if fixture == "live_heap_bounded_queue" && (!bytes.Contains(ll, []byte("@brava_debug_heap_bounded_queue_enqueue_writer_")) ||
				!bytes.Contains(ll, []byte("icmp sge i64 %n, 3")) || !bytes.Contains(ll, []byte("@brava_debug_queue_dequeue_writer_"))) {
				t.Fatal("no capacity-checked heap BoundedPriorityQueue writers")
			}
			if fixture == "live_frame_queue_dequeue" && (!bytes.Contains(ll, []byte("@brava_debug_bounded_queue_dequeue_writer_")) ||
				bytes.Contains(ll, []byte("@brava_debug_heap_bounded_queue_enqueue_writer_"))) {
				t.Fatal("the frame-form BoundedPriorityQueue lacks its in-place dequeue writer")
			}
			if fixture == "live_old_structured_loan_edits" && !bytes.Contains(ll, []byte("call void @brava_rt_seq_dup_all.nr(ptr")) &&
				!bytes.Contains(ll, []byte("call i1 @brava_rt_seq_dup_all(ptr")) {
				// (the status ABI calls the no-raise form)
				t.Fatal("the 'old snapshot of a String List does not take its own element references")
			}
			if fixture == "live_rich_invariant_edits" && (!bytes.Contains(ll, []byte("define internal i1 @brava.debug.invariant.Station")) ||
				!bytes.Contains(ll, []byte("call i1 @brava_group_invariant_of_station")) ||
				!bytes.Contains(ll, []byte("call i1 @brava.debug.invariant.Station(ptr %new)"))) {
				t.Fatal("the debug writers do not evaluate the compiled group invariant")
			}
			if fixture == "live_helper_contract_guard" && (!bytes.Contains(ll, []byte("require precondition violated in halve")) ||
				!bytes.Contains(ll, []byte("ensure postcondition violated in halve"))) {
				t.Fatal("the proven helper contract is not checked at run time")
			}
			if fixture == "live_list_first_guard" && !bytes.Contains(ll, []byte("@brava_rt_seq_first")) {
				t.Fatal("first no longer reads through the checked runtime kernel")
			}
			if fixture == "live_list_insert_guard" && !bytes.Contains(ll, []byte("IndexOutOfRange")) {
				t.Fatal("the proven insertion position is not checked at run time")
			}
			if fixture == "live_optional_union_case_guard" && !bytes.Contains(ll, []byte("read of an absent Option")) {
				t.Fatal("the narrowed optional union subject is not tested before dispatch")
			}
			if fixture == "live_priority_queue_guard" && !bytes.Contains(ll, []byte("require precondition violated in peek")) {
				t.Fatal("the edited queue's peek precondition is not checked at run time")
			}
			if fixture == "live_heap_bounded_keyed_edits" && (!bytes.Contains(ll, []byte("@brava_debug_heap_bounded_set_writer_")) ||
				!bytes.Contains(ll, []byte("@brava_debug_heap_bounded_map_upsert_"))) {
				t.Fatal("no checked heap Set and Map writers")
			}
			if fixture == "live_generator_count_precondition" &&
				(!bytes.Contains(ll, []byte("@brava_debug_edit_list")) ||
					!bytes.Contains(ll, []byte("require precondition violated in choices"))) {
				t.Fatal("live generator edit requires both the checked List removal and the precondition")
			}
			if fixture == "live_set_edits" && !bytes.Contains(ll, []byte("@brava_debug_set_writer")) {
				t.Fatal("no checked Set writer in the debug IR")
			}
			if fixture == "live_map_edits" && (!bytes.Contains(ll, []byte("@brava_debug_map_put_writer")) ||
				!bytes.Contains(ll, []byte("@brava_debug_map_remove_writer"))) {
				t.Fatal("missing checked Map writers in the debug IR")
			}
			if fixture == "live_owning_collection_removal" && (!bytes.Contains(ll, []byte("@brava_debug_map_remove_string_writer")) ||
				!bytes.Contains(ll, []byte("@brava_debug_set_remove_string_writer"))) {
				t.Fatal("missing checked String removal writers in the debug IR")
			}
			if fixture == "live_owning_collection_put" && (!bytes.Contains(ll, []byte("@brava_debug_map_put_owned_writer")) ||
				!bytes.Contains(ll, []byte("@brava_debug_set_add_string_writer"))) {
				t.Fatal("missing checked String insertion writers in the debug IR")
			}
			if fixture == "live_bounded_owned_edits" {
				for _, symbol := range []string{"@brava_debug_list_owned_bounded_local_", "@brava_debug_set_add_string_bounded_local_",
					"@brava_debug_map_put_owned_bounded_local_", "%oversized"} {
					if !bytes.Contains(ll, []byte(symbol)) {
						t.Fatalf("%s lacks %s", fixture, symbol)
					}
				}
			}
			if fixture == "live_string_list_edits" && !bytes.Contains(ll, []byte("@brava_debug_list_owned_writer")) {
				t.Fatal("missing checked String List writer in the debug IR")
			}
			if fixture == "live_bounded_list_edits" && !bytes.Contains(ll, []byte("@brava_debug_bounded_list_writer_")) {
				t.Fatal("no checked BoundedList writer in the debug IR")
			}
			if fixture == "live_bounded_keyed_edits" && (!bytes.Contains(ll, []byte("@brava_debug_bounded_set_writer_upsert_")) ||
				!bytes.Contains(ll, []byte("@brava_debug_bounded_map_writer_upsert_"))) {
				t.Fatal("missing checked bounded Set or Map writers in the debug IR")
			}
			if fixture == "live_contract_loan_edits" &&
				!bytes.Contains(ll, []byte("ensure postcondition violated")) {
				t.Fatal("loan postcondition was erased from the debug IR")
			}
		})
	}
}

// TestDebugRuntimeKeepsPanicMessage: in a -g program the whole-program link
// keeps the -g runtime's brava_rt_panic a function of its own whose
// `message` parameter has a location, so a debugger stopped on it reads the
// panic's message (docs/spec/design/llvm_facts_design.md 6.4: an internalized function's
// arguments could be removed). The image's DWARF is read here; LLDB itself
// is the operator's check where it runs.
func TestDebugRuntimeKeepsPanicMessage(t *testing.T) {
	for _, tool := range []string{optPath, lldPath} {
		if _, err := os.Stat(tool); err != nil {
			t.Skipf("LLVM tool not found: %s", tool)
		}
	}
	root, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	rtObj := filepath.Join(root, "llvm_compiler", "Runtime", "runtime.obj")
	if mods, err := runtimeModules(filepath.Join(root, "llvm_compiler", "Runtime", "dwarf", "runtime.obj")); err != nil {
		t.Skipf("-g runtime not built: %v", err)
	} else if _, err := os.Stat(mods[0]); err != nil {
		t.Skipf("-g runtime not built: %v", err)
	}
	dir := t.TempDir()
	src := filepath.Join(dir, "boom.brava")
	writeFile(t, src, `use Io
use Panic

function main() require none ensure none is
    Io.print_line("before")
    panic Panic.DuplicateKey()
end main
`)
	out := filepath.Join(dir, "out")
	if err := compile(src, flags{out: out, stdlibPath: filepath.Join(root, "standard_source"), link: true, runtime: rtObj,
		exe: "boom", linker: lldPath, optPath: optPath, llcPath: llcPath, debugInfo: true, optLevel: "0"}); err != nil {
		t.Fatalf("compile: %v", err)
	}
	exe := filepath.Join(out, "boom.exe")
	got, _ := exec.Command(exe).CombinedOutput()
	if !strings.Contains(string(got), "DuplicateKey") {
		t.Fatalf("run: output %q, want the DuplicateKey panic", got)
	}
	img, err := pe.Open(exe)
	if err != nil {
		t.Fatal(err)
	}
	defer img.Close()
	d, err := img.DWARF()
	if err != nil {
		t.Fatalf("the -g image has no DWARF: %v", err)
	}
	r := d.Reader()
	found, located := false, false
	inPanic := false
	for {
		e, err := r.Next()
		if err != nil {
			t.Fatal(err)
		}
		if e == nil {
			break
		}
		switch e.Tag {
		case dwarf.TagSubprogram:
			link, _ := e.Val(dwarf.AttrLinkageName).(string)
			inPanic = link == "brava_rt_panic" && e.Val(dwarf.AttrLowpc) != nil
			found = found || inPanic
		case dwarf.TagFormalParameter:
			if name, _ := e.Val(dwarf.AttrName).(string); inPanic && name == "message" {
				located = located || e.AttrField(dwarf.AttrLocation) != nil
			}
		case 0:
			inPanic = false
		}
	}
	if !found {
		t.Fatalf("the -g image has no brava_rt_panic subprogram with code")
	}
	if !located {
		t.Errorf("brava_rt_panic's message parameter has no location in the -g image")
	}
}

// TestDriverDebugQuantitySymbol: a quantity's unit has no run-time
// representation (R-02-UNIT-11), so its symbol rides in the formatter
// marker of the debug type, "<marker> | <symbol>" (R-17-FORMAT-6); a plain
// number keeps the bare marker.
func TestDriverDebugQuantitySymbol(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "probe.brava")
	writeFile(t, src, "unit Metre as \"m\"\nunit Second as \"s\"\nunit Kelvin as \"K\"\nscale Celsius as \"°C\" unit Kelvin\n"+
		"type Metres is digits 15 0.0..1000.0 unit Metre\n"+
		"type Speed is delta 0.01 0.0..1000.0 unit Metre / Second\n"+
		"type Cabin is delta 0.1 -60.0..60.0 scale Celsius\n"+
		"type Plain is delta 0.01 0.0..1000.0\n"+
		"function probe(a: Metres, b: Speed, c: Cabin, d: Plain) return Plain is\n    return d\nend probe\n")
	out := filepath.Join(dir, "out")
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	if err := compile(src, flags{out: out, runner: fake.run, optPath: "opt", llcPath: "llc", debugInfo: true, optLevel: "0"}); err != nil {
		t.Fatal(err)
	}
	buf, err := os.ReadFile(filepath.Join(out, "probe.ll"))
	if err != nil {
		t.Fatal(err)
	}
	ll := string(buf)
	for _, want := range []string{`name: "__BravaReal 64 | m"`, `name: "__BravaDelta 2 | m/s"`, `name: "__BravaDelta 1 | \C2\B0C"`, `name: "__BravaDelta 2"`} {
		if !strings.Contains(ll, want) {
			t.Errorf("debug module is missing %s", want)
		}
	}
}
