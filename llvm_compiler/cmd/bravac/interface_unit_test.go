package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	pkgiface "bravac/pkg"
)

// The package of these tests: a generic whose instance is proven at the
// consumer's call (R-00-VERIFY-6) from its body, which reads a private named
// number; a function with a contract; an expression-bodied predicate
// (R-00-VERIFY-5).
const stepsSource = `package Steps is

    use Unit

public

    function bumped(x: N: Numeric) return N
        require x < N'last
        ensure none
    is
        return N(x + N'unit * STEP)
    end bumped

    function halved(x: Byte) return Byte
        require x >= 2
        ensure none
    is
        less: Byte = x - Unit.one(x)
        return less
    end halved

    function below(x: Byte, y: Byte) return Boolean
        require none
        ensure none
    is
        return x < y
    end below

private

    STEP = 1

end Steps
`

const stepsConsumer = `use Steps

type Small is 0..10

function main() require none ensure none is
    value_s: Small = bumped(Small(9))
    half_h: Byte = halved(Byte(4))
    if below(half_h, 9)
        _ = value_s
    end if
end main
`

// stepsSetup writes the package under a library root and the consumer
// beside it, and returns the root, the consumer and the output directory.
func stepsSetup(t *testing.T) (root, src, out string) {
	t.Helper()
	dir := t.TempDir()
	root = filepath.Join(dir, "lib")
	if err := os.MkdirAll(filepath.Join(root, "Steps"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "Steps", "steps.brava"), stepsSource)
	if err := os.MkdirAll(filepath.Join(root, "Unit"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "Unit", "unit.brava"), unitSource)
	src = filepath.Join(dir, "uses_steps.brava")
	writeFile(t, src, stepsConsumer)
	return root, src, filepath.Join(dir, "out")
}

func stepsCompile(root, src, out string) error {
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	return compile(src, flags{
		out:         out,
		stdlibPath:  root,
		prove:       true,
		proveStdlib: true,
		runner:      fake.run,
		optPath:     "opt",
		llcPath:     "llc",
	})
}

// unitSource is a package Steps uses: the interface of Steps records the
// `use`, and the text read back from it resolves through it.
const unitSource = `package Unit is

public

    function one(x: Byte) return Byte
        require none
        ensure one'result == 1
    is
        _ = x
        return 1
    end one

end Unit
`

// TestInterfaceUnitProvesGenericInstance — R-12-MULTIFILE-9, R-00-VERIFY-6.
// The first build compiles Steps from source and writes its interface:
// format version 2 with the `proved` line, the contract texts, the
// predicate's expression and the generic's body with the private number it
// reads. The second build reads Steps from that interface (its .ll, written
// only by a compile from source, is not recreated) and proves the instance
// bumped'Small the consumer creates from the interface's body. The third,
// after the interface's copy of the generic's require is weakened, rejects
// the program: the proof read the interface, not the unchanged source, and
// names the line of the source the body came from.
func TestInterfaceUnitProvesGenericInstance(t *testing.T) {
	root, src, out := stepsSetup(t)
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("first compile: %v", err)
	}
	bravai := filepath.Join(out, "stdlib", "steps.bravai")
	b, err := os.ReadFile(bravai)
	if err != nil {
		t.Fatal(err)
	}
	text := string(b)
	for _, want := range []string{"bravai 5\n", "\nproved ", "\nuse Unit\n", "require x >= 2", "is x < y", "body ",
		"|         return N(x + N'unit * STEP)", "private ", "|     STEP = 1"} {
		if !strings.Contains(text, want) {
			t.Errorf("interface lacks %q:\n%s", want, text)
		}
	}
	stepsLL := filepath.Join(out, "stdlib", "steps.ll")
	if err := os.Remove(stepsLL); err != nil {
		t.Fatal(err)
	}
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("second compile (Steps from its interface): %v", err)
	}
	if _, err := os.Stat(stepsLL); !os.IsNotExist(err) {
		t.Fatalf("steps.ll was recreated: Steps was compiled from source, not read from its interface (stat err = %v)", err)
	}
	weakened := strings.ReplaceAll(text, "x < N'last", "x <= N'last")
	if weakened == text {
		t.Fatal("the interface does not hold the generic's require")
	}
	if err := os.WriteFile(bravai, []byte(weakened), 0o644); err != nil {
		t.Fatal(err)
	}
	err = stepsCompile(root, src, out)
	if err == nil {
		t.Fatal("third compile accepted the instance of the weakened generic")
	}
	msg := err.Error()
	if !strings.Contains(msg, "E_UNPROVEN") || !strings.Contains(msg, "in the generic body, at "+filepath.Join(root, "Steps", "steps.brava")+":11:") {
		t.Errorf("third compile: want E_UNPROVEN in the generic body at steps.brava:11, got:\n%s", msg)
	}
	if _, err := os.Stat(stepsLL); !os.IsNotExist(err) {
		t.Errorf("third compile recreated steps.ll: Steps was not read from its interface")
	}
}

// TestInterfaceUnitWithoutSource — R-12-MULTIFILE-9: the interface alone is
// what a consumer's proof needs. Steps' interface is copied where no source
// exists (the package's directory is empty) and the consumer is checked
// and proven against it: the instance of the generic proves; a copy whose
// generic require is weakened is rejected at the consumer's call, naming the
// generic body's line in the source the interface was written from.
func TestInterfaceUnitWithoutSource(t *testing.T) {
	root, src, out := stepsSetup(t)
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("compile from source: %v", err)
	}
	orig, err := os.ReadFile(filepath.Join(out, "stdlib", "steps.bravai"))
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, from, to, wantErr string
	}{
		{"proves", "", "", ""},
		{"weakened", "x < N'last", "x <= N'last", "E_UNPROVEN"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			bare := filepath.Join(dir, "lib")
			stepsDir := filepath.Join(bare, "Steps")
			if err := os.MkdirAll(stepsDir, 0o755); err != nil {
				t.Fatal(err)
			}
			// Unit, which Steps uses, keeps its source
			if err := os.MkdirAll(filepath.Join(bare, "Unit"), 0o755); err != nil {
				t.Fatal(err)
			}
			writeFile(t, filepath.Join(bare, "Unit", "unit.brava"), unitSource)
			text := string(orig)
			if tc.from != "" {
				text = strings.ReplaceAll(text, tc.from, tc.to)
			}
			bravai := filepath.Join(dir, "steps.bravai")
			writeFile(t, bravai, text)
			consumer := filepath.Join(dir, "uses_steps.brava")
			body, _ := os.ReadFile(src)
			writeFile(t, consumer, string(body))

			f := flags{stdlibPath: bare, prove: true, checkOnly: true}
			manifest, err := resolveManifest(f, consumer)
			if err != nil {
				t.Fatal(err)
			}
			ctx := &compileContext{stdlibPath: bare, stdlibRoots: buildStdlibRoots(f), flags: f,
				compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}, Manifest: manifest}
			fh, err := os.Open(bravai)
			if err != nil {
				t.Fatal(err)
			}
			iface, err := pkgiface.Read(fh)
			fh.Close()
			if err != nil {
				t.Fatal(err)
			}
			absDir, _ := filepath.Abs(stepsDir)
			cf, err := interfaceUnit(iface, bravai, absDir, absDir, "steps", ctx)
			if err != nil {
				t.Fatalf("interfaceUnit: %v", err)
			}
			ctx.compiledFiles[absDir] = cf
			_, err = compileOne(consumer, ctx, false)
			switch {
			case tc.wantErr == "" && err != nil:
				t.Fatalf("consumer against the interface alone: %v", err)
			case tc.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tc.wantErr)):
				t.Fatalf("want %s, got %v", tc.wantErr, err)
			case tc.wantErr != "" && !strings.Contains(err.Error(), filepath.Join(root, "Steps", "steps.brava")+":11:"):
				t.Errorf("the obligation does not name the generic body's line in its source:\n%v", err)
			}
		})
	}
}

// TestInterfaceVersion1RecompilesFromSource — a cached interface of format
// version 1 lacks what a consumer reads: it is never read in part; the unit
// compiles from source (its .ll is written again).
func TestInterfaceVersion1RecompilesFromSource(t *testing.T) {
	root, src, out := stepsSetup(t)
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("first compile: %v", err)
	}
	bravai := filepath.Join(out, "stdlib", "steps.bravai")
	b, err := os.ReadFile(bravai)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(bravai, []byte(strings.Replace(string(b), "bravai 5\n", "bravai 1\n", 1)), 0o644); err != nil {
		t.Fatal(err)
	}
	stepsLL := filepath.Join(out, "stdlib", "steps.ll")
	if err := os.Remove(stepsLL); err != nil {
		t.Fatal(err)
	}
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("second compile: %v", err)
	}
	if _, err := os.Stat(stepsLL); err != nil {
		t.Errorf("a version-1 interface was read: steps.ll was not recreated (%v)", err)
	}
	if b, _ := os.ReadFile(bravai); !strings.HasPrefix(string(b), "bravai 5\n") {
		t.Errorf("the recompile did not rewrite the interface as version 5")
	}
}

// TestInterfaceUnprovedRecompilesUnderProof — R-00-VERIFY-9: under the
// proof, a unit whose interface lacks the `proved` record of this language
// version is compiled (and proven) from source, never read from its
// interface.
func TestInterfaceUnprovedRecompilesUnderProof(t *testing.T) {
	root, src, out := stepsSetup(t)
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("first compile: %v", err)
	}
	bravai := filepath.Join(out, "stdlib", "steps.bravai")
	b, _ := os.ReadFile(bravai)
	var kept []string
	for _, l := range strings.Split(string(b), "\n") {
		if !strings.HasPrefix(l, "proved ") {
			kept = append(kept, l)
		}
	}
	if err := os.WriteFile(bravai, []byte(strings.Join(kept, "\n")), 0o644); err != nil {
		t.Fatal(err)
	}
	stepsLL := filepath.Join(out, "stdlib", "steps.ll")
	if err := os.Remove(stepsLL); err != nil {
		t.Fatal(err)
	}
	if err := stepsCompile(root, src, out); err != nil {
		t.Fatalf("second compile: %v", err)
	}
	if _, err := os.Stat(stepsLL); err != nil {
		t.Errorf("an interface without `proved` was read under the proof (%v)", err)
	}
}

// keepSource retains the argument of keep (it returns it) and not that of
// total (R-00-MUTABLE-22).
const keepSource = `package Keep is

    use Collections

public

    function keep(xs: List(Byte)) return List(Byte) require none ensure none is
        return xs
    end keep

    function total(xs: List(Byte)) return Integral require none ensure none is
        return count(xs)
    end total

    function apply_view(xs: List(Byte), cb: function(List(Byte)) return List(Byte))
        return List(Byte) require none ensure none is
        return cb(xs)
    end apply_view

    function forward_view(cb: function(List(Byte)) return List(Byte), xs: List(Byte))
        return List(Byte) require none ensure none is
        return apply_view(xs, cb)
    end forward_view
end Keep
`

// keepReader borrows a mutable binding through total only.
const keepReader = `use Collections
use Keep

function main() require none ensure none is
    mutable table: List(Byte) = List(Byte(1))
    size: Byte = Byte(total(table))
    table = append(table, Byte(2))
    _ = size
end main
`

// keepRetainer passes a mutable binding to keep, which retains it.
const keepRetainer = `use Collections
use Keep

function main() require none ensure none is
    mutable table: List(Byte) = List(Byte(1))
    kept: List(Byte) = keep(table)
    table = append(table, Byte(2))
    _ = kept
end main
`

// TestInterfaceUnitRecordsRetention — R-00-MUTABLE-22, R-12-MULTIFILE-9
// (finding #901): a unit's interface records the parameters each function
// retains, and a consumer compiled against the interface alone (no source,
// no body) is checked against that record: passing a `mutable` binding to
// keep is rejected; with the record edited to `retains none` it is accepted
// (the record, not a body, decided); an entry without the line is not read.
func TestInterfaceUnitRecordsRetention(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join(dir, "lib")
	if err := os.MkdirAll(filepath.Join(root, "Keep"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "Keep", "keep.brava"), keepSource)
	reader := filepath.Join(dir, "reader.brava")
	writeFile(t, reader, keepReader)
	out := filepath.Join(dir, "out")
	std, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatal(err)
	}
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	if err := compile(reader, flags{out: out, stdlibPath: std, extraStdlibPaths: []string{root},
		runner: fake.run, optPath: "opt", llcPath: "llc"}); err != nil {
		t.Fatalf("compile from source: %v", err)
	}
	orig, err := os.ReadFile(filepath.Join(out, "stdlib", "keep.bravai"))
	if err != nil {
		t.Fatal(err)
	}
	text := string(orig)
	if !strings.Contains(text, "function keep(xs: List(Byte)) return List(Byte)\n") ||
		!strings.Contains(text, "    retains xs\n") || !strings.Contains(text, "    retains none\n") {
		t.Fatalf("the interface does not record keep's retained parameter and total's none:\n%s", text)
	}
	if !strings.Contains(text, "    retains_if 1 2 1\n") || !strings.Contains(text, "    retains_if 2 1 1\n") {
		t.Fatalf("missing callback retention dependencies:\n%s", text)
	}
	view := strings.Replace(keepRetainer, "keep(table)", "forward_view(callback_view, table)", 1)
	readingView := strings.Replace(view, "function main()", `function callback_view(xs: List(Byte)) return List(Byte) is
    return List()
end callback_view

function main()`, 1)
	retainingView := strings.Replace(readingView, "return List()", "return xs", 1)
	legacy := strings.ReplaceAll(text, "    retention_checked\n", "")
	legacy = strings.ReplaceAll(legacy, "    retains_if 1 2 1\n", "")
	legacy = strings.ReplaceAll(legacy, "    retains_if 2 1 1\n", "")
	for _, tc := range []struct {
		name, consumer, from, to, wantErr string
	}{
		{"reader", keepReader, "", "", ""},
		{"known_callback_reads", readingView, "", "", ""},
		{"known_callback_retains", retainingView, "", "", "E_MUTABLE_ESCAPE"},
		{"legacy_unknown_retention", readingView, text, legacy, "E_MUTABLE_ESCAPE"},
		{"retainer", keepRetainer, "", "", "E_MUTABLE_ESCAPE"},
		{"record_says_none", keepRetainer, "    retains xs\n", "    retains none\n", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			d := t.TempDir()
			bare := filepath.Join(d, "lib")
			keepDir := filepath.Join(bare, "Keep")
			if err := os.MkdirAll(keepDir, 0o755); err != nil {
				t.Fatal(err)
			}
			iftext := text
			if tc.from != "" {
				iftext = strings.Replace(iftext, tc.from, tc.to, 1)
			}
			bravai := filepath.Join(d, "keep.bravai")
			writeFile(t, bravai, iftext)
			consumer := filepath.Join(d, "consumer.brava")
			writeFile(t, consumer, tc.consumer)
			f := flags{stdlibPath: std, extraStdlibPaths: []string{bare}, checkOnly: true}
			manifest, err := resolveManifest(f, consumer)
			if err != nil {
				t.Fatal(err)
			}
			ctx := &compileContext{stdlibPath: std, stdlibRoots: buildStdlibRoots(f), flags: f,
				compiledFiles: map[string]*compiledFile{}, inProgress: map[string]bool{}, Manifest: manifest}
			iface, err := pkgiface.Read(strings.NewReader(iftext))
			if err != nil {
				t.Fatal(err)
			}
			absDir, _ := filepath.Abs(keepDir)
			cf, err := interfaceUnit(iface, bravai, absDir, absDir, "keep", ctx)
			if err != nil {
				t.Fatalf("interfaceUnit: %v", err)
			}
			ctx.compiledFiles[absDir] = cf
			_, err = compileOne(consumer, ctx, false)
			switch {
			case tc.wantErr == "" && err != nil:
				t.Fatalf("consumer against the interface: %v", err)
			case tc.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tc.wantErr)):
				t.Fatalf("want %s, got %v", tc.wantErr, err)
			}
		})
	}
	stripped := strings.Replace(text, "    retains xs\n", "", 1)
	if _, err := pkgiface.Read(strings.NewReader(stripped)); err == nil {
		t.Errorf("an entry without its retains line was read")
	}
}

// shapesSource has a public group, a union of k = 1 (a String in one member
// only) and a private range the group names: the interface records the
// layout of each (format version 4, value representation design 9).
const shapesSource = `package Shapes is

public

    group Point is
        xp: Coord
        yp: Coord
        label: Boolean
    end Point

    type Mark is (Named(name: String), Plain(at: Coord))

    function width(p: Point) return Coord
        require none
        ensure none
    is
        return p.xp
    end width

private

    type Coord is 0..500

end Shapes
`

const shapesConsumer = `use Shapes

function main() require none ensure none is
    spot: Point = Point(xp = 3, yp = 4, label = TRUE)
    _ = width(spot)
end main
`

// TestInterfaceUnitChecksLayouts — value representation design 9. The
// interface records the layout of each type its public signatures name,
// the public group's with its fields; a unit read from it recomputes each
// from the restated declarations; a recorded layout that differs is a
// build error naming the type and both layouts, never a reason to read the
// unit from source.
func TestInterfaceUnitChecksLayouts(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join(dir, "lib")
	if err := os.MkdirAll(filepath.Join(root, "Shapes"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "Shapes", "shapes.brava"), shapesSource)
	src := filepath.Join(dir, "uses_shapes.brava")
	writeFile(t, src, shapesConsumer)
	out := filepath.Join(dir, "out")
	build := func() error {
		fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
		return compile(src, flags{out: out, stdlibPath: root, runner: fake.run, optPath: "opt", llcPath: "llc"})
	}
	if err := build(); err != nil {
		t.Fatalf("first compile: %v", err)
	}
	bravai := filepath.Join(out, "stdlib", "shapes.bravai")
	b, err := os.ReadFile(bravai)
	if err != nil {
		t.Fatal(err)
	}
	text := string(b)
	point := "layout Point inline size=6 align=2 k=0 ref=none niche=label@4=2 eb=i64 fields=xp:0:u16,yp:2:u16,label:4:u8\n"
	for _, want := range []string{"bravai 5\n", point,
		"layout Coord inline size=2 align=2 k=0 ref=none niche=@0=501 eb=i64\n",
		"layout Mark inline size=16 align=16 k=1 ref=8?tag@0/1:0 niche=$tag@0=2 eb=i64,i64\n"} {
		if !strings.Contains(text, want) {
			t.Errorf("interface lacks %q:\n%s", want, text)
		}
	}
	shapesLL := filepath.Join(out, "stdlib", "shapes.ll")
	if err := os.Remove(shapesLL); err != nil {
		t.Fatal(err)
	}
	if err := build(); err != nil {
		t.Fatalf("second compile (Shapes from its interface): %v", err)
	}
	if _, err := os.Stat(shapesLL); !os.IsNotExist(err) {
		t.Fatalf("shapes.ll was recreated: Shapes was not read from its interface (stat err = %v)", err)
	}
	wrong := strings.Replace(text, point, strings.Replace(point, "size=6", "size=8", 1), 1)
	if err := os.WriteFile(bravai, []byte(wrong), 0o644); err != nil {
		t.Fatal(err)
	}
	err = build()
	if err == nil {
		t.Fatal("third compile accepted an interface whose recorded layout differs")
	}
	if msg := err.Error(); !strings.Contains(msg, "the layout of type Point differs") ||
		!strings.Contains(msg, "size=8") || !strings.Contains(msg, "size=6") {
		t.Errorf("third compile: want the layout error naming Point and both layouts, got:\n%s", msg)
	}
	if _, err := os.Stat(shapesLL); !os.IsNotExist(err) {
		t.Errorf("third compile recreated shapes.ll: the mismatch fell back to the source")
	}
}
