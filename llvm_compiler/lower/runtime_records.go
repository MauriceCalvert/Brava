package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Runtime records: a group or class that crosses an `is external` boundary
// (a parameter or result of a function the runtime defines) is a cell the
// runtime builds or reads. The runtime is Brava code, but it reaches the
// fields of such a cell by byte offsets written in its source (store_i64(r,
// ...), load_ptr(ptr_add(x, 16))), so a change of the cell layout (value
// representation step 4 narrowed scalar fields and ordered them by alignment)
// moves a field away from the offset the runtime uses and nothing says so.
//
// runtimeRecords is the one table of those records. An entry states each
// field's offset as the runtime source uses it; declaring an `is external`
// function over a type without an entry, or with an entry that differs from
// check.CellLayoutOf's offsets, is an E_LOWER error that names the type and the
// field (BL-4: a layout change cannot silently break a runtime read). A type
// the runtime only passes along, never reads or builds, is listed with Opaque
// and the reason.
type runtimeRecord struct {
	// Source is the runtime source (file and function) that builds or reads it.
	Source string
	// Opaque is why the runtime does not read the fields ("" for a record it does).
	Opaque string
	// Fields are the field offsets as the runtime uses them, by declared name.
	Fields map[string]int
}

// runtimeRecords lists, by declared name, every standard-library group or class
// that a standard-library `is external` function takes or returns (audit of
// 2026-12-22: the packages Args, Channel, Concurrent, Display, Dos, Environment,
// File, Io, Net*, Process*, Shell*, Task and the rest that declare one).
var runtimeRecords = map[string]runtimeRecord{
	// Runtime: RtOsL1.os_name_new builds it (units at 0; the second word it
	// also writes is the retired in-object count, now the Store header's, and
	// lies past the cell); RtOsL0.os_name_units reads word 0.
	"OsName": {Source: "Runtime/RtOsL1 os_name_new, RtOsL0 os_name_units", Fields: map[string]int{"units": 0}},
	// Runtime: RtDos.dos_outcome builds five 8-byte words in this order. The
	// fields are Count (an 8-byte storage) so that the cell keeps that layout
	// (standard_source/Dos/dos.brava).
	"DosOutcome": {Source: "Runtime/RtDos dos_outcome", Fields: map[string]int{
		"status": 0, "code": 8, "exit_code": 16, "stdout": 24, "stderr": 32}},
	// Handles the runtime builds and the program only passes back: no field
	// is declared, so there is no offset to disagree on.
	"Sender":         {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
	"Receiver":       {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
	"SharedSender":   {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
	"SharedReceiver": {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
	"Task":           {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
	"TaskScope":      {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
	"CancelToken":    {Opaque: "a handle declared without fields: the runtime builds it, no field is read through the type"},
}

// externCrossingTypes are the groups and classes a short-form `is external`
// function takes or returns, through optionals, references and collections.
func (l *lowerer) externCrossingTypes(fd *parse.FunctionDecl) []*check.TypeInfo {
	sym := l.cr.Symbols[fd]
	if sym == nil || sym.Type == nil {
		return nil
	}
	var out []*check.TypeInfo
	seen := map[*check.TypeInfo]bool{}
	var walk func(ti *check.TypeInfo)
	walk = func(ti *check.TypeInfo) {
		if ti == nil || seen[ti] {
			return
		}
		seen[ti] = true
		switch ti.Kind {
		case check.TkGroup, check.TkClass:
			out = append(out, ti)
		case check.TkRef, check.TkSequence, check.TkSet, check.TkChannel:
			walk(ti.Elem)
		case check.TkCollection:
			walk(ti.Key)
			walk(ti.Value)
		}
	}
	for _, p := range sym.Type.Params {
		walk(p)
	}
	for _, r := range sym.Type.Returns {
		walk(r)
	}
	return out
}

// checkRuntimeBoundary judges every record type fd (an `is external` function)
// hands to the runtime against runtimeRecords.
func (l *lowerer) checkRuntimeBoundary(fd *parse.FunctionDecl) {
	if l.cr == nil || l.cr.RuntimeUnit || !l.cr.StandardLibrary || !fd.IsExternal || fd.Body != nil {
		return
	}
	for _, ti := range l.externCrossingTypes(fd) {
		gl, ok := l.layoutForTypeInfo(ti)
		key := gl.typeName
		if !ok {
			// a generic class (Sender(T), Task(T)) has no layout of its own
			// here: it is judged by its declared name
			key = l.baseTypeName(ti)
		}
		lay := check.CellLayoutOf(ti, cellTarget)
		offsets := map[string]int{}
		for _, c := range lay.Components {
			offsets[c.Name] = c.Offset
		}
		if lay.Kind == "hardware" {
			continue // laid out in declaration order by rule (R-16-CIF-4)
		}
		if ok && builtinRuntimeRecord(gl) {
			continue // a universe record: TestCellLayoutRuntimeRecords
		}
		rec, ok := runtimeRecords[key]
		if !ok {
			l.errorf("%s takes or returns the %s %s over `is external`: the runtime reads or builds its cell at offsets of its own, and %s has no entry in lower.runtimeRecords (cell: %s)",
				fd.Name.Name, recordKind(ti), key, key, describeOffsets(lay))
			continue
		}
		if rec.Opaque != "" {
			if len(lay.Components) > 0 {
				l.errorf("%s: %s is listed in lower.runtimeRecords as an opaque handle (%s) but declares fields (%s)",
					fd.Name.Name, key, rec.Opaque, describeOffsets(lay))
			}
			continue
		}
		for name, want := range rec.Fields {
			got, found := offsets[name]
			if !found || got != want {
				l.errorf("%s: the runtime (%s) uses offset %d for %s.%s, the cell layout puts it at %s (cell: %s)",
					fd.Name.Name, rec.Source, want, key, name, offsetText(got, found), describeOffsets(lay))
			}
		}
		for _, c := range lay.Components {
			if _, listed := rec.Fields[c.Name]; !listed {
				l.errorf("%s: the runtimeRecords entry of %s does not list the field %s (offset %d)", fd.Name.Name, key, c.Name, c.Offset)
			}
		}
	}
}

func builtinRuntimeRecord(gl groupLayout) bool { return gl.runtimeRecord }

func recordKind(ti *check.TypeInfo) string {
	if ti.Kind == check.TkClass {
		return "class"
	}
	return "group"
}

func offsetText(off int, found bool) string {
	if !found {
		return "(no such field)"
	}
	return fmt.Sprint(off)
}

func describeOffsets(lay *check.Layout) string {
	var parts []string
	for _, c := range lay.Components {
		parts = append(parts, fmt.Sprintf("%s@%d/%d", c.Name, c.Offset, c.Size))
	}
	return strings.Join(parts, " ")
}
