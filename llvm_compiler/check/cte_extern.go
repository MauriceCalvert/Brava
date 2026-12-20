package check

import (
	"unicode/utf16"
	"unicode/utf8"

	"bravac/parse"
)

// External library operations the evaluator models (finding #1474). An
// `is external` function has no Brava body; its meaning is the runtime's,
// and a constant computed through it is evaluable only where the evaluator
// reproduces that meaning exactly. The set is closed: File's `OsName`
// construction from text and joining (the runtime holds a name as UTF-16
// code units, Runtime/os.brava), which the pure `join_path` of the
// platform's path separator needs.

// cteExternOp evaluates the external function fd named by its declaration;
// handled is false for any other.
func cteExternOp(env *cteEnv, fd *parse.FunctionDecl, args []cteValue, given []bool) (cteValue, bool, *cteError) {
	for i := range args {
		if !given[i] {
			return cteValue{}, false, nil
		}
	}
	if !cteIsFilePackageFunc(env, fd) {
		return cteValue{}, false, nil
	}
	switch fd.Name.Name {
	case "os_name_from_string":
		// the name of a text, none when the platform cannot hold it (a text
		// holding U+0000)
		if len(args) != 1 || args[0].kind != cvString {
			return cteValue{}, false, nil
		}
		s := args[0].s
		for _, r := range s {
			if r == 0 {
				return cteValue{kind: cvNone}, true, nil
			}
		}
		units := cteUTF16Units(s)
		if err := env.allocate(int64(len(units)) + 1); err != nil {
			return cteValue{}, true, err
		}
		return cteOsName(units), true, nil
	case "os_name_join":
		if len(args) != 1 || args[0].kind != cvList {
			return cteValue{}, false, nil
		}
		var units []cteValue
		for _, p := range args[0].items {
			u, ok := cteOsNameUnits(p)
			if !ok {
				return cteValue{}, false, nil
			}
			units = append(units, u...)
		}
		if err := env.allocate(int64(len(units)) + 1); err != nil {
			return cteValue{}, true, err
		}
		return cteOsName(units), true, nil
	}
	return cteValue{}, false, nil
}

// cteIsFilePackageFunc: fd is a function of package File, the only package
// whose externals the evaluator models.
func cteIsFilePackageFunc(env *cteEnv, fd *parse.FunctionDecl) bool {
	if env.cr == nil || env.cr.Effects == nil {
		return false
	}
	for _, f := range env.cr.Effects.PackageFuncs["File"][fd.Name.Name] {
		if f == fd {
			return true
		}
	}
	return false
}

func cteUTF16Units(s string) []cteValue {
	var units []cteValue
	for _, u := range utf16.Encode([]rune(s)) {
		units = append(units, cteInt(int64(u)))
	}
	return units
}

func cteOsName(units []cteValue) cteValue {
	return cteGroup("OsName", map[string]cteValue{"units": cteList(units)})
}

func cteOsNameUnits(v cteValue) ([]cteValue, bool) {
	if v.kind != cvGroup || v.typeName != "OsName" {
		return nil, false
	}
	u, ok := v.fields["units"]
	if !ok || u.kind != cvList {
		return nil, false
	}
	return u.items, true
}

var _ = utf8.RuneError
