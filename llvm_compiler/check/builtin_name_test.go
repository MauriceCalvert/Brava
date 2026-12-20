package check

import "testing"

// TestBuiltinTypeNameCanonical: a built-in type with several spellings
// displays its canonical one on every call, never an alias chosen by map
// iteration order (finding #940).
func TestBuiltinTypeNameCanonical(t *testing.T) {
	want := map[*TypeInfo]string{
		typeIntegral:  "Integral",
		typeCountable: "Countable",
		typeReal:      "Real",
		typeString:    "String",
	}
	for i := 0; i < 50; i++ {
		for ti, name := range want {
			if got := DisplayName(nil, ti); got != name {
				t.Fatalf("DisplayName = %q, want %q", got, name)
			}
			if got, ok := BuiltinTypeName(ti); !ok || got != name {
				t.Fatalf("BuiltinTypeName = %q, %v, want %q", got, ok, name)
			}
		}
	}
	// Every built-in TypeInfo has exactly one canonical name.
	for name, ti := range BuiltinTypes() {
		canon, ok := BuiltinTypeName(ti)
		if !ok {
			t.Errorf("%s: no canonical name", name)
		}
		if !builtinAliasNames[name] && canon != name {
			t.Errorf("%s: canonical name is %q", name, canon)
		}
	}
}
