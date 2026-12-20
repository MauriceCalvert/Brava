package facts

import "testing"

func TestLint(t *testing.T) {
	at := Provenance{Param: -1}
	for _, tc := range []struct {
		line  string
		given []Promise
		ok    bool
	}{
		{"  %p = getelementptr inbounds i8, ptr %b, i64 16", []Promise{Inbounds(L4, at)}, true},
		{"  %p = getelementptr inbounds i8, ptr %b, i64 16", nil, false},
		{"  %p = getelementptr i8, ptr %b, i64 16", []Promise{Inbounds(L4, at)}, false},
		{"  %v = load i64, ptr %p, align 8", []Promise{Align(8, Typed, at)}, true},
		{"  %s = alloca i64, align 8", nil, true},
		{`  call void @f(ptr @.str) ; nounwind "inbounds"`, nil, true},
		{"  unreachable", []Promise{Unreachable(C6, at)}, true},
		{"  %r = add nsw i64 %a, 1", nil, false},
		{"  %r = add i64 %a, 1", nil, true},
		{"  call void @g(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %st)", StatusSlot(), true},
	} {
		err := Lint(tc.line, tc.given)
		if (err == nil) != tc.ok {
			t.Errorf("%q given %v: %v", tc.line, tc.given, err)
		}
	}
}

func TestConstructorsNameTheirFacts(t *testing.T) {
	for _, f := range []func(){
		func() { NoReturn(L1) },
		func() { Inbounds(C1, Provenance{}) },
		func() { Align(3, L4, Provenance{}) },
		func() { Unreachable(L5, Provenance{}) },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Error("a promise made on the wrong fact was accepted")
				}
			}()
			f()
		}()
	}
	if ClassOf(L3) != Proof || ClassOf(R1) != Trusted || ClassOf(L1) != Structural {
		t.Error("fact classes")
	}
}

func TestUndefined(t *testing.T) {
	for line, want := range map[string]bool{
		"  %a = insertvalue {i1, i64} undef, i1 true, 0":                                 true,
		"  %a = insertvalue {i1, i64} zeroinitializer, i1 true, 0":                       false,
		"  %b = shufflevector <2 x i64> %x, <2 x i64> poison, <2 x i32> zeroinitializer": true,
		`@.s = private constant [6 x i8] c"undef\00"`:                                    false,
		"  ret void ; undef here once":                                                   false,
		"  %undef.x = add i64 %a, 1":                                                     false,
	} {
		if Undefined(line) != want {
			t.Errorf("Undefined(%q) != %v", line, want)
		}
	}
	if w := Words("@g = internal global i64 0, align 8"); len(w) != 0 {
		t.Errorf("a global's alignment is a request: %v", w)
	}
}

// TestCountedLoopCounter: K1 is structural, is spelled nsw / nuw one
// promise each, and is not irreducible (mode none drops it).
func TestCountedLoopCounter(t *testing.T) {
	if ClassOf(CountedLoop) != Structural {
		t.Error("K1 is a structural fact")
	}
	for _, p := range []Promise{NoWrapCounterS(), NoWrapCounterU()} {
		if p.Why() != CountedLoop || p.Irreducible() {
			t.Errorf("%s: fact %s, irreducible %v", p, p.Why(), p.Irreducible())
		}
	}
	if err := Lint("  %n = add nsw nuw i64 %c, 1", []Promise{NoWrapCounterS(), NoWrapCounterU()}); err != nil {
		t.Error(err)
	}
	if err := Lint("  %n = add nsw i64 %c, 1", nil); err == nil {
		t.Error("an nsw with no promise passed the lint")
	}
}
