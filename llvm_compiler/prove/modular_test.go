package prove

import "testing"

// Modular scales (finding #2635 item 3, design §7.15): the reduction of a
// circle's arithmetic, and the window of an enumeration subset (#2780).

func TestReduceItv(t *testing.T) {
	for _, c := range []struct {
		name          string
		in            Itv
		lo, hi        int64
		want          Itv
		wantUnbounded bool
	}{
		{"inside the residues: the identity", rngI(7, 11), 0, 23, rngI(7, 11), false},
		{"the whole circle is itself", rngI(0, 23), 0, 23, rngI(0, 23), false},
		{"across the cut: the residues whole", rngI(20, 26), 0, 23, rngI(0, 23), false},
		{"one period up: shifted", rngI(24, 30), 0, 23, rngI(0, 6), false},
		{"one period down: shifted", rngI(-5, -1), 0, 23, rngI(19, 23), false},
		{"a point three periods up", ptI(75), 0, 23, ptI(3), false},
		{"centred, inside", rngI(-90, 90), -179, 180, rngI(-90, 90), false},
		{"centred, one period up", rngI(190, 200), -179, 180, rngI(-170, -160), false},
		{"more than a period wide", rngI(0, 100), 0, 7, rngI(0, 7), false},
	} {
		if got := reduceItv(c.in, bi(c.lo), bi(c.hi)); !got.eq(c.want) {
			t.Errorf("%s: reduce %s into %d..%d = %s, want %s", c.name, c.in, c.lo, c.hi, got, c.want)
		}
	}
	if got := reduceItv(Itv{nil, bi(5)}, bi(0), bi(7)); !got.eq(rngI(0, 7)) {
		t.Errorf("an interval open below reduces to the residues, got %s", got)
	}
}

// modProg is a function that binds `modreduce(sum)` of an interval to a
// type: the reduction as the translation (core/modular.go) writes it.
func modProg(sum, residues, target *Ty, vouched bool, args ...*Stmt) *Program {
	op := &Expr{K: EOpaque, Why: modReduceWhy, Typed: true, Ty: residues, Args: []*Expr{pr("add", v("p"), v("d"))}}
	if vouched {
		op.Scale = 1
	}
	body := append(append([]*Stmt{}, args...), decl("r", target, op))
	return &Program{Fns: []*Fn{{Name: "probe", Params: []Param{{Name: "p", Ty: sum}, {Name: "d", Ty: rangeTy("D", 0, 3)}}, Body: body}}}
}

func TestModReduceTerm(t *testing.T) {
	ring := rangeTy("Slot", 0, 7)
	// the sum of a slot and 0..3 is 0..10: reduced it is a slot, so any slot is a slot
	wantProven(t, modProg(ring, ring, ring, true))
	// ...but not an arc of the circle
	wantUnproven(t, modProg(ring, ring, rangeTy("Low", 0, 3), true), "computed 0..7 against 0..3")
	// the identity case: p in 0..2, d in 0..3, the exact sum 0..5 stays inside, so it is in 0..5
	wantProven(t, modProg(rangeTy("Few", 0, 2), ring, rangeTy("Six", 0, 5), true))
	wantUnproven(t, modProg(rangeTy("Few", 0, 2), ring, rangeTy("Five", 0, 4), true), "computed 0..5 against 0..4")
	// an unvouched argument (other units) is not read: the residues whole
	wantUnproven(t, modProg(rangeTy("Few", 0, 2), ring, rangeTy("Six", 0, 5), false), "computed 0..7 against 0..5")
}

func TestEnumSubsetWindow(t *testing.T) {
	day := &Ty{K: TEnum, Name: "Day", Lits: []string{"Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"}}
	week := &Ty{K: TEnum, Name: "Weekday", Lits: day.Lits, Win: []int{0, 4}}
	prog := func(ord int) *Program {
		lit := &Expr{K: EVal, V: &Val{K: VLit, Enum: "Day", Ord: ord}}
		return &Program{Fns: []*Fn{{Name: "probe", Body: block(decl("work", week, lit))}}}
	}
	wantProven(t, prog(2))
	wantProven(t, prog(4))
	wantUnproven(t, prog(5), "Sat is not in the subset Weekday")
	// a value of the whole enumeration is not known to be in the window
	whole := &Program{Fns: []*Fn{{Name: "probe", Params: []Param{{Name: "d", Ty: day}}, Body: block(decl("work", week, v("d")))}}}
	wantUnproven(t, whole, "not known to fit")
	// a value of the subset binds to the whole enumeration and to itself
	sub := &Program{Fns: []*Fn{{Name: "probe", Params: []Param{{Name: "w", Ty: week}}, Body: block(decl("any", day, v("w")), decl("same", week, v("w")))}}}
	wantProven(t, sub)
}
