package oir

import (
	"math"
	"math/big"
	"testing"
)

func bi(n int64) *big.Int { return big.NewInt(n) }

func TestIntervalIntegersAreExact(t *testing.T) {
	a := intIv(bi(-3), bi(5))
	b := intIv(bi(2), bi(7))
	if s := addInt(a, b); s.lo.Int64() != -1 || s.hi.Int64() != 12 {
		t.Errorf("add: %s", s)
	}
	if s := subInt(a, b); s.lo.Int64() != -10 || s.hi.Int64() != 3 {
		t.Errorf("sub: %s", s)
	}
	if s := mulInt(a, b); s.lo.Int64() != -21 || s.hi.Int64() != 35 {
		t.Errorf("mul: %s", s)
	}
	// past the word: exact, not wrapped
	big1 := intIv(bi(math.MaxInt64), bi(math.MaxInt64))
	if s := addInt(big1, big1); s.lo.IsInt64() || s.lo.Sign() <= 0 {
		t.Errorf("add past the word: %s", s)
	}
}

func TestIntervalJoinMeetOrder(t *testing.T) {
	a := intIv(bi(0), bi(4))
	b := intIv(bi(2), bi(9))
	j := joinIv(a, b)
	if j.lo.Int64() != 0 || j.hi.Int64() != 9 {
		t.Errorf("join: %s", j)
	}
	m := meetIv(a, b)
	if m.lo.Int64() != 2 || m.hi.Int64() != 4 {
		t.Errorf("meet: %s", m)
	}
	if !leqIv(a, j) || leqIv(j, a) {
		t.Errorf("order of %s and %s", a, j)
	}
	if !leqIv(a, intTop()) {
		t.Errorf("everything is under the top")
	}
}

func TestIntervalRealsMoveOutward(t *testing.T) {
	a := realIv(0.1, 0.1)
	s := addReal(a, a)
	if !(s.flo < 0.2 && s.fhi > 0.2) {
		t.Errorf("0.1 + 0.1 must bracket 0.2 strictly: %s", s)
	}
	m := mulReal(realIv(-2, 3), realIv(-5, 4))
	if m.flo > -15 || m.fhi < 12 {
		t.Errorf("mul: %s", m)
	}
}
