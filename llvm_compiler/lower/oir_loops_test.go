package lower

import "testing"

func TestGuardEmptyAndBoolInt(t *testing.T) {
	if boolInt(true) != 1 || boolInt(false) != 0 {
		t.Error("boolInt")
	}
	// `while v < bound` is empty when v >= bound; `v <= bound` when v > bound
	if guardEmpty(true) != "sge" || guardEmpty(false) != "sgt" {
		t.Error("guardEmpty")
	}
}

// A chunk exists only for a List walk or a unit-step range of the word: the
// iterators the emitter cannot cut at a position (lazy, Map entries, packs,
// class, stream) have no chunk form, so the loop pass's chunk ops on them
// are refused and the function falls back to the loops as built.
func TestNextChunkOK(t *testing.T) {
	e := &oirEmitter{}
	if e.nextChunkOK(nil) {
		t.Error("no iterator has no chunk form")
	}
	if !e.nextChunkOK(&oirIter{list: true}) {
		t.Error("a List walk has a chunk form")
	}
	for name, it := range map[string]*oirIter{
		"lazy":   {list: true, lazy: true},
		"mapKV":  {list: true, mapKV: true},
		"class":  {list: true, cls: true},
		"stream": {list: true, stream: "s"},
	} {
		if e.nextChunkOK(it) {
			t.Errorf("a %s iterator has no chunk form", name)
		}
	}
	if e.nextChunkOK(&oirIter{hasStep: true}) {
		t.Error("a stepped range has no chunk form")
	}
}

// The chunk is capped so the budget a task has left is never overshot by a
// chunk much larger than the poll interval.
func TestChunkCap(t *testing.T) {
	if chunkCap != 1024 {
		t.Errorf("chunkCap = %d", chunkCap)
	}
}
