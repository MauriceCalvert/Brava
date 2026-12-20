package lower

import (
	"os"
	"regexp"
	"strconv"
	"strings"
	"testing"
)

// The block the lowerer reserves is the one static_block.brava lays out,
// and every offset of its layout lies inside it.
func TestStaticBlockInStep(t *testing.T) {
	src, err := os.ReadFile(runtimeFile(t, storeRuntimeDir(t), "static_block.brava"))
	if err != nil {
		t.Fatal(err)
	}
	re := regexp.MustCompile(`(?m)^\s*(STATIC_[A-Z_]+):\s*Count\s*=\s*(\d+)`)
	got := map[string]int{}
	for _, m := range re.FindAllStringSubmatch(string(src), -1) {
		n, _ := strconv.Atoi(m[2])
		got[m[1]] = n
	}
	if got["STATIC_BLOCK_BYTES"] != staticBlockBytes {
		t.Fatalf("STATIC_BLOCK_BYTES = %d in static_block.brava, lower/static_block.go reserves %d",
			got["STATIC_BLOCK_BYTES"], staticBlockBytes)
	}
	// The last word of each region (the pool's 8 classes of 32 bytes, the
	// per-kind counts, the quarantine's 4 words) stays inside the block.
	ends := map[string]int{"STATIC_STORE_CELLS": 8 * 32, "STATIC_HEAP_LIVE": 8, "STATIC_HEAP_DESCS": 8,
		"STATIC_HEAP_LIVE_KIND": storeKinds * 8, "STATIC_HEAP_CELLS": 4 * 8, "STATIC_PANIC_ROOT": 5976,
		"STATIC_FILE_QUEUE": 5 * 8, "STATIC_PROCESS_PIPE": 8, "STATIC_PROCESS_CLOCK": 3 * 8,
		"STATIC_NET_REACTOR": 67 * 8, "STATIC_W_MAIN": 6272}
	for name, n := range ends {
		off, ok := got[name]
		if !ok {
			t.Errorf("%s missing from static_block.brava", name)
			continue
		}
		if off%8 != 0 || off+n > staticBlockBytes {
			t.Errorf("%s at %d (+%d bytes) is not an aligned region of the %d-byte block", name, off, n, staticBlockBytes)
		}
	}
}

// The runtime's dup / drop / unique (store_count.brava) and the emitted
// brava_store_dup / drop / unique (store.go) keep the same three rules:
// the immortal count is never changed, the sole holder is the last without
// an update, and unique is a count of exactly 1.
func TestStoreCountInStep(t *testing.T) {
	src, err := os.ReadFile(runtimeFile(t, storeRuntimeDir(t), "store_count.brava"))
	if err != nil {
		t.Fatal(err)
	}
	brava := string(src)
	body := func(text, start, end string) string {
		i := strings.Index(text, start)
		if i < 0 {
			t.Fatalf("%q not found", start)
		}
		j := strings.Index(text[i:], end)
		if j < 0 {
			t.Fatalf("%q not closed by %q", start, end)
		}
		return text[i : i+j]
	}
	for _, c := range []struct{ fn, ir, bravaStart, bravaEnd string }{
		{"dup", "@brava_store_dup(", "function dup(", "end dup"},
		{"drop", "@brava_store_drop(", "function drop(", "end drop"},
		{"unique", "@brava_store_unique(", "function unique(", "end unique"},
	} {
		ir := body(storeHelpers("", ""), c.ir, "\n}")
		bv := body(brava, c.bravaStart, c.bravaEnd)
		if !strings.Contains(ir, "i64 -8") || !strings.Contains(bv, "raw_sub(0, STORE_COUNT_AT)") {
			t.Errorf("%s: the count word is not at -8 in both halves", c.fn)
		}
		// both halves choose the plain path on the same link word (rule A1)
		if !strings.Contains(ir, "load i64, ptr "+MultitaskSymbol) || !strings.Contains(ir, "%plain = icmp eq i64 %mt, 0") ||
			!strings.Contains(bv, "multitask_word() == 0") {
			t.Errorf("%s: the halves do not both read the link word %s", c.fn, MultitaskSymbol)
		}
		switch c.fn {
		case "dup":
			if !strings.Contains(ir, "%pimm = icmp eq i64 %pcur, 0") || !strings.Contains(ir, "%pnew = add i64 %pcur, 1") ||
				!strings.Contains(bv, "now <> STORE_IMMORTAL") || !strings.Contains(bv, "store_i64(count, raw_add(now, 1))") {
				t.Errorf("dup: the plain halves differ on the immortal skip or the increment")
			}
			if !strings.Contains(ir, "icmp eq i64 %cur, 0") || !strings.Contains(ir, "atomicrmw add ptr %rc, i64 1") ||
				!strings.Contains(bv, "== STORE_IMMORTAL") || !strings.Contains(bv, "atomic_add(count, 1)") {
				t.Errorf("dup: the halves differ on the immortal skip or the increment")
			}
		case "drop":
			if !strings.Contains(ir, "%psole = icmp eq i64 %pcur, 1") || !strings.Contains(ir, "%pimm = icmp eq i64 %pcur, 0") ||
				!strings.Contains(ir, "%pnew = sub i64 %pcur, 1") ||
				!strings.Contains(bv, "held == 1") || !strings.Contains(bv, "held == STORE_IMMORTAL") ||
				!strings.Contains(bv, "store_i64(count, raw_sub(held, 1))") {
				t.Errorf("drop: the plain halves differ on the sole holder, the immortal keep or the decrement")
			}
			if !strings.Contains(ir, "icmp eq i64 %cur, 1") || !strings.Contains(ir, "icmp eq i64 %cur, 0") ||
				!strings.Contains(ir, "atomicrmw sub ptr %rc, i64 1") || !strings.Contains(ir, "icmp eq i64 %old, 1") ||
				!strings.Contains(bv, "now == 1") || !strings.Contains(bv, "now == STORE_IMMORTAL") ||
				!strings.Contains(bv, "atomic_add(count, raw_sub(0, 1)) == 1") {
				t.Errorf("drop: the halves differ on the sole holder, the immortal keep or the decrement")
			}
		case "unique":
			if !strings.Contains(ir, "icmp eq i64 %cur, 1") || !strings.Contains(bv, "== 1") {
				t.Errorf("unique: the halves differ on the count of 1")
			}
		}
	}
	if storeImmortal != 0 || !strings.Contains(brava, "STORE_COUNT_AT: Count = 8") {
		t.Errorf("the immortal count or the count word's place moved")
	}
}
