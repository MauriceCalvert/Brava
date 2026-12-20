package check

import (
	"strings"
	"testing"
)

// R-13-SEND-4 / R-13-SEND-7 (finding #1301): a bounded set or map is a
// message type but has no default layout, so it is not wire-encodable
// without an explicit layout; a bounded list of bytes is.
func TestWireEncodableBoundedCollections(t *testing.T) {
	c := &checker{}
	b := &TypeInfo{Kind: TkByte}
	list := &TypeInfo{Kind: TkSequence, Elem: b, BoundedCap: 4}
	set := &TypeInfo{Kind: TkSet, Elem: b, BoundedCap: 4}
	mp := &TypeInfo{Kind: TkCollection, Key: b, Value: b, BoundedCap: 4}
	holder := &TypeInfo{Kind: TkGroup, Fields: []Field{{Name: "m", Type: mp}}}

	for _, ti := range []*TypeInfo{list, set, mp, holder} {
		if !c.messageTI(ti, map[*TypeInfo]bool{}) {
			t.Errorf("%v: a bounded collection of bytes is a message type", ti.Kind)
		}
	}
	if !c.WireEncodableTI(list) || c.WireEncodableReason(list) != "" {
		t.Error("BoundedList(Byte, 4) is wire-encodable")
	}
	for name, ti := range map[string]*TypeInfo{"BoundedSet": set, "BoundedMap": mp, "group holding a BoundedMap": holder} {
		if c.WireEncodableTI(ti) {
			t.Errorf("%s with no explicit layout must not be wire-encodable", name)
		}
		if r := c.WireEncodableReason(ti); !strings.Contains(r, "explicit `layout`") {
			t.Errorf("%s: reason %q does not name the way out", name, r)
		}
	}
	unbounded := &TypeInfo{Kind: TkSequence, Elem: b}
	if c.WireEncodableTI(unbounded) || !strings.Contains(c.WireEncodableReason(unbounded), "message type") {
		t.Error("an unbounded List is not a message type, so not wire-encodable")
	}
}
