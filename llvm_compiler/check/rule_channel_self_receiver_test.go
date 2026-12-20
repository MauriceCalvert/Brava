package check

import "testing"

// The R-13-CLIFE-6 relation on hand-built types: T -> U when a T value
// can hold a Receiver(U) as a component.

var (
	testSenderBase   = &TypeInfo{Kind: TkClass}
	testReceiverBase = &TypeInfo{Kind: TkClass}
)

func testEnd(base *TypeInfo, elem *TypeInfo) *TypeInfo {
	return &TypeInfo{Kind: TkClass, InstanceOf: base, Params: []*TypeInfo{elem}}
}

func testEndOf(t *TypeInfo) string {
	if t == nil || len(t.Params) != 1 {
		return ""
	}
	switch t.InstanceOf {
	case testSenderBase:
		return "Sender"
	case testReceiverBase:
		return "Receiver"
	}
	return ""
}

func TestSelfReceiverDirectField(t *testing.T) {
	msg := &TypeInfo{Kind: TkGroup}
	msg.Fields = []Field{{Name: "reply", Type: testEnd(testReceiverBase, msg)}}
	if receiverCycle(nil, msg, testEndOf) == nil {
		t.Fatal("Msg holding Receiver(Msg) must lie on a cycle")
	}
}

func TestSelfReceiverThroughCollections(t *testing.T) {
	msg := &TypeInfo{Kind: TkUnion}
	list := &TypeInfo{Kind: TkSequence, Elem: testEnd(testReceiverBase, msg)}
	opt := &TypeInfo{Kind: TkRef, Elem: list}
	msg.Cases = []UnionCase{{Name: "Stop"}, {Name: "More", Fields: []Field{{Name: "rs", Type: opt}}}}
	if receiverCycle(nil, msg, testEndOf) == nil {
		t.Fatal("a variant's @List(Receiver(Msg)) must close the cycle")
	}
	mp := &TypeInfo{Kind: TkCollection, Key: &TypeInfo{Kind: TkString}, Value: testEnd(testReceiverBase, msg)}
	holder := &TypeInfo{Kind: TkGroup}
	holder.Fields = []Field{{Name: "m", Type: mp}}
	msg2 := &TypeInfo{Kind: TkGroup, Fields: []Field{{Name: "h", Type: holder}}}
	// msg2 holds Receiver(msg), not Receiver(msg2): msg2 lies on no cycle.
	if receiverCycle(nil, msg2, testEndOf) != nil {
		t.Fatal("Msg2 -> Msg -> Msg: Msg2 itself lies on no cycle")
	}
}

func TestSelfReceiverTwoTypes(t *testing.T) {
	a := &TypeInfo{Kind: TkGroup}
	b := &TypeInfo{Kind: TkGroup}
	a.Fields = []Field{{Name: "to_b", Type: testEnd(testReceiverBase, b)}}
	b.Fields = []Field{{Name: "to_a", Type: testEnd(testReceiverBase, a)}}
	path := receiverCycle(nil, a, testEndOf)
	if len(path) != 2 || path[0] != a || path[1] != b {
		t.Fatalf("want the cycle A, B; got %v", path)
	}
}

func TestSelfReceiverSenderAddsNoEdge(t *testing.T) {
	// A request carrying its reply Sender, and a type holding a Sender
	// of a type that holds a Receiver of it: no cycle (R-13-CLIFE-7
	// empties a queue no one can read).
	msg := &TypeInfo{Kind: TkGroup}
	msg.Fields = []Field{{Name: "reply", Type: testEnd(testSenderBase, msg)}}
	if receiverCycle(nil, msg, testEndOf) != nil {
		t.Fatal("Sender(Msg) inside Msg adds no edge")
	}
	a := &TypeInfo{Kind: TkGroup}
	b := &TypeInfo{Kind: TkGroup}
	a.Fields = []Field{{Name: "s", Type: testEnd(testSenderBase, b)}}
	b.Fields = []Field{{Name: "r", Type: testEnd(testReceiverBase, a)}}
	if receiverCycle(nil, a, testEndOf) != nil {
		t.Fatal("A holds Sender(B), B holds Receiver(A): no cycle")
	}
}

func TestSelfReceiverNestedReceiverIsNotWalked(t *testing.T) {
	// Receiver(Receiver(Voltage)) (R-13-SEND-4): Receiver(Voltage) ->
	// Voltage, and Voltage holds nothing.
	volt := &TypeInfo{Kind: TkRange, Low: 0, High: 240}
	inner := testEnd(testReceiverBase, volt)
	if receiverCycle(nil, inner, testEndOf) != nil {
		t.Fatal("Receiver(Voltage) lies on no cycle")
	}
	// A recursive type with no channel end terminates.
	node := &TypeInfo{Kind: TkGroup}
	node.Fields = []Field{{Name: "next", Type: &TypeInfo{Kind: TkRef, Elem: node}}}
	if receiverCycle(nil, node, testEndOf) != nil {
		t.Fatal("a recursive Node holds no Receiver")
	}
}

func TestChanTypeKeyStructural(t *testing.T) {
	msg := &TypeInfo{Kind: TkGroup}
	l1 := &TypeInfo{Kind: TkSequence, Elem: msg}
	l2 := &TypeInfo{Kind: TkSequence, Params: []*TypeInfo{msg}}
	if chanTypeKey(l1, 0) != chanTypeKey(l2, 0) {
		t.Fatal("two copies of List(Msg) must share a key")
	}
	if chanTypeKey(&TypeInfo{Kind: TkRef, Elem: msg}, 0) == chanTypeKey(msg, 0) {
		t.Fatal("@Msg and Msg differ")
	}
}
