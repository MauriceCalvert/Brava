package core

import (
	"testing"

	"bravac/check"
)

// TestFieldValueTyCycle (#992 audit): a group that holds itself through a List
// (`kids: List(Node)`) is no record of scalars, and the walk terminates.
func TestFieldValueTyCycle(t *testing.T) {
	node := &check.TypeInfo{Kind: check.TkGroup}
	node.Fields = []check.Field{
		{Name: "value", Type: &check.TypeInfo{Kind: check.TkTypeParam, ParamName: "T"}},
		{Name: "kids", Type: &check.TypeInfo{Kind: check.TkSequence, Elem: node}},
	}
	if fieldValueTy(node) {
		t.Errorf("a recursive group read as a record of scalars")
	}
	flat := &check.TypeInfo{Kind: check.TkGroup, Fields: []check.Field{{Name: "a", Type: &check.TypeInfo{Kind: check.TkBoolean}}}}
	if !fieldValueTy(&check.TypeInfo{Kind: check.TkGroup, Fields: []check.Field{{Name: "x", Type: flat}, {Name: "y", Type: flat}}}) {
		t.Errorf("a group of scalar groups (the same group twice) is a record")
	}
}
