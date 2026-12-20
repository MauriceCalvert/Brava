package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// Finding #998: a group nested in a generic class is the implicit instance
// Node(T) over the class's parameters, and the class's instance holds the
// instance of the group over its arguments, the cycle mapped to a cycle.
func TestNestedGroupInGenericClassInstance(t *testing.T) {
	src := `package Trees is
    use Memory
public
    type Height is 0..100
    class Tree(T: Comparable) is
    public
        function tree() return Tree(T) is
            return Tree(NONE)
        end tree
    private
        constructor Tree(root_value: @Node)
            require none
        is
            root = root_value
        end Tree
        root: @Node
        group Node is
            value: T
            left: @Node
        end Node
    end Tree
end Trees
`
	f, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	var node, tree *TypeInfo
	parse.Walk(f, func(n parse.Node) {
		switch d := n.(type) {
		case *parse.GroupDecl:
			node = cr.Symbols[d].Type
		case *parse.ClassDecl:
			tree = cr.Symbols[d].Type
		}
	})
	if node == nil || tree == nil || len(node.Params) != 1 || node.Params[0].Kind != TkTypeParam {
		t.Fatalf("Node: want Params [T], got %+v", node)
	}
	if !mentionsTypeParam(node) {
		t.Errorf("Node(T) is not seen as open")
	}
	inst := instantiate(cr, tree, []*TypeInfo{typeIntegral})
	root := inst.Fields[0].Type
	if root == nil || root.Kind != TkRef || root.Elem == nil || root.Elem == node {
		t.Fatalf("Tree(Integer).root: got %+v, want a reference to Node(Integer)", root)
	}
	n := root.Elem
	if v := n.Fields[0].Type; v != typeIntegral {
		t.Errorf("Node(Integer).value: got %+v, want Integer", v)
	}
	if l := n.Fields[1].Type; l == nil || l.Kind != TkRef || l.Elem != n {
		t.Errorf("Node(Integer).left: got %+v, want a reference to Node(Integer) itself", l)
	}
}

// Finding #998: a field held in a List of the group's own instances is
// substituted deep.
func TestGenericGroupListFieldSubstituted(t *testing.T) {
	src := "type Small is 0..100\ngroup Tree(T) is\n    value: T\n    kids: List(Tree(T))\nend Tree\nfunction use_it(t: Tree(Small)) return Small require none ensure none is\n    return t.value\nend use_it\n"
	f, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	var inst *TypeInfo
	parse.Walk(f, func(n parse.Node) {
		if d, ok := n.(*parse.FunctionDecl); ok {
			inst = cr.Symbols[d].Type.Params[0]
		}
	})
	kids := inst.Fields[1].Type
	if kids == nil || kids.Kind != TkSequence || seqElementType(kids) != inst {
		t.Errorf("kids: got %+v, want a List of Tree(Small) itself", kids)
	}
}
