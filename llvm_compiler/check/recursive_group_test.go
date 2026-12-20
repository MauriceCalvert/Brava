package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// Finding #992 part 1: a group's field that refers back to the group is a
// reference to the group itself (a cyclic TypeInfo), not `@<BadType>`.
func TestResolveRecursiveGroupSelfReference(t *testing.T) {
	src := "use Memory\ntype Height is 0..100\ngroup Node is\n    value: Height\n    left: @Node\nend Node\n"
	f, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	var gd *parse.GroupDecl
	for _, d := range f.Decls {
		if g, ok := d.(*parse.GroupDecl); ok {
			gd = g
		}
	}
	sym := cr.Symbols[gd]
	if sym == nil || sym.Type == nil || len(sym.Type.Fields) != 2 {
		t.Fatalf("group symbol: %+v", sym)
	}
	left := sym.Type.Fields[1].Type
	if left == nil || left.Kind != TkRef || left.Elem != sym.Type {
		t.Errorf("left: got %+v, want a reference to the group itself", left)
	}
}

// Finding #992 part 2: a group nested in a generic class sees the class's
// type parameters (`value: T` is Tree's T), and a class field or constructor
// parameter written `@Node` ahead of the nested group's declaration resolves
// to the group (the nested declaration resolves on demand).
func TestResolveNestedGroupInGenericClass(t *testing.T) {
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
            ht: Height
        end Node
    end Tree
end Trees
`
	f, cr, diags := parseAndResolve(t, src)
	if diag.HasErrors(diags) {
		t.Fatalf("%v", diags)
	}
	var node, tree *TypeInfo
	var ctor *TypeInfo
	parse.Walk(f, func(n parse.Node) {
		switch d := n.(type) {
		case *parse.GroupDecl:
			if s := cr.Symbols[d]; s != nil {
				node = s.Type
			}
		case *parse.ClassDecl:
			if s := cr.Symbols[d]; s != nil {
				tree = s.Type
			}
		case *parse.FunctionDecl:
			if s := cr.Symbols[d]; s != nil && d.Ctor != nil {
				ctor = s.Type
			}
		}
	})
	if node == nil || len(node.Fields) != 3 || tree == nil || len(tree.Fields) != 1 || ctor == nil || len(ctor.Params) != 1 {
		t.Fatalf("declarations: node %+v tree %+v ctor %+v", node, tree, ctor)
	}
	if v := node.Fields[0].Type; v == nil || v.Kind != TkTypeParam || v.ParamName != "T" {
		t.Errorf("value: got %+v, want the class's type parameter T", v)
	}
	if l := node.Fields[1].Type; l == nil || l.Kind != TkRef || l.Elem != node {
		t.Errorf("left: got %+v, want a reference to the group itself", l)
	}
	if r := tree.Fields[0].Type; r == nil || r.Kind != TkRef || r.Elem != node {
		t.Errorf("root: got %+v, want a reference to the nested group", r)
	}
	if p := ctor.Params[0]; p == nil || p.Kind != TkRef || p.Elem != node {
		t.Errorf("constructor parameter: got %+v, want a reference to the nested group", p)
	}
}
