package parse

import "testing"

// Finding #434: constructors parse and desugar into functions.

const ctorSrc = `class Box is
public
    constructor Box(w: Dim)
        require none
    is
        width = w
        height = w
    end Box

    constructor Box(from old: Box, h: Dim)
        require none
    is
        height = h
    end Box
private
    width: Dim
    height: Dim
end Box
`

func TestConstructorDesugar(t *testing.T) {
	f := mustParse(t, ctorSrc)
	cd := f.Decls[0].(*ClassDecl)
	plain := cd.Public[0].(*FunctionDecl)
	if plain.Ctor == nil || plain.Ctor.Template || plain.Name.Name != "new_Box" {
		t.Fatalf("plain constructor: %+v", plain)
	}
	if got := len(plain.Body.Stmts); got != 3 {
		t.Fatalf("plain body: %d statements, want 2 field locals + return", got)
	}
	if tv, ok := plain.Body.Stmts[0].(*TypedVarDecl); !ok || !tv.CtorField || tv.Name.Name != "width" {
		t.Fatalf("field assignment not desugared: %#v", plain.Body.Stmts[0])
	}
	ret := plain.Body.Stmts[2].(*ReturnStmt)
	call := ret.Values[0].(*CallExpr)
	if !call.Synthetic || len(call.Args) != 2 || call.Args[0].Name.Name != "width" {
		t.Fatalf("synthetic construction: %#v", call)
	}
	tmpl := cd.Public[1].(*FunctionDecl)
	if tmpl.Ctor == nil || !tmpl.Ctor.Template || tmpl.Name.Name != "copy_Box" || !tmpl.Params[0].From {
		t.Fatalf("template constructor: %+v", tmpl)
	}
	tcall := tmpl.Body.Stmts[len(tmpl.Body.Stmts)-1].(*ReturnStmt).Values[0].(*CallExpr)
	if len(tcall.Args) != 2 || tcall.Args[0].Name.Name != "" || tcall.Args[1].Name.Name != "height" {
		t.Fatalf("template construction: %#v", tcall)
	}
	if CtorDisplayName("copy_Box") != "Box" || CtorDisplayName("new_value") != "new_value" {
		t.Fatalf("CtorDisplayName")
	}
}

func TestConstructorRules(t *testing.T) {
	cases := []struct{ name, code, src string }{
		{"ensure", "E_FUNCTION_FORM", "class B is\npublic\n    constructor B(w: D)\n        require none\n        ensure none\n    is\n        x = w\n    end B\nprivate\n    x: D\nend B\n"},
		{"return", "E_FUNCTION_FORM", "class B is\npublic\n    constructor B(w: D)\n        require none\n    is\n        x = w\n        return\n    end B\nprivate\n    x: D\nend B\n"},
		{"missing", "E_GROUP_MISSING_FIELD", "class B is\npublic\n    constructor B(w: D)\n        require none\n    is\n        x = w\n    end B\nprivate\n    x: D\n    y: D\nend B\n"},
		{"twice", "E_FIELD_WRITE", "class B is\npublic\n    constructor B(w: D)\n        require none\n    is\n        x = w\n        x = w\n    end B\nprivate\n    x: D\nend B\n"},
		{"nested", "E_CLASS_PRIVATE", "class B is\npublic\n    constructor B(w: D)\n        require none\n    is\n        if TRUE\n            x = w\n        end if\n        x = w\n    end B\nprivate\n    x: D\nend B\n"},
		{"shadow", "E_SHADOW", "class B is\npublic\n    constructor B(x: D)\n        require none\n    is\n        x = x\n    end B\nprivate\n    x: D\nend B\n"},
		{"name", "E_FUNCTION_FORM", "class B is\npublic\n    constructor C(w: D)\n        require none\n    is\n        x = w\n    end C\nprivate\n    x: D\nend B\n"},
		{"placement", "E_FUNCTION_FORM", "class B is\npublic\n    function f(b: B) return D require none ensure none is\n        return b.x\n    end f\n    constructor B(w: D)\n        require none\n    is\n        x = w\n    end B\nprivate\n    x: D\nend B\n"},
		{"default", "E_FUNCTION_FORM", "class B is\npublic\n    constructor B(w: D = 1)\n        require none\n    is\n        x = w\n    end B\nprivate\n    x: D\nend B\n"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) { parseWithError(t, tc.src, tc.code) })
	}
}
