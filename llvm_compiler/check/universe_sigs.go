package check

// builtinSignatures are the parameter lists the universe gives the operations
// it binds without a declaration and that store a value into a collection
// (`append(s: List(T), e: T)`, `put(c: Map(K, V), k: K, v: V)`, ...), one per
// receiver kind: the checker judges each argument against what its parameter
// requires, as for a declared function (R-02-CONV-7 in a generic body, #3496).
// A built-in that takes a parameter of type T and has no entry is a finding of
// TestUniverseOperationsStoringTHaveSignatures. nil for any other built-in.
func builtinSignatures(name string) []*TypeInfo {
	t := &TypeInfo{Kind: TkTypeParam, ParamName: "T"}
	k := &TypeInfo{Kind: TkTypeParam, ParamName: "K"}
	v := &TypeInfo{Kind: TkTypeParam, ParamName: "V"}
	list := &TypeInfo{Kind: TkSequence, Elem: t}
	set := &TypeInfo{Kind: TkSet, Elem: t}
	queue := &TypeInfo{Kind: TkClass, GenericName: "PriorityQueue", Params: []*TypeInfo{t}}
	table := &TypeInfo{Kind: TkCollection, Key: k, Value: v, Params: []*TypeInfo{k, v}}
	sig := func(params ...*TypeInfo) *TypeInfo { return &TypeInfo{Kind: TkFunc, Params: params} }
	switch name {
	case "append", "prepend":
		return []*TypeInfo{sig(list, t)}
	case "insert":
		return []*TypeInfo{sig(list, nil, t)}
	case "add":
		return []*TypeInfo{sig(set, t)}
	case "enqueue":
		return []*TypeInfo{sig(queue, t)}
	case "put":
		return []*TypeInfo{sig(table, k, v), sig(list, nil, t)}
	}
	return nil
}
