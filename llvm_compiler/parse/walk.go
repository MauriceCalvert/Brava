package parse

import "reflect"

var nodeIface = reflect.TypeOf((*Node)(nil)).Elem()

// Walk calls fn for every AST node reachable from root (root included),
// walking struct fields, slices and interfaces by reflection so that no
// node kind is missed when new node types are added.
func Walk(root Node, fn func(Node)) {
	if root == nil {
		return
	}
	visited := map[uintptr]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Ptr:
			if v.IsNil() {
				return
			}
			p := v.Pointer()
			if visited[p] {
				return
			}
			visited[p] = true
			if v.CanInterface() && v.Type().Implements(nodeIface) {
				fn(v.Interface().(Node))
			}
			walk(v.Elem())
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				walk(v.Field(i))
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(root))
}
