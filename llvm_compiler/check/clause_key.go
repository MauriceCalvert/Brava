package check

import (
	"fmt"
	"reflect"
	"strings"

	"bravac/parse"
)

// ClauseKey renders a contract clause structurally (spans dropped), with
// the function's parameter names replaced by their positions so a provider
// may name a parameter differently from its slot.
func ClauseKey(fd *parse.FunctionDecl, e parse.Expr) string {
	names := map[string]int{}
	for i, p := range fd.Params {
		names[p.Name.Name] = i + 1
	}
	var b strings.Builder
	renderNode(&b, reflect.ValueOf(e), names)
	return b.String()
}

var clauseIdentType = reflect.TypeOf(parse.Ident{})
var clauseSpanType = reflect.TypeOf(parse.Span{})

func renderNode(b *strings.Builder, v reflect.Value, names map[string]int) {
	switch v.Kind() {
	case reflect.Invalid:
		b.WriteString("nil")
	case reflect.Interface, reflect.Ptr:
		if v.IsNil() {
			b.WriteString("nil")
			return
		}
		if v.Kind() == reflect.Ptr {
			b.WriteString("&")
		}
		renderNode(b, v.Elem(), names)
	case reflect.Slice, reflect.Array:
		b.WriteString("[")
		for i := 0; i < v.Len(); i++ {
			renderNode(b, v.Index(i), names)
			b.WriteString(",")
		}
		b.WriteString("]")
	case reflect.Struct:
		if v.Type() == clauseIdentType {
			n := v.Field(0).String()
			if i, ok := names[n]; ok {
				fmt.Fprintf(b, "$%d", i)
			} else {
				b.WriteString(n)
			}
			return
		}
		if v.Type() == clauseSpanType {
			return
		}
		b.WriteString(v.Type().Name() + "{")
		for i := 0; i < v.NumField(); i++ {
			if !v.Type().Field(i).IsExported() {
				continue
			}
			renderNode(b, v.Field(i), names)
			b.WriteString(";")
		}
		b.WriteString("}")
	case reflect.String:
		fmt.Fprintf(b, "%q", v.String())
	case reflect.Bool:
		fmt.Fprintf(b, "%t", v.Bool())
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		fmt.Fprintf(b, "%d", v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		fmt.Fprintf(b, "%d", v.Uint())
	case reflect.Float32, reflect.Float64:
		fmt.Fprintf(b, "%g", v.Float())
	}
}

