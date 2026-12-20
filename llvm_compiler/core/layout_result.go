package core

import "bravac/check"

// layoutErrorSchema is the checked error record of a Layout Result.
type layoutErrorSchema struct {
	name, enum string
	fields     []string
	ordinals   map[string]int
}

func (t *translator) layoutErrorResult(rt *check.TypeInfo, hasOffset bool, reasons ...string) (layoutErrorSchema, bool) {
	if rt == nil || len(rt.Params) != 2 || rt.Params[1] == nil || rt.Params[1].Kind != check.TkGroup {
		return layoutErrorSchema{}, false
	}
	errorType := rt.Params[1]
	required := map[string]bool{"field_path": true, "reason": true}
	if hasOffset {
		required["bit_offset"] = true
	}
	if len(errorType.Fields) != len(required) {
		return layoutErrorSchema{}, false
	}
	schema := layoutErrorSchema{name: t.nameOf(errorType), ordinals: map[string]int{}}
	for _, field := range t.layout(errorType) {
		if !required[field.Name] {
			return layoutErrorSchema{}, false
		}
		schema.fields = append(schema.fields, field.Name)
		if field.Name == "reason" {
			if field.Type == nil || field.Type.Kind != check.TkEnum {
				return layoutErrorSchema{}, false
			}
			schema.enum = t.nameOf(field.Type)
			for i, name := range field.Type.EnumNames {
				schema.ordinals[name] = i
			}
		}
	}
	for _, reason := range reasons {
		if _, ok := schema.ordinals[reason]; !ok {
			return layoutErrorSchema{}, false
		}
	}
	return schema, true
}

func (schema layoutErrorSchema) reject(t *translator, offset T, path, reason string) T {
	values := map[string]T{
		"bit_offset": offset,
		"field_path": t.textLit(path),
		"reason":     eVal(valLit(schema.enum, schema.ordinals[reason])),
	}
	args := make([]T, 0, len(schema.fields))
	for _, field := range schema.fields {
		args = append(args, values[field])
	}
	record := eRecord(schema.name, schema.fields, args)
	return sRet(eInject("Err", eRecord("Err", []string{"error"}, []T{record})))
}
