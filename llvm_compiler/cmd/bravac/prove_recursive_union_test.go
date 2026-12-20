package main

import (
	"path/filepath"
	"testing"
)

func TestProveMixedRecursiveUnion(t *testing.T) {
	src := filepath.Join(t.TempDir(), "mixed_union.brava")
	writeFile(t, src, `use Collections
use Json

function mixed_literal(id: JsonValue) return JsonValue require none ensure none is
    failure: JsonValue = JsonValue.JsonObject(members = Map("code" = JsonValue.JsonNull))
    return JsonValue.JsonObject(members = Map("id" = id, "error" = failure))
end mixed_literal

function mixed_put(id: JsonValue) return JsonValue require none ensure none is
    members: Map(String, JsonValue) = Map("code" = JsonValue.JsonNull)
    return JsonValue.JsonObject(members = put(members, "id", id))
end mixed_put

function mixed_branch(id: JsonValue, found: Boolean) return JsonValue require none ensure none is
    version: JsonValue = JsonValue.JsonNull
    if found
        version = id
    end if
    return version
end mixed_branch
`)
	libs := filepath.Join("..", "..", "..", "standard_source")
	if err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: libs}); err != nil {
		t.Fatal(err)
	}
}
