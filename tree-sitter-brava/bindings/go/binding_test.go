package tree_sitter_brava_test

import (
	"testing"

	tree_sitter "github.com/smacker/go-tree-sitter"
	"github.com/tree-sitter/tree-sitter-brava"
)

func TestCanLoadGrammar(t *testing.T) {
	language := tree_sitter.NewLanguage(tree_sitter_brava.Language())
	if language == nil {
		t.Errorf("Error loading Brava grammar")
	}
}
