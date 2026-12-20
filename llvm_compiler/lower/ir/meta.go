package ir

import (
	"fmt"
	"strconv"
	"strings"
)

// Metadata is a module's one registry of numbered metadata
// (docs/spec/design/llvm_facts_design.md 5.1): debug information and the lowering's own
// nodes (branch weights, loop hints) take their ids from it, so no range
// of ids is set aside for one emitter. A node is written as its text
// (`!{!"branch_weights", i32 1, i32 1048575}`) and referred to by the
// reference the registry gives (`!12`).
type Metadata struct {
	nodes []string
	named []string
	keyed map[string]string
}

// Add registers a node and gives its reference.
func (m *Metadata) Add(node string) string {
	m.nodes = append(m.nodes, node)
	return "!" + strconv.Itoa(len(m.nodes)-1)
}

// Reserve gives the reference of a node whose text is set later (Set): a
// node that names itself (`distinct !{!N, ...}`), or one completed after
// the nodes it refers to.
func (m *Metadata) Reserve() string {
	return m.Add("")
}

// Set gives the node at ref its text.
func (m *Metadata) Set(ref, node string) {
	m.nodes[m.index(ref)] = node
}

// Get is the text of the node at ref.
func (m *Metadata) Get(ref string) string {
	return m.nodes[m.index(ref)]
}

// Keyed registers once, under key, the node build writes, and gives its
// reference; build is given the node's own reference.
func (m *Metadata) Keyed(key string, build func(self string) string) string {
	if ref, ok := m.keyed[key]; ok {
		return ref
	}
	if m.keyed == nil {
		m.keyed = map[string]string{}
	}
	ref := m.Reserve()
	m.keyed[key] = ref
	m.Set(ref, build(ref))
	return ref
}

// Lookup gives the reference of the node registered under key by Keyed,
// and whether there is one.
func (m *Metadata) Lookup(key string) (string, bool) {
	ref, ok := m.keyed[key]
	return ref, ok
}

// Named adds a named metadata line (`!llvm.dbg.cu = !{!0}`).
func (m *Metadata) Named(line string) {
	m.named = append(m.named, line)
}

// Len is the number of numbered nodes registered.
func (m *Metadata) Len() int {
	return len(m.nodes)
}

// Lines prints the registry: the named lines, then every numbered node.
func (m *Metadata) Lines() []string {
	if len(m.nodes) == 0 && len(m.named) == 0 {
		return nil
	}
	out := append([]string(nil), m.named...)
	for i, node := range m.nodes {
		if node == "" {
			node = "!{}"
		}
		out = append(out, fmt.Sprintf("!%d = %s", i, node))
	}
	return out
}

func (m *Metadata) index(ref string) int {
	i, err := strconv.Atoi(strings.TrimPrefix(ref, "!"))
	if err != nil || i < 0 || i >= len(m.nodes) {
		panic("ir: no metadata node " + ref)
	}
	return i
}
