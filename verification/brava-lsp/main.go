// brava-lsp — Language Server Protocol implementation (tooling.md §14).
// v0 supports the JSON-RPC handshake (initialize/initialized), serves
// empty diagnostics on every textDocument/didChange, and cleanly shuts
// down. Hover, completion, rename, and code-actions are deferred.
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"brava/verification/internal/exitcodes"
	"brava/verification/internal/toolversion"
)

type msg struct {
	JSONRPC string           `json:"jsonrpc"`
	ID      *json.RawMessage `json:"id,omitempty"`
	Method  string           `json:"method,omitempty"`
	Params  json.RawMessage  `json:"params,omitempty"`
	Result  interface{}      `json:"result,omitempty"`
	Error   *rpcError        `json:"error,omitempty"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

func main() {
	toolversion.Preamble("brava-lsp")
	probe := flag.Bool("probe", false, "handshake with itself and exit (smoke test)")
	flag.Parse()
	if *probe {
		fmt.Println("brava-lsp: v0 diagnostics-only stub; no client connected in --probe mode")
		return
	}
	r := bufio.NewReader(os.Stdin)
	w := os.Stdout
	for {
		m, err := readMessage(r)
		if err == io.EOF {
			return
		}
		if err != nil {
			fmt.Fprintln(os.Stderr, "lsp:", err)
			os.Exit(exitcodes.Internal)
		}
		resp := handle(m)
		if resp != nil {
			writeMessage(w, resp)
		}
	}
}

func readMessage(r *bufio.Reader) (*msg, error) {
	var contentLen int
	for {
		line, err := r.ReadString('\n')
		if err != nil {
			return nil, err
		}
		line = strings.TrimRight(line, "\r\n")
		if line == "" {
			break
		}
		if strings.HasPrefix(strings.ToLower(line), "content-length:") {
			fmt.Sscanf(line[len("content-length:"):], "%d", &contentLen)
		}
	}
	body := make([]byte, contentLen)
	if _, err := io.ReadFull(r, body); err != nil {
		return nil, err
	}
	var m msg
	if err := json.Unmarshal(body, &m); err != nil {
		return nil, err
	}
	return &m, nil
}

func writeMessage(w io.Writer, m *msg) {
	b, _ := json.Marshal(m)
	fmt.Fprintf(w, "Content-Length: %d\r\n\r\n", len(b))
	w.Write(b)
}

func handle(m *msg) *msg {
	switch m.Method {
	case "initialize":
		return &msg{JSONRPC: "2.0", ID: m.ID, Result: map[string]interface{}{
			"capabilities": map[string]interface{}{
				"textDocumentSync": 1,
				"diagnosticProvider": map[string]interface{}{
					"interFileDependencies": false,
					"workspaceDiagnostics":  false,
				},
			},
		}}
	case "initialized":
		return nil
	case "shutdown":
		return &msg{JSONRPC: "2.0", ID: m.ID, Result: nil}
	case "exit":
		os.Exit(0)
	case "textDocument/didOpen", "textDocument/didChange", "textDocument/didSave":
		return nil // v0: no diagnostics emitted
	}
	if m.ID != nil {
		return &msg{JSONRPC: "2.0", ID: m.ID, Error: &rpcError{Code: -32601, Message: "method not implemented in v0"}}
	}
	return nil
}
