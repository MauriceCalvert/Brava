package main

// The language-server query loop behind `bravac --serve`
// (docs/spec/design/language_server_design.md sections 3 and 5). One JSON object per line
// on stdin, one response line on stdout, strictly request/response.
// M0: the loop, the document overlay, shutdown and the position helpers;
// open/change/close store text and answer an empty diagnostics list.

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"strings"
	"time"
)

// serveRequest is one line of the private protocol. Fields of ops not
// built yet are simply not declared (the decoder ignores them).
type serveRequest struct {
	ID                 json.RawMessage `json:"id"`
	Op                 string          `json:"op"`
	URI                string          `json:"uri"`
	Version            int64           `json:"version"`
	Text               *string         `json:"text"`
	Position           *lspPos         `json:"position"`
	IncludeDeclaration bool            `json:"include_declaration"`
	NewName            string          `json:"new_name"`
	Query              string          `json:"query"`
	Range              *lspRange       `json:"range"`
}

// serveDiagnostics is one document's diagnostics in an open/change reply.
type serveDiagnostics struct {
	URI   string        `json:"uri"`
	Items []interface{} `json:"items"`
}

type serveReply struct {
	ID          json.RawMessage  `json:"id"`
	OK          bool             `json:"ok"`
	Error       string           `json:"error,omitempty"`
	Diagnostics interface{}      `json:"diagnostics,omitempty"`
	Found       *bool            `json:"found,omitempty"`
	Range       *lspRange        `json:"range,omitempty"`
	Hover       *hoverInfo       `json:"hover,omitempty"`
	Locations   interface{}      `json:"locations,omitempty"`
	Symbols     interface{}      `json:"symbols,omitempty"`
	Links       interface{}      `json:"links,omitempty"`
	Calls       interface{}      `json:"calls,omitempty"`
	Types       interface{}      `json:"types,omitempty"`
	Ranges      interface{}      `json:"ranges,omitempty"`
	Items       interface{}      `json:"items,omitempty"`
	Signature   *signatureReply  `json:"signature,omitempty"`
	Placeholder string           `json:"placeholder,omitempty"`
	Files       []serveFileEdits `json:"files,omitempty"`
	Hints       interface{}      `json:"hints,omitempty"`
	Tokens      []int            `json:"tokens,omitempty"`
	Actions     interface{}      `json:"actions,omitempty"`
}

// serveDoc is one open document in the overlay.
type serveDoc struct {
	uri     string
	version int64
	text    string
}

// overlay is the set of open documents, keyed by normalised path (or the
// raw URI for a non-file scheme).
type overlay struct {
	docs map[string]*serveDoc
}

func newOverlay() *overlay { return &overlay{docs: map[string]*serveDoc{}} }

func overlayKey(uri string) string {
	if p, ok := uriToPath(uri); ok {
		return pathKey(p)
	}
	return uri
}

func (o *overlay) set(uri string, version int64, text string) {
	o.docs[overlayKey(uri)] = &serveDoc{uri: uri, version: version, text: text}
}

func (o *overlay) remove(uri string) { delete(o.docs, overlayKey(uri)) }

func (o *overlay) get(uri string) *serveDoc { return o.docs[overlayKey(uri)] }

// readSource reads a source file: the open document's text when the path
// is in the overlay, else the disk (section 5.2). The checking driver
// routes its reads through it from M1.
func (o *overlay) readSource(path string) ([]byte, error) {
	if d, ok := o.docs[pathKey(path)]; ok {
		return []byte(d.text), nil
	}
	return os.ReadFile(path)
}

// serveTestHook, when set, runs at the start of every handler (tests make
// it panic to exercise the recover path).
var serveTestHook func(op string)

type server struct {
	f         flags
	ov        *overlay
	ctx       *compileContext         // long-lived: Core units are checked once
	published map[string]string       // pathKey -> diagnostics last sent for that file
	units     map[string]*checkedUnit // pathKey -> latest result of the unit holding the file
	good      map[string]*checkedUnit // pathKey -> last result whose files all parsed cleanly
	errw      io.Writer
	trace     bool
	stopped   bool
}

// serve runs the loop until stdin reaches EOF or a shutdown request.
func serve(in io.Reader, out, errw io.Writer, f flags) error {
	s := &server{f: f, ov: newOverlay(), errw: errw, trace: f.serveTrace, published: map[string]string{}, units: map[string]*checkedUnit{}, good: map[string]*checkedUnit{}}
	readSourceFile = s.ov.readSource
	defer func() { readSourceFile = os.ReadFile }()
	rd := bufio.NewReaderSize(in, 1<<20)
	wr := bufio.NewWriter(out)
	for {
		line, rerr := rd.ReadBytes('\n')
		if t := strings.TrimSpace(string(line)); t != "" {
			start := time.Now()
			reply, op := s.handleLine([]byte(t))
			b, err := json.Marshal(reply)
			if err != nil {
				b = []byte(`{"id":null,"ok":false,"error":"serve: cannot encode reply"}`)
			}
			wr.Write(b)
			wr.WriteByte('\n')
			wr.Flush()
			if s.trace {
				fmt.Fprintf(errw, "serve: %s %.2fms\n", op, float64(time.Since(start).Microseconds())/1000)
			}
			if s.stopped {
				return nil
			}
		}
		if rerr != nil {
			return nil // EOF: exit 0
		}
	}
}

// handleLine decodes and handles one request under recover(): a panic
// becomes an ok:false reply plus a stderr trace, never a dead server.
func (s *server) handleLine(line []byte) (reply serveReply, op string) {
	var req serveRequest
	if err := json.Unmarshal(line, &req); err != nil {
		return serveReply{ID: json.RawMessage("null"), Error: "bad request: " + err.Error()}, "?"
	}
	if len(req.ID) == 0 {
		req.ID = json.RawMessage("null")
	}
	op = req.Op
	defer func() {
		if r := recover(); r != nil {
			fmt.Fprintf(s.errw, "serve: panic in %s: %v\n", op, r)
			reply = serveReply{ID: req.ID, Error: fmt.Sprintf("internal error in %s: %v", op, r)}
		}
	}()
	if serveTestHook != nil {
		serveTestHook(op)
	}
	reply = serveReply{ID: req.ID}
	switch op {
	case "open", "change":
		if req.URI == "" || req.Text == nil {
			reply.Error = op + ": uri and text are required"
			return
		}
		s.ov.set(req.URI, req.Version, *req.Text)
		reply.OK = true
		reply.Diagnostics = s.recheck(req.URI)
	case "close":
		if req.URI == "" {
			reply.Error = "close: uri is required"
			return
		}
		s.ov.remove(req.URI)
		if p, ok := uriToPath(req.URI); ok {
			delete(s.published, pathKey(p))
			s.invalidate(p)
		}
		reply.OK = true
	case "hover":
		if req.URI == "" || req.Position == nil {
			reply.Error = "hover: uri and position are required"
			return
		}
		reply.OK = true
		s.hover(&reply, req.URI, *req.Position)
	case "definition", "references":
		if req.URI == "" || req.Position == nil {
			reply.Error = op + ": uri and position are required"
			return
		}
		reply.OK = true
		if op == "definition" {
			reply.Locations = s.definition(req.URI, *req.Position)
		} else {
			reply.Locations = s.references(req.URI, *req.Position, req.IncludeDeclaration)
		}
	case "symbols", "folding":
		if req.URI == "" {
			reply.Error = op + ": uri is required"
			return
		}
		reply.OK = true
		if op == "symbols" {
			reply.Symbols = s.symbols(req.URI)
		} else {
			reply.Ranges = s.folding(req.URI)
		}
	case "completion", "signature":
		if req.URI == "" || req.Position == nil {
			reply.Error = op + ": uri and position are required"
			return
		}
		reply.OK = true
		if op == "completion" {
			reply.Items = s.completion(req.URI, *req.Position)
		} else {
			reply.Signature = s.signature(req.URI, *req.Position)
		}
	case "prepare_rename", "rename":
		if req.URI == "" || req.Position == nil {
			reply.Error = op + ": uri and position are required"
			return
		}
		if op == "prepare_rename" {
			s.prepareRename(&reply, req.URI, *req.Position)
		} else {
			s.rename(&reply, req.URI, *req.Position, req.NewName)
		}
	case "workspace_symbols":
		reply.OK = true
		reply.Symbols = s.workspaceSymbols(req.Query)
	case "call_prepare", "call_in", "call_out":
		if req.URI == "" || req.Position == nil {
			reply.Error = req.Op + ": uri and position are required"
			return
		}
		reply.OK = true
		switch req.Op {
		case "call_prepare":
			reply.Calls = s.callPrepare(req.URI, *req.Position)
		case "call_in":
			reply.Calls = s.callsIn(req.URI, *req.Position)
		default:
			reply.Calls = s.callsOut(req.URI, *req.Position)
		}
	case "type_prepare", "type_super", "type_sub":
		if req.URI == "" || req.Position == nil {
			reply.Error = req.Op + ": uri and position are required"
			return
		}
		reply.OK = true
		switch req.Op {
		case "type_prepare":
			reply.Types = s.typePrepare(req.URI, *req.Position)
		case "type_super":
			reply.Types = s.typeSupers(req.URI, *req.Position)
		default:
			reply.Types = s.typeSubs(req.URI, *req.Position)
		}
	case "links":
		if req.URI == "" {
			reply.Error = "links: uri is required"
			return
		}
		reply.OK = true
		reply.Links = s.ruleLinks(req.URI)
	case "format":
		if req.URI == "" {
			reply.Error = "format: uri is required"
			return
		}
		reply.OK = true
		if edits, why := s.format(req.URI); why == "" {
			reply.Files = []serveFileEdits{{URI: req.URI, Edits: append([]serveEdit{}, edits...)}}
		}
	case "with_regions":
		if req.URI == "" {
			reply.Error = "with_regions: uri is required"
			return
		}
		reply.OK = true
		if r, ok := s.withRegions(req.URI); ok {
			reply.Ranges = r
		}
	case "hints":
		if req.URI == "" {
			reply.Error = "hints: uri is required"
			return
		}
		reply.OK = true
		reply.Hints = s.narrowingHints(req.URI)
	case "tokens":
		if req.URI == "" {
			reply.Error = "tokens: uri is required"
			return
		}
		reply.OK = true
		reply.Tokens = s.tokens(req.URI)
	case "actions":
		if req.URI == "" || req.Range == nil {
			reply.Error = "actions: uri and range are required"
			return
		}
		reply.OK = true
		reply.Actions = s.actions(req.URI, *req.Range)
	case "shutdown":
		reply.OK = true
		s.stopped = true
	default:
		reply.Error = "unknown op: " + op
	}
	return
}

// hover answers the hover op. The current result is used when the unit
// produced one; a unit that did not parse cleanly falls back to the last
// clean result, whose answer hoverAt checks against the current text.
func (s *server) hover(reply *serveReply, uri string, pos lspPos) {
	no := false
	reply.Found = &no
	path, ok := uriToPath(uri)
	if !ok {
		return
	}
	k := pathKey(path)
	cu := s.units[k]
	if cu == nil {
		cu = s.checkDoc(path)
	}
	if cu.cr == nil || cu.pkg == nil || cu.parseErrs {
		if g := s.good[k]; g != nil {
			cu = g
		}
	}
	info, rng := s.hoverAt(cu, path, pos)
	if info == nil && !cu.parseErrs && cu.texts[pathKey(path)] == s.fileText(path) {
		info, rng = s.exprBounds(cu, path, pos)
	}
	if info == nil {
		return
	}
	yes := true
	reply.Found, reply.Range, reply.Hover = &yes, rng, info
}
