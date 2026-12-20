package main

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
)

// frame is one source-level frame: an address can expand to several when
// the optimiser inlined calls into it (innermost first).
type frame struct {
	fn   string // display name
	file string // source path, "" when unknown
	line int
}

// location is the file:line of a frame, "" when unknown.
func (f frame) location() string {
	if f.file == "" || f.line == 0 {
		return ""
	}
	return fmt.Sprintf("%s:%d", shortPath(f.file), f.line)
}

// shortPath keeps the file name, with its directory when that names a
// package or example (raster.brava -> Drawing/raster.brava).
func shortPath(p string) string {
	p = filepath.ToSlash(p)
	parts := strings.Split(p, "/")
	if len(parts) >= 2 {
		return parts[len(parts)-2] + "/" + parts[len(parts)-1]
	}
	return p
}

// demangle turns a Brava linkage name into Package.function: brava_Pkg_name
// (a package), brava_name (the program), brava_rt_name (the runtime),
// rcoll_name (RuntimeCollections), brava_ext_name (a foreign binding), with
// clone suffixes (.nr, .7, $own) dropped and __T_X instance tags as [X].
func demangle(name string) string {
	if i := strings.IndexAny(name, ".$"); i > 0 {
		name = name[:i]
	}
	inst := ""
	if i := strings.Index(name, "__T_"); i > 0 {
		inst = "[" + strings.ReplaceAll(name[i+4:], "__T_", ", ") + "]"
		name = name[:i]
	}
	switch {
	case strings.HasPrefix(name, "brava_rt_"):
		name = "Runtime." + name[len("brava_rt_"):]
	case strings.HasPrefix(name, "rcoll_"):
		name = "RuntimeCollections." + name[len("rcoll_"):]
	case strings.HasPrefix(name, "brava_ext_"):
		name = "extern " + name[len("brava_ext_"):]
	case strings.HasPrefix(name, "brava_"):
		rest := name[len("brava_"):]
		if i := strings.IndexByte(rest, '_'); i > 0 && rest[0] >= 'A' && rest[0] <= 'Z' {
			name = rest[:i] + "." + rest[i+1:]
		} else {
			name = rest
		}
	}
	return name + inst
}

// symbolizer resolves addresses of the main module through llvm-symbolizer
// and its DWARF (bravac -g), with inlined frames.
type symbolizer struct {
	tool, exe string
	raw       bool // keep linkage names
}

// findSymbolizer locates llvm-symbolizer: the flag, then the LLVM install
// the project's toolchain uses (C:\Program Files\LLVM\bin, as bc.bat), then
// PATH. PATH comes last: other toolchains put older copies on it that lack
// the JSON output style.
func findSymbolizer(flag string) (string, error) {
	if flag != "" {
		return flag, nil
	}
	def := `C:\Program Files\LLVM\bin\llvm-symbolizer.exe`
	if _, err := os.Stat(def); err == nil {
		return def, nil
	}
	if p, err := exec.LookPath("llvm-symbolizer"); err == nil {
		return p, nil
	}
	return "", fmt.Errorf("llvm-symbolizer not found: pass -symbolizer")
}

// resolve maps each address (a virtual address at the image's preferred
// base) to its frames, innermost first. One process serves the whole batch.
func (s symbolizer) resolve(addrs []uint64) (map[uint64][]frame, error) {
	out := make(map[uint64][]frame, len(addrs))
	if len(addrs) == 0 {
		return out, nil
	}
	cmd := exec.Command(s.tool, "--obj="+s.exe, "--inlining", "--output-style=JSON", "--functions=linkage")
	var input strings.Builder
	for _, a := range addrs {
		fmt.Fprintf(&input, "0x%x\n", a)
	}
	cmd.Stdin = strings.NewReader(input.String())
	var errs strings.Builder
	cmd.Stderr = &errs
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	type symbol struct {
		FunctionName string
		FileName     string
		Line         int
	}
	var reply struct {
		Symbol []symbol
	}
	sc := bufio.NewScanner(stdout)
	sc.Buffer(make([]byte, 1<<20), 1<<24)
	for i := 0; sc.Scan() && i < len(addrs); i++ {
		reply.Symbol = nil
		if err := json.Unmarshal(sc.Bytes(), &reply); err != nil {
			return nil, fmt.Errorf("llvm-symbolizer: %v", err)
		}
		var frames []frame
		for _, sym := range reply.Symbol {
			name := sym.FunctionName
			if name == "" || name == "??" {
				name = fmt.Sprintf("?%#x", addrs[i])
			} else if !s.raw {
				name = demangle(name)
			}
			frames = append(frames, frame{fn: name, file: sym.FileName, line: sym.Line})
		}
		if len(frames) == 0 {
			frames = []frame{{fn: fmt.Sprintf("?%#x", addrs[i])}}
		}
		out[addrs[i]] = frames
	}
	if err := cmd.Wait(); err != nil {
		return nil, fmt.Errorf("llvm-symbolizer on %s: %v: %s", s.exe, err, strings.TrimSpace(errs.String()))
	}
	return out, nil
}

// export is a named entry point of a module, for naming system DLL frames.
type export struct {
	rva  uint32
	name string
}

// exportName names rva by the nearest export at or below it.
func exportName(exports []export, rva uint32) string {
	i := sort.Search(len(exports), func(i int) bool { return exports[i].rva > rva })
	if i == 0 {
		return ""
	}
	return exports[i-1].name
}

// sourceCache serves source lines for the hot-line report.
type sourceCache map[string][]string

func (c sourceCache) line(file string, n int) string {
	lines, ok := c[file]
	if !ok {
		if data, err := os.ReadFile(file); err == nil {
			lines = strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n")
		}
		c[file] = lines
	}
	if n < 1 || n > len(lines) {
		return ""
	}
	return strings.TrimSpace(lines[n-1])
}
