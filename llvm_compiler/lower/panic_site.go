package lower

import (
	"os"
	"sort"

	"bravac/parse"
)

// emitPanicSite tells the runtime where the panic statement n is raised: the
// enclosing function's name and the line of the statement. The runtime keeps
// them in the task's reserved block and copies them into PanicInfo.source and
// .line when the info is taken, so raising allocates nothing (R-15-INFO-1,
// R-15-SINK-20). A statement outside any function, or whose file cannot be read,
// reports the function name and line 0. The third argument is the function
// that holds the statement (l.siteFn, null when the function table names
// none): the head of the call chain, which names it even when the optimizer
// folded it into its caller (panic_frame.go).
func (l *lowerer) emitPanicSite(n parse.Node) {
	if l.curFd == nil || l.runtime {
		return
	}
	src := l.staticString(l.curFd.Name.Name).reg
	line := int64(l.lineOf(parse.NodeSpan(n).Start))
	fn := "null"
	if l.siteFn != "" {
		fn = l.siteFn
	}
	l.siteNoted = true
	l.ensureExtern("@brava_rt_panic_site")
	l.emitRTCall("void @brava_rt_panic_site(ptr %s, i64 %d, ptr %s)", src, line, fn)
}

// lineOf is the 1-based line of byte offset off in the file being lowered, or 0
// when the file cannot be read.
func (l *lowerer) lineOf(off int) int {
	line, _ := l.sourcePosition(l.curFile, off)
	return line
}

// sourcePosition returns 1-based byte coordinates for a source offset.
func (l *lowerer) sourcePosition(file string, off int) (line, column int) {
	if file == "" || off < 0 {
		return 0, 0
	}
	starts, ok := l.lineTables[file]
	if !ok {
		if data, err := os.ReadFile(file); err == nil {
			starts = []int{0}
			for i, c := range data {
				if c == '\n' {
					starts = append(starts, i+1)
				}
			}
		}
		if l.lineTables == nil {
			l.lineTables = map[string][]int{}
		}
		l.lineTables[file] = starts
	}
	if len(starts) == 0 {
		return 0, 0
	}
	line = sort.Search(len(starts), func(i int) bool { return starts[i] > off })
	return line, off - starts[line-1] + 1
}
