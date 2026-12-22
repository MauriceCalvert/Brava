package lower

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// panicInfoCopySize is the size of a PanicInfo copied out of the task's
// reserved panic block with its call chain and suppressed entry
// (brava_rt_panic_info_copy, panic_info.brava).
const panicInfoCopySize = 336

// panicInfoHeader is the Store header in front of a handler's frame copy.
const panicInfoHeader = 16

// handlerInfo binds a handler's `info`: a copy of the caught panic's info,
// never the task's reserved block, which every later raise of the task
// reuses (a kept info used to change under its holder). A handler that only
// reads it in place (check.HandlerKeepsInfo) copies it into its own frame,
// allocating nothing; one that may keep it copies it onto the heap.
func (l *lowerer) handlerInfo(st *parse.TryStmt) string {
	if check.HandlerKeepsInfo(l.cr, st) {
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_panic_info_clone()")
		return r
	}
	// the copy sits behind a Store header with the immortal count, as the
	// stack Lists inside it do (interior_header): its holders' dups and
	// drops, which count it as any PanicInfo, change nothing
	frame := l.lyAlloca(fmt.Sprintf("[%d x i8], align 16", panicInfoCopySize+panicInfoHeader))
	block := l.b.FreshReg()
	l.emitRTCallAssign(block, "ptr @brava_rt_panic_get_info()")
	slot := l.b.FreshReg()
	l.emitRTCallAssign(slot, "ptr @brava_rt_panic_info_copy(ptr %s, ptr %s)", block, frame)
	return slot
}
