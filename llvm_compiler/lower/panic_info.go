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
	slot := l.lyAlloca(fmt.Sprintf("[%d x i8], align 8", panicInfoCopySize))
	block := l.b.FreshReg()
	l.emitRTCallAssign(block, "ptr @brava_rt_panic_get_info()")
	l.emitRTCall("void @brava_rt_panic_info_copy(ptr %s, ptr %s)", block, slot)
	return slot
}
