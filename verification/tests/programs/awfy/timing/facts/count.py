"""count.py: count how often functions of a Windows x64 exe are entered (evidence tooling, not compiler code).

usage: count.py <exe> <map> "<program args>" sym1 sym2 ...
Runs the exe as a debuggee, plants an int3 at the entry of every named symbol (address from the lld-link
map), counts the hits, re-arms by single-stepping. Single-threaded programs only (the benchmarks are).

A name is a symbol, `re:<regex>` (every symbol matching), or `addr:<label>=0x<VA>` (one instruction address, for
a call site or a `lock cmpxchg` inside a function). `<map>` "-" resolves names with llvm-nm (the C++ harness).
Environment: ARGSUM=<label substring> sums the 8-byte word at [register] on each hit of those labels (ARGOFF =
the register's offset in the Win64 CONTEXT, 0x80 rcx, 0x88 rdx), e.g. the length of the list a clone copies.
"""
import os, ctypes, ctypes.wintypes as wt, re, subprocess, sys, os

k32 = ctypes.WinDLL("kernel32", use_last_error=True)
k32.OpenThread.restype = wt.HANDLE
k32.OpenThread.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
k32.GetThreadContext.argtypes = [wt.HANDLE, ctypes.c_void_p]
k32.SetThreadContext.argtypes = [wt.HANDLE, ctypes.c_void_p]
k32.ReadProcessMemory.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
k32.WriteProcessMemory.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
k32.FlushInstructionCache.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_size_t]
k32.WaitForDebugEvent.argtypes = [ctypes.c_void_p, wt.DWORD]
k32.ContinueDebugEvent.argtypes = [wt.DWORD, wt.DWORD, wt.DWORD]
k32.CloseHandle.argtypes = [wt.HANDLE]

DBG_CONTINUE = 0x00010002
DBG_NOT_HANDLED = 0x80010001
EXC_BP, EXC_SS = 0x80000003, 0x80000004
CONTEXT_CONTROL = 0x100001
THREAD_ALL = 0x1FFFFF


def symbols(mapfile):
    out = {}
    for line in open(mapfile, errors="replace"):
        m = re.match(r"\s*0001:[0-9a-f]{8}\s+(\S+)\s+([0-9a-f]{16})\s", line)
        if m:
            out.setdefault(m.group(1), int(m.group(2), 16))
    return out


def main():
    exe, mapfile, args = sys.argv[1], sys.argv[2], sys.argv[3]
    names = sys.argv[4:]
    if mapfile == "-":  # a C++ build: function symbols from llvm-nm
        r = subprocess.run([os.path.join(os.environ.get("LLVM_BIN", r"C:\Program Files\LLVM\bin"), "llvm-nm.exe"), "--defined-only", os.path.abspath(exe)], capture_output=True, text=True)
        syms = {}
        for line in r.stdout.splitlines():
            q = line.split()
            if len(q) == 3 and q[1] in "tT":
                syms.setdefault(q[2], int(q[0], 16))
    else:
        syms = symbols(mapfile)
    pref = 0x140000000
    want = {}
    top = 40
    for n in names:
        if n.startswith("re:"):  # every code symbol whose name matches the pattern
            for k, a in syms.items():
                if re.search(n[3:], k):
                    want[k] = a - pref
            top = 10**9
        elif n.startswith("addr:"):  # addr:LABEL=0xVA : one instruction address of the image
            lab, va = n[5:].split("=")
            want[lab] = int(va, 16) - pref
        elif n in syms:
            want[n] = syms[n] - pref
        else:
            print("no symbol", n, "(inlined or absent)")
    p = subprocess.Popen([os.path.abspath(exe)] + args.split(), creationflags=0x2, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    hproc = wt.HANDLE(int(p._handle))
    ev = ctypes.create_string_buffer(512)
    raw = ctypes.create_string_buffer(1232 + 32)
    ctx = (ctypes.addressof(raw) + 15) & ~15
    base = None
    addr2name, orig, counts, pending = {}, {}, {}, {}
    sums = {}
    argsum = os.environ.get('ARGSUM')

    def wr(a, data):
        n = ctypes.c_size_t()
        buf = ctypes.create_string_buffer(data, len(data))
        ok = k32.WriteProcessMemory(hproc, ctypes.c_void_p(a), buf, len(data), ctypes.byref(n))
        k32.FlushInstructionCache(hproc, ctypes.c_void_p(a), len(data))
        return ok

    def rd(a, ln):
        buf = ctypes.create_string_buffer(ln)
        n = ctypes.c_size_t()
        k32.ReadProcessMemory(hproc, ctypes.c_void_p(a), buf, ln, ctypes.byref(n))
        return buf.raw

    while True:
        if not k32.WaitForDebugEvent(ctypes.addressof(ev), 0xFFFFFFFF):
            break
        code = int.from_bytes(ev.raw[0:4], "little")
        pid = int.from_bytes(ev.raw[4:8], "little")
        tid = int.from_bytes(ev.raw[8:12], "little")
        status = DBG_CONTINUE
        if code == 3:  # CREATE_PROCESS
            base = int.from_bytes(ev.raw[16 + 24:16 + 32], "little")
            for n, rva in want.items():
                a = base + rva
                orig[a] = rd(a, 1)
                addr2name[a] = n
                counts[n] = 0
                wr(a, b"\xcc")
        elif code == 1:  # EXCEPTION
            ec = int.from_bytes(ev.raw[16:20], "little")
            ea = int.from_bytes(ev.raw[16 + 16:16 + 24], "little")
            if ec == EXC_BP and ea in addr2name:
                counts[addr2name[ea]] += 1
                wr(ea, orig[ea])
                h = k32.OpenThread(THREAD_ALL, False, tid)
                ctypes.memset(ctx, 0, 1232)
                ctypes.c_uint32.from_address(ctx + 0x30).value = CONTEXT_CONTROL | (0x100002 if argsum else 0)
                k32.GetThreadContext(h, ctypes.c_void_p(ctx))
                if argsum and argsum in addr2name[ea]:
                    rcx = ctypes.c_uint64.from_address(ctx + int(os.environ.get('ARGOFF', '0x80'), 16)).value
                    sums[addr2name[ea]] = sums.get(addr2name[ea], 0) + int.from_bytes(rd(rcx, 8), 'little')
                ctypes.c_uint64.from_address(ctx + 0xF8).value = ea
                ctypes.c_uint32.from_address(ctx + 0x44).value |= 0x100
                k32.SetThreadContext(h, ctypes.c_void_p(ctx))
                k32.CloseHandle(h)
                pending[tid] = ea
            elif ec == EXC_SS and tid in pending:
                wr(pending.pop(tid), b"\xcc")
            elif ec in (EXC_BP, EXC_SS):
                pass
            else:
                status = DBG_NOT_HANDLED
        elif code == 5:  # EXIT_PROCESS
            k32.ContinueDebugEvent(pid, tid, DBG_CONTINUE)
            break
        elif code == 6:  # LOAD_DLL: close the file handle
            hf = int.from_bytes(ev.raw[16:24], "little")
            if hf:
                k32.CloseHandle(wt.HANDLE(hf))
        k32.ContinueDebugEvent(pid, tid, status)
    for n, v in sums.items():
        print(f"{v:>12}  SUM[[rcx]] {n}")
    show = sorted(counts.items(), key=lambda kv: -kv[1])
    for n, c in show[:40 if top == 40 else 60]:
        if c or top == 40:
            print(f"{c:>12}  {n}")


if __name__ == "__main__":
    main()
