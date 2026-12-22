"""steps.py: count the instructions one call of a function executes (evidence tooling, not compiler code).

usage: steps.py <exe> <map-or-"-"> "<program args>" <entry-symbol> [cap]
Runs the exe as a debuggee, breaks at the entry of <entry-symbol> (first call), then single-steps that thread
until the call returns (RSP rises above the entry RSP) or <cap> instructions were stepped. Attributes each
stepped instruction to the function whose map address range holds it. Single-threaded programs only.
<map>: an lld-link map (Brava: <name>.map) or "-" to resolve names with llvm-nm on the exe (C++ harness).
"""
import os, ctypes, ctypes.wintypes as wt, re, subprocess, sys, os, bisect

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
DBG_CONTINUE, DBG_NOT_HANDLED = 0x00010002, 0x80010001
EXC_BP, EXC_SS = 0x80000003, 0x80000004


def map_symbols(mapfile):
    out = {}
    for line in open(mapfile, errors="replace"):
        m = re.match(r"\s*0001:[0-9a-f]{8}\s+(\S+)\s+([0-9a-f]{16})\s", line)
        if m:
            out.setdefault(m.group(1), int(m.group(2), 16) - 0x140000000)
    return out


def nm_symbols(exe):
    """RVA of every function symbol via llvm-nm (the preferred image base 0x140000000 is subtracted)."""
    r = subprocess.run([os.path.join(os.environ.get("LLVM_BIN", r"C:\Program Files\LLVM\bin"), "llvm-nm.exe"), "--defined-only", exe], capture_output=True, text=True)
    out = {}
    for line in r.stdout.splitlines():
        p = line.split()
        if len(p) == 3 and p[1] in "tT":
            out.setdefault(p[2], int(p[0], 16) - 0x140000000)
    return out


def main():
    exe, mapfile, args, entry = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    cap = int(sys.argv[5]) if len(sys.argv) > 5 else 5_000_000
    exe = os.path.abspath(exe)
    syms = nm_symbols(exe) if mapfile == "-" else map_symbols(mapfile)
    if entry not in syms:
        sys.exit("no symbol " + entry)
    starts = sorted((v, k) for k, v in syms.items())
    addrs = [v for v, _ in starts]
    p = subprocess.Popen([exe] + args.split(), creationflags=0x2, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    hproc = wt.HANDLE(int(p._handle))
    ev = ctypes.create_string_buffer(512)
    raw = ctypes.create_string_buffer(1232 + 32)
    ctx = (ctypes.addressof(raw) + 15) & ~15
    base = 0
    entry_addr = 0
    orig = b""
    stepping = False
    entry_rsp = 0
    total = 0
    per = {}
    locks = 0
    lockper = {}
    done = False

    def wr(a, data):
        n = ctypes.c_size_t()
        buf = ctypes.create_string_buffer(data, len(data))
        k32.WriteProcessMemory(hproc, ctypes.c_void_p(a), buf, len(data), ctypes.byref(n))
        k32.FlushInstructionCache(hproc, ctypes.c_void_p(a), len(data))

    def rd(a, ln):
        buf = ctypes.create_string_buffer(ln)
        n = ctypes.c_size_t()
        k32.ReadProcessMemory(hproc, ctypes.c_void_p(a), buf, ln, ctypes.byref(n))
        return buf.raw

    def getctx(h):
        ctypes.memset(ctx, 0, 1232)
        ctypes.c_uint32.from_address(ctx + 0x30).value = 0x100001
        k32.GetThreadContext(h, ctypes.c_void_p(ctx))

    hthread = None
    while True:
        if not k32.WaitForDebugEvent(ctypes.addressof(ev), 0xFFFFFFFF):
            break
        code = int.from_bytes(ev.raw[0:4], "little")
        pid = int.from_bytes(ev.raw[4:8], "little")
        tid = int.from_bytes(ev.raw[8:12], "little")
        status = DBG_CONTINUE
        if code == 3:
            base = int.from_bytes(ev.raw[16 + 24:16 + 32], "little")
            entry_addr = base + syms[entry]
            orig = rd(entry_addr, 1)
            wr(entry_addr, b"\xcc")
        elif code == 1 and not done:
            ec = int.from_bytes(ev.raw[16:20], "little")
            ea = int.from_bytes(ev.raw[16 + 16:16 + 24], "little")
            if ec == EXC_BP and ea == entry_addr and not stepping:
                wr(entry_addr, orig)
                hthread = k32.OpenThread(0x1FFFFF, False, tid)
                getctx(hthread)
                entry_rsp = ctypes.c_uint64.from_address(ctx + 0x98).value
                ctypes.c_uint64.from_address(ctx + 0xF8).value = ea
                ctypes.c_uint32.from_address(ctx + 0x44).value |= 0x100
                k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
                stepping = True
            elif ec == EXC_SS and stepping:
                getctx(hthread)
                rip = ctypes.c_uint64.from_address(ctx + 0xF8).value
                rsp = ctypes.c_uint64.from_address(ctx + 0x98).value
                rva = rip - base
                i = bisect.bisect_right(addrs, rva) - 1
                name = starts[i][1] if i >= 0 else "?"
                total += 1
                per[name] = per.get(name, 0) + 1
                if rd(rip, 1) == b"\xf0":
                    locks += 1
                    lockper[name] = lockper.get(name, 0) + 1
                if rsp > entry_rsp or total >= cap:
                    ctypes.c_uint32.from_address(ctx + 0x44).value &= ~0x100
                    k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
                    stepping = False
                    done = True
                    p.kill()
                else:
                    ctypes.c_uint32.from_address(ctx + 0x44).value |= 0x100
                    k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
            elif ec in (EXC_BP, EXC_SS):
                pass
            else:
                status = DBG_NOT_HANDLED
        elif code == 5:
            k32.ContinueDebugEvent(pid, tid, DBG_CONTINUE)
            break
        elif code == 6:
            hf = int.from_bytes(ev.raw[16:24], "little")
            if hf:
                k32.CloseHandle(wt.HANDLE(hf))
        k32.ContinueDebugEvent(pid, tid, status)
    note = " (CAP REACHED)" if total >= cap else ""
    print(f"instructions in one call of {entry}: {total}{note}")
    print(f"lock-prefixed instructions executed: {locks}  ({', '.join(f'{n}={c}' for n, c in sorted(lockper.items(), key=lambda kv: -kv[1])[:6])})")
    for n, c in sorted(per.items(), key=lambda kv: -kv[1])[:14]:
        print(f"{c:>12} {100*c/total:5.1f}%  {n}")


main()
