"""Benchmark ratchet: the counts of the 14 AWFY ports may only go down.

Per benchmark, at a fixed size, it records
  allocations, frees, retains/releases (plain, atomic): the `--debug-heap` exit report
      (`debug-heap counts <retain plain> <retain atomic> <release plain> <release atomic> <frees>`
      and `debug-heap live <n>`; allocations = frees + live), run at HEAP_INNER;
  instructions: every instruction of the program's own code that one call of the benchmark's inner loop
      (brava_<Name>Benchmark_inner_benchmark_loop) executes in the shipped (production-runtime) build, single-stepped
      at STEP_INNER; start-up, the report printing and every call into the system run free and are not counted. The ports keep their
      ClockMocked clock, so the output (and the count) does not depend on the time.
A benchmark whose smallest size is too long to single-step has `instructions: null` in the
baseline, with the reason (INSTRUCTIONS_OFF); its heap counts are kept.

  ratchet.py check  [--root <built checkout>] [--baseline FILE] [--bench A,B] [--workers N]
  ratchet.py shrink [same]     rewrite the baseline, every count at most its old value
  ratchet.py init   [same]     write a new baseline (refuses to overwrite)
  ratchet.py measure [same]    print the counts, no comparison
  ratchet.py rebase --bench X --reason "..."   new counts for X alone, recorded with old, new, reason and commit;
                               refused unless X's own sources (its port, its lib, Harness, Som) differ from the baseline's

`check` exits non-zero for: a count above the baseline (benchmark, count, old, new named) unless an
`exceptions` entry covers it (benchmark, count, new_max, reason, finding: the finding must exist and
be open, else the exception is void); an instruction count is compared with INSTRUCTION_TOLERANCE; a count below the baseline (STALE: run `shrink`, in the same
commit); any atomic count above 0; a missing tool, build, port or exit report (no skips).
The root is a checkout built with build.bat (llvm_compiler/bin/bravac.exe, runtime/*.obj,
standard_source/); the ports come from the same checkout.
"""
import argparse, concurrent.futures as cf, ctypes, ctypes.wintypes as wt, json, os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
LLVM = os.environ.get("LLVM_BIN", r"C:\Program Files\LLVM\bin")

# the awfy_time.py sizes; the iteration count is 1 (the first, cold one: deterministic)
HEAP_INNER = {"DeltaBlue": 12000, "Richards": 100, "Json": 100, "CD": 250, "Havlak": 1,
              "Bounce": 1500, "List": 1500, "Mandelbrot": 500, "NBody": 250000,
              "Permute": 1000, "Queens": 1000, "Sieve": 3000, "Storage": 1000, "Towers": 600}
# the sizes the instructions are stepped at (set by the probe in the commit message)
STEP_INNER = {"DeltaBlue": 1, "Richards": None, "Json": None, "CD": None, "Havlak": None,
              "Bounce": 1, "List": 1, "Mandelbrot": None, "NBody": 1,
              "Permute": 1, "Queens": 1, "Sieve": 1, "Storage": None, "Towers": None}
# rough stepping cost (instructions at STEP_INNER), longest first so the long ones start first
STEP_COST = {"Permute": 1.4, "Queens": 1.2, "Bounce": 1.0, "List": 0.4, "DeltaBlue": 0.36, "Sieve": 0.16, "NBody": 0.01}
INSTRUCTIONS_OFF = "its smallest valid size runs over 1.5 million instructions of the benchmark (about 9k a second when single-stepped; over the time budget), or too few to measure"
COUNTS = ["allocations", "frees", "retains_plain", "retains_atomic", "releases_plain", "releases_atomic", "instructions"]
ATOMIC = ("retains_atomic", "releases_atomic")
# Counted over the benchmark's inner loop alone the instructions are exact (4 full runs, 2 checkouts, equal to the
# unit); counted from start-up they read 11 high in 2 of 8 runs. No tolerance; a slack, if ever needed, goes here.
INSTRUCTION_TOLERANCE = 0


class Fail(Exception):
    pass


# ---------------------------------------------------------------- build and run

def tools(root):
    paths = {"bravac": os.path.join(root, "llvm_compiler", "bin", "bravac.exe"),
             "runtime": os.path.join(root, "llvm_compiler", "runtime", "runtime.obj"),
             "stdlib": os.path.join(root, "standard_source"),
             "ports": os.path.join(root, "verification", "tests", "programs", "awfy")}
    for k in ("opt.exe", "llc.exe", "lld-link.exe", "llvm-nm.exe"):
        paths[k] = os.path.join(LLVM, k)
    for k, p in paths.items():
        if not os.path.exists(p) and k != "runtime":  # runtime.obj is built on demand by bravac
            raise Fail(f"missing {k}: {p}")
    return paths


def build(root, work, bench, debug_heap):
    t = tools(root)
    n = bench.lower()
    out = os.path.join(work, ("dh-" if debug_heap else "sh-") + n)
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out)
    cmd = [t["bravac"], "-O3", "--prove=false"] + (["--debug-heap"] if debug_heap else []) + [
        "--out", out, "--opt", t["opt.exe"], "--llc", t["llc.exe"], "--link", "--linker", t["lld-link.exe"],
        "--runtime", t["runtime"], "--exe", n, "-stdlib", t["stdlib"], n + ".brava"]
    port = os.path.join(t["ports"], n)
    if not os.path.isdir(port):
        raise Fail(f"missing port {bench}: {port}")
    r = subprocess.run(cmd, cwd=port, capture_output=True, text=True)
    exe = os.path.join(out, n + ".exe")
    if r.returncode or not os.path.exists(exe):
        raise Fail(f"build {bench} (debug-heap={debug_heap}) failed:\n{(r.stdout + r.stderr)[-600:]}")
    return exe


def parse_heap(text, bench):
    """The five counts and the live blocks of a debug-heap exit report."""
    m = re.findall(r"^debug-heap counts (\d+) (\d+) (\d+) (\d+) (\d+)\s*$", text, re.M)
    live = re.findall(r"^debug-heap live (\d+)\s*$", text, re.M)
    if len(m) != 1 or len(live) != 1:
        raise Fail(f"{bench}: no single `debug-heap counts` and `debug-heap live` line in the exit report")
    rp, ra, dp, da, frees = map(int, m[0])
    return {"allocations": frees + int(live[0]), "frees": frees, "retains_plain": rp, "retains_atomic": ra,
            "releases_plain": dp, "releases_atomic": da}


def heap_counts(exe, bench):
    p = subprocess.run([exe, bench, "1", str(HEAP_INNER[bench])], capture_output=True, text=True, timeout=1800)
    if p.returncode:
        raise Fail(f"{bench}: the debug-heap run exited {p.returncode}")
    return parse_heap(p.stdout + "\n" + p.stderr, bench)


# ---------------------------------------------------------------- single stepping

def map_entries(mapfile, syms):
    """RVA of each of syms found in the map (an entry the link kept as a thunk or as a plain function); at least one."""
    out = []
    for line in open(mapfile, errors="replace"):
        m = re.match(r"\s*0001:[0-9a-f]{8}\s+(\S+)\s+([0-9a-f]{16})\s", line)
        if m and m.group(1) in syms:
            out.append(int(m.group(2), 16) - 0x140000000)
    if not out:
        raise Fail(f"none of {', '.join(syms)} in {mapfile}")
    return out


def entry_symbol(bench):
    return f"brava_{bench}Benchmark_inner_benchmark_loop"


def step_count(exe, bench, inner, cap=60_000_000):
    """Instructions of the program's own code executed in one call of the benchmark's inner loop (the run up to it
    and after it, start-up and report printing, runs free and is not counted)."""
    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.OpenThread.restype = wt.HANDLE
    k32.OpenThread.argtypes = [wt.DWORD, wt.BOOL, wt.DWORD]
    for f in (k32.GetThreadContext, k32.SetThreadContext):
        f.argtypes = [wt.HANDLE, ctypes.c_void_p]
    k32.ReadProcessMemory.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
    k32.WriteProcessMemory.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
    k32.FlushInstructionCache.argtypes = [wt.HANDLE, ctypes.c_void_p, ctypes.c_size_t]
    k32.WaitForDebugEvent.argtypes = [ctypes.c_void_p, wt.DWORD]
    k32.ContinueDebugEvent.argtypes = [wt.DWORD, wt.DWORD, wt.DWORD]
    k32.CloseHandle.argtypes = [wt.HANDLE]
    BP, SS, CONT, NOTH = 0x80000003, 0x80000004, 0x00010002, 0x80010001
    entry_rvas = map_entries(os.path.splitext(exe)[0] + ".map", [entry_symbol(bench), entry_symbol(bench) + ".thunk"])
    p = subprocess.Popen([os.path.basename(exe), bench, "1", str(inner)], executable=exe, creationflags=0x2,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    hproc = wt.HANDLE(int(p._handle))
    ev = ctypes.create_string_buffer(512)
    raw = ctypes.create_string_buffer(1232 + 32)
    ctx = (ctypes.addressof(raw) + 15) & ~15
    u64 = ctypes.c_uint64
    flags_p, rsp_p, rip_p = ctx + 0x44, ctx + 0x98, ctx + 0xF8
    base = total = entry_rsp = image_end = 0
    entries = {}  # address -> the byte the breakpoint replaced
    stepping = done = freerun = False
    ret_bp = 0
    ret_orig = None
    hthread = None

    def getctx():
        ctypes.memset(ctx, 0, 1232)
        ctypes.c_uint32.from_address(ctx + 0x30).value = 0x100001
        k32.GetThreadContext(hthread, ctypes.c_void_p(ctx))

    try:
        while k32.WaitForDebugEvent(ctypes.addressof(ev), 0xFFFFFFFF):
            code = int.from_bytes(ev.raw[0:4], "little")
            pid = int.from_bytes(ev.raw[4:8], "little")
            tid = int.from_bytes(ev.raw[8:12], "little")
            status = CONT
            if code == 5:  # the process ended: the runtime exits from inside brava_main
                k32.ContinueDebugEvent(pid, tid, CONT)
                if not done and int.from_bytes(ev.raw[16:20], "little") != 0:
                    raise Fail(f"{bench}: the run exited {int.from_bytes(ev.raw[16:20], 'little')} at inner {inner} (a panic is no measurement)")
                done = done or stepping  # (ExitProcess ran free, or was stepped)
                break
            if code == 3:
                base = int.from_bytes(ev.raw[16 + 24:16 + 32], "little")
                hdr = ctypes.create_string_buffer(0x400)
                nr = ctypes.c_size_t()
                k32.ReadProcessMemory(hproc, ctypes.c_void_p(base), hdr, 0x400, ctypes.byref(nr))
                lfanew = int.from_bytes(hdr.raw[0x3C:0x40], "little")
                image_end = base + int.from_bytes(hdr.raw[lfanew + 0x50:lfanew + 0x54], "little")  # SizeOfImage
                for rva in entry_rvas:
                    at = base + rva
                    o = ctypes.create_string_buffer(1)
                    k32.ReadProcessMemory(hproc, ctypes.c_void_p(at), o, 1, ctypes.byref(ctypes.c_size_t()))
                    entries[at] = o
                    k32.WriteProcessMemory(hproc, ctypes.c_void_p(at), ctypes.create_string_buffer(b"\xcc", 1), 1, ctypes.byref(ctypes.c_size_t()))
                    k32.FlushInstructionCache(hproc, ctypes.c_void_p(at), 1)
            elif code == 1 and not done:
                ec = int.from_bytes(ev.raw[16:20], "little")
                ea = int.from_bytes(ev.raw[16 + 16:16 + 24], "little")
                if ec == BP and freerun and ea == ret_bp:
                    # back from the system call: put the byte back and step on
                    k32.WriteProcessMemory(hproc, ctypes.c_void_p(ret_bp), ret_orig, 1, ctypes.byref(ctypes.c_size_t()))
                    k32.FlushInstructionCache(hproc, ctypes.c_void_p(ret_bp), 1)
                    getctx()
                    u64.from_address(rip_p).value = ea
                    ctypes.c_uint32.from_address(flags_p).value |= 0x100
                    k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
                    freerun = False
                elif ec == SS and stepping:
                    getctx()
                    rip = u64.from_address(rip_p).value
                    rsp = u64.from_address(rsp_p).value
                    inimg = base <= rip < image_end
                    if inimg:
                        total += 1  # the program's own code: not the system's (loader, ExitProcess), which varies
                    if rsp > entry_rsp or total >= cap:
                        if total >= cap:
                            raise Fail(f"{bench}: more than {cap} instructions at inner {inner}")
                        done = True
                        stepping = False
                        ctypes.c_uint32.from_address(flags_p).value &= ~0x100
                        k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
                        p.kill()
                    else:
                        if not inimg:
                            # in the system: run it free to its return into the program (its instructions are not counted)
                            rb = ctypes.create_string_buffer(8)
                            k32.ReadProcessMemory(hproc, ctypes.c_void_p(rsp), rb, 8, ctypes.byref(ctypes.c_size_t()))
                            ra = int.from_bytes(rb.raw, "little")
                            if base <= ra < image_end:
                                ret_orig = ctypes.create_string_buffer(1)
                                k32.ReadProcessMemory(hproc, ctypes.c_void_p(ra), ret_orig, 1, ctypes.byref(ctypes.c_size_t()))
                                k32.WriteProcessMemory(hproc, ctypes.c_void_p(ra), ctypes.create_string_buffer(b"\xcc", 1), 1, ctypes.byref(ctypes.c_size_t()))
                                k32.FlushInstructionCache(hproc, ctypes.c_void_p(ra), 1)
                                ret_bp, freerun = ra, True
                        if freerun:
                            ctypes.c_uint32.from_address(flags_p).value &= ~0x100
                        else:
                            ctypes.c_uint32.from_address(flags_p).value |= 0x100
                        k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
                elif ec == BP and ea in entries and not stepping:
                    for at, o in entries.items():
                        k32.WriteProcessMemory(hproc, ctypes.c_void_p(at), o, 1, ctypes.byref(ctypes.c_size_t()))
                        k32.FlushInstructionCache(hproc, ctypes.c_void_p(at), 1)
                    hthread = k32.OpenThread(0x1FFFFF, False, tid)
                    getctx()
                    entry_rsp = u64.from_address(rsp_p).value
                    u64.from_address(rip_p).value = ea
                    ctypes.c_uint32.from_address(flags_p).value |= 0x100
                    k32.SetThreadContext(hthread, ctypes.c_void_p(ctx))
                    stepping = True
                elif ec not in (BP, SS):
                    status = NOTH
            k32.ContinueDebugEvent(pid, tid, status)
    finally:
        if p.poll() is None:
            p.kill()
    if not done:
        raise Fail(f"{bench}: {entry_symbol(bench)} did not return under the stepper (inner {inner}, {total} steps)")
    return total


# ---------------------------------------------------------------- measure

def _heap_job(args):
    root, work, bench = args
    return bench, heap_counts(build(root, work, bench, True), bench)


def _step_job(args):
    root, work, bench = args
    t0 = time.time()
    exe = build(root, work, bench, False)
    t1 = time.time()
    ok = subprocess.run([exe, bench, "1", str(STEP_INNER[bench])], capture_output=True, text=True, timeout=600)
    if ok.returncode:
        raise Fail(f"{bench}: the run at the stepped size {STEP_INNER[bench]} exits {ok.returncode} (not a valid size)")
    n = step_count(exe, bench, STEP_INNER[bench])
    print(f"  stepped {bench} inner {STEP_INNER[bench]}: {n} instructions (build {t1 - t0:.0f}s, step {time.time() - t1:.0f}s)", flush=True)
    return bench, n


def measure(root, work, benches, workers):
    for b in benches:
        if b not in HEAP_INNER:
            raise Fail(f"unknown benchmark {b}")
    res = {b: {} for b in benches}
    with cf.ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_step_job, (root, work, b)) for b in sorted(benches, key=lambda b: -STEP_COST.get(b, 0)) if STEP_INNER[b]]
        futs += [ex.submit(_heap_job, (root, work, b)) for b in benches]
        for f in cf.as_completed(futs):
            b, v = f.result()  # a Fail in a worker propagates: loud
            res[b].update(v if isinstance(v, dict) else {"instructions": v})
    for b in benches:
        if not STEP_INNER[b]:
            res[b]["instructions"] = None
    return res


# ---------------------------------------------------------------- lock and sources

def pid_alive(pid):
    k = ctypes.WinDLL("kernel32", use_last_error=True)
    k.OpenProcess.restype = wt.HANDLE
    h = k.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
    if not h:
        return False
    code = wt.DWORD()
    k.GetExitCodeProcess(h, ctypes.byref(code))
    k.CloseHandle(h)
    return code.value == 259  # STILL_ACTIVE


def acquire(lock, wait_s=1800, poll_s=5):
    """Take the lock file atomically (O_EXCL, our pid inside). A dead holder's lock is taken over (by renaming it,
    which only one taker wins); a live holder is waited for, up to wait_s, saying who holds it."""
    deadline = time.time() + wait_s
    told = False
    while True:
        try:
            fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            os.write(fd, f"{os.getpid()} {time.strftime('%Y-%m-%d %H:%M:%S')}".encode())
            os.close(fd)
            return
        except FileExistsError:
            pass
        try:
            with open(lock) as fh:
                words = fh.read().split(None, 1)
            holder = int(words[0]) if words else 0
            since = words[1] if len(words) > 1 else "?"
        except (OSError, ValueError):
            holder, since = 0, "?"  # just created, pid not yet written, or gone: look again
            time.sleep(0.2)
            if os.path.exists(lock) and time.time() < deadline:
                continue
        if holder and not pid_alive(holder):
            try:
                os.rename(lock, f"{lock}.stale-{os.getpid()}")  # one taker wins this rename
                os.remove(f"{lock}.stale-{os.getpid()}")
                print(f"took over the lock of dead process {holder}", flush=True)
            except OSError:
                pass
            continue
        if time.time() >= deadline:
            raise Fail(f"{lock} is held by process {holder} (running, since {since}) for over {wait_s // 60} minutes")
        if not told:
            print(f"waiting for process {holder}, which holds {lock} since {since} (up to {wait_s // 60} minutes)", flush=True)
            told = True
        time.sleep(poll_s)


def source_hash(root, bench):
    """Hash of the port's own sources: its directory, its lib directory, and the shared libs it uses."""
    import hashlib
    awfy = os.path.join(root, "verification", "tests", "programs", "awfy")
    dirs = [os.path.join(awfy, bench.lower()), os.path.join(awfy, "lib", bench + "Benchmark"),
            os.path.join(awfy, "lib", "Harness"), os.path.join(awfy, "lib", "Som")]
    h = hashlib.sha256()
    for d in dirs:
        if not os.path.isdir(d):
            raise Fail(f"{bench}: source directory missing: {d}")
        for dp, dn, fn in sorted(os.walk(d)):
            dn.sort()
            for f in sorted(fn):
                full = os.path.join(dp, f)
                h.update(os.path.relpath(full, awfy).replace("\\", "/").encode())
                with open(full, "rb") as fh:
                    h.update(fh.read().replace(b"\r\n", b"\n"))
    return h.hexdigest()[:16]


def head_commit(root):
    r = subprocess.run(["git", "-C", root, "rev-parse", "--short", "HEAD"], capture_output=True, text=True)
    if r.returncode:
        raise Fail(f"git rev-parse failed in {root}: {r.stderr.strip()}")
    return r.stdout.strip()


# ---------------------------------------------------------------- compare

def finding_open(findings_dir, n):
    for f in os.listdir(findings_dir):
        if f.startswith(f"{n:04d}-") and f.endswith(".md"):
            for line in open(os.path.join(findings_dir, f), encoding="utf-8"):
                if line.startswith("disposition:"):
                    return line.split(":", 1)[1].strip() == "open"
    raise Fail(f"exception names finding {n}, which does not exist")


def compare(base, new, exceptions, findings_dir, tol=INSTRUCTION_TOLERANCE):
    """Returns (worse, better): lists of (bench, count, old, new, why)."""
    worse, better = [], []
    for b, counts in base["counts"].items():
        if b not in new:
            worse.append((b, "(benchmark)", "present", "missing", ""))
            continue
        for c in COUNTS:
            old, cur = counts.get(c), new[b].get(c)
            if old is None and cur is None:
                continue
            if (old is None) != (cur is None):
                worse.append((b, c, old, cur, "measured where the baseline has none, or the reverse"))
                continue
            if c in ATOMIC and cur > old:
                worse.append((b, c, old, cur, "an atomic count update"))
                continue
            slack = tol if c == "instructions" else 0
            if cur > old + slack:
                ex = [e for e in exceptions if e["benchmark"] == b and e["count"] == c]
                if ex and cur <= ex[0]["new_max"]:
                    if not finding_open(findings_dir, ex[0]["finding"]):
                        worse.append((b, c, old, cur, f"its exception names finding {ex[0]['finding']}, which is closed"))
                    continue
                worse.append((b, c, old, cur, ""))
            elif cur < old - slack:
                better.append((b, c, old, cur, ""))
    for b in new:
        if b not in base["counts"]:
            worse.append((b, "(benchmark)", "missing", "present", "not in the baseline: run init or shrink"))
    return worse, better


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["check", "shrink", "init", "measure", "rebase"])
    ap.add_argument("--reason", default=None)
    ap.add_argument("--root", default=os.path.abspath(os.path.join(HERE, *[".."] * 5)))
    ap.add_argument("--baseline", default=None)
    ap.add_argument("--bench", default=",".join(HEAP_INNER))
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--work", default=None)
    a = ap.parse_args(argv)
    root = os.path.abspath(a.root)
    baseline = a.baseline or os.path.join(root, "workflow", "benchmark_baseline.json")
    findings = os.path.join(root, "workflow", "findings")
    # the work directory is part of the build (its path is in the program): a count is exact for one path,
    # and differs by ~0.05% for another, so the default is fixed and one run at a time holds it
    work = a.work or os.path.join(os.environ.get("RATCHET_WORK", tempfile.gettempdir()), "brava-ratchet-run")
    benches = a.bench.split(",")
    t0 = time.time()
    held = False
    try:
        if a.cmd == "rebase":
            if len(benches) != 1 or not a.reason or not a.reason.strip():
                raise Fail("rebase takes one benchmark (--bench X) and a --reason")
            if not os.path.exists(baseline):
                raise Fail(f"no baseline at {baseline} (init writes one)")
            stored = json.load(open(baseline)).get("sources", {}).get(benches[0])
            if stored is None:
                raise Fail(f"the baseline records no sources for {benches[0]}")
            if source_hash(root, benches[0]) == stored:
                raise Fail(f"{benches[0]}: its sources are those of the last baseline: a change of count is the compiler's, "
                           "not a rebase (fix it, or add an exception with a finding)")
        os.makedirs(os.path.dirname(work), exist_ok=True)
        acquire(work + ".lock")
        held = True
        shutil.rmtree(work, ignore_errors=True)
        os.makedirs(work)
        if a.cmd in ("check", "shrink") and not os.path.exists(baseline):
            raise Fail(f"no baseline at {baseline} (init writes one)")
        new = measure(root, work, benches, a.workers)
        secs = time.time() - t0
        if a.cmd == "measure":
            print(json.dumps(new, indent=1))
            print(f"time {secs:.0f}s")
            return 0
        if a.cmd == "init":
            if os.path.exists(baseline):
                raise Fail(f"{baseline} exists: shrink lowers it, init does not overwrite")
            doc = {"format": 1, "heap_inner": HEAP_INNER, "step_inner": STEP_INNER,
                   "instructions_off": {b: INSTRUCTIONS_OFF for b in HEAP_INNER if not STEP_INNER[b]},
                   "exceptions": [], "rebases": [], "sources": {b: source_hash(root, b) for b in HEAP_INNER},
                   "counts": new}
            json.dump(doc, open(baseline, "w"), indent=1)
            print(f"wrote {baseline} ({secs:.0f}s)")
            return 0
        base = json.load(open(baseline))
        if a.cmd == "rebase":
            b = benches[0]
            base.setdefault("rebases", []).append({"benchmark": b, "reason": a.reason, "commit": head_commit(root),
                                    "old": base["counts"][b], "new": new[b]})
            base["counts"][b] = new[b]
            base.setdefault("sources", {})[b] = source_hash(root, b)
            json.dump(base, open(baseline, "w"), indent=1)
            print(f"{b} rebased: {a.reason} ({secs:.0f}s)")
            return 0
        if base["heap_inner"] != HEAP_INNER or base["step_inner"] != STEP_INNER:
            raise Fail("the baseline was taken at other sizes than this script's: sizes change with a new baseline, not silently")
        if set(benches) != set(base["counts"]):
            raise Fail("a partial run cannot be compared or shrunk: run every benchmark")
        worse, better = compare(base, new, base["exceptions"], findings)
        for b in benches:
            if source_hash(root, b) != base.get("sources", {}).get(b):
                print(f"NOTE   {b}: its sources differ from the baseline's: if its counts moved for that reason, "
                      f"`rebase --bench {b} --reason ...`")
        for b, c, old, cur, why in worse:
            print(f"WORSE  {b} {c}: baseline {old}, now {cur} {why}".rstrip())
        for b, c, old, cur, _ in better:
            print(f"BETTER {b} {c}: baseline {old}, now {cur}")
        if a.cmd == "shrink":
            if worse:
                print("shrink refuses while a count is worse")
                return 1
            for b, c, old, cur, _ in better:
                base["counts"][b][c] = cur
            json.dump(base, open(baseline, "w"), indent=1)
            print(f"baseline lowered: {len(better)} counts ({secs:.0f}s)")
            return 0
        if better and not worse:
            print(f"STALE: lower the baseline in the same commit: python {os.path.relpath(__file__)} shrink")
        print(f"ratchet: {len(worse)} worse, {len(better)} better, {secs:.0f}s")
        return 1 if worse or better else 0
    except Fail as e:
        print(f"ratchet FAILED: {e}")
        return 2
    finally:
        if held:
            shutil.rmtree(work, ignore_errors=True)
            os.remove(work + ".lock")


if __name__ == "__main__":
    sys.exit(main())
