// Host for the ray tracer built as wasm64: the Windows functions the
// Brava runtime imports, written for a web worker. An experiment (README.md).
'use strict';
let mem, t0 = performance.now(), fmaCalls = 0;
const u8 = () => new Uint8Array(mem.buffer);
const dv = () => new DataView(mem.buffer);
const PAGE = 65536n;
function grow(size) {               // fresh zeroed pages at the top of linear memory
  const pages = (size + PAGE - 1n) / PAGE;
  const old = mem.grow(pages);
  return BigInt(old) * PAGE;
}
// exact fused multiply-add: JavaScript has none, so round the exact BigInt value once
const f = new Float64Array(1), q = new BigUint64Array(f.buffer);
function split(x) {
  f[0] = x; const b = q[0], e = Number((b >> 52n) & 0x7ffn);
  let m = b & 0xfffffffffffffn; if (e) m |= 1n << 52n;
  return [(b >> 63n) ? -m : m, (e || 1) - 1075];
}
function fma(a, b, c) {
  fmaCalls++;
  if (!isFinite(a) || !isFinite(b) || !isFinite(c)) return isFinite(a) && isFinite(b) ? c : a * b + c;
  if (a === 0 || b === 0) return a * b + c;
  const [ma, ea] = split(a), [mb, eb] = split(b), [mc, ec] = split(c);
  let m = ma * mb, e = ea + eb;
  if (mc !== 0n) {
    if (e > ec) { m = (m << BigInt(e - ec)) + mc; e = ec; }
    else m += mc << BigInt(ec - e);
  }
  if (m === 0n) return 0;
  const neg = m < 0n; if (neg) m = -m;
  const len = m.toString(2).length;
  let drop = Math.max(len - 53, -1074 - e);
  if (drop > 0) {
    const d = BigInt(drop), half = 1n << (d - 1n), rest = m & ((1n << d) - 1n);
    m >>= d; if (rest > half || (rest === half && (m & 1n))) m++;
    e += drop;
  }
  let r = Number(m);
  while (e > 1000) { r *= 2 ** 1000; e -= 1000; }
  while (e < -1000) { r *= 2 ** -1000; e += 1000; }
  r *= 2 ** e;
  return neg ? -r : r;
}
const i128 = (lo, hi) => (BigInt.asIntN(64, hi) << 64n) | BigInt.asUintN(64, lo);
function put128(p, v) { const d = dv(); d.setBigUint64(Number(p), BigInt.asUintN(64, v), true);
  d.setBigUint64(Number(p) + 8, BigInt.asUintN(64, v >> 64n), true); }
let line = '';
const tls = [0n];
let cmdline = 0n;
const host = {
  GetCommandLineW() {
    if (!cmdline) { cmdline = grow(PAGE); const d = dv(); let p = Number(cmdline);
      for (const ch of 'demo') { d.setUint16(p, ch.charCodeAt(0), true); p += 2; } }
    return cmdline;
  },
  VirtualAlloc(addr, size) { return addr ? addr : grow(size); },
  VirtualFree: () => 1, VirtualLock: () => 1, SetProcessWorkingSetSize: () => 1,
  GetStdHandle: () => 2n,
  GetFileType: () => 3n,
  WriteFile(h, buf, len, pn) {
    const n = Number(BigInt.asUintN(32, len));
    line += new TextDecoder().decode(u8().slice(Number(buf), Number(buf) + n));
    let k; while ((k = line.indexOf('\n')) >= 0) { postMessage({ line: line.slice(0, k).replace(/\r$/, '') }); line = line.slice(k + 1); }
    if (pn) dv().setUint32(Number(pn), n, true);
    return 1;
  },
  ExitProcess(c) { throw { exit: Number(c) }; },
  brava_floor_deliver(p, n) { postMessage({ line: 'PANIC: ' + new TextDecoder().decode(u8().slice(Number(p), Number(p) + Number(n))) }); },
  brava_floor_init() {},
  TlsAlloc() { tls.push(0n); return BigInt(tls.length - 1); },
  TlsSetValue(i, v) { tls[Number(i)] = v; return 1n; },
  TlsGetValue(i) { return tls[Number(i)] || 0n; },
  GetCurrentThreadId: () => 1n, GetActiveProcessorCount: () => 1n,
  GetTickCount64: () => BigInt(Math.floor(performance.now())),
  GetLastError: () => 0n, SetLastError() {}, SetUnhandledExceptionFilter: () => 0n,
  AcquireSRWLockExclusive() {}, ReleaseSRWLockExclusive() {}, WakeConditionVariable() {},
  SetThreadStackGuarantee: () => 1,
  RtlCaptureStackBackTrace: () => 0n, RtlLookupFunctionEntry: () => 0n,
  GetSystemTimePreciseAsFileTime(p) { dv().setBigUint64(Number(p), (BigInt(Date.now()) + 11644473600000n) * 10000n, true); },
  GetEnvironmentVariableW: () => 0n, Sleep() {},
  NtQueryInformationProcess: () => 0xC0000002n, NtQueryInformationFile: () => 0xC0000002n,
  fma,
  __multi3(r, al, ah, bl, bh) { put128(r, i128(al, ah) * i128(bl, bh)); },
  __divti3(r, al, ah, bl, bh) { put128(r, i128(al, ah) / i128(bl, bh)); },
  __udivti3(r, al, ah, bl, bh) { put128(r, BigInt.asUintN(128, i128(al, ah)) / BigInt.asUintN(128, i128(bl, bh))); },
  __muloti4(r, al, ah, bl, bh, o) { const v = i128(al, ah) * i128(bl, bh);
    dv().setInt32(Number(o), BigInt.asIntN(128, v) === v ? 0 : 1, true); put128(r, v); },
};
onmessage = async (ev) => {
  try {
    const mod = await WebAssembly.compileStreaming(fetch(ev.data));
    const env = {};
    for (const i of WebAssembly.Module.imports(mod))
      env[i.name] = host[i.name] || (() => { throw new Error('unimplemented host function ' + i.name); });
    const inst = await WebAssembly.instantiate(mod, { env });
    mem = inst.exports.memory;
    t0 = performance.now();
    try { inst.exports.brava_main(); }
    catch (e) { if (e.exit === undefined) throw e; postMessage({ line: 'exit ' + e.exit }); }
    postMessage({ done: true, ms: performance.now() - t0, fmaCalls, bytes: mem.buffer.byteLength });
  } catch (e) { postMessage({ line: 'HOST ERROR: ' + (e.stack || e), done: true }); }
};
