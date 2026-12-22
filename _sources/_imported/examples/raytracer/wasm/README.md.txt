# The ray tracer in a browser (experiment)

The ray tracer built as wasm64. It is not a supported Brava target: the IR
bravac emits for Windows is rewritten textually, and `web/worker.js` stands in
for the Windows functions the runtime imports.

## Run it

Needs a built toolchain (`build.bat`), LLVM (`clang`, `wasm-ld`), Python, and
a browser with 64-bit WebAssembly memory. From the repository root:

```powershell
python examples/raytracer/wasm/build.py
```

```powershell
python -m http.server 8911 --bind 127.0.0.1 --directory examples/raytracer/wasm/web
```

| Page | Shows |
|---|---|
| `http://127.0.0.1:8911/view.html` | the picture, refined over 64 passes |
| `http://127.0.0.1:8911/view.html?m=test.wasm` | the self-checks and the pinned test render |
| `http://127.0.0.1:8911/view.html?m=bench.wasm` | the timing program |

The test render's output matches the expected output in `../raytracer.md`.
Turn off forced dark or light modes for the page: they recolour the picture.

## Measured, 2026-12-22

200 x 200 at 64 samples per pixel (`bench.brava`): 6.2 s natively (3 runs),
12.6 s in the browser (1 run), checksum 1379553668 in both.

The picture page (`view.brava`, 64 passes) runs in 39.02 s and 769 MiB, with 0 fma calls.

## Limits

- The stack probe does nothing and the task switch traps.
- Most host functions only do what this program needs.
- `VirtualFree` does nothing, so large blocks are never returned: the picture
  page reaches about 770 MiB.
- Pixels reach the page as printed text, which costs much of the picture
  page's time.
- `build.py` adapts release callbacks that return `i1` and are called as
  `void`.
