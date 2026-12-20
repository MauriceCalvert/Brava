# gpu_linear — GPU linear layer forward pass

Demonstrates the full CPU → GPU → CPU pipeline for a single linear layer
with ReLU activation, addressing the five issues a skilled GPU programmer
would raise about a naive design.

## Layout

The Tensor and Gpu libraries are not part of the standard library. This
directory ships the API the program uses as a **host-side reference
implementation**: the types, the `Releasable` ownership of every GPU
resource and the stream-ordering contract are those of a CUDA backend,
but the arithmetic runs on the CPU. Each package file lists the CUDA call
behind each operation.

| Path | Kind | Contents |
|---|---|---|
| `gpu_linear.brava` | program | `random_flat`, `main` |
| `Tensor/` | package | `Single`, `Matrix`, `Vector`, `mean`, `max_element`, `min_element` |
| `Gpu/` | package | `GpuDevice`, `GpuStream`, `GpuEvent`, `PinnedMatrix`, `PinnedVector` |
| `Gpu/Compute/` | package | `GpuMatrix`, `GpuVector`, `PendingMatrix`, `upload`, `matmul`, `broadcast_add`, `relu`, `download`, `await` |
| `HostClock/` | package | `milliseconds()` — an `is separate` slot (§12.14) |
| `HostClockWindows/` | gateway | provider of `HostClock` (`GetTickCount64`), bound in `manifest.brava` |

## What it computes

`output = relu(input @ weights + bias)` on the GPU.

| Tensor | Shape | Host memory |
|---|---|---|
| `input` | 256 × 512 | Pinned |
| `weights` | 512 × 128 | Pinned |
| `bias` | 128 | Pinned |
| `output` | 256 × 128 | Heap (from await) |

## Five design decisions illustrated

**1. Pinned memory (`PinnedMatrix`, `PinnedVector`).**
All three input tensors are pinned via `pin()` before the GPU pipeline
begins. `cudaMemcpyAsync` with pageable heap memory is not truly async
— the CUDA driver inserts a staging copy to pinned memory internally.
The pinned classes use `cudaMallocHost` directly, so DMA begins as soon
as the submission is made. Weights and bias are pinned once and reused;
in a real training loop, `pinned_in` would be refilled each batch
(CPU writes to pinned memory, then `upload` again).

**2. cuBLAS handle per device (`GpuDevice`).**
`gpu_device(1)` creates one `cublasHandle_t` for the RTX 4000 Ada and
stores it in the `GpuDevice`. Every `matmul` call does `cublasSetStream`
to bind that handle to the active stream before issuing SGEMM. There is
no handle per stream — that would be both wrong (handles are device-level)
and expensive (~milliseconds each to create).

**3. CUDA events (`GpuEvent`).**
`t_start` and `t_end` are recorded before and after the forward pass
submissions. `elapsed(t_start, t_end)` gives the compute time without
blocking the entire stream. Events are `Releasable` and managed by `with`.

**4. `PendingMatrix` and `await` (type-enforced download hazard).**
`download` returns a `PendingMatrix`, not a plain `Matrix`. The class
exposes no element access at all, so any attempt to read it directly is
a compile error; `await` is the only way to the data. `await` blocks the
CPU via `cudaEventSynchronize` on the event recorded by `download` after
the DMA submission. This synchronises on the specific DMA point — other
work submitted after `download` (if any) may still be running on the GPU.
Compare to a naive `synchronize(stream)` which drains everything.

**5. Unified memory — not used here.**
A unified-memory tensor (`cudaMallocManaged`) would eliminate the upload/download
calls, but page fault latency makes it unsuitable for a tight loop. Each
64 KB page not yet resident on the GPU stalls the kernel until the hardware
migrates it over PCIe. For this batch-forward-pass pattern, explicit pinned
transfers with known cost are the correct choice.

## Expected output

```
input:   256 x 512
weights: 512 x 128
device:  GPU 1

compute time:    X.XXX ms
mean activation: 0.XXXXXX
max  activation: X.XXXXXX
min  activation: 0.000000
```

`min_act` is always exactly 0.0 — ReLU zeroes every negative element.
`compute_ms` covers only matmul + broadcast_add + relu (the three GPU
kernel submissions), not the upload or download DMA. The `X` digits are
run-dependent: the timing always, the activations because they depend
on the generator stream. In the host implementation the timing comes
from `HostClock` (millisecond tick counter, ~15.6 ms resolution), so the
fraction prints as `.000`.

## Extending this example

- Refill `pinned_in` with the next batch's data on the CPU while the GPU
  processes the current batch (double buffering via two streams +
  an event wait).
- Add a second layer: `output2 = relu(s, output2_gpu)` where
  `input2_gpu = upload(s, await_pinned(pending))` feeds directly from the
  first layer's pinned result without a heap round-trip.
- Replace `relu` with `softmax(s, biased_gpu, axis = 1)` for a
  classification head.

## Porting notes

- `random_flat` draws with `next_count(g, DRAWS)` and scales the integer
  into `[-1, 1)`; `next_real` currently returns `0.0` on every call
  (library bug), which would make every tensor zero.
- The weight bound is computed in a wide real type (`FanScale`) and
  narrowed with a checked conversion; values are narrowed from binary64
  to `Single` with `round(x, to = Single, mode = HalfEven)` (a conversion
  never rounds).
