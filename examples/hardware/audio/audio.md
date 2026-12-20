# audio.brava — Real-Time Audio Processing

## What this example is

A two-oscillator drone synthesiser that plays a sine wave at 220 Hz (A3) and a detuned sawtooth at 221 Hz through a low-pass filter to the default audio output device. The beating effect between the two frequencies is audible.

The device is a provider-bound package (§12.14): `AudioDevice/` declares its operations as `is separate` slots and the manifest binds `AudioDeviceMocked/`, a simulated device, so the program runs without sound hardware. A hardware build binds `PortaudioDevice/` instead, which delegates to the `Portaudio/` gateway, where the callback lives.


## Why this example exists

Audio libraries (PortAudio, JACK, CoreAudio) call a function pointer at 44100 Hz or higher to fill audio buffers. brava functions cannot be passed as pointers to C code — there are no lambdas, and nested functions cannot escape their scope.

The `callback` declaration in a gateway solves this (§16.4). The compiler generates all bridging code: the C-callable function, the lock-free buffer, the marshalling. On the brava side, a callback appears as a typed channel. No handwritten C. No trampolines. No ring buffers to manage.

The example also demonstrates the purity boundary: only the device operations and the channels are impure. Everything else — oscillators, envelopes, mixers, effects — is pure and fully testable without audio hardware.


## Structure

| Section | Name | Where | Pure? | Purpose |
|---------|------|-------|-------|---------|
| 1 | `AudioTypes` | `AudioTypes/` | Yes (package) | Sample, AudioBuffer, Frame, device/stream config types |
| 2 | `AudioDevice` | `AudioDevice/` | No (`is separate` slots) | The device boundary: discovery, open/start/stop/close; a stream is a playback and a capture byte channel |
| 2a | `AudioDeviceMocked` | `AudioDeviceMocked/` | No (provider) | The simulated device the manifest binds |
| 2b | `PortaudioDevice` | `PortaudioDevice/` | No (provider) | The hardware provider: each slot delegates to `Portaudio` |
| 2c | `Portaudio` | `Portaudio/` | No (gateway) | PortAudio over portaudio.dll, in Brava: externals, the stream callback, the bridge task |
| 3 | `Stream`, `open`, bridges | `audio.brava` | No | Typed wrapper: opens streams, bridges the device's PCM channels to Frame channels |
| 3a | `Pcm` | `Pcm/` | Yes (package) | Interleave / deinterleave Frames to 16-bit PCM bytes |
| 4 | `Synth` | `Synth/` | Yes (package) | Pure waveform generators: sine, square, sawtooth |
| 5 | `Effects` | `Effects/` | Yes (package) | Pure audio effects: gain, mix, clip, low-pass, fade |
| 6 | `main`, `play_drone` | `audio.brava` | No (functions) | Wires oscillators through effects to the audio output |


## brava features demonstrated

### The device as a provider-bound package (§12.14)

`AudioDevice/` holds only `is separate` slots with Brava types (R-16-HWTYPE-2). `open_stream(parent, config, playback, capture)` takes the end the device reads interleaved PCM from and the end it writes captured PCM to, and attaches the device's own tasks to `parent`. The manifest binds `AudioDeviceMocked/`: one device whose task takes each playback buffer as soon as it is sent and answers it with a buffer of captured silence (dropped when nobody reads capture, as a full hardware input buffer drops).

### Where the callbacks live (§16.4)

A callback is declared only in a gateway (R-16-CB-1). The `Portaudio/` gateway declares `callback on_stream(...) return Hardware.Int32`, a request-response callback with PortAudio's exact `PaStreamCallback` signature (input and output buffer pointers, frame count, time info, status flags, user data), so the compiler-generated trampoline is the function PortAudio calls (R-16-CB-13). The stream's bridge task receives each request, fills the output buffer from the playback channel (silence when no buffer is ready), copies the input buffer to the capture channel, and responds `paContinue`. PortAudio's functions are full-form externals of `portaudio.dll` (R-16-CIF-2); bravac builds the import library from the declarations. The gateway is all Brava; no C is written.

`PortaudioDevice/` is the provider package: its public surface is exactly AudioDevice's slots (R-12-IMPL-2), each delegating to the gateway, whose helpers are gateway functions. A hardware build binds it in `manifest.brava`:

```brava
providers = List(ProviderBinding(consumer = "AudioDevice", provider = "PortaudioDevice"))
```

and runs with `portaudio.dll` beside the executable. CI builds this binding without running it (`verification/tests/core/16_gateways/R-16-CB-5/portaudio_build`), since running needs a sound device. The application code is the same in both builds.
### Pure audio synthesis (S5)

Every function in `Synth` and `Effects` is pure. Given a phase and a buffer length, produce samples. Given two buffers, mix them. Fully testable: write the samples to a file, compare against reference outputs.

### Phase accumulator pattern

Oscillator state (`Oscillator` group) is passed in and returned from each `generate` call so the waveform continues smoothly across buffer boundaries. This is functional state threading — no mutable global, no closure capture.

### Rebinding locals for buffer building (S5.3)

The interleave/deinterleave routines and the synthesis functions rebind locals (`samples = append(samples, s)`) to build byte/sample sequences element by element. Mutation is rebinding; `mutable` is only for in/out loans.

### Samples as binary32, bytes as 16-bit PCM

`type Sample is digits 6 -16.0..16.0` is IEEE binary32 (Float32) with headroom above full scale for mixing; `clip` returns to -1.0..+1.0. The oscillators run their phase in `Real64` and round each output once (`round(x, to = Sample, mode = HalfEven)`). The `Pcm` package turns samples into interleaved 16-bit little-endian PCM bytes with plain integer arithmetic, so the marshalling is pure too.

### Spawned tasks and channels (S12)

`open` detaches two bridge tasks (`Task.detach(parent, output_bridge, ...)`): one reads Frames from the application channel (silence when none is ready), interleaves them and sends them to the device's playback channel; the other reads the capture channel and offers Frames to the application. The `Stream` keeps only the typed channels and the cancel token. The `with` block guarantees cleanup.

### The `with` resource block (S10.5)

`play_drone` uses `with root: TaskScope = Task.scope()` around `with stream: Stream = open(root, config) ... end with` for deterministic cleanup. When the block exits, `release(stream)` cancels the bridge tasks and stops and closes the stream; releasing the task scope then ends the tasks still waiting on a channel.


## Architecture

```
[Sine osc] ---\
               mix -> low_pass -> clip -> output channel
[Saw osc]  ---/                              |
                                        bridge task
                                              |
                                   playback channel (PCM)
                                              |
                              AudioDevice provider (mock, or a
                              PortAudio gateway's pull callback)
                                              |
                                        audio hardware
```

All audio generation and effects are pure. The only impure operations are opening the stream and sending frames.


## Scheduling note

Task priority is not needed for real-time audio. A standard preemptive work-stealing scheduler runs any ready task within one scheduling quantum (1-10 ms). An audio application has a handful of tasks on a machine with 8-24 cores. There is no contention. The bridge task runs promptly because there is always a free core.


## Expected output

With the simulated device the manifest binds (`AudioDeviceMocked`), the
1722 buffers of the 10-second drone are taken as fast as they are made:

```
Using: Mock audio device (no hardware)
Playing 10s of drone...
Done
```
