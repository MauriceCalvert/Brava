# tlb_shootdown — Multi-core TLB shootdown protocol

This is a complete, production-quality SMP TLB shootdown implementation
in Brava. No C. No assembly. No `volatile int*`. No `asm volatile`.

## What is a TLB shootdown?

When the kernel modifies a page table entry — remapping a page, revoking
permissions, freeing a mapping — every CPU that has cached the old
translation in its Translation Lookaside Buffer (TLB) will continue using
the stale physical address. On a multiprocessor system you must force
every other CPU to flush that TLB entry before the modification is
complete.

Getting this wrong produces memory corruption at rates of roughly one fault
per 10^9 TLB operations. The system runs correctly 99.999% of the time.
The bug manifests as apparent hardware failure. It is not.

## Why this is hard

**Memory ordering.** The target virtual address must be globally visible
on all CPUs *before* the IPI fires. This requires MFENCE — specifically
placed, not approximated. One missing fence and you have a race that
cannot be reliably reproduced. The comment in the initiator marks the
exact location and explains what happens without it.

**The PAUSE instruction in the spin-wait.** Omitting PAUSE makes the
protocol self-defeating. Without it, the initiating CPU hammers the cache
line holding `pending_acks` with read requests, causing coherence traffic
that delays the remote CPUs completing their own flushes. The spin-wait
is actively slowing down the thing it is waiting for.

**The generation counter.** A second shootdown cannot begin while
`pending_acks > 0`, but the defensive generation check costs nothing and
prevents ABA bugs if the protocol is ever relaxed. The IPI handler reads
the generation counter *before* reading the target address, and verifies
it *before* decrementing the acks. The window is narrow but real.

**The EOI write.** The last write in the IPI handler — one 32-bit store
to the LAPIC EOI register — is mandatory. Without it, the CPU's interrupt
priority level stays elevated and the processor accepts no further
interrupts of equal or lower priority. The system appears to hang. The
bug looks like a hardware fault. It is not.

**INVLPG vs CR3 reload.** For small ranges, individual INVLPG
instructions are faster (they invalidate one entry each). For large
ranges, a CR3 write flushes everything at once and is cheaper than
33+ INVLPG instructions. The threshold (33 pages in this implementation)
is empirically determined; Linux uses a similar value. The same decision
applies on both the initiating and the remote CPU.

## What is remarkable about this file

Every instruction — INVLPG, MFENCE, LFENCE, PAUSE, RDGSBASE, MOV CR3,
LOCK XADD (for the atomic ack decrement), and the volatile LAPIC MMIO
writes — is a privileged CPU instruction or memory-ordering primitive
with no corresponding callable C symbol.

In any other safe language, this file requires dropping to C or inline
assembly. The `is intrinsic` gateway form makes it ordinary Brava.

The IPI handler (`tlb_shootdown_ipi_handler`) is a C-export gateway
function (§16.8), marked `is exported "tlb_shootdown_ipi_handler"`:
Hardware-types-only signature, Brava body, compiled with C ABI, no
Brava prologue, no panic machinery. The CPU's IDT entry
for vector 0xFE points directly to this symbol. There is no C trampoline.

## Structure

| Section | Unit | Purpose |
|---------|------|---------|
| 1 | gateway `X86Intrinsics` | `is intrinsic` bindings: INVLPG, INVPCID, CR3/CR4, RDGSBASE, CPUID, fences, PAUSE, atomics, volatile MMIO, RDMSR/WRMSR |
| 2 | gateway `ApicDetect` | Boot-time detection: x2APIC mode, INVPCID support |
| 3 | constants + gateway `ShootdownLayout` | Per-CPU shootdown block layout, LAPIC offsets, ICR commands |
| 4 | gateway `TlbFlush` | Full flush (INVPCID type 2 / CR4.PGE toggle) and per-page flush |
| 5 | gateway `ApicIpi` | Shootdown IPI by x2APIC WRMSR or xAPIC MMIO |
| 6 | gateway `TlbInitiator` | The initiating CPU: publish, fence, IPI, flush, spin-wait |
| 7 | gateway `TlbIpiHandler` | The remote CPU: C-export IPI handler |
| — | `main` | Kernel-side driver: boot detection, then two shootdowns |

Gateways are the only place `use Hardware`, `is intrinsic` and
`is external` are legal (§16). Their Brava-facing functions take
Brava types — `VirtualAddress`, `PageCount`, `CpuCount`, `Boolean` —
and convert to `Hardware` types inside (R-16-HWTYPE-2); `Hardware`
types appear only in the intrinsic bindings, in gateway-internal
helpers, and in the exported IPI handler. The constants are named
numbers, which bind to the `Hardware` type at each use. The handler
carries its own flush helpers because everything reachable from an
exported function must stay inside its gateway (R-16-CEXP-4/5).

## What an OS kernel using Brava would look like

The `tlb_shootdown` function is called after any page table
modification; `main` plays the kernel's part:

```brava
# In the kernel's paging module, page-table lock held:
modify_pte(vaddr, new_flags)
TlbInitiator.tlb_shootdown(vaddr, PageCount(1), cpu_count,
                           lapic_base, X2APIC, INVPCID)
# Safe to reuse the physical page here.
```

`X2APIC` and `INVPCID` come from `ApicDetect.x2apic_enabled()` and
`ApicDetect.invpcid_supported()`, run once at boot. `main` must run at
CPL 0: RDMSR, MOV CR4, INVPCID and INVLPG are privileged.

The IPI handler is registered at boot:

```brava
# In the kernel's interrupt initialisation (a gateway):
idt_set_handler(
    vector = Hardware.Uint8(0xFE),
    handler = Hardware.Pointer_of_function(tlb_shootdown_ipi_handler),
    ist = IST_KERNEL_STACK)
```

Both are type-safe Brava. The kernel's memory management subsystem,
interrupt handling, and CPU synchronisation are all expressible without
leaving the language.
