## 17.26 Panic

<!-- R-17-PANIC-1, normal -->
The `Panic` package collects every standard runtime-induced
panic type and the API for managing the per-task sink stack.
Spec counterpart: §15.6, §15.8, §15.9.

```brava
package Panic is

    use Time                # Duration
    use Concurrent          # Sender
    use Memory              # @T

public

    # Bounded integer subtype used throughout the catalogue for
    # diagnostic counters (line numbers, slot indices, generation
    # counters). `Integral` is never stored (R-02-COUNT-4), so fields
    # take this named range.
    type PanicIndex is 0..MAX_LENGTH

    # An operating-system exception code or signal number: signed
    # 32-bit codes (POSIX signals, errno) and unsigned 32-bit codes
    # (Windows exception codes such as 0xC0000005) both fit.
    type PlatformCode is -(2 ** 31)..2 ** 32 - 1

    # ===================================================================
    # 1. Standard runtime panic types (closed catalogue, §15.6).
    #    Class per R-15-CAT-6: logic — RangeOverflow, DivisionByZero,
    #    IndexOutOfRange, EmptyCollection, StepZero,
    #    AssertError; resource — AllocationFailure, StackExhausted,
    #    DuplicateKey, ChannelClosed, Deadlock (§13.0), TaskCancelled (§13.5),
    #    SinkTimeout, SinkReleaseFailed; foreign — ForeignFault.
    # ===================================================================

    group RangeOverflow is Equatable, Formattable
        value:       String     # string image of the overflowing value
        target_type: String     # name of the range type that overflowed
    end RangeOverflow

    group DivisionByZero is Equatable, Formattable
        numerator:    String
        divisor_type: String
    end DivisionByZero

    group IndexOutOfRange is Equatable, Formattable
        index:     PanicIndex
        valid:     Range(PanicIndex) # the valid index range at the panic site
        container: String       # "List", "Map", "String", etc.
    end IndexOutOfRange

    group EmptyCollection is Equatable, Formattable
        operation: String       # "first", "last", etc.
        container: String
    end EmptyCollection

    group DuplicateKey is Equatable, Formattable
        key:       String       # image of the repeated key
        container: String       # "Map"
    end DuplicateKey

    group StepZero is Equatable, Formattable
        source: String          # function:line of the offending for-step
    end StepZero

    group AllocationFailure is Equatable, Formattable
        bytes_requested: PanicIndex
    end AllocationFailure

    # Which check failed (R-11-ENSURE-5): an `assert`, a caller's
    # `require` (the caller's bug) or the function's `ensure` (its own).
    type AssertKind is (Assertion, Precondition, Postcondition)

    group AssertError is Equatable, Formattable
        kind:    AssertKind
        message: String
        source:  String
        line:    PanicIndex
    end AssertError

    type ChannelDirection is (Send, Receive)

    group ChannelClosed is Equatable, Formattable
        direction: ChannelDirection
    end ChannelClosed

    # Members are named through the type: `Panic.DeadlockCall.Join`
    # (ChannelDirection shares Send and Receive; no bare member of Panic).
    type DeadlockCall is (Join, Send, Receive)

    group Deadlock is Equatable, Formattable
        call: DeadlockCall      # the blocked call this task was in
    end Deadlock

    # Resource class (R-15-CAT-8): a call in Brava code would exceed
    # the task's stack.
    group StackExhausted is Equatable, Formattable
        source: String          # function whose call was refused
    end StackExhausted

    # Fatal class (R-15-CAT-7): uncatchable; delivered to the
    # floor sink only, then the process exits with the manifest's
    # foreign_fault_exit_code (default 139, R-15-EXIT-3).
    group ForeignFault is Equatable, Formattable
        source:        String   # `is external` or exported function name
        platform_code: PlatformCode  # OS exception code or signal number
        description:   String
    end ForeignFault

    # Fatal class (R-15-CAT-9): a task has not ended when the grace
    # period after its kill is over (R-13-KILL-5). Delivered to the
    # floor sink only, then the process exits with the manifest's
    # kill_timeout_exit_code (default 137, R-15-EXIT-4).
    group KillTimeout is Equatable, Formattable
        source: String          # entry function of the task
        grace:  Duration        # the grace period that ran out
    end KillTimeout

    group SinkTimeout is Equatable, Formattable
        sink_name: String
        budget:    Duration
    end SinkTimeout

    group SinkReleaseFailed is Equatable, Formattable
        sink_name: String
        reason:    String
    end SinkReleaseFailed

    # ===================================================================
    # 2. PanicInfo, PanicRecord, SinkOutcome
    #    (§15.2, §15.8.1, §15.8.2)
    # ===================================================================

    # Captured automatically for every panic. Re-stated here (mirrors
    # §15.2) so the Panic package definition is self-contained.
    group PanicInfo is Formattable
        source:     String                 # function name
        line:       PanicIndex            # source line
        stack:      List(String)           # call chain
        utc_microseconds: Quantity         # when it happened (R-15-INFO-1; reading it is impure, R-15-INFO-3)
        suppressed: List(PanicInfo)       # panics suppressed during unwind
    end PanicInfo

    # Immutable (R-15-SINK-5). The payload is rendered for delivery
    # (R-15-SINK-20): payload types are Formattable (R-15-PANIC-6).
    # A message type (R-13-SEND-6): bounded, acyclic, so a Sender(PanicRecord)
    # is a legal channel. The runtime truncates a longer value at capture.
    type PanicText is BoundedString(256)

    group PanicSuppressed is Formattable
        source:        PanicText
        line:          PanicIndex
        payload_image: PanicText
    end PanicSuppressed

    group PanicRecordInfo is Formattable
        source:           PanicText
        line:             PanicIndex
        stack:            BoundedList(PanicText, 16)
        utc_microseconds: Quantity
        suppressed:       BoundedList(PanicSuppressed, 8)   # flat, not recursive
    end PanicRecordInfo

    group PanicRecord is Formattable
        payload_type:  PanicText
        payload_image: PanicText
        info:          PanicRecordInfo
        annotations:   BoundedMap(PanicText, PanicText, 16)  # from earlier sinks' results
    end PanicRecord

    type SinkOutcome is
        (Continue,
         Stop,
         StopSuppressPropagation)

    # What a sink returns (R-15-SINK-3): the outcome, annotations to
    # add to the record, and optionally the program-root exit code
    # (R-15-TERM-2; ExitCode is the Core range 0..255).
    group SinkResult is Formattable
        outcome:     SinkOutcome
        annotations: Map(String, String) = Map()
        exit_code:   @ExitCode = NONE
    end SinkResult

    # ===================================================================
    # 3. Sinks are function values (§15.8.1, R-15-SINK-19)
    # ===================================================================

    # A sink is a top-level function of type
    #     function(PanicRecord) return SinkResult impure panics any
    # or, registered with a configuration value of type C,
    #     function(PanicRecord, C) return SinkResult impure panics any
    # There is no sink class or contract, and no run-time dispatch.

    # Standard sinks. The floor implementations selected by the
    # manifest (§15.8.6) are their allocation-free counterparts.
    type SmtpPort is 0..65535

    # Also the configuration of the manifest's `Mail` floor sink
    # (BuildManifest.PanicSinkChoice, §17.31): one type for both.
    group MailSinkConfig is Equatable
        server:    String
        port:      SmtpPort
        sender:    String
        recipient: String
    end MailSinkConfig

    group CrashDumpConfig is Equatable
        dir: String
    end CrashDumpConfig

    function console_sink(record: PanicRecord) return SinkResult
        require none
        ensure  none
    function event_log_sink(record: PanicRecord) return SinkResult
        require none
        ensure  none
    function mail_sink(record: PanicRecord, config: MailSinkConfig)
        return SinkResult
        require none
        ensure  none
    function crash_dump_sink(record: PanicRecord,
                             config: CrashDumpConfig) return SinkResult
        require none
        ensure  none
    function silent_sink(record: PanicRecord) return SinkResult
        require none
        ensure  none

    # ===================================================================
    # 4. Sink registration (§15.9)
    # ===================================================================

    # Returned by register; release removes the sink from the task's
    # stack. Releasable; must be consumed by a `with` block
    # (§15.4.1). The slot/generation pair pinpoints the entry in the
    # runtime's fixed-capacity stack: slot is the array index,
    # generation is bumped on release so a stale handle (the runtime
    # has reused the slot for a later registration) is detected by
    # comparing generation against the slot's current generation
    # counter.
    class SinkHandle is Releasable
    public
        function release(h: SinkHandle)
            require none
            ensure  none
            is external "" "brava_rt_panic_release_handle"
    private
        slot:       PanicIndex
        generation: PanicIndex
    end SinkHandle

    type SinkPriority is -1_000..1_000

    DEFAULT_SINK_BUDGET: Duration = seconds(5)

    group SinkOptions is
        priority: SinkPriority = 0
        budget:   Duration      = DEFAULT_SINK_BUDGET
    end SinkOptions

    # The register overloads hand (function value, configuration,
    # priority, budget) to brava_rt_panic_register_impl in the
    # runtime. The function value is an ordinary typed value; no
    # address is taken outside the type system. Lower priority runs
    # earlier; within a priority class, most-recently-registered runs
    # first (§15.9.3).
    function register(deliver: function(PanicRecord) return SinkResult impure panics any)
        return SinkHandle
        require none
        ensure  none
        is intrinsic "brava.panic.register"
    function register(deliver: function(PanicRecord) return SinkResult impure panics any,
                      options: SinkOptions) return SinkHandle
        require none
        ensure  none
        is intrinsic "brava.panic.register_options"
    function register(deliver: function(PanicRecord, C) return SinkResult impure panics any,
                      config: C) return SinkHandle
        require none
        ensure  none
        is intrinsic "brava.panic.register_config"
    function register(deliver: function(PanicRecord, C) return SinkResult impure panics any,
                      config: C, options: SinkOptions) return SinkHandle
        require none
        ensure  none
        is intrinsic "brava.panic.register_full"

    # (No exit-code accessors: a sink returns its exit code in
    # SinkResult, R-15-TERM-2.)

end Panic
```

Notes:

<!-- R-17-PANIC-2, structural -->
- The catalogue (§17.26.1) is closed. Adding a new runtime-induced
  panic kind is a spec change. User panics use any value (§15.1).
<!-- R-17-PANIC-3, runtime -->
- `SinkHandle.release` is best-effort: must not allocate, must not
  block, and a panic raised by it is recorded as
  `SinkReleaseFailed` in `suppressed`.
<!-- R-17-PANIC-4, robust -->
- `register` may be called only from `main` and from functions
  transitively reachable from `main`'s body (§15.9.6). Compile-time
  diagnostic.
<!-- R-17-PANIC-5, normal -->
- `register`, `release`, and any sink that performs I/O are
  impure. The walk loop, the
  snapshot mechanism, and the floor sink are runtime code under the
  C-export discipline of §16.8.
<!-- R-17-PANIC-6, normal -->
- Standard sinks (`console_sink`, `event_log_sink`, `mail_sink`,
  `crash_dump_sink`, `silent_sink`) are top-level Brava functions;
  the configured ones take a configuration group at registration.
  The build profile selects which floor implementation is installed
  (§15.8.6); a composite is a manifest choice, not a registered sink
  (the stack already composes registered sinks).
