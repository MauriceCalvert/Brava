## 17.31 BuildManifest

The `BuildManifest` package defines the types that describe
a Brava build manifest — the static declarative description
of the build's target, floor sink, providers, library roots,
compile-time limits and memory discipline (§14.3; field list
§14.3.2).

<!-- R-17-BUILDMANIFEST-1, normal -->
A build manifest is one Brava source file, `manifest.brava` in
the program's source root (R-14-MANIFEST-13), that declares a single constant
`MANIFEST: BuildManifest`. The Brava compiler type-checks
the file against this package before any user source file is
loaded.

```brava
package BuildManifest is
    use Panic                 # MailSinkConfig

public

    type PanicSinkChoice is
        (Console,
         EventLog,
         Mail(config: Panic.MailSinkConfig), # the sink's own config (§17.26)
         CrashDump(dir: String),
         Composite(parts: List(PanicSinkChoice)),
         Silent,
         User(function_name: String))        # a top-level sink function

    group ProviderBinding is Equatable
        consumer: String
        provider: String
    end ProviderBinding

    # Compile-time-evaluation limits (R-12-CONST-7/10, R-14-MANIFEST-12).
    type CteSteps            is 1..1_000_000_000_000
    type CteAllocationUnits is 1..1_000_000_000_000

    # Process exit code of a fatal panic (R-14-MANIFEST-19, -22); never 0.
    type FaultExitCode is 1..255
    # Grace period after a kill, in milliseconds (R-14-MANIFEST-21).
    type KillGraceMilliseconds is 1..3_600_000
    # Scheduler pool size (R-14-MANIFEST-20); 0 is one per processor.
    type WorkerCount is 0..1024
    # The most callback values the program constructs (R-14-MANIFEST-24).
    type CallbackValues is 0..1_000_000

    # Allocation discipline (R-00-PERF-5, §14.5). Static names the
    # steady-state function of the certified no-allocation profile.
    type MemoryDiscipline is
        (Unrestricted,
         Static(steady_state_function: String))

    # Whether the program accepts the library axioms, the trusted base of
    # Math's accuracy (R-17-MATH-15, §14.6).
    type LibraryAxioms is (Accepted, Refused)

    # The x86-64 instruction set the image targets (R-14-MANIFEST-23):
    # Level3 (x86-64 level 3, the default) or AvxFma (older processors).
    type InstructionSet is (Level3, AvxFma)

    group BuildManifest is Equatable
        target_triple: String
        panic_sink:    PanicSinkChoice =
                       PanicSinkChoice.Console
        providers:     List(ProviderBinding) = List()
        roots:         Set(String) = Set()   # library roots (R-14-MANIFEST-18)
        cte_step_limit:       CteSteps            = 10_000_000
        cte_allocation_limit: CteAllocationUnits = 67_108_864
        memory_discipline:    MemoryDiscipline =
                              MemoryDiscipline.Unrestricted
        library_axioms:       LibraryAxioms    = LibraryAxioms.Accepted
        foreign_fault_exit_code: FaultExitCode = 139
        workers: WorkerCount = 0   # scheduler pool size (R-14-MANIFEST-20)
        kill_grace_milliseconds: KillGraceMilliseconds = 5_000
        kill_timeout_exit_code:  FaultExitCode = 137
        callback_values: CallbackValues = 0   # R-14-MANIFEST-24
        memory_region: MemoryRegion = 0       # R-14-MANIFEST-25
        instruction_set: InstructionSet = InstructionSet.Level3
    end BuildManifest

end BuildManifest
```

<!-- R-17-BUILDMANIFEST-2, normal -->
`BuildManifest` is meaningful to the compiler driver, not
to user code at run time. The package is on the
PackageLoader's search path so a manifest file's
`BuildManifest(...)` constructor and
`PanicSinkChoice.X` references resolve in the normal way.

<!-- R-17-BUILDMANIFEST-4, normal -->
The `providers` field is the explicit consumer→provider map
the link step consumes to fill `is separate` slots (§12.14,
§14.3, R-14-MANIFEST-11). Each `ProviderBinding` names a
consumer package and the provider unit bound to it; the empty
default binds none.

<!-- R-17-BUILDMANIFEST-3, structural -->
v2.7 commits to the fields shown (`target_triple`,
`panic_sink`, `providers`, `roots`, `cte_step_limit`,
`cte_allocation_limit`, `memory_discipline`, `library_axioms`,
`foreign_fault_exit_code`), whose one
consolidated description is §14.3.2 (R-14-MANIFEST-17);
`target_triple` has no default (R-14-MANIFEST-15). Future versions may add new
`BuildManifest` group members with defaults so conforming
manifests stay valid without edit.
