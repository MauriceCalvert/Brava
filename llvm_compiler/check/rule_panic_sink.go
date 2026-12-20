package check

import "bravac/parse"

// checkPanicSinkInvariants enforces the floor-sink invariants of
// §15.8.6 R-15-FLOOR-3: every class declaring `is PanicSink` has a
// `deliver` method whose reachable call graph is `panics none` and
// allocation-free. The pass mirrors the §16.8 C-export discipline; an
// untested-from-stdlib companion (the §16.8 check itself) is parked
// for a future v2.x cycle but the analysis machinery (computePanic in
// panic.go, computeAlloc in alloc.go) is structured so the C-export
// version can lift the same inference when its scope opens.
//
// Two diagnostics:
//
//   - E_PANIC_SINK_PANICS — the reachable call graph contains a
//     panicking operation (direct `panic` statement, or a transitive
//     call into one).
//   - E_PANIC_SINK_ALLOCATES — the reachable call graph contains an
//     allocator call (string concat, f-string, multi-line string
//     literal, List / Set / Map constructor, or a transitive call
//     into one).
//
// Both diagnostics are emitted at the deliver method's declaration
// span so the operator sees a single, decisive location. The pass
// runs after computePanic and computeAlloc; see check.go for the
// ordering.
//
// Closes finding #63 M6 (compile-fail half of R-15-FLOOR-3).
func (c *checker) checkPanicSinkInvariants() {
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.ClassDecl:
			if isPanicSinkImpl(d) {
				c.checkOnePanicSink(d)
			}
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

// isPanicSinkImpl reports whether cd's Impls clause names PanicSink.
// Matches the bare leaf name so both `is PanicSink` and
// `is Panic.PanicSink` are accepted; the PanicSink contract is
// universe-bound (see check/universe.go) and may surface qualified or
// bare depending on the user's `use` clauses.
func isPanicSinkImpl(cd *parse.ClassDecl) bool {
	if cd == nil {
		return false
	}
	for _, ie := range cd.Impls {
		nt, ok := ie.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			continue
		}
		leaf := nt.Name[len(nt.Name)-1].Name
		if leaf == "PanicSink" {
			return true
		}
	}
	return false
}

// IsPanicSinkImpl is the exported wrapper over isPanicSinkImpl. The
// bravac driver (cmd/bravac) consults it when resolving a build
// manifest's `panic_sink = PanicSinkChoice.User(class_name=...)`
// to the named class's deliver symbol — the floor-sink User-variant
// resolution of §15.8.6 R-15-FLOOR-3 (finding #124).
func IsPanicSinkImpl(cd *parse.ClassDecl) bool {
	return isPanicSinkImpl(cd)
}

// checkOnePanicSink verifies cd's deliver method against the
// panics-none / allocation-free floor-sink invariants. A class with
// no deliver method falls through silently — the missing-method
// diagnostic is owned by ruleClassContract / R-07-CONTRACT-2 (the
// universe-bound PanicSink contract has no Required entries so
// ruleClassContract does not currently emit; child finding #124
// (M5b) will surface that separately).
func (c *checker) checkOnePanicSink(cd *parse.ClassDecl) {
	fd := classMethod(cd, "deliver")
	if fd == nil {
		return
	}
	span := fd.Span
	if pl := c.cr.PanicOf[fd]; len(pl) > 0 {
		c.errorf(span, "E_PANIC_SINK_PANICS",
			"PanicSink class %q method %q may panic; the floor-sink invariant (§15.8.6 R-15-FLOOR-3) requires the reachable call graph to be panics none",
			cd.Name.Name, fd.Name.Name)
	}
	if c.cr.AllocOf[fd] {
		c.errorf(span, "E_PANIC_SINK_ALLOCATES",
			"PanicSink class %q method %q allocates; the floor-sink invariant (§15.8.6 R-15-FLOOR-3) requires the reachable call graph to be allocation-free",
			cd.Name.Name, fd.Name.Name)
	}
}
