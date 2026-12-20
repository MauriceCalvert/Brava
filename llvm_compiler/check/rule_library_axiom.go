package check

// checkLibraryAxioms enforces the no-library-axiom profile (§14.6) when the
// build manifest selects library_axioms = LibraryAxioms.Refused
// (cr.LibraryAxiomsRefused).
//
// R-14-NOAXIOM-2: a function of the program that contains an operation
// whose proof rests on a library axiom (restsOnLibraryAxiom, R-17-MATH-15),
// or calls a function of a used package — the standard library included —
// whose summary marks it as reaching one (computeAlloc's Axiom witness, its
// `.bravai` record `library_axiom` on an incremental cache hit,
// R-12-MULTIFILE-9), is E_LIBRARY_AXIOM, naming the operation and the call
// chain. A call of another function of the program that reaches one is
// reported at that function's own operation or call, so every function
// reaching the trusted base is named once. Generic instances reach their
// placeholders' members through the same edges (instantiatedMembers).
func (c *checker) checkLibraryAxioms() {
	if !c.cr.LibraryAxiomsRefused {
		return
	}
	for _, fd := range fileFunctions(c.file) {
		for _, s := range c.allocSites[fd] {
			switch {
			case s.axiom != "":
				c.errorf(s.span, "E_LIBRARY_AXIOM",
					"%s: the program refuses the library axioms (manifest library_axioms = LibraryAxioms.Refused), "+
						"and the proof of %s rests on them (R-14-NOAXIOM-2, R-17-MATH-15)",
					s.axiom, fd.Name.Name)
			case s.target != nil:
				if _, local := c.allocFacts[s.target]; local {
					continue
				}
				f := c.cr.Effects.Facts[s.target]
				if f == nil || f.Axiom == nil {
					continue
				}
				c.errorf(s.span, "E_LIBRARY_AXIOM",
					"%s calls %s, whose proof rests on the library axioms (%s, call chain %s): "+
						"the program refuses them (manifest library_axioms = LibraryAxioms.Refused; R-14-NOAXIOM-2, R-17-MATH-15)",
					fd.Name.Name, f.Axiom.Chain[0], f.Axiom.Op, (&Witness{Chain: append([]string{fd.Name.Name}, f.Axiom.Chain...)}).ChainText())
			}
		}
	}
}
