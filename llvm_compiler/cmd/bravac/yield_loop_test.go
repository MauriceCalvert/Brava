package main

import (
	"bytes"
	"os"
	"path/filepath"
	"regexp"
	"testing"
)

func TestDriverDirectYieldLoopResumesProducer(t *testing.T) {
	for _, fixture := range []string{"iterable_class_prefix", "iterable_yield_resume", "iterable_delegated_prefix",
		"iterable_string_prefix", "iterable_precondition", "iterable_stored_prefix", "iterable_collection_prefix",
		"iterable_resource_prefix", "iterable_suspended_resource", "iterable_loop_prefix", "iterable_nested_suspension",
		"iterable_direct_count", "iterable_direct_first", "iterable_stored_measures", "iterable_generator_delegation",
		"iterable_try_suspension", "iterable_filtering_producer", "iterable_forwarding_factory", "iterable_handler_suspension",
		"iterable_multi_prefix", "iterable_count_precondition", "iterable_try_in_resource", "iterable_resource_in_try",
		"iterable_handler_payload", "iterable_forwarded_delegation", "iterable_local_aliases", "iterable_last", "iterable_passthrough",
		"iterable_contains", "iterable_terminal_argument"} {
		t.Run(fixture, func(t *testing.T) {
			out := t.TempDir()
			fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
			err := compile(filepath.Join("testdata", fixture+".brava"), flags{
				out: out, runner: fake.run, optPath: "opt", llcPath: "llc",
				optLevel: "0", stdlibPath: filepath.Join("..", "..", "..", "standard_source"),
				debugMode: true, debugInfo: true,
			})
			if err != nil {
				t.Fatal(err)
			}
			ll, err := os.ReadFile(filepath.Join(out, fixture+".ll"))
			if err != nil {
				t.Fatal(err)
			}
			scoped := fixture == "iterable_suspended_resource" || fixture == "iterable_nested_suspension" ||
				fixture == "iterable_generator_delegation" || fixture == "iterable_try_in_resource" || fixture == "iterable_resource_in_try"
			if !scoped && fixture != "iterable_direct_first" && fixture != "iterable_forwarding_factory" && !bytes.Contains(ll, []byte("switch i64")) {
				t.Fatal("direct consumer did not emit a generator resume dispatch")
			}
			if !bytes.Contains(ll, []byte("inlinedAt:")) {
				t.Fatal("direct consumer did not describe the inlined producer")
			}
			if fixture == "iterable_precondition" && !bytes.Contains(ll, []byte("require precondition violated in values")) {
				t.Fatal("direct consumer did not retain the generator precondition")
			}
			if fixture == "iterable_count_precondition" && !bytes.Contains(ll, []byte("require precondition violated in choices")) {
				t.Fatal("deferred consumer did not retain the generator's collection precondition")
			}
			if (fixture == "iterable_direct_first" || fixture == "iterable_stored_measures") &&
				!bytes.Contains(ll, []byte("require precondition violated in first")) {
				t.Fatal("direct first did not retain its nonempty precondition")
			}
			if fixture == "iterable_last" && !bytes.Contains(ll, []byte("require precondition violated in last")) {
				t.Fatal("streamed last did not retain its nonempty precondition")
			}
		})
	}
}

func TestDriverAtContainsStreamsLookups(t *testing.T) {
	const fixture = "iterable_at_contains"
	out := t.TempDir()
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	if err := compile(filepath.Join("testdata", fixture+".brava"), flags{
		out: out, runner: fake.run, optPath: "opt", llcPath: "llc", optLevel: "0",
		stdlibPath: filepath.Join("..", "..", "..", "standard_source"), debugMode: true, debugInfo: true,
	}); err != nil {
		t.Fatal(err)
	}
	ll, err := os.ReadFile(filepath.Join(out, fixture+".ll"))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Contains(ll, []byte("icmp eq i8")) {
		t.Fatal("the at search did not compare each selected Byte to the needle")
	}
}

// TestDriverLazyGeneratorCoroutine: a generator its consumers cannot fuse
// (returned through a factory, stored, copied, read by an Iterator) is a
// switched-resume coroutine (R-11-YIELD-12): the capture keeps the
// generator's symbol, the body is `<symbol>$coro` marked
// presplitcoroutine, each yield suspends, and consumers start an
// iteration per loop (the run-time behaviour is the verification
// fixtures' R-11-YIELD-10/-12).
func TestDriverLazyGeneratorCoroutine(t *testing.T) {
	for _, fixture := range []string{"lazy_infinite_exit", "lazy_returned", "lazy_record_field", "lazy_iterator_next",
		"lazy_with_cancel", "lazy_panic_prefix", "lazy_copied", "lazy_pack", "lazy_strings", "lazy_debug_stack"} {
		t.Run(fixture, func(t *testing.T) {
			out := t.TempDir()
			fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
			err := compile(filepath.Join("testdata", fixture+".brava"), flags{
				out: out, runner: fake.run, optPath: "opt", llcPath: "llc",
				optLevel: "0", stdlibPath: filepath.Join("..", "..", "..", "standard_source"),
				debugMode: true, debugInfo: true,
			})
			if err != nil {
				t.Fatal(err)
			}
			ll, err := os.ReadFile(filepath.Join(out, fixture+".ll"))
			if err != nil {
				t.Fatal(err)
			}
			// the function's attributes are a shared group (`#N`), the marker among them
			if !regexp.MustCompile(`(?m)^define [^\n]*\$coro\(ptr %gen\.inst, ptr %gen\.stream\) #(\d+)`).Match(ll) ||
				!regexp.MustCompile(`(?m)^attributes #\d+ = \{[^\n]*presplitcoroutine`).Match(ll) {
				t.Fatal("the lazy generator's body is not marked presplitcoroutine")
			}
			for _, want := range []string{
				"call i8 @llvm.coro.suspend(token none, i1 false)", "call ptr @llvm.coro.begin(", "@brava.gen_start(ptr"} {
				if !bytes.Contains(ll, []byte(want)) {
					t.Fatalf("the lazy generator's IR lacks %q", want)
				}
			}
			if fixture == "lazy_with_cancel" && !bytes.Contains(ll, []byte("call void @llvm.coro.destroy(ptr")) {
				t.Fatal("the iterator's release does not destroy a suspended producer")
			}
			if fixture == "lazy_iterator_next" && !bytes.Contains(ll, []byte("call i64 @brava.gen_fill(ptr")) {
				t.Fatal("next(mutable it) does not resume the producer through the iteration's buffer")
			}
		})
	}
}
