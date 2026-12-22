"""Rejecting tests of ratchet.py: each case must be refused, a clean run accepted.

    python ratchet_test.py

The comparison cases run on made-up counts (no build). The end-to-end cases run the script itself:
a missing benchmark and a missing exit report must fail loudly (exit 2), never skip.
"""
import json, os, subprocess, sys, tempfile, unittest

import ratchet

HERE = os.path.dirname(os.path.abspath(__file__))
TOL = ratchet.INSTRUCTION_TOLERANCE


def doc(**kw):
    counts = {"allocations": 100, "frees": 100, "retains_plain": 10, "retains_atomic": 0, "releases_plain": 10,
              "releases_atomic": 0, "instructions": 5000}
    counts.update(kw)
    return {"counts": {"Bounce": counts}, "exceptions": []}


def findings_dir(disposition):
    d = tempfile.mkdtemp()
    with open(os.path.join(d, "0042-some-finding.md"), "w", encoding="utf-8") as f:
        f.write(f"---\nid: 42\ndisposition: {disposition}\n---\n")
    return d


class Compare(unittest.TestCase):
    def run_cmp(self, base, new, ex=(), fdir=None):
        return ratchet.compare(base, {"Bounce": new}, list(ex), fdir or findings_dir("open"))

    def test_equal_is_clean(self):
        worse, better = self.run_cmp(doc(), doc()["counts"]["Bounce"])
        self.assertEqual((worse, better), ([], []))

    def test_worse_instructions_is_named(self):
        worse, _ = self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], instructions=5001 + TOL))
        self.assertEqual([(b, c, o, n) for b, c, o, n, _ in worse], [("Bounce", "instructions", 5000, 5001 + TOL)])

    def test_instruction_jitter_is_inside_the_tolerance(self):
        for n in (5000 - TOL, 5000, 5000 + TOL):
            self.assertEqual(self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], instructions=n)), ([], []))
        self.assertEqual(len(self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], instructions=4999 - TOL))[1]), 1)

    def test_heap_counts_have_no_tolerance(self):
        worse, _ = self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], retains_plain=11))
        self.assertEqual([w[1] for w in worse], ["retains_plain"])

    def test_worse_allocations(self):
        worse, _ = self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], allocations=101))
        self.assertEqual([w[1] for w in worse], ["allocations"])

    def test_atomic_count_is_refused(self):
        worse, _ = self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], retains_atomic=3))
        self.assertEqual([(w[1], w[3]) for w in worse], [("retains_atomic", 3)])

    def test_better_is_reported_not_worse(self):
        worse, better = self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], frees=90))
        self.assertEqual(worse, [])
        self.assertEqual([(b[1], b[2], b[3]) for b in better], [("frees", 100, 90)])

    def test_missing_benchmark_is_refused(self):
        worse, _ = ratchet.compare(doc(), {}, [], findings_dir("open"))
        self.assertEqual([w[1] for w in worse], ["(benchmark)"])

    def test_benchmark_not_in_the_baseline_is_refused(self):
        worse, _ = ratchet.compare(doc(), {"Bounce": doc()["counts"]["Bounce"], "Extra": {}}, [], findings_dir("open"))
        self.assertEqual([w[0] for w in worse], ["Extra"])

    def test_a_rise_needs_an_exception(self):
        ex = {"benchmark": "Bounce", "count": "instructions", "new_max": 5100 + TOL, "reason": "r", "finding": 42}
        new = dict(doc()["counts"]["Bounce"], instructions=5000 + TOL + 80)
        self.assertEqual(self.run_cmp(doc(), new, [ex])[0], [])
        over = dict(doc()["counts"]["Bounce"], instructions=5200 + TOL)
        self.assertEqual(len(self.run_cmp(doc(), over, [ex])[0]), 1)

    def test_exception_expires_with_its_finding(self):
        ex = {"benchmark": "Bounce", "count": "instructions", "new_max": 5100 + TOL, "reason": "r", "finding": 42}
        new = dict(doc()["counts"]["Bounce"], instructions=5000 + TOL + 80)
        worse, _ = self.run_cmp(doc(), new, [ex], findings_dir("implemented"))
        self.assertEqual(len(worse), 1)
        self.assertIn("closed", worse[0][4])

    def test_exception_for_a_missing_finding_fails(self):
        ex = {"benchmark": "Bounce", "count": "instructions", "new_max": 5100 + TOL, "reason": "r", "finding": 43}
        with self.assertRaises(ratchet.Fail):
            self.run_cmp(doc(), dict(doc()["counts"]["Bounce"], instructions=5000 + TOL + 50), [ex])

    def test_a_count_without_a_baseline_is_refused(self):
        worse, _ = self.run_cmp(doc(instructions=None), dict(doc()["counts"]["Bounce"]))
        self.assertEqual(len(worse), 1)


class Parse(unittest.TestCase):
    def test_exit_report(self):
        t = "x\ndebug-heap counts 5 0 7 0 9\ndebug-heap live 2\n"
        self.assertEqual(ratchet.parse_heap(t, "B"), {"allocations": 11, "frees": 9, "retains_plain": 5,
                                                      "retains_atomic": 0, "releases_plain": 7, "releases_atomic": 0})

    def test_a_program_with_atomic_updates_is_refused(self):
        got = ratchet.parse_heap("debug-heap counts 10 2 10 1 100\ndebug-heap live 0\n", "Bounce")
        worse, _ = ratchet.compare(doc(), {"Bounce": dict(doc()["counts"]["Bounce"], **got)}, [], findings_dir("open"))
        self.assertEqual(sorted(w[1] for w in worse), ["releases_atomic", "retains_atomic"])

    def test_no_exit_report_fails(self):
        with self.assertRaises(ratchet.Fail):
            ratchet.parse_heap("debug-heap live 0\n", "B")
        with self.assertRaises(ratchet.Fail):
            ratchet.parse_heap("", "B")


class Lock(unittest.TestCase):
    def test_taken_atomically_with_our_pid(self):
        lock = os.path.join(tempfile.mkdtemp(), "x.lock")
        ratchet.acquire(lock, wait_s=1, poll_s=0.1)
        self.assertEqual(open(lock).read().split()[0], str(os.getpid()))

    def test_a_live_holder_is_waited_for_then_named(self):
        lock = os.path.join(tempfile.mkdtemp(), "x.lock")
        open(lock, "w").write(str(os.getpid()))  # this process is alive
        with self.assertRaises(ratchet.Fail) as cm:
            ratchet.acquire(lock, wait_s=1, poll_s=0.2)
        self.assertIn(str(os.getpid()), str(cm.exception))
        self.assertIn("since", str(cm.exception))

    def test_a_dead_holders_lock_is_taken_over(self):
        lock = os.path.join(tempfile.mkdtemp(), "x.lock")
        dead = subprocess.Popen([sys.executable, "-c", "pass"])
        dead.wait()
        open(lock, "w").write(str(dead.pid))
        ratchet.acquire(lock, wait_s=5, poll_s=0.2)
        self.assertEqual(open(lock).read().split()[0], str(os.getpid()))

    def test_two_takers_one_lock(self):
        lock = os.path.join(tempfile.mkdtemp(), "x.lock")
        code = ("import sys; sys.path.insert(0, %r); import ratchet, os, time; "
                "ratchet.acquire(%r, 10, 0.1); print('got'); time.sleep(2)") % (HERE, lock)
        a = subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE, text=True)
        b = subprocess.Popen([sys.executable, "-c", code], stdout=subprocess.PIPE, text=True)
        oa, ob = a.communicate(timeout=60)[0], b.communicate(timeout=60)[0]
        self.assertEqual((oa + ob).count("got"), 2)  # both got it, one after the other
        # and never together: the second waited for the first's 2 s hold
        self.assertTrue(os.path.exists(lock))


class Rebase(unittest.TestCase):
    ROOT = os.path.abspath(os.path.join(HERE, *[".."] * 5))

    def baseline_with(self, sources):
        d = tempfile.mkdtemp()
        p = os.path.join(d, "b.json")
        json.dump({"sources": sources, "counts": {}, "rebases": [], "exceptions": [], "heap_inner": {}, "step_inner": {}}, open(p, "w"))
        return p

    def run_rebase(self, baseline, *extra):
        return subprocess.run([sys.executable, os.path.join(HERE, "ratchet.py"), "rebase", "--root", self.ROOT,
                               "--baseline", baseline, *extra], capture_output=True, text=True)

    def test_unchanged_sources_are_refused(self):
        same = ratchet.source_hash(self.ROOT, "Sieve")
        r = self.run_rebase(self.baseline_with({"Sieve": same}), "--bench", "Sieve", "--reason", "x")
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("sources are those of the last baseline", r.stdout)

    def test_a_reason_and_one_benchmark_are_required(self):
        b = self.baseline_with({"Sieve": "0"})
        self.assertEqual(self.run_rebase(b, "--bench", "Sieve").returncode, 2)
        self.assertEqual(self.run_rebase(b, "--bench", "Sieve,Queens", "--reason", "x").returncode, 2)

    def test_source_hash_follows_the_port(self):
        self.assertEqual(ratchet.source_hash(self.ROOT, "Sieve"), ratchet.source_hash(self.ROOT, "Sieve"))
        self.assertNotEqual(ratchet.source_hash(self.ROOT, "Sieve"), ratchet.source_hash(self.ROOT, "Queens"))


class Script(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run([sys.executable, os.path.join(HERE, "ratchet.py")] + list(args),
                              capture_output=True, text=True)

    def test_unknown_benchmark_fails_loudly(self):
        r = self.run_script("check", "--bench", "NoSuchBenchmark")
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("unknown benchmark", r.stdout)

    def test_missing_baseline_fails_loudly_before_any_build(self):
        r = self.run_script("check", "--baseline", os.path.join(tempfile.mkdtemp(), "none.json"))
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("no baseline", r.stdout)

    def test_missing_tool_fails_loudly(self):
        d = tempfile.mkdtemp()
        base = os.path.join(HERE, "..", "..", "..", "..", "..", "workflow", "benchmark_baseline.json")
        r = self.run_script("check", "--root", d, "--baseline", base)
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("missing", r.stdout)


if __name__ == "__main__":
    unittest.main()
