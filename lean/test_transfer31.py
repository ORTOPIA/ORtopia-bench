"""Regression tests for live decision proofs and their failure paths.

Synthetic logs exercise the real audit and result handling. A tiny optional
Lean example below also changes the submitted decision set after compiling a
valid library lemma. It uses no contestant archive.
"""
from contextlib import contextmanager
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from unified import clock59, gap31, pointwise31, replacement31, scoped31, templates
from whole import basis

FIXED = ("WholeReference", {"fixed": "WholeReference.model p"})
BOTH = ("AllocationVariants", {"divisible": "divisible", "wholeUnits": "wholeUnits"})
COMPILER = basis.rows.LeanWithImports(os.environ.get("LEAN_BIN", "lean"), ())


def audits(*names):
    return "".join(f"'{n}' depends on axioms: [propext]\n" for n in names)


@contextmanager
def library(pid, module, kind="Submission"):
    oid = sha256(module).hexdigest()
    route = dict(source=kind, modules={"Proof": oid}, origins=["test"])
    with patch.object(templates, "index", return_value={pid: [route]}), patch.object(
        templates, "source", return_value=module
    ):
        yield


class TransferTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        for name in ("Submission", "WholeReference", "AllocationVariants"):
            (self.work / (name + ".lean")).write_bytes(name.encode())

    def test_inapplicable_interfaces_and_expiry_never_start_lean(self):
        for driver, pid in ((gap31, "P0114"), (scoped31, "P0013"),
                            (clock59, "P0059"), (replacement31, "P0502")):
            with self.subTest(driver=driver.__name__), patch.object(basis.rows, "run_lean") as run:
                for interface in (BOTH, ("WholeReference", {"other": "x"})):
                    self.assertIsNone(driver.check_ready(pid, self.work, COMPILER, interface))
                with patch.object(proof_limits, "expired", return_value=True):
                    self.assertIsNone(driver.check_ready(pid, self.work, COMPILER, FIXED))
                run.assert_not_called()
        with patch.object(templates, "index") as index:
            for interface in (FIXED, ("AllocationVariants", {"wholeUnits": "x"})):
                self.assertIsNone(gap31.check_ready("P0462", self.work, COMPILER, interface))
            index.assert_not_called()

    def test_export_and_source_are_only_search_hints(self):
        for symbol, kind in (("R14separation", "Predicates"), ("unknown", "Submission")):
            with library("P0114", f"#print axioms {symbol}".encode(), kind), patch.object(
                basis.rows, "run_lean"
            ) as run:
                self.assertIsNone(gap31.check_ready("P0114", self.work, COMPILER, FIXED))
                run.assert_not_called()
        self.assertIsNone(gap31.goal_for("P0019", {"R14separation"}))
        self.assertIsNone(gap31.goal_for("P0204", {"fullClaim"}))
        for pid, (name, *_) in pointwise31.SPECS.items():
            self.assertEqual(gap31.goal_for(pid, {name})[0], "counterexample-needs-review")

    def test_cost_goal_requires_a_strict_attained_bound_on_every_opponent(self):
        for pid, (name, ref, *_) in gap31.COST_HINTS.items():
            with self.subTest(pid=pid):
                status, _, code = gap31.gate_for(pid, ["Proof"], {name})
                self.assertEqual(status, "separated-cost")
                a, b = "WholeReference.model p", "submitted p"
                if not ref:
                    a, b = b, a
                self.assertIn("(WholeReference.model p).accepts d", code)
                self.assertIn(f"({a}).sense = .min ∧ ({b}).sense = .min", code)
                self.assertIn("lo < hi", code)
                self.assertIn(f"∃ x, ({a}).feasible d x ∧ ({a}).value d x = lo", code)
                self.assertIn(f"∀ y, ({b}).feasible d y → hi ≤ ({b}).value d y", code)

    def test_failed_library_or_final_proof_has_no_result(self):
        first = audits("R14separation")
        last = audits("ortopiaTransfer")
        for logs in (
            [ValueError("module failure")], ["declaration uses 'sorry'"], ["sorryAx"],
            [audits("other")], [first, ValueError("gate failure")],
            [first, subprocess.TimeoutExpired("lean", 1)], [first, first],
            [first, last + last], [first, last.replace("propext", "unknownAxiom")],
        ):
            with self.subTest(logs=logs), library("P0114", b"#print axioms R14separation"), patch.object(
                basis.rows, "run_lean", side_effect=logs
            ):
                self.assertIsNone(gap31.check_ready("P0114", self.work, COMPILER, FIXED))
        with library("P0114", b"#print axioms R14separation"), patch.object(
            basis.rows, "run_lean", side_effect=[first, last]
        ), patch.object(proof_limits, "expired", side_effect=[False, True]):
            self.assertIsNone(gap31.check_ready("P0114", self.work, COMPILER, FIXED))

    def test_special_gates_need_every_audit(self):
        for pid, symbol, interface, names in (
            ("P0415", "R14", FIXED, ("Road31.exchange", "ortopiaStrict")),
            ("P0445", "R14", FIXED,
             ("FirstSale31.checked", "FirstSale31.revenue", "FirstSale31.mismatch")),
            ("P0463", "Dispatch.law", FIXED, ("Tour31.verified",)),
            ("P0462", "R13exact", BOTH, ("IntegralAllocation.underBoth",)),
        ):
            for missing in names:
                partial = audits(*(n for n in names if n != missing))
                with self.subTest(pid=pid, missing=missing), library(
                    pid, f"#print axioms {symbol}".encode()
                ), patch.object(basis.rows, "run_lean", side_effect=[audits(symbol), partial]) as run:
                    self.assertIsNone(gap31.check_ready(pid, self.work, COMPILER, interface))
                    self.assertEqual(run.call_count, 2)

    def test_scoped_bridge_requires_both_graph_and_decision_evidence(self):
        for pid in scoped31._TRIGGERS:
            with self.subTest(pid=pid):
                text, names = scoped31._bridge(pid)
                self.assertEqual(names[:2], ("Scope31.separated", "Scope31.mismatch"))
                self.assertIn(".accepts ", text)
                self.assertIn("PlanGraph.Equivalent", text)
                for name in names:
                    self.assertIn("#print axioms " + name, text)
        for pid in ("P0013", "P0505"):
            names = scoped31._bridge(pid)[1]
            for missing in names:
                partial = audits(*(n for n in names if n != missing))
                with self.subTest(pid=pid, missing=missing), patch.object(
                    basis.rows, "run_lean", return_value=partial
                ) as run:
                    self.assertIsNone(scoped31.check_ready(pid, self.work, COMPILER, FIXED))
                    self.assertEqual(run.call_args.args[2], ["--stdin"])
        for failure in ("sorryAx", ValueError("replay failed"), subprocess.TimeoutExpired("lean", 2)):
            with patch.object(basis.rows, "run_lean", side_effect=[failure]):
                self.assertIsNone(scoped31.check_ready("P0013", self.work, COMPILER, FIXED))

    def test_replacement_requires_a_strict_bound_and_a_graph_refutation(self):
        for only in ("BusLoad.separates", "BusLoad.refutation"):
            with patch.object(basis.rows, "run_lean", return_value=audits(only)) as run:
                self.assertIsNone(replacement31.check_ready("P0502", self.work, COMPILER, FIXED))
                self.assertGreater(run.call_count, 1)

    def test_dispatch_needs_positive_probability_and_the_actual_recursion(self):
        names = ["Clock59." + n for n in clock59._NAMES]
        for missing in names:
            with self.subTest(missing=missing), patch.object(
                basis.rows, "run_lean", return_value=audits(*(n for n in names if n != missing))
            ):
                self.assertIsNone(clock59.check_ready("P0059", self.work, COMPILER, FIXED))
        with patch.object(basis.rows, "run_lean", return_value=audits(*names)) as run:
            result = clock59.check_ready("P0059", self.work, COMPILER, FIXED)
            code = run.call_args.args[3]
        self.assertIn("(submitted par).value d policy = price := rfl", code)
        self.assertIn("0 < (r.law {ω | obs 1 ω ∈ joint}).toReal", code)
        self.assertIn("(ω 1).2 = pair", code)
        self.assertIn("policy 1 (request h", code)
        self.assertEqual(result["business_status"], "separated-observable")
        evidence = result["effective_check"]["fixed"]
        self.assertEqual(evidence["observable"], "second-arrival-pairing-probability")
        self.assertIn("time zero", evidence["limitation"])
        self.assertIn("No claim is made about a difference in long-run optimal values", evidence["limitation"])
        self.assertEqual(evidence["compiled_submission_sha256"], sha256(b"Submission").hexdigest())
        self.assertEqual(evidence["reference_sha256"], sha256(b"WholeReference").hexdigest())

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"),
                         "requires Lean and compiled mathlib")
    def test_real_lean_rejects_a_correct_old_lemma_on_a_changed_model(self):
        compiler = basis.with_mathlib(os.environ["LEAN_BIN"])

        def compile_module(name, text):
            (self.work / (name + ".lean")).write_text(text, encoding="utf8")
            basis.rows.run_lean(compiler, self.work, ["-o", name + ".olean", name + ".lean"])

        compile_module("PlanGraph", "import Mathlib.Tactic.NormNum\n")
        model = """abbrev GParam := Unit
abbrev GInput (_ : GParam) := Unit
structure Model where
  accepts : Unit → Prop
  feasible : Unit → Unit → Prop
def WholeReference.model (_ : GParam) : Model := ⟨fun _ => True, fun _ _ => True⟩
def old (_ : GParam) : Model := ⟨fun _ => True, fun _ _ => False⟩
"""
        lemma = """import Submission
theorem R14separation : (WholeReference.model ()).accepts () ∧
  ((∃ x, (WholeReference.model ()).feasible () x) ∧ ¬∃ y, (old ()).feasible () y) :=
  ⟨trivial, ⟨(), trivial⟩, fun ⟨_,h⟩ => h⟩
#print axioms R14separation
"""
        with library("P0000", lemma.encode()):
            compile_module("Submission", model + "def submitted := old\n")
            result = gap31.check_ready("P0000", self.work, compiler, FIXED)
            self.assertEqual(result["business_status"], "separated-feasibility")
            compile_module("Submission", model + "def submitted := WholeReference.model\n")
            self.assertIsNone(gap31.check_ready("P0000", self.work, compiler, FIXED))


if __name__ == "__main__":
    unittest.main()
