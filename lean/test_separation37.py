"""Only a fresh, audited Lean separation can upgrade a restricted result."""
from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
from unittest import TestCase
from unittest.mock import patch

from test_mathematical36 import example, outcome
from unified import separation37 as sep
from whole import basis


def audited(names):
    return "".join(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for n in names)


class SeparationTests(TestCase):
    def test_current_pair_and_exact_statement_required(self):
        for pid in sorted(sep.supported()):
            with self.subTest(pid=pid):
                r = example(pid)
                check = r["semantic_check"]
                self.assertEqual(outcome(r)["verdict"], "fail")
                src, names = sep.gate(pid)
                self.assertIn("separates (WholeReference.model p) (_root_.submitted p)", src)
                self.assertIn("Separation37.identitySafe", names)
                with patch.object(basis.rows, "run_lean", return_value=audited(names)) as run:
                    check["separation_proof"] = sep.prove(pid, "lean", "current", check)
                    run.assert_called_once_with("lean", "current", ["-Dlinter.unusedVariables=false", "--stdin"], src)
                result = outcome(r)
                self.assertEqual(result["reason"], "same-input-counterexample")
                self.assertEqual(result["verdict"], "fail")
                self.assertEqual(result["mathematical_check"]["restricted_equivalence"]["theorem"], "Domain36.graph")
                self.assertNotIn("refutes_public_graph_only", result)
                self.assertEqual(outcome(r, b"else")["verdict"], "error")
                for key in list(check["separation_proof"]):
                    alt = deepcopy(r)
                    del alt["semantic_check"]["separation_proof"][key]
                    self.assertEqual(outcome(alt)["diagnostic"]["reason"], "restricted-proof-only", key)
                for key in ("reference_sha256", "compiled_submission_sha256"):
                    alt = deepcopy(r)
                    alt["semantic_check"][key] = alt["lean_binding"][key] = "b" * 64
                    self.assertEqual(outcome(alt)["diagnostic"]["reason"], "restricted-proof-only")
                self.assertEqual(outcome(dict(r, whole="equivalent", strict_result="correct"))["verdict"], "pass")

    def test_failed_or_incomplete_proof_does_not_decide(self):
        pid = "P0123"
        r = example(pid)
        check = r["semantic_check"]
        names = sep.gate(pid)[1]
        good = audited(names)
        for log in ("", audited(names[:-1]), good + audited(names[:1]),
                    good + "sorryAx", good.replace("Classical.choice", "untrusted")):
            with patch.object(basis.rows, "run_lean", return_value=log):
                self.assertIsNone(sep.prove(pid, None, None, check))
        for err in (ValueError(), subprocess.TimeoutExpired("lean", 1)):
            with patch.object(basis.rows, "run_lean", side_effect=err):
                self.assertIsNone(sep.prove(pid, None, None, check))
        with patch.dict(sep._PINS, {"Conclusion": "0"*64}):
            with patch.object(basis.rows, "run_lean") as run:
                self.assertIsNone(sep.prove(pid, None, None, check))
                run.assert_not_called()
        self.assertEqual(outcome(r)["diagnostic"]["reason"], "restricted-proof-only")

    def test_signed_transfer_requires_fresh_full_proof(self):
        src = sep.signed_source()
        self.assertIn("PlanGraph.Equivalent (WholeReference.model p) (_root_.submitted p)", src)
        self.assertNotIn("theorem effective", src)
        names = ["Rescue.forward", "Rescue.reverse", "signedContinuation37"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("Submission.lean", "WholeReference.lean"):
                (root / name).write_bytes(name.encode())
            args = ("P0009", root, basis.rows.LeanWithImports("lean", ()))
            fixed = ("WholeReference", {"fixed": "WholeReference.model p"})
            with patch.object(basis.rows, "run_lean", return_value=audited(names[:-1])):
                self.assertIsNone(sep.check_ready(*args, fixed))
            with patch.object(basis.rows, "run_lean", return_value=audited(names)) as run:
                self.assertIsNone(sep.check_ready(*args, ("WholeReference", {"fixed": "another p"})))
                run.assert_not_called()
                result = sep.check_ready(*args, fixed)
                self.assertEqual(result["whole"], "equivalent")
                self.assertEqual(result["effective_check"]["fixed"]["theorems"], names)
                run.assert_called_once_with(args[2], root, ["--stdin"], src)
