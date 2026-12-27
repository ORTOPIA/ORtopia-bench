"""Closed AST and live-proof controls for history kernels and their trajectory laws."""

import os
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import proof_limits
from unified import rebind30
from whole import basis, general_terms


class HistoryKernel(unittest.TestCase):
    def test_scope_and_arity(self):
        c = general_terms.Compiler({"fields": {}}, {})
        for bad in (["summable"], ["measurableSet", 0, 1], ["measureRestrict", 0],
                    ["aeForall", "x", "Real", ["var", "x"], ["true"]],
                    ["aeForall", "x", "Real", ["volume"], ["var", "missing"]]):
            with self.subTest(bad=bad), self.assertRaises(general_terms.Invalid):
                c.expr(bad, {}, set())

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"), "requires Lean and mathlib")
    def test_closed_probability_operators(self):
        c = general_terms.Compiler({"fields": {}}, {})
        region = ["setOf", ["lambda", "x", "Real", ["lt", 0, ["var", "x"]]]]
        terms = [
            ["measurableSet", region],
            ["summable", ["lambda", "n", "Nat", ["as", "Real", 0]]],
            ["aeForall", "x", "Real", ["measureRestrict", ["volume"], region],
             ["lt", 0, ["var", "x"]]],
        ]
        claims = [c.expr(t, {}, set()) for t in terms]
        src = "".join(f"import {m}\n" for m in sorted(c.imports))
        src += "set_option autoImplicit false\nset_option linter.unusedVariables false\n"
        src += "".join(f"example : Prop := {t}\n" for t in claims)
        with tempfile.TemporaryDirectory() as tmp:
            basis.rows.run_lean(basis.with_mathlib(os.environ["LEAN_BIN"]), Path(tmp), ["--stdin"], src)

    def test_live_graph_and_scope(self):
        code = rebind30.clock_source()
        self.assertIn("import Submission\n", code)
        self.assertIn("PlanGraph.Equivalent (WholeReference.model p) (submitted p)", code)
        self.assertIn("theorem lawGraph", code)
        self.assertNotIn("def submitted ", code)
        self.assertNotIn("sorry", code)

    def test_every_theorem_and_live_binding_required(self):
        names = [*rebind30.routes()["P0059"]["names"], *("Clock40." + n for n in rebind30._CLOCK_NAMES)]
        def log(keep):
            return "".join(f"'{n}' depends on axioms: [propext]\n" for n in keep)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            ref, model = b"reference", b"MeasureTheory.Measure Nat.rec synthetic"
            (work / "WholeReference.lean").write_bytes(ref)
            (work / "Submission.lean").write_bytes(model)
            for missing in names:
                with self.subTest(missing=missing), patch.object(
                    basis.rows, "run_lean", return_value=log([n for n in names if n != missing])
                ):
                    self.assertIsNone(rebind30._clock_check(work, None))
            with patch.object(basis.rows, "run_lean", return_value=log(names).replace("propext", "sorryAx")):
                self.assertIsNone(rebind30._clock_check(work, None))
            with patch.object(basis.rows, "run_lean", return_value=log(names)):
                ok = rebind30._clock_check(work, None)
                fixed = ok["effective_check"]["fixed"]
                self.assertEqual(fixed["compiled_submission_sha256"], sha256(model).hexdigest())
                self.assertEqual(fixed["reference_sha256"], sha256(ref).hexdigest())
            with patch.object(proof_limits, "expired", return_value=True), patch.object(
                basis.rows, "run_lean"
            ) as run:
                self.assertIsNone(rebind30._clock_check(work, None))
                run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
