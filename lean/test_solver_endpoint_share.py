"""Endpoint conventions remain observable under a unique wholesale response."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_endpoint_share, solver_search, solver_witness


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
_HINT = {"observe": "(Prod.fst x)", "raw_type": "((GPlan p) × (ℝ))",
         "feasible": "ProfitSharing.Result.endpointConvention Option.some Option.none "
                     "ProfitSharing.Input.demandSq Real.sqrt"}
_SUB = """
open ProfitSharing
abbrev GParam := WholeReference.Parameter
abbrev GInput := WholeReference.Input
abbrev GPlan := WholeReference.Plan
abbrev GValue := WholeReference.Value
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) ℝ where
  Raw := fun _ => Result × ℝ
  accepts := (WholeReference.model p).accepts
  feasible := fun d x =>
    uniqueResponse d x.2 ∧ (x.1.alpha ≥ alpha d x.2 ∧ x.1.alpha ≤ alpha d d.cost) ∧
    x.1.endpointConvention = (if sigma d = 0 then some 1 else none)
  observe := fun _ x => x.1
  value := fun d x => retailValue d x.1.alpha
  sense := .max
"""


class EndpointShareTests(unittest.TestCase):
    @unittest.skipUnless(LEAN, "requires Lean and mathlib")
    def test_endpoint_tag(self):
        folder = (kernel.basis.LEAN.parent / "optimization_problem_sets/01b_warehousing_supply_chain_planning"
                  / "Distributionally-Robust-Supply-Chain-Profit-Sharing_OR(UTD-24)_2018")
        ref = (folder / "lean/WholeReference.lean").read_text(encoding="utf-8")
        self.assertTrue(solver_endpoint_share.applicable(ref, _HINT))
        self.assertFalse(solver_endpoint_share.applicable(ref, dict(_HINT, observe="x")))
        self.assertFalse(solver_endpoint_share.applicable(ref, dict(_HINT, feasible="Real.sqrt")))
        header = "import WholeReference\nimport GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        header += "set_option linter.unreachableTactic false\nset_option linter.unnecessarySeqFocus false\n"
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            compiler = kernel.basis.native_runner("P0456", LEAN, folder, core)
            for tag, want in (("none", ("different", (1, 1, 0), None)),
                              ("some 0", ("unknown", (1, 1, None), None))):
                with self.subTest(tag=tag), proof_limits.proof_window():
                    sub = _SUB.replace("else none", "else " + tag)
                    imports = (*solver_witness.IMPORTS, *solver_endpoint_share.TRIAL_IMPORTS)
                    src = solver_search._header(header + sub, imports)
                    src += solver_endpoint_share.trial(ref, _HINT) + "end\n"
                    self.assertEqual(kernel._proof_result(compiler, core, src, 1), want)


if __name__ == "__main__":
    unittest.main()
