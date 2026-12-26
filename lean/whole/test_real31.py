"""Check that operator counterexamples cannot be transferred to real arithmetic."""

import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from whole import basis
from unified import real31


LEAN = os.environ.get("LEAN_BIN") or shutil.which("lean")


@unittest.skipUnless(LEAN, "requires Lean")
class NumericScopeTest(unittest.TestCase):
    def test_multiplication_mask_and_identity(self):
        # Multiplying by the incidence bit works over the reals. It fails for
        # a dictionary whose multiplication always returns zero. After replacing
        # the candidate with the reference itself, that refutation must fail.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for name in (
                "lean_equivalence/ModelJudge.lean",
                "evaluation/Pilot.lean",
                "evaluation/ModelAST.lean",
                "evaluation/P0198/Contract.lean",
                "evaluation/P0198/Reference.lean",
                "whole/PlanGraph.lean",
                "whole/GraphTransfer.lean",
            ):
                basis.compile_module(LEAN, work, basis.LEAN / name)
            base = """import Reference
import ModelAST
open Contract Pilot
def Candidate.model (p : Parameter) : Form p := """
            mask = """{ Reference.model p with
  cover := fun d x => ∀ i, sum p.club
    (fun g => (if d.member i g then (1:p.num.R) else 0) * x.take g) = 1 }
"""

            def build(body):
                (work / "Candidate.lean").write_text(base + body, encoding="utf8")
                basis.rows.run_lean(LEAN, work, ["-o", "Candidate.olean", "Candidate.lean"])

            build(mask)
            probe = real31.dictionary("P0198", False)
            result = basis.rows.run_lean(LEAN, work, ["--stdin"], probe)
            basis.rows.audit(result, ["NonArithmetic31.operatorGap"])
            if os.environ.get("RCO_WHOLE_LEAN_PATH") or os.environ.get("RCO_MATHLIB_ROOT"):
                ml = basis.with_mathlib(LEAN)
                real = real31.numeric("P0198", False)
                log = basis.rows.run_lean(ml, work, ["--stdin"], real)
                basis.rows.audit(log, ["RealGraph31.allInputs"])
                build(mask.replace("then (1:p.num.R)", "then (0:p.num.R)"))
                with self.assertRaises(ValueError):
                    basis.rows.run_lean(ml, work, ["--stdin"], real)
            build("Reference.model p\n")
            with self.assertRaises(ValueError):
                basis.rows.run_lean(LEAN, work, ["--stdin"], probe)


if __name__ == "__main__":
    unittest.main()

