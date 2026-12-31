"""Exercise the original public signatures against synthetic candidates."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import proof_limits
from whole import general_kernel as kernel, solver_operations


LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")
BASE = Path(__file__).resolve().parent / "evaluation"
# The three short synthetic feasibility predicates expose each changed
# equation separately. The reference keeps every row of the public contract.
CASES = (
    ("P0060", "matrix-product", """fun d x =>
      sum p.n (fun i => x.allocated i * d.rate i) = d.total ∧ True"""),
    ("P0427", "matrix-product", """fun d x => True ∧ True ∧ True ∧ True ∧
      (∀ g r, sum p.sample (fun i => if d.member g i = true then 1 else 0) * x.chance g r =
        sum p.sample (fun i => if d.member g i = true then x.weight g i r else 0)) ∧ True"""),
    ("P0099", "saturated-product", """fun d x => ∀ n, d.positive n = false →
      sum p.k (x.hits n) ≤ sum p.k (fun _ => x.label n)"""),
)


def fixture(pid):
    # Rename fields to test that a literal decision name is never required.
    def load(kind):
        text = (BASE / pid / (kind + ".lean")).read_text(encoding="utf-8")
        return text.replace("weight", "coef").replace("hits", "counts")
    return load("Contract"), load("Reference")


class OperationTests(unittest.TestCase):
    def test_shape(self):
        for pid, family, _ in CASES:
            contract, reference = fixture(pid)
            self.assertEqual(solver_operations.propose(contract, reference)[0], family)
            self.assertIsNone(solver_operations.propose(contract, reference.replace("*", "+")))
            self.assertIsNone(solver_operations.propose(contract.replace("Pilot.Numbers", "Nat"), reference))

    @unittest.skipUnless(LEAN, "requires Lean")
    def test_universal_interface(self):
        header = "import GraphTransfer\nimport PlanGraph\nimport Pilot\n" + kernel.OPTIONS
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for pid, _, row in CASES:
                contract, reference = fixture(pid)
                _, body = solver_operations.propose(contract, reference)
                definitions = (contract.removeprefix("import Pilot\n")
                               + "\n" + reference.removeprefix("import Contract\n") + """
abbrev GParam := Contract.Parameter
abbrev GInput := Contract.Data
abbrev GPlan := Contract.Plan
abbrev GValue (p : GParam) := p.num.R
def submitted (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
""")
                same = "Contract.asModel p (Reference.model p)"
                feasible = " ".join(row.replace("hits", "counts").replace("weight", "coef").split())
                test = "{ " + same + " with feasible := (" + feasible + ") }"
                for expr, expected in ((test, "different"), (same, "unknown")):
                    with self.subTest(pid=pid, expected=expected), proof_limits.proof_window():
                        src = header + definitions + "  " + expr + "\n" + body
                        actual, _, issue = kernel._proof_result(LEAN, core, src)
                        self.assertIsNone(issue)
                        self.assertEqual(actual, expected)


if __name__ == "__main__":
    unittest.main()
