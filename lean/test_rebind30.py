"""Independent product-coordinate controls for the three paper transfers."""

import os
from pathlib import Path
import shutil
import tempfile
import unittest
import evaluate
import proof_limits
from unified import rebind30 as rb, fixed_transfer
from whole import basis, general_kernel as kernel

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")

# The private records are encoded as ordinary product coordinates.
PRODUCTS = {
    "P0019": (
        "Plan p × (I p → p.Sample → ℝ → ℕ) × (I p → J p → p.Sample → ℝ → ℕ) × (I p → p.Sample → ℝ → ℕ) × (I p → J p → p.Sample → ℝ → ℕ)",
        "⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩",
    ),
    "P0059": (
        "((n : ℕ) → Current p n → Action p → ℝ) × MeasureTheory.Measure (WholeReference.Path p)",
        "⟨x.1,x.2⟩",
    ),
    "P0165": (
        "Plan p × (Scenario p → State p) × (Scenario p → LocalEdges p) × (Scenario p → OtherEnd p)",
        "⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩",
    ),
}


def controls(pid):
    ty, unpack = PRODUCTS[pid]
    ns = "Via" + pid
    blocks = ["import GraphTransfer\nimport Pilot\n", rb.paper(pid)]
    blocks.append(
        f"""
open WholeReference {ns}
noncomputable section
abbrev Encoded (p : {ns}.GParam) := {ty}
def decodeCurrent (p : {ns}.GParam) (d : {ns}.GInput p) (x : Encoded p) : (raw p).Raw d := {unpack}
def submitted (p : {ns}.GParam) : ModelJudge.Model ({ns}.GInput p) ({ns}.GPlan p) ({ns}.GValue p) where
  Raw := fun _ => Encoded p
  accepts := fun _ => True
  feasible := fun d x => True ∧ (raw p).feasible d (decodeCurrent p d x)
  observe := fun d x => (raw p).observe d (decodeCurrent p d x)
  value := fun d x => (raw p).value d (decodeCurrent p d x)
  sense := (raw p).sense
def impossible (p : {ns}.GParam) := {{submitted p with feasible := fun _ _ => False}}
end
"""
    )
    script = rb.trial(pid)
    blocks.append(script)
    # The exact same proof attempt must fail on the impossible row.
    alt = script.split("def currentGraph", 1)[1].split("#print axioms", 1)[0]
    alt = alt.replace("_root_.submitted", "_root_.impossible")
    blocks.append(
        f"""
namespace {ns}
def badRow{alt}
example : currentGraph.status = Pilot.Status.equivalent := rfl
example : badRow.status = Pilot.Status.unknown := rfl
#print axioms {ns}.badRow
end {ns}
"""
    )
    return "".join(blocks)


class RebindControls(unittest.TestCase):
    def test_tracked_groups(self):
        self.assertEqual(set(rb.routes()), set(PRODUCTS))
        self.assertEqual(sum(len(s["rounds"]) for s in rb.routes().values()), 11)
        for pid, s in rb.routes().items():
            self.assertEqual(s["rounds"], [v["round"] for v in fixed_transfer.routes()[pid]])
            for task in fixed_transfer.routes()[pid]:
                for key in task["targets"]:
                    self.assertIn("Via" + pid + "." + key, s["names"])
            src = rb.source(pid)
            self.assertIn("import Submission", src)
            self.assertIn(
                "PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)", src
            )
            self.assertIn("#print axioms Via" + pid + ".currentGraph", src)
            self.assertNotIn("def submitted ", src)

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean 4.8 and mathlib required")
    def test_product_controls(self):
        import judge

        comp = basis.with_mathlib(LEAN)
        with tempfile.TemporaryDirectory() as cache:
            core = kernel._core(LEAN, Path(cache))
            for pid, spec in rb.routes().items():
                with self.subTest(
                    pid=pid
                ), proof_limits.proof_window(), tempfile.TemporaryDirectory() as tmp:
                    folder = judge.problem_folders()[pid]
                    w = Path(tmp)
                    for src in kernel.CORE:
                        name = src.with_suffix(".olean").name
                        shutil.copyfile(core / name, w / name)
                    kernel._prepare(pid, folder, LEAN, w, basis.binding(pid, folder))
                    out = basis.rows.run_lean(comp, w, ["--stdin"], controls(pid))
                    basis.rows.audit(
                        out,
                        [
                            *spec["names"],
                            "Via" + pid + ".currentGraph",
                            "Via" + pid + ".currentSlice",
                            "Via" + pid + ".badRow",
                        ],
                    )


if __name__ == "__main__":
    unittest.main()
