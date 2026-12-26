"""A numeric certificate requires the two independent live elaborations."""
from copy import deepcopy
from hashlib import sha256
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

import evaluate
from unified import r10, real31, real36
from whole import basis, formula19


class NumericTests(unittest.TestCase):
    def test_mathematical_domains_do_not_assume_business_hypotheses(self):
        for pid in real36.supported():
            code = real36.source(pid)
            self.assertIn("parameter ℝ", code)
            self.assertIn("Complete (asModel p (Reference.model p)) (asModel p (Candidate.model p))", code)
            self.assertIn("PlanGraph.Obligations gold candidate", code)
            self.assertIn("optimal gold d x v ↔ optimal candidate d x v", code)
            self.assertNotIn("DIMS", code)
            for target in real36.TARGETS:
                self.assertEqual(code.count("#print axioms " + target), 1)

    @staticmethod
    def elaborate(audits):
        pid = "P0198"
        raw = b"fresh"
        proof = "current formula proof"
        evidence = dict(problem=pid, stage="lean", interface="default", criterion="lean-plan-1",
                        normalized_sha256="1" * 64, submission_sha256=sha256(raw).hexdigest(),
                        reference_digests=basis.pilot.grade.reference_pins(pid),
                        arithmetic_certificate={"hypotheses": formula19.law_names(pid)},
                        judge_sha256=r10._digest(proof), judge_log_sha256="a" * 64,
                        real_graph=dict(status="equivalent", criterion="PlanGraph.Equivalent",
                                        reference="RealGraph31.reference", submitted="RealGraph31.candidate",
                                        source_sha256=r10._digest(real31.numeric(pid, False)),
                                        theorems=["RealGraph31.allInputs"], log_sha256="b" * 64))
        ready = ('"arithmetic-certified"\n' + "'whole' depends on axioms: [propext]\n" +
                 "'onUsualArithmetic' depends on axioms: [propext]\n")
        with tempfile.TemporaryDirectory() as folder, patch.object(
                basis.rows, "run_lean", side_effect=(ready, audits)), patch.object(
                basis, "with_mathlib", return_value=None):
            work = Path(folder)
            (work / "Candidate.lean").write_bytes(raw)
            r10.specialize(pid, None, work, proof, evidence)
        return evidence

    def test_missing_or_untrusted_optimization_proof(self):
        audits = ["'" + k + "' depends on axioms: [propext]\n"
                  for k in ("sum_standard", "ordered", "effective", *real36.TARGETS)]
        log = "".join(audits)
        for altered in (log.replace(audits[-1], ""), log + audits[-1],
                        log.replace("propext", "sorryAx")):
            result = self.elaborate(altered)
            self.assertFalse(real36.certified(result))
        valid = self.elaborate(log)
        self.assertTrue(real36.certified(valid))
        for key in ("submission_sha256", "normalized_sha256", "judge_sha256"):
            self.assertFalse(real36.certified(dict(valid, **{key: "4" * 64})))
        for group, key in (("real_graph", "source_sha256"), ("real_graph", "theorems"),
                           ("real_specialization", "theorems"), ("real_specialization", "source_sha256"),
                           ("reference_digests", "Reference.lean"), ("real_specialization", "gate_sha256")):
            trial = deepcopy(valid)
            del trial[group][key]
            self.assertFalse(real36.certified(trial), (group, key))


if __name__ == "__main__":
    unittest.main()
