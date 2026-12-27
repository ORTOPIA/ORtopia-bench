"""Controls for the physical policy and stochastic recovery interfaces."""
from hashlib import sha256
from pathlib import Path
import os
import unittest

import evaluate
from unified import queue40, transfer39, r20semantic39


class Trajectories(unittest.TestCase):
    def setUp(self):
        self.doc = dict(version=queue40.VERSION, **{k: next(iter(v)) for k, v in queue40.TERMS.items()})

    def check_policy(self, doc, *, proof=False, pid="P0468"):
        result = evaluate.evaluate_bytes(pid, evaluate.json_bytes(doc), os.getenv("LEAN_BIN"),
                                         validate_only=not proof, interface="revised")
        return result["automatic_check"]["verdict"]

    def test_schema_and_fields(self):
        self.assertEqual(evaluate.schema_for("P0468", "revised")["alternative_coordinates"], queue40.schema())
        self.assertEqual(self.check_policy(self.doc), "not-run")
        self.assertEqual(self.check_policy(self.doc, pid="P0445"), "invalid")
        for name in queue40.TERMS:
            partial = self.doc.copy()
            partial.pop(name)
            with self.subTest(name=name):
                self.assertEqual(self.check_policy(partial), "invalid")
                self.assertEqual(self.check_policy(dict(self.doc, **{name: ["max"]})), "invalid")
                self.assertEqual(self.check_policy(dict(self.doc, **{name: "by trivial"})), "invalid")
        self.assertEqual(self.check_policy(dict(self.doc, audit=True)), "invalid")
        self.assertEqual(self.check_policy(dict(self.doc, selection="greatest-all-action-index")), "invalid")
        stages = dict(dispatch="arrivals-and-reassigned-waiters", selection="greatest-all-action-index")
        self.assertEqual(self.check_policy(dict(self.doc, **stages)), "not-run")
        self.assertEqual(self.check_policy(dict(self.doc, **dict(stages, dispatch="unknown"))), "invalid")

    def test_only_current_model_enters_proof(self):
        ref = queue40.reference()
        self.assertIn("def paper ", ref)
        self.assertNotIn("def original ", ref)
        self.assertNotIn("def submitted40 ", ref)
        gate = Path(queue40.__file__).with_suffix(".lean").read_text(encoding="utf8")
        self.assertEqual(sha256(gate.encode()).hexdigest(), queue40.GATE)
        self.assertIn("PlanGraph.Equivalent (paper I J Ω family) (submitted40 I J Ω family)", gate)
        self.assertIn("implementation40 obs π", gate)
        self.assertNotIn("sorry", gate)

    def test_math_supplements_are_audited(self):
        for scope, (pid, _, _, _, names, detail) in transfer39._PHYSICAL.items():
            source, kind, targets, text = transfer39._gate(scope, "import Submission", physical=True)
            self.assertTrue(transfer39.applicable(pid, scope))
            self.assertEqual((kind, text), ("recovery", detail))
            self.assertNotIn("sorry", source)
            for name in names:
                self.assertIn(name, targets)
                self.assertIn("#print axioms " + name, source)
            self.assertEqual(transfer39._gate(scope, "import Submission")[1], "observable")
        kind, module, digest, names, _ = r20semantic39._PHYSICAL["P0522"]
        self.assertEqual(kind, "recovery")
        src = Path(r20semantic39.__file__).with_name("r20_probes").joinpath(module).read_bytes()
        self.assertEqual(digest, sha256(src).hexdigest())
        self.assertIn("Pricing40.thresholds", names)
        for name in names:
            self.assertIn(("#print axioms " + name).encode(), src)

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"), "requires Lean and mathlib")
    def test_policy_variants(self):
        self.assertEqual(self.check_policy(self.doc, proof=True), "pass")
        stages = dict(self.doc, dispatch="arrivals-and-reassigned-waiters", selection="greatest-all-action-index")
        self.assertEqual(self.check_policy(stages, proof=True), "pass")
        self.assertEqual(self.check_policy(dict(stages, selection="least-all-action-index"), proof=True),
                         "undetermined")
        other = dict(self.doc, stability="finite-limit-by-customer", workload="capacity-by-customer",
                     objective="expected-rate-by-customer", implementation="single-history-map")
        self.assertEqual(self.check_policy(other, proof=True), "pass")
        for k, value in (("objective", "cumulative"), ("implementation", "unrestricted"),
                         ("service", "unrestricted"), ("workload", "none"),
                         ("stability", "none"), ("information", "unrestricted"), ("sense", "min")):
            with self.subTest(key=k):
                bad = dict(self.doc, **{k: value})
                self.assertEqual(self.check_policy(bad, proof=True), "undetermined")


if __name__ == "__main__":
    unittest.main()
