"""A different source or a different scope must not inherit a certificate."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from whole import strict_extension as ext
from whole import strict_obstruction as obstruction


class StrictExtensionTests(unittest.TestCase):
    def test_templates_and_targets(self):
        base = Path(ext.__file__).with_name("strict_extensions")
        pins = json.loads((base / "index.json").read_bytes())
        self.assertTrue(pins)
        for pid, record in pins.items():
            data = (base / (pid + ".lean")).read_bytes().replace(b"\r\n", b"\n")
            self.assertEqual(record["proof_sha256"], ext.digest(data))
            target = ext.goal(record["kind"], record["extra_count"])
            self.assertIn(target, data.decode())
            if record["scope"] == "observation-type":
                self.assertIn("Function.LeftInverse", target)
                self.assertNotIn("samePairs", target)
            else:
                self.assertIn("(WholeReference.model p).accepts d", target)
            self.assertNotIn("sorryAx", data.decode())
            self.assertNotIn("checkedStrictExtension", data.decode())
            self.assertIn("extensionWitness", data.decode())

    def test_no_promotion_of_partial_witness(self):
        for scope in ("observation-type", "component", "other"):
            with self.assertRaises(ValueError):
                obstruction.gate({"strict_extension": {"scope": scope}}, "")
        r = dict(strict_extension=dict(scope="typed-extension", obstruction="pair"),
                 extra_count=1, sense="min", compare_public=False, public_pair_obligation=False)
        with self.assertRaises(ValueError):
            obstruction.gate(r, "")

    def test_dependent_extension(self):
        r = dict(strict_extension=dict(scope="typed-extension", obstruction="pair"),
                 extra_count=2, sense="max", compare_public=True, public_pair_obligation=True)
        src = ("def externalInputs (p : GParam) (d : GInput p) "
               "(freeArg0 : (Nat)) (freeArg1 : (Fin freeArg0)) : Prop :=")
        generated = obstruction.gate(r, src)
        self.assertIn("f1 : (Fin f0)", generated)
        self.assertIn("¬ ∀ p : GParam, Strict (actual p)", generated)
        self.assertNotIn("sorry", generated)
        with self.assertRaises(ValueError):
            obstruction.gate({**r, "extra_count": 3}, src)

    def test_bad_arity(self):
        for n in (True, -1, 0, "1", 513):
            with self.assertRaises(ValueError):
                ext.goal("pair", n)
        with self.assertRaises(ValueError):
            ext.goal("score", 2)

    def test_wrong_module_not_used(self):
        with TemporaryDirectory() as temp, patch.object(ext.basis.rows,"run_lean") as run:
            w = Path(temp)
            idx = json.loads((Path(ext.__file__).with_name("strict_extensions") / "index.json").read_bytes())
            p = next(pid for pid,t in idx.items() if t["kind"]=="pair")
            audit = dict(idx[p],problem=p,public_pair_obligation=True)
            (w/"Parameterized.lean").write_text("unrelated")
            self.assertIsNone(ext.certify(w,w,"lean",audit))
            for key,val in (("submission_sha256",""), ("reference_modules",{}),
                            ("problem","../"+p), ("public_pair_obligation",False)):
                self.assertIsNone(ext.certify(w,w,"lean",{**audit,key:val}))
            run.assert_not_called()

    def test_targets_use_different_obligations(self):
        pair = ext.goal("pair", 3)
        self.assertIn("externalInputs p d aux0 aux1 aux2 ∧ ¬ samePairs p d aux0 aux1 aux2", pair)
        self.assertIn("feasible d x", ext.goal("domain", 2))
        self.assertIn("¬ ∃ y v, submittedPairs", ext.goal("empty", 2))
        self.assertIn("PlanGraph.Reachable", ext.goal("no-value-binding", 1))
        self.assertIn("PlanGraph.Reachable", ext.goal("extra-value", 1))
