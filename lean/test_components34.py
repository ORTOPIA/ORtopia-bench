"""Regression controls for the extended interfaces with multiple components."""
from hashlib import sha256
import os
from pathlib import Path
import tempfile
import unittest

import evaluate
from unified import structured20


class ComponentTests(unittest.TestCase):
    def check(self, doc, interface, *, verify=False):
        data = evaluate.json_bytes(doc, compact=True)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "model.json"
            path.write_bytes(data)
            result = evaluate.evaluate_one(doc["problem"], path, os.getenv("LEAN_BIN"),
                                           not verify, interface)
        self.assertEqual(result["interface"], "r20")
        self.assertEqual(result["submission_sha256"], sha256(data).hexdigest())
        return result

    def test_primary_scope(self):
        model = structured20.example("P0478")
        model["models"]["general"]["sense"] = "max"
        for interface in ("r20", "revised"):
            result = self.check(model, interface)
            self.assertEqual(result["stage"], "valid-syntax")
            self.assertEqual(result["scored_components"], ["primary"])
            self.assertEqual(result["unscored_components"], ["general"])
            self.assertEqual(result["edited_fields"], ["general.sense"])
            self.assertEqual(result["scored_edited_fields"], [])
        model["models"]["primary"]["sense"] = "max"
        self.assertEqual(self.check(model, "revised")["scored_edited_fields"], ["primary.sense"])

    def test_mixed_directions_cannot_be_silently_minimized(self):
        for component in ("diffusion", "queue"):
            model = structured20.example("P0507")
            model["models"][component]["sense"] = "max"
            for interface in ("r20", "revised"):
                result = self.check(model, interface)
                self.assertEqual((result["stage"], result["whole"]), ("invalid-submission", "not-graded"))
                self.assertIn("share one optimization direction", result["reason"])

    def test_combined_direction_comes_from_both_components(self):
        model = structured20.example("P0507")
        for row in model["models"].values():
            row["sense"] = "max"
        result = self.check(model, "revised")
        self.assertEqual(result["stage"], "valid-syntax")
        self.assertEqual(result["scored_components"], ["diffusion", "queue"])
        self.assertEqual(result["scored_edited_fields"], ["diffusion.sense", "queue.sense"])
        code = structured20.compile_fields("P0507", model)["structured_source"]
        self.assertIn("with sense := (submittedDiffusion p).sense", code)

    @unittest.skipUnless(os.getenv("LEAN_BIN") and os.getenv("RCO_MATHLIB_ROOT"),
                         "Lean 4.8 and compiled mathlib required")
    def test_live_combined_direction(self):
        model = structured20.example("P0507")
        for row in model["models"].values():
            row["sense"] = "max"
        wrong = self.check(model, "revised", verify=True)
        self.assertEqual((wrong["stage"], wrong["whole"]), ("lean", "different"), wrong)
        code = structured20.compile_fields("P0507", model)["structured_source"].encode()
        self.assertEqual(wrong["compiled_submission_sha256"], sha256(code).hexdigest())


if __name__ == "__main__":
    unittest.main()
