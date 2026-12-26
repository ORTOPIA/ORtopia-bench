"""Coverage and separation tests for laws of the original operators."""
from hashlib import sha256
import unittest

import evaluate
from unified import semantic32, standard36


def candidate(pid):
    chain = semantic32._chain(pid)
    original = chain["Repair"]
    src, claim, names = semantic32._gate(pid, original)
    chain["Repair"] = src
    return src.decode(), dict(scope="standard-interpretation", claim=claim,
                              template_sha256=sha256(original).hexdigest(),
                              module_sha256={k: sha256(v).hexdigest() for k, v in chain.items()},
                              theorems=names)


class StandardTests(unittest.TestCase):
    def test_obligations_and_implementation(self):
        problems = {pid for pid, scope in semantic32._SCOPE.items()
                    if scope == "standard-interpretation"}
        self.assertEqual(standard36.supported(), problems)
        for pid in sorted(problems):
            with self.subTest(problem=pid):
                source, proof = candidate(pid)
                self.assertTrue(standard36.verified(pid, proof))
                statement = source.split("theorem standard36 ", 1)[1].split(" := ", 1)[0]
                self.assertIn("PlanGraph.Reachable (_root_.WholeReference.model", statement)
                self.assertIn("PlanGraph.Reachable (_root_.submitted", statement)
                for name in proof["theorems"]:
                    self.assertEqual(source.count("#print axioms " + name + "\n"), 1)
                    altered = [s for s in proof["theorems"] if s != name]
                    self.assertFalse(standard36.verified(pid, dict(proof, theorems=altered)))
                for k in proof["module_sha256"]:
                    altered = {**proof["module_sha256"], k: "0" * 64}
                    self.assertFalse(standard36.verified(pid, dict(proof, module_sha256=altered)))
                self.assertFalse(standard36.verified(pid, dict(proof, claim="other")))
                self.assertFalse(standard36.verified(pid, dict(proof, scope="local-lemma")))

    def test_pathwise_requirements(self):
        brownian, _ = candidate("P0506")
        self.assertIn("∀ i, y.control i w = x.control i w", brownian.split("theorem standard36")[1])
        prices, _ = candidate("P0517")
        same = prices.split("def same36 ")[1].split("theorem operator36")[0]
        for term in ("rule", "quoted", "stock", "sold"):
            self.assertIn("x." + term, same)
        self.assertIn("same36 a x y", prices.split("theorem standard36")[1])

    def test_no_activation_by_old_certificate(self):
        for pid in standard36.supported():
            raw = semantic32._chain(pid)["Repair"]
            code, claim, names = semantic32._base_gate(pid, raw)
            _, proof = candidate(pid)
            self.assertFalse(standard36.verified(pid, dict(proof, theorems=names)))
            legacy = {**proof["module_sha256"], "Repair": sha256(code).hexdigest()}
            self.assertFalse(standard36.verified(pid, dict(proof, module_sha256=legacy)))


if __name__ == "__main__":
    unittest.main()
