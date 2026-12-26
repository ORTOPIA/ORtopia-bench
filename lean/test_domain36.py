"""Scope, chain and proof checks for domain comparisons."""
from copy import deepcopy
from unittest import TestCase

import evaluate
from unified import domain36, semantic32, templates


def receipt(pid):
    chain = semantic32._chain(pid)
    raw = chain["Repair"]
    chain["Repair"], claim, names = semantic32._gate(pid, raw)
    evidence = dict(scope="domain-restricted", status="equivalent",
                    criterion="PlanGraph.Equivalent", applies_to_submission=True, audited=True,
                    template_sha256=templates.digest(raw), claim=claim, theorems=names,
                    module_sha256={k: templates.digest(v) for k, v in chain.items()})
    return dict(problem=pid, interface="default", semantic_check=evidence)


class DomainChecks(TestCase):
    def test_extension_and_scope(self):
        for pid in domain36.supported():
            with self.subTest(problem=pid):
                r = receipt(pid)
                info = domain36.classify(r)
                self.assertIsNotNone(info)
                self.assertEqual(info["theorem"], "Domain36.graph")
                self.assertTrue(info["condition"])
                if pid in ("P0009", "P0123", "P0360", "P0412"):
                    self.assertFalse(info["certified"])
                data, names = domain36.augment(pid, b"")
                self.assertIn(b"(_root_.submitted p)", data)
                self.assertIn(b"(model p)", data)
                self.assertIn("Domain36.graph", names)
                self.assertNotIn(b"sorry", data)
                self.assertNotIn(b"axiom ", data)

    def test_no_missing_or_unrelated_evidence(self):
        for pid in domain36.supported():
            r = receipt(pid)
            for field, replacement in (
                ("scope", "alternative-reference"), ("claim", "other claim"),
                ("status", "local-lemma"), ("template_sha256", "0" * 64),
                ("applies_to_submission", False), ("audited", False),
            ):
                with self.subTest(problem=pid, field=field):
                    copy = deepcopy(r)
                    copy["semantic_check"][field] = replacement
                    self.assertIsNone(domain36.classify(copy))
            for name in r["semantic_check"]["theorems"]:
                copy = deepcopy(r)
                copy["semantic_check"]["theorems"].remove(name)
                self.assertIsNone(domain36.classify(copy))
            for module in (*r["semantic_check"]["module_sha256"], "Submission"):
                copy = deepcopy(r)
                copy["semantic_check"]["module_sha256"][module] = "0" * 64
                self.assertIsNone(domain36.classify(copy))

    def test_unscoped_results_do_not_enter(self):
        self.assertIsNone(domain36.classify({}))
        self.assertIsNone(domain36.classify(receipt("P0058")))
        self.assertEqual(domain36.augment("P0183", b"unchanged"), (b"unchanged", []))
