import unittest
from hashlib import sha256
from unittest.mock import patch

from unified import automatic, business, interface35, model36, reform38, semantic39


class BusinessPairs(unittest.TestCase):
    def check(self, pid, whole="different", **kw):
        row = dict(problem=pid, stage="lean", interface="default", criterion="lean-plan-1",
                   whole=whole, strict_result={"different":"not-passed","equivalent":"correct",
                                              "unknown":"unknown"}[whole],
                   submission_sha256=sha256(b"test").hexdigest())
        row.update(kw)
        return automatic.attach(row, pid, b"test")

    def test_all_source_files_pinned(self):
        self.assertEqual(len(business._index()), 250)
        for pid in business._index():
            self.assertTrue(business.source_matches(pid), pid)

    def test_no_raw_rejection_outside_domain(self):
        for pid in ["P0189","P0072","P0496","P0501"]:
            with self.subTest(pid=pid):
                r = self.check(pid)
                self.assertEqual(r["automatic_check"]["verdict"], "fail")
                self.assertEqual(r["business_check"]["verdict"], "undetermined")

    def test_no_certificate_no_rescue(self):
        for pid in ["P0007","P0448","P0475","P0511","P0527"]:
            r = self.check(pid, business_check={"verdict":"pass"},
                           automatic_check={"verdict":"pass","reason":"full-recovery-proved"})
            self.assertEqual(r["business_check"]["verdict"], "undetermined")

    def test_assessment_does_not_bypass_input_binding(self):
        r = self.check("P0007", "equivalent", submission_sha256="a"*64,
                       business_check={"verdict":"pass"})
        self.assertNotIn("business_check", r)

    def test_coverage(self):
        for extra in ({"unscored_components":["finite"]}, {"mathematical_rows":1}):
            self.assertEqual(self.check("P0177","equivalent",**extra)["business_check"]["verdict"],
                             "undetermined")

    def test_no_unapproved_domain(self):
        with patch.object(model36, "evidence", return_value=dict(certified=True,scope="arbitrary")):
            self.assertEqual(self.check("P0177")["business_check"]["verdict"],"undetermined")

    def test_optima_are_not_all_pairs(self):
        for scope in ("dominated-route-removal","optimal-freight-policies"):
            with patch.object(reform38,"classify",return_value=dict(scope=scope)):
                self.assertEqual(self.check("P0177")["business_check"]["verdict"],"fail")
                self.assertEqual(self.check("P0177","unknown")["business_check"]["verdict"],
                                 "undetermined")

    def test_recovery_uses_checked_route(self):
        with patch.object(interface35,"recovery",return_value=("semantic_check",dict(scope="lossless-decoder"))):
            r = self.check("P0172")
            self.assertEqual(r["business_check"]["kind"],"decoded")
            self.assertEqual(r["automatic_check"]["verdict"],"fail")

    def test_incomplete_semantic_evidence(self):
        s = dict(verdict="pass",reason="semantic-recovery-proved",
                 semantic_evidence=dict(kind="recovery",theorems=["threshold"]))
        with patch.object(semantic39,"classify",return_value=s):
            self.assertEqual(self.check("P0527")["business_check"]["verdict"],"undetermined")

    def test_missing_source_never_passes(self):
        with patch.object(business,"source_matches",return_value=False):
            self.assertEqual(self.check("P0177","equivalent")["business_check"]["verdict"],
                             "undetermined")

    def test_independent_full_proof_allowed_on_reviewed_domain(self):
        with patch.object(interface35, "recovery",
                          return_value=("semantic_check",dict(scope="public-plan-decoder"))):
            result = self.check("P0189")
            self.assertEqual(result[result["primary_check"]]["verdict"], "pass")

    def test_extra_finite_network_objective_not_silently_certified(self):
        r = self.check("P0506", "equivalent")
        self.assertEqual(r["business_check"]["verdict"], "undetermined")

    def test_reoriented_income_is_not_the_original_objective(self):
        proof = {"scope":"reversible-objective-sign",
                 "theorems":["SignedColumns.value","SignedColumns.recover"]}
        with patch.object(interface35, "recovery", return_value=("recovery_proof", proof)):
            self.assertEqual(self.check("P0448")["business_check"]["verdict"], "undetermined")
            proof["theorems"].append("SignedColumns.rawMismatch")
            self.assertEqual(self.check("P0448")["business_check"]["verdict"], "fail")
            self.assertEqual(self.check("P0448", "equivalent")["business_check"]["verdict"], "pass")

    def test_recomputed_profit_does_not_certify_a_zero_objective(self):
        proof = {"scope":"joint-equilibria-and-payoffs","theorem":"Reform38.valid"}
        fixed = {"reformulation_proof":{"theorems":["Reform38.marketGraph","Reform38.valid"]}}
        with patch.object(reform38, "classify", return_value=proof):
            r = self.check("P0475", effective_check={"fixed":fixed})
            self.assertEqual(r["business_check"]["verdict"], "fail")
            self.assertEqual(r["business_check"]["route"], "Reform38.valid")

