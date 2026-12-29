"""Cross-check the main gate with positive and negative secondary evidence."""
from hashlib import sha256
from unittest import TestCase
from unittest.mock import patch
import auto_check
import evaluate
from unified import automatic

class StrictPairs(TestCase):
    body = b'current'
    def record(self, status="different", **updates):
        r = dict(problem="P0177", submission_sha256=sha256(self.body).hexdigest(),
                 stage="lean", interface="default", criterion="lean-plan-1", whole=status,
                 strict_result={"equivalent":"correct", "different":"not-passed",
                                "unknown":"unknown"}[status])
        r.update(updates)
        return r

    def test_successful_secondary_proofs_never_overrule(self):
        for name, detail in [
            ("full-recovery-proved", dict(recovery_scope="public-plan-decoder")),
            ("valid-reformulation-proved", dict(reformulation={"scope":"dominated-route-removal"})),
            ("semantic-recovery-proved", dict(semantic_evidence={"kind":"recovery"})),
            ("reference-mathematics-proved", dict(mathematical_check={"certified":True})),
        ]:
            diag=dict(reason=name,verdict="pass",**detail)
            with self.subTest(name=name), patch.object(automatic,"_diagnose",
                    return_value={"automatic_check":diag}):
                for status, verdict in (("different","fail"),("unknown","undetermined")):
                    r=automatic.attach(self.record(status),"P0177",self.body)
                    self.assertEqual(r["automatic_check"]["verdict"],verdict)
                    self.assertFalse(r["supplemental_evidence"]["scoring"])
                    self.assertNotIn("verdict",r["supplemental_evidence"])
                    self.assertEqual(r["supplemental_evidence"]["reason"],name)
                    self.assertNotEqual(r["business_status"],"equivalent")

    def test_coverage_and_binding(self):
        entries=[]
        for args, verdict in [
            (dict(), "pass"),
            (dict(unscored_components=["general"]), "undetermined"),
            (dict(mathematical_rows={"additional":1}), "undetermined"),
            (dict(variants={"a":"equivalent","b":"different"}),"undetermined"),
            (dict(stage="referee-timeout"),"undetermined"),
            (dict(submission_sha256="0"*64),"error"),
            (dict(strict_result="unknown"),"error"),
        ]:
            result=automatic.attach(self.record("equivalent",**args),"P0177",self.body)
            self.assertEqual(result["automatic_check"]["verdict"],verdict)
            self.assertEqual(result["automatic_check"]["edition"],automatic.EDITION)
            if "business_check" in result:
                self.assertEqual(result["business_check"]["edition"],auto_check.EDITION)
            entries.append(result)
        self.assertEqual(evaluate.batch_report(entries,[])["automatic_counts"],
                         {"pass":1,"undetermined":4,"error":2})

    def test_frozen_counterexample_preserved_on_both_interfaces(self):
        for interface, criterion in (("r20","r20-plan-graph"),("default","lean-plan-1")):
            r=self.record(interface=interface,criterion=criterion,business_status="equivalent",
                          automatic_check={"verdict":"pass"})
            result=automatic.attach(r,"P0177",self.body)
            self.assertEqual(result["automatic_check"]["verdict"],"fail")
            self.assertEqual(result["business_status"],"different")
            self.assertNotEqual(auto_check.EDITION,"reference-math-6")

