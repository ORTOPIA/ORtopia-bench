import json
import unittest
from hashlib import sha256
from pathlib import Path

import evaluate
from unified import source32, verdict32


def receipt(contract="separated-cost", **extra):
    return dict(problem="P0058", whole="different", strict_result="not-passed",
                stage="lean", business_status=contract, **extra)


def check(**extra):
    fields = dict(status="equivalent", route="interpreted-graph",
                  criterion="PlanGraph.Equivalent", scope="lossless-decoder",
                  log_sha256={"Repair": "8"*64}, module_sha256={"Repair": "9"*64},
                  reference_sha256="0"*64, compiled_submission_sha256="1"*64,
                  applies_to_submission=True, audited=True,
                  theorems=["R15.compared32", "R15.senses32"])
    fields.update(extra)
    return fields


class EvidenceTests(unittest.TestCase):
    def test_decoder_preserves_raw_refutation(self):
        r = receipt(semantic_check=check())
        verdict32.classify(r)
        self.assertEqual((r["whole"],r["strict_result"]),("different","not-passed"))
        self.assertEqual(r["business_status"],"equivalent-with-decoder")
        self.assertEqual(r["contract_status"],"separated-cost")
        self.assertEqual(r["manuscript_status"],"not-certified")
        self.assertEqual(verdict32.classify(dict(r)), r)

    def test_local_or_changed_evidence_does_not_pass(self):
        for raw in (check(applies_to_submission=False), check(status="local-lemma"),
                    check(scope="modified-model"), check(scope="partial"), check(scope="retranslation"),
                    check(audited=False), check(theorems=[]), check(log_sha256={}),
                    check(reference_sha256="2"*64), check(compiled_submission_sha256="3"*64)):
            r=receipt(semantic_check=raw,effective_check={"fixed":{"reference_sha256":"0"*64,
                       "compiled_submission_sha256":"1"*64}})
            self.assertEqual(verdict32.classify(r)["business_status"],"counterexample-needs-review")

    def test_different_reference_cannot_cancel_a_counterexample(self):
        r = receipt(semantic_check=check(scope="alternative-reference"))
        self.assertEqual(verdict32.classify(r)["business_status"],"counterexample-needs-review")
        self.assertEqual(r["contract_status"],"separated-cost")
        self.assertEqual(r["semantic_check"]["status"],"equivalent")

    def test_mathematical_convention_is_scoped(self):
        r = receipt(semantic_check=check(scope="standard-interpretation"))
        self.assertEqual(verdict32.classify(r)["business_status"],"equivalent-under-interpretation")

    def test_observable_without_recovery_proof(self):
        r=receipt("separated-observable")
        r["problem"]="P0492"
        self.assertEqual(verdict32.classify(r)["business_status"],"counterexample-needs-review")

    def test_attainment_alone_is_not_a_strict_optimum_gap(self):
        r=receipt("separated-cost")
        r["problem"]="P0504"
        self.assertEqual(verdict32.classify(r)["business_status"],"counterexample-needs-review")
        self.assertEqual(r["contract_status"],"separated-cost")

    def test_failures_remain_ungraded(self):
        for stage in ("referee-timeout","invalid-submission","dependency-unavailable"):
            r={"problem":"P0058","stage":stage,"semantic_check":check()}
            self.assertNotIn("business_status",verdict32.classify(r))

    def test_original_has_extra_domain_and_changed_axes(self):
        source=json.dumps({"symbols":[{"id":"prob","kind":"input","domain":r"\mathbb Q"},
                                       {"id":"g","kind":"input","axes":["i"]}],
                           "formulas":[{"kind":"input","id":"law"}]}).encode()
        target=json.dumps({"formulas":[{"kind":"constraint","expr":
                           ["app",["field",["input"],"g"],["var","i"],["var","t"]]}]}).encode()
        r=receipt("equivalent",submission_sha256=sha256(target).hexdigest())
        a=source32.attach(r,source,target)["source_audit"]
        self.assertEqual(a["changed_input_arities"],{"g":{"declared_axes":1,"read_arities":[2]}})
        self.assertEqual(a["source_rational_inputs"],["prob"])
        self.assertEqual(a["input_ids_only_in_source"],["law"])
        self.assertEqual(r["business_status"],"equivalent")
        self.assertEqual(r["manuscript_status"],"translation-not-certified")
        with self.assertRaises(ValueError):
            source32.attach(r,source,source)

    def test_no_input_smuggling_or_duplicate_keys(self):
        t=b'{"a":1}'
        r={"submission_sha256":sha256(t).hexdigest()}
        with self.assertRaises(ValueError):
            source32.attach(r,b'{"a":1,"a":2}',t)
        source32.attach(r,t,t)
        self.assertEqual(r["manuscript_status"],"same-document")

    def test_unmodified_example_is_not_source_evidence(self):
        r=receipt("equivalent",example_based=True,edited_fields=[])
        verdict32.classify(r)
        self.assertIn("unmodified-public-example",r["review_reasons"])
        self.assertEqual(r["manuscript_status"],"not-certified")
        totals=evaluate.batch_report([dict(r,interface="r20")],[],interface="revised")
        self.assertEqual(totals["manuscript_counts"],{"not-certified":1})


if __name__ == "__main__":
    unittest.main()
