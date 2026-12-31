"""Regression tests for the statement proofs in both public interfaces."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import json
import re

import evaluate
from unified import automatic, business, business_proofs as bp


class BusinessProofs(TestCase):
    def test_all_modules_and_claims_pinned(self):
        specs = bp.obligations()
        self.assertEqual({k for k,v in specs.items() if "pair_module" not in v}, set(business.REVIEW))
        self.assertEqual(Counter(x["interface"] for x in specs.values()), {"default": 25, "r20": 2})
        for pid, spec in specs.items():
            with self.subTest(pid=pid):
                chain = bp._modules(pid, spec)
                self.assertNotIn("Submission", chain)
                self.assertNotIn("WholeReference", chain)
                self.assertNotIn("verdict", spec)
                self.assertIn(spec["claim"], spec["required"])
                names = set()
                for k in ("Business", "ValidBound", "Resolution"):
                    names.update(re.findall(r"(?m)^#print axioms ([\w.]+)", chain.get(k,b"").decode()))
                self.assertTrue(set(spec["required"]) <= names)
        self.assertEqual(Counter(bp.conclusion(x)[0] for x in specs.values()),
                         {"source":18, "counterexample":9})

    def test_pair_modules_cannot_decide_from_a_stored_verdict(self):
        for pid,spec in bp.obligations().items():
            if 'pair_module' not in spec:
                continue
            row = self.fixture(pid)
            self.assertNotIn("business_proof", row)
            row.update(proof_route="live-pair-separation", strict_check={
                **row["lean_binding"], "status":"different", "source_sha256":spec["modules"]["Business"],
                "theorems":["checkedSeparation"]},business_proof=dict(spec))
            self.assertEqual(business.assess(row,"fail","equivalence-refuted")["verdict"],"undetermined")

    def test_live_order_witness_required(self):
        spec = bp.obligations()["P0488"]
        self.assertEqual(set(bp._modules("P0488", spec)), {"Business"})
        row = self.fixture("P0488")
        self.assertEqual(business.assess(row,"fail","equivalence-refuted")["verdict"],"fail")
        self.assertEqual(business.assess(row,"pass","equivalence-proved")["verdict"],"undetermined")
        replay = json.loads(json.dumps(row))
        self.assertEqual(business.assess(replay,"fail","equivalence-refuted")["verdict"],"undetermined")
        row["business_proof"]["theorems"] = ["OrderPolicy.emptyStock"]
        self.assertIsNone(bp.evidence(row))

    def test_edited_proof_source_is_rejected(self):
        spec = bp.obligations()["P0458"]
        with patch.object(bp, "_read", return_value=b""):
            with self.assertRaises(ValueError):
                bp._modules("P0458", spec)

    def fixture(self, pid="P0114", log="ok"):
        # Exercise the control flow in isolation. The actual Lean integration
        # tests use the public CLI with real input models, outside this fixture.
        spec = bp.obligations()[pid]
        interface = spec["interface"]
        binding = {k: sha256(k.encode()).hexdigest() for k in bp.BINDING}
        r = dict(problem=pid, stage="lean", whole="different", strict_result="not-passed",
                 criterion="lean-plan-1" if interface == "default" else "r20-plan-graph",
                 interface=interface, lean_binding=binding, submission_sha256=sha256(b"cur").hexdigest())
        def compile_module(compiler, root, args):
            code = (root / args[-1]).read_text(encoding="utf8")
            if log != "ok":
                return log
            return "\n".join(f"'{name}' does not depend on any axioms"
                             for name in re.findall(r"(?m)^#print axioms ([\w.]+)", code))
        with TemporaryDirectory() as tmp, patch.object(bp.basis,"with_mathlib"), \
                patch.object(bp.basis.rows, "run_lean", side_effect=compile_module):
            for file, k in zip(("Submission.lean", "WholeReference.lean"),bp.BINDING):
                (Path(tmp)/file).write_bytes(k.encode())
            bp.attempt(pid, interface, Path(tmp), "lean", r)
        bp.bind_submission(r, b"cur")
        return r

    def test_all_verdict_types_and_public_diagnostic(self):
        for pid, want in (("P0114","pass"), ("P0458","fail"), ("P0516","pass"),
                          ("P0522","fail"), ("P0506","fail"), ("P0009","pass"),
                          ("P0027","pass"), ("P0028","pass"), ("P0360","pass"), ("P0412","pass")):
            with self.subTest(pid=pid):
                r = self.fixture(pid)
                self.assertIsNotNone(bp.evidence(r))
                result = automatic.attach(r, pid, b"cur")
                self.assertEqual(result[result["primary_check"]]["verdict"],want)
                self.assertEqual(result["automatic_check"]["verdict"],"fail")

    def test_no_import_of_json_receipts(self):
        for pid in ("P0080","P0458","P0516","P0506","P0522","P0412"):
            r = json.loads(json.dumps(self.fixture(pid)))
            self.assertIsNone(bp.evidence(r))
            self.assertEqual(automatic.attach(r,pid,b"cur")["business_check"]["verdict"], "undetermined")

    def test_cannot_rebind_proof(self):
        row = self.fixture()
        row["submission_sha256"] = sha256(b"other").hexdigest()
        bp.bind_submission(row, b"other")
        self.assertIsNone(bp.evidence(row))
        self.assertEqual(automatic.attach(row,"P0114",b"other")["business_check"]["verdict"],
                         "undetermined")
        for key in bp.BINDING:
            row = self.fixture()
            row["lean_binding"][key] = "b"*64
            self.assertIsNone(bp.evidence(row))
        row = self.fixture()
        for field in ({"interface":"r20"},{"problem":"P0028"},{"stage":"valid-syntax"},
                      {"variants":{"x":"different"}},{"compiled_submission_sha256":"0"*64}):
            self.assertIsNone(bp.evidence(dict(row,**field)))
        row["business_proof"]["log_sha256"]["Business"] = "a"*64
        self.assertIsNone(bp.evidence(row))

    def test_no_audit_no_verdict(self):
        for log in ("", "sorryAx", "'Business0114.allPairs' depends on axioms: [outside]"):
            row = self.fixture(log=log)
            self.assertNotIn("business_proof",row)
            self.assertEqual(row["business_attempt"]["status"], "unproved")
            self.assertEqual(business.assess(row, "fail", "equivalence-refuted")["verdict"],
                             "undetermined")

    def test_preserve_unchecked_rows_and_conflicts(self):
        r = self.fixture()
        for extra in ({"mathematical_rows":1},{"unscored_components":["extra"]}):
            self.assertEqual(business.assess(dict(r, **extra),"fail","equivalence-refuted")["verdict"],
                             "undetermined")
        self.assertEqual(business.assess(self.fixture("P0458"),"pass","equivalence-proved")["verdict"],
                         "undetermined")

    def test_missing_resolution_does_not_promote_previous_conditional_proof(self):
        for pid,spec in bp.obligations().items():
            if "Resolution" not in spec["modules"]:
                continue
            with self.subTest(pid=pid):
                r=self.fixture(pid)
                r["business_proof"]["module_sha256"].pop("Resolution")
                self.assertIsNone(bp.evidence(r))
                self.assertEqual(business.assess(r,"fail","equivalence-refuted")["verdict"],
                                 "undetermined")

    def test_component_pass_does_not_cover_missing_finite_task(self):
        r=self.fixture("P0506")
        self.assertEqual(business.assess(r,"pass","equivalence-proved")["verdict"],"fail")

    def test_batch_never_overwrites_business_with_raw_counts(self):
        rows = [automatic.attach(self.fixture(k), k, b"cur") for k in ("P0080","P0458","P0522")]
        # A proof that only checks an earlier sub-goal leaves the row pending.
        rows[-1].pop("business_proof")
        rows[-1] = automatic.attach(rows[-1],"P0522",b"cur")
        report = evaluate.batch_report(rows,[],interface="revised")
        self.assertEqual(report[report["primary_counts"]], {"pass":1,"fail":1,"undetermined":1})
        self.assertEqual(report["automatic_counts"], {"fail":3})
        self.assertEqual(report["business_status_counts"], {"different":3})
        self.assertEqual(report["business_edition"],business.EDITION)

