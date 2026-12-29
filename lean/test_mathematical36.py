"""The raw graph, a restricted theorem and a live mathematical result are distinct."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
from unittest import TestCase
from unittest.mock import patch

import evaluate
from unified import automatic, domain36, real36, semantic32, standard36, traffic36
from whole import basis


def digest(data):
    return sha256(data).hexdigest()


def base(pid, interface="default"):
    return dict(problem=pid, interface=interface, whole="different",
                stage="lean", strict_result="not-passed",
                criterion="lean-plan-1" if interface == "default" else "r20-plan-graph",
                submission_sha256=digest(b"submitted"),
                lean_binding=dict(compiled_submission_sha256=digest(b"active"),
                                  reference_sha256=digest(b"reference")))


def example(pid):
    r = base(pid)
    chain = semantic32._chain(pid)
    raw = chain["Repair"]
    chain["Repair"], claim, names = semantic32._gate(pid, raw)
    r["semantic_check"] = dict(
        **r["lean_binding"], applies_to_submission=True, audited=True, status="equivalent",
        scope=semantic32._SCOPE[pid], template_sha256=digest(raw), route="interpreted-graph",
        module_sha256={name: digest(src) for name, src in chain.items()},
        log_sha256={name: digest(b"log") for name in chain},
        claim=claim, criterion="PlanGraph.Equivalent", theorems=names)
    return r


def outcome(r, raw=b"submitted"):
    result = automatic.attach(r, r["problem"], raw)
    return dict(result["automatic_check"], diagnostic=result["supplemental_evidence"])


class MathematicalChecks(TestCase):
    def test_passing_does_not_override_original_countermodel(self):
        for pid in sorted(standard36.supported() | domain36.supported()):
            r = example(pid)
            answer = outcome(r)
            self.assertEqual(r["whole"], "different")
            self.assertEqual(answer["public_graph_verdict"], "fail")
            self.assertFalse(answer["certifies_manuscript"])
            proof = answer["diagnostic"]["mathematical_check"]
            self.assertEqual(answer["verdict"], "fail")
            self.assertFalse(answer["diagnostic"]["scoring"])
            if proof["scope"] == "restricted-domain":
                self.assertEqual(answer["diagnostic"]["reason"], "restricted-proof-only")
            else:
                self.assertEqual(answer["diagnostic"]["reason"], "reference-mathematics-proved")
            self.assertEqual(outcome(r, b"other")["verdict"], "error")
            for key in ("lean_binding", "semantic_check"):
                altered = deepcopy(r)
                altered[key]["reference_sha256"] = "8"*64
                self.assertNotEqual(outcome(altered)["verdict"], "pass")
            for key in ("log_sha256", "module_sha256", "theorems"):
                altered = deepcopy(r)
                del altered["semantic_check"][key]
                self.assertNotEqual(outcome(altered)["verdict"], "pass")
            self.assertEqual(outcome(dict(r, stage="referee-timeout"))["verdict"], "undetermined")

    def test_missing_audit_is_not_a_license_to_retry(self):
        pid = "P0514"
        chain = semantic32._chain(pid)
        with tempfile.TemporaryDirectory() as folder:
            w = Path(folder)
            for n in ("Submission.olean", "Submission.lean", "WholeReference.lean"):
                (w / n).write_bytes(n.encode())
            compiler = basis.rows.LeanWithImports("lean", ())
            with patch.object(basis.rows, "run_lean", return_value="") as lean:
                info = semantic32.check_ready(pid, w, compiler, ("WholeReference", {"fixed":"WholeReference.model p"}))
                self.assertIsNone(info)
                self.assertEqual(lean.call_count, len(chain))

    def test_witness_on_unchanged_input_is_required(self):
        r = base("P0190", "r20")
        r["proof_route"] = "r20-current-witness"
        r["semantic_check"] = dict(
            **r["lean_binding"], applies_to_submission=True, audited=True, status="equivalent",
            scope="domain-restricted", route="interpreted-graph", criterion="PlanGraph.Equivalent",
            theorems=["Revised32.preparedGraph"], module_sha256={"Prepared": "1"*64},
            log_sha256={"Prepared":"2"*64})
        r["effective_check"] = {"fixed":dict(
            **r["lean_binding"], status="separated-feasibility", criterion="feasible-existence",
            theorems=["R20Probe.checked", *traffic36.NAMES],
            module_sha256={"Traffic36.lean": traffic36.PIN}, audit_sha256={"Traffic36.lean": "7"*64})}
        self.assertEqual(outcome(r)["reason"], "same-input-counterexample")
        r["effective_check"]["fixed"]["theorems"].pop()
        self.assertEqual(outcome(r)["verdict"], "fail")
        self.assertEqual(outcome(r)["public_graph_verdict"], "fail")
