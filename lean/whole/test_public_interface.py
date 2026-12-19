"""Whole-model HTTP protocol, including a formerly unregistered native problem."""
import copy
from http.server import HTTPServer
import json
import os
from pathlib import Path
import shutil
import sys
import threading
import unittest
from unittest.mock import patch
from urllib.error import HTTPError
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "evaluation/meaning_pilot"))
import serve


class QuietHandler(serve.Handler):
    def log_message(self, fmt, *args):
        pass


class InterfaceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = HTTPServer(("127.0.0.1", 0), QuietHandler)
        cls.server.lean = os.getenv("LEAN_BIN") or shutil.which("lean")
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()
        cls.url = f"http://127.0.0.1:{cls.server.server_port}/v1/problems/"

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.thread.join()
        cls.server.server_close()

    def call(self, target, doc=None):
        request = Request(self.url+target, data=None if doc is None else json.dumps(doc).encode(),
                          headers={"Content-Type":"application/json"})
        try:
            response = urlopen(request)
        except HTTPError as error:
            response = error
        with response:
            return response.status, json.load(response)

    def setUp(self):
        self.doc = json.loads((HERE / "examples/P0450.json").read_bytes())

    def test_business_contract_and_formats(self):
        for pid, mode in [("P0450","fixed"),("P0462","conditional")]:
            status, contract = self.call(pid+"/contract")
            self.assertEqual(status, 200)
            self.assertEqual(contract["reference_mode"], mode)
            self.assertIn("whole-model-1", contract["submission_formats"])
            for role in ("input", "plan", "value", "parameter"):
                self.assertIn(role, contract["coordinates"]["roots"])
        self.assertEqual(self.call("P9999/contract")[0], 404)

    def test_invalid_submission_does_not_score(self):
        for tree in [["arbitraryLean","WholeReference.model"],["var","unbound"],
                     ["field",["raw"],"\ud800"]]:
            self.doc["formulas"][-1]["expr"] = tree
            status, reply = self.call("P0450/evaluate", self.doc)
            self.assertEqual((status, reply["stage"], reply["whole"]), (422,"invalid-submission","not-graded"))

    def test_annotations_required_before_proof(self):
        for section in ("axes", "bindings", "roots", "formulas"):
            bad = copy.deepcopy(self.doc)
            bad.pop(section)
            for method in ("validate", "evaluate"):
                status, result = self.call("P0450/" + method, bad)
                self.assertEqual((status, result["stage"]), (422, "invalid-submission"))

    def test_all_catalogued_contracts_are_reachable_over_http(self):
        with urlopen(self.url.rstrip("/")) as response:
            rows = json.load(response)["problems"]
        self.assertEqual(len(rows), 250)
        for row in rows:
            code, contract = self.call(row["problem"]+"/contract")
            self.assertEqual(code, 200, row["problem"])
            self.assertEqual(row["problem"], contract["coordinates"]["problem"])
            self.assertTrue(contract["whole_model_grading"])
            code, statement = self.call(row["problem"]+"/statement")
            self.assertEqual(code, 200)
            self.assertEqual(set(statement), {"problem", "language", "text"})
            self.assertTrue(statement["text"].strip())

    def test_return_cannot_replace_model_or_already_mapped_field(self):
        original = copy.deepcopy(self.doc)
        key, other = list(original["bindings"])[:2]
        original["bindings"][key] = {"meaning":"需要澄清的量"}
        status, receipt = self.call("P0450/evaluate", original)
        self.assertEqual((status,receipt["stage"]), (200,"mapping-unresolved"))
        for revised in (dict(self.doc, version="formula-meaning-1"),
                        dict(self.doc, sense="max" if self.doc["sense"]=="min" else "min"),
                        dict(self.doc, bindings={**self.doc["bindings"],other:self.doc["bindings"][key]})):
            status, reply = self.call("P0450/resubmit", {"original":original,"revised":revised,
                                                        "return_token":receipt["return_token"]})
            self.assertEqual((status,reply["reason_code"]), (422,"model-changed"))

    @unittest.skipUnless(os.getenv("LEAN_BIN") or shutil.which("lean"), "requires Lean")
    def test_corrected_alias_receives_whole_proof(self):
        original = copy.deepcopy(self.doc)
        key = next(iter(original["bindings"]))
        original["bindings"][key] = {"meaning":"需要澄清的量"}
        _, first = self.call("P0450/validate", original)
        self.assertEqual(first["stage"], "mapping-unresolved")
        status, reply = self.call("P0450/resubmit", {"original":original, "revised":self.doc,
                                                     "return_token":first["return_token"]})
        self.assertEqual((status,reply["whole"]), (200,"equivalent"), reply)
        self.assertEqual(reply["resubmission"]["edited_paths"], ["/bindings/"+key])
        self.assertNotIn("source_formulas",reply)

    @unittest.skipUnless(os.getenv("LEAN_BIN") or shutil.which("lean"), "requires Lean")
    def test_missing_mathlib_module_is_a_service_dependency(self):
        from whole import general_kernel
        with patch.object(general_kernel, "verify",
                          side_effect=ValueError("object file 'Mathlib/X.olean' does not exist")):
            status, result = self.call("P0450/evaluate", self.doc)
        self.assertEqual((status,result["stage"],result["whole"]),
                         (503,"dependency-unavailable","not-graded"))

    @unittest.skipUnless(os.getenv("LEAN_BIN") or shutil.which("lean"), "requires Lean")
    def test_target_type_error_belongs_to_submission(self):
        self.doc["formulas"][-1]["expr"] = ["true"]
        status, reply = self.call("P0450/evaluate", self.doc)
        self.assertEqual((status,reply["stage"],reply["whole"]), (422,"invalid-submission","not-graded"), reply)


if __name__ == "__main__":
    unittest.main()
