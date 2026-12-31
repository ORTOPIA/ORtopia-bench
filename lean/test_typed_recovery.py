"""Small structural tests: python -B lean/test_typed_recovery.py."""
from copy import deepcopy
import json
import unittest

from whole.typed_recovery import recover


def fixture(expr):
    return {"version": "whole-model-1", "roots": {"raw": "Original decision"},
            "axes": {"rangeIndex1": "Existing index"}, "bindings": {},
            "formulas": [{"kind": "constraint", "meaning": "Test row", "expr": expr}]}


class TestRecovery(unittest.TestCase):
    def test_declared_binary_is_a_domain_not_an_operation_law(self):
        x = ["app", ["raw"], ["var", "i"]]
        eq = ["eq", ["mul", x, ["sub", 1, x]], 0]
        doc = fixture(["forall", "i", ["Fin", 1], eq])
        issue = "AddCommMonoid p.num.R"
        self.assertEqual((doc, []), recover(doc, issue, native=True))
        doc["formulas"][0]["meaning"] = "The flag can take only zero or one."
        self.assertEqual((doc, []), recover(doc, issue))
        self.assertEqual((doc, []), recover(doc, native=True))
        out, log = recover(doc, issue, native=True)
        self.assertEqual(log[0]["rule"], "declared_binary_domain")
        self.assertEqual(out["formulas"][0]["expr"][3], ["or", ["eq",x,0], ["eq",x,1]])
        self.assertEqual((out, []), recover(out, issue, native=True))
        self.assertEqual(doc["formulas"][0]["expr"][3], eq)

    def test_native_eliminator_and_ranges(self):
        for op, target in (("prodIn","finsetRange"),("sumIn","finsetRange"),("mapList","listRange")):
            expr = ([op,"i","Nat",["range",0],1] if op!="mapList" else
                    [op,["lambda","i","Nat",["var","i"]],["range",0]])
            out, log = recover(fixture(expr), native=True)
            self.assertIn([target,0],out["formulas"][0]["expr"])
            self.assertTrue(log)
            self.assertEqual((out, []), recover(out, native=True))
        for n in [0,1]:
            expr = ["lambda","i",["Fin",n],["absurdEmpty",["var","i"]]]
            out, log = recover(fixture(expr),native=True)
            self.assertEqual(bool(log), n == 0)
            self.assertEqual(out["formulas"][0]["expr"][3][0],"finZeroElim" if n==0 else "absurdEmpty")
        expr = ["lambda","i",["Fin",0],["lambda","i","Nat",["absurdEmpty",["var","i"]]]]
        self.assertEqual((fixture(expr), []), recover(fixture(expr),native=True))

    def check(self, doc, err="", schema=None):
        old = deepcopy(doc)
        candidate, log = recover(doc, errors=err, schema=schema)
        self.assertEqual(doc, old)
        self.assertIsNot(doc, candidate)
        self.assertTrue(log)
        self.assertEqual((candidate, []), recover(candidate, errors=err, schema=schema))
        self.assertEqual(log, json.loads(json.dumps(log)))
        for entry in log:
            self.assertNotEqual(entry["before_sha256"], entry["after_sha256"])
        return candidate

    def test_sum_cases(self):
        left = ["lambda", "n", "Nat", ["eq", ["var", "n"], 1]]
        right = ["lambda", "m", "Nat", ["eq", ["var", "m"], 2]]
        doc = fixture(["sumCases", ["input"], left, right])
        row = self.check(doc)["formulas"][0]
        self.assertEqual(row["expr"], ["sumCases", left, right, ["input"]])

    def test_nat_range(self):
        n = ["var", "n"]
        doc = fixture(["forall", "n", "Nat", ["prodIn", "i", "Nat", ["range", n], 1]])
        out = self.check(doc)
        domain = out["formulas"][0]["expr"][3][3]
        self.assertEqual(domain, ["image", ["lambda", "rangeIndex2", ["Fin", n],
            ["finVal", ["var", "rangeIndex2"]]], ["as", ["Finset", ["Fin", n]], ["univ"]]])
        self.assertIn("rangeIndex2", out["axes"])
        doc["formulas"][0]["expr"][2] = ["arrow", "Nat", "Nat"]
        self.assertEqual((doc, []), recover(doc))
        valid = fixture(["range", ["lambda", "i", "Nat", ["var", "i"]]])
        self.assertEqual((valid, []), recover(valid))

    def test_list_appends_at_end(self):
        doc = fixture(["mapList", ["lambda", "i", "Nat", ["var", "i"]], ["range", 3]])
        fold = self.check(doc)["formulas"][0]["expr"][2]
        self.assertEqual(fold[:3], ["natFold", ["List", "Nat"], ["nil"]])
        self.assertEqual(fold[3][3][3], ["append", ["var", fold[3][3][1]],
                          ["cons", ["var", fold[3][1]], ["nil"]]])
        self.assertEqual(fold[-1], 3)

    def test_recurrence(self):
        step = ["lambda", "x", "Real", ["lambda", "j", "Nat", ["var", "x"]]]
        doc = fixture(["natFold", "Real", 0, step, 4])
        self.assertEqual(self.check(doc)["formulas"][0]["expr"][3],
                         ["lambda", "j", "Nat", ["lambda", "x", "Real", ["var", "x"]]])
        doc["formulas"][0]["expr"][1] = "Nat"
        step[2] = "Nat"
        self.assertEqual((doc, []), recover(doc))
        typ = ["arrow", "Real", "Real"]
        base = ["lambda", "y", "Real", 0]
        step = ["lambda", "x", typ, ["lambda", "y", "Real", ["var", "y"]]]
        out = self.check(fixture(["natFold", typ, base, step, 4]))
        self.assertEqual(out["formulas"][0]["expr"][3][2:], ["Nat", step])

    def test_no_zero_without_nonempty_input(self):
        bound = ["field", ["parameter"], "size"]
        doc = fixture(["eq", ["as", ["Fin", bound], 0], ["var", "z"]])
        err = "OfNat (Fin p.size) 0"
        self.assertEqual((doc, []), recover(doc, err))
        doc["formulas"].insert(0, {"kind": "input", "expr": ["ge", bound, 1]})
        body = self.check(doc, err)["formulas"][1]["expr"]
        self.assertEqual(body[0], "exists")
        self.assertEqual(body[3][2], ["eq", ["var", body[1]], ["var", "z"]])

    def test_pilot_diagnostic_required(self):
        doc = fixture(["sum", "i", ["Fin", 5], ["var", "x"]])
        self.assertEqual((doc, []), recover(doc, "some unrelated diagnostic"))
        expr = self.check(doc, "AddCommMonoid p.num.R")["formulas"][0]["expr"]
        self.assertEqual(expr, ["orderedSum", 5, ["lambda", "i", ["Fin", 5], ["var", "x"]]])

    def test_dependent_branches(self):
        plan = ["fst", ["raw"]]
        doc = fixture(["if", ["eq", ["parameter"], ["boolTrue"]],
                       ["eq", ["fst", plan], ["snd", plan]], ["eq", plan, plan]])
        doc["raw_type"] = ["pairType", "Plan", "Bool"]
        self.assertEqual((doc, []), recover(doc))
        expr = self.check(doc, schema={"plan_cases": ["a", "b"]})["formulas"][0]["expr"]
        self.assertEqual(expr[:3], ["boolPlanCases", "Prop", plan])
        self.assertEqual(expr[4], ["eq", ["var", expr[3]], ["var", expr[3]]])
        self.assertEqual(expr[6], ["eq", ["fst", ["var", expr[5]]], ["snd", ["var", expr[5]]]])

    def test_empty_domain_only(self):
        hist = ["lambda", "j", ["Fin", 0], ["absurdEmpty", ["var", "j"]]]
        doc = fixture(["app", ["snd", ["snd", ["raw"]]], 0, hist])
        fn = ["arrow", ["Fin", ["var", "t"]], "Real"]
        doc["raw_type"] = ["pairType", "Plan",
                           ["pairType", "Real", ["piType", "t", "Nat", ["arrow", fn, "Prop"]]]]
        doc["observe"] = ["fst", ["raw"]]
        out = self.check(doc, "IsEmpty of Fin 0")
        self.assertEqual(out["raw_type"][2], ["arrow", ["Fin", 0], "Real"])
        self.assertEqual(out["observe"], ["fst", ["fst", ["raw"]]])
        self.assertEqual(out["formulas"][0]["expr"][3], ["snd", ["raw"]])
        hist[2] = ["Fin", 1]
        self.assertEqual((doc, []), recover(doc, "IsEmpty of Fin 0"))


if __name__ == "__main__":
    unittest.main()
