"""Regression tests for schema migration and proof scope."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import os
from unittest.mock import patch

import proof_limits
from unified import r20
from whole import general_terms as terms, meanings, solver_search


class LabelReplay(unittest.TestCase):
    def test_new_and_legacy_english_names(self):
        for pid, key, label, old in (
            ("P0193", "WholeReference.Input.toWarehouse",
             "Private car travel cost from personal origin to warehouse", "Private car travel time to warehouse"),
            ("P0075", "WholeReference.Plan.length", "Occupation duration by operation", "Makespan"),
            ("P0173", "WholeReference.Input.gridLimit",
             "Shared limit for purchases and leaf active and reactive power flows", "Grid purchase limit"),
            ("P0151", "WholeReference.Input.stockPerCar", "Passenger capacity per car",
             "Inventory units consumed per car"),
            ("P0512", "WholeReference.Input.cap", "Upper bound on promised utility",
             "Intensity upper bound"),
        ):
            names = meanings.catalogue()[pid]
            fields = {k: dict(aliases=[],owner="input") for k in names}
            meanings.annotate(pid, fields)
            self.assertEqual(fields[key]["meaning"], label)
            self.assertNotIn(old, fields[key]["aliases"])
            public = dict(problem=pid,fields=fields)
            for text in (label, old):
                item=terms.Compiler(public,{"local":{"meaning":text}},annotations={})
                self.assertEqual(item.mapping,{"local":key})
            self.assertIsNone(meanings.replay_label("P0001",key,label))
            self.assertIsNone(meanings.replay_label(pid,key,"Other scope"))
            with self.assertRaises(terms.Unaligned):
                terms.Compiler(dict(problem="P0001",fields=fields),
                               {"local":{"meaning":old}},annotations={})


    def test_separate_purchase_cap(self):
        p = r20.schema("P0173")
        key="WholeReference.Input.gridLimit"
        self.assertIn("WholeReference.Input.buyMax",p["fields"])
        self.assertEqual(p["fields"][key]["meaning"],"Limit on leaf active and reactive power flows")
        old=terms.Compiler(p,{"a":{"meaning":"Grid purchase limit"}},annotations={})
        self.assertEqual(old.mapping,{"a":key})


class RangeOperators(unittest.TestCase):
    @unittest.skipUnless(os.getenv("LEAN_BIN"), "requires the pinned Lean environment")
    def test_ranges_in_kernel(self):
        from whole import basis
        c=terms.Compiler({"fields":{}},{})
        expressions=[c.expr([op,n],{},set()) for op,n in (
            ("listRange",3),("listRange",0),("finsetRange",3),("finsetRange",0))]
        self.assertEqual(terms.UNARY["range"],"Set.range")
        imports="".join("import "+name+"\n" for name in sorted(c.imports))
        a,b,x,y=expressions
        src=imports+f"""
example : {a} = ([0,1,2] : List Nat) := by decide
example : {b} = ([] : List Nat) := by decide
example : ({x} : Finset Nat).card = 3 := by simp
example : ({y} : Finset Nat).card = 0 := by simp
"""
        with TemporaryDirectory() as td, proof_limits.proof_window():
            basis.rows.run_lean(basis.with_mathlib(os.environ["LEAN_BIN"]),Path(td),["--stdin"],src)


class R20ProofScope(unittest.TestCase):
    def attempt(self, verdict, detail, error=None, model=None):
        def probe(check, compiler, work, prefix, ref, compiled, budget, counts):
            self.assertEqual(ref,"test R20 reference")
            self.assertIn("import Submission",prefix)
            counts["solver_search"] = {"trial":detail}
            return verdict,error
        receipt={"stage":"lean","whole":"unknown"}
        with TemporaryDirectory() as name, proof_limits.proof_window():
            w=Path(name)
            (w/"WholeReference.lean").write_text("test R20 reference",encoding="utf-8")
            (w/"Submission.olean").touch()
            with patch.object(solver_search,"search_fixed",side_effect=probe):
                r20._bounded_graph_search(model or {},None,w,"",receipt)
        return receipt

    def test_no_conclusion_from_unknown_timeout_or_missing_audit(self):
        self.assertEqual(self.attempt("unknown",{})["whole"],"unknown")
        self.assertEqual(self.attempt("different",{})["stage"],"certificate-audit-error")
        self.assertEqual(self.attempt("equivalent",{"status":"equivalent","issue":"timeout",
                         "source_sha256":"1"*64})["whole"],"not-graded")
        self.assertEqual(self.attempt("different",{},"certificate-audit-error: sorryAx")["whole"],"not-graded")
        self.assertEqual(self.attempt("different",{},model={"structured_source":"x"})["whole"],"unknown")

    def test_refutation_stays_with_its_contract(self):
        r=self.attempt("different",{"status":"different","source_sha256":"b"*64})
        self.assertEqual(r["effective_check"]["fixed"]["scope"],"r20-reference-only")
        self.assertEqual(r["business_status"],"counterexample-needs-review")
