"""Regression tests for public-plan separation. No archived candidate is needed."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import evaluate
import proof_limits
from unified import r9, separate30
from whole import basis, general_kernel as kernel

LEAN = os.getenv("LEAN_BIN") or shutil.which("lean")


def clipped_quantity():
    price = ["snd", ["raw"]]
    subsidy = ["fst", ["raw"]]
    demand = ["sub", 8, ["mul", 2, ["sub", price, subsidy]]]
    return json.dumps(
        {
            "version": "whole-model-1",
            "sense": "min",
            "axes": {},
            "bindings": {},
            "roots": {"raw": "补贴和价格", "raw.fst": "补贴", "raw.snd": "报价"},
            "raw_type": ["pairType", "Real", "Real"],
            "observe": ["tuple", subsidy, price, ["if", ["le", demand, 2], demand, 2]],
            "formulas": [
                {"kind": "constraint", "meaning": "报价非负", "expr": ["ge", price, 0]},
                {"kind": "objective", "meaning": "补贴", "expr": subsidy},
            ],
        }
    ).encode()


def shared_sector():
    f, i, j, t = (["var", v] for v in "fijt")
    legs = ["Fin", ["app", ["field", ["parameter"], "intermediate"], f]]
    sector = lambda a: ["app", ["field", ["input"], "sector"], f, a]
    record = lambda a: ["app", ["raw"], f, ["castSucc", ["finSucc", a]], t]
    rule = ["implies", ["eq", sector(i), sector(j)],
            ["forall", "t", "Int", ["eq", record(i), record(j)]]]
    for name, typ in [("j", legs), ("i", legs), ("f", ["Fin", ["field", ["parameter"], "flights"]])]:
        rule = ["forall", name, typ, rule]
    return json.dumps(
        dict(
            version="whole-model-1",
            sense="min",
            axes=dict(f="航班", i="首段", j="次段", t="时间"),
            roots=dict(raw="累计到达", parameter="维度", input="航路数据"),
            bindings={key: {"meaning": val} for key, val in
                      [("flights","航班数"), ("intermediate","航班中间扇区数"), ("sector","路径阶段所属扇区")]},
            raw_type="Plan",
            observe=["raw"],
            formulas=[
                dict(kind="constraint", meaning="重复扇区共用到达记录", expr=rule),
                dict(kind="objective", meaning="常数成本", expr=["as","Real",0]),
            ],
        )
    ).encode()


class LiveSeparationTests(unittest.TestCase):
    def test_sources_bind_both_models_and_audit_final_claim(self):
        self.assertEqual(len(separate30.CASES), 9)
        for pid in separate30.CASES:
            with self.subTest(pid=pid):
                source, names = separate30.source(pid)
                self.assertIn("import Submission\n", source)
                self.assertIn("_root_.WholeReference.model p", source)
                self.assertIn("_root_.submitted p", source)
                self.assertIn("liveSeparation", names)
                self.assertNotRegex(source, r"\b(?:axiom|sorry|admit|native_decide)\b")
                for n in names:
                    self.assertIn("#print axioms " + n + "\n", source)
        self.assertIsNone(separate30.check_ready("P0000", None, None))

    def test_failed_audit_never_makes_a_finding(self):
        with proof_limits.proof_window(), patch.object(
            basis, "with_mathlib", return_value=None
        ), patch.object(basis.rows, "run_lean", return_value=""), patch.object(
            basis.rows, "audit", side_effect=ValueError("incomplete")
        ) as audit:
            self.assertIsNone(separate30.check_ready("P0473", None, None))
            audit.assert_called_once()

    def test_shared_sector_schema(self):
        result = evaluate.judge.validate_submission("P0071", shared_sector())
        self.assertEqual(result["stage"], "valid-syntax", result)

    def test_fresh_quantity_schema(self):
        result = evaluate.judge.validate_submission("P0473", clipped_quantity())
        self.assertEqual(result["stage"], "valid-syntax", result)

    @unittest.skipUnless(LEAN and os.getenv("RCO_MATHLIB_ROOT"), "Lean 4.8 with mathlib required")
    def test_distinct_raw_layout_and_identity_control(self):
        self.verify_schema("P0473", clipped_quantity())
        self.verify_schema("P0071", shared_sector())

    def verify_schema(self, pid, payload):
        folder = evaluate.judge.problem_folders()[pid]
        with proof_limits.proof_window(), tempfile.TemporaryDirectory(prefix="ortopia-live-") as t:
            work = Path(t)
            core = kernel._core(LEAN, Path(os.getenv("RCO_WHOLE_CORE_CACHE") or work / "core"))
            for module in kernel.CORE:
                name = module.with_suffix(".olean").name
                shutil.copyfile(core / name, work / name)
            kernel._prepare(pid, folder, LEAN, work, basis.binding(pid, folder))
            compiler = basis.with_mathlib(LEAN)
            contract, current, _ = r9.compile_sources(pid, payload, folder)

            def compile_module(name, text):
                (work / (name + ".lean")).write_bytes(text.encode())
                basis.rows.run_lean(compiler, work, ["-o", name + ".olean", name + ".lean"])

            compile_module("InputContract", contract)
            compile_module("Submission", current)
            proof = separate30.check_ready(pid, work, compiler)
            self.assertIsNotNone(proof)
            self.assertEqual(proof["whole"], "different")
            self.assertEqual(proof["business_status"], "counterexample-needs-review")
            self.assertEqual(
                proof["strict_check"]["compiled_submission_sha256"],
                sha256(current.encode()).hexdigest(),
            )
            compile_module(
                "Submission",
                "import InputContract\nnoncomputable def submitted := WholeReference.model\n",
            )
            self.assertIsNone(separate30.check_ready(pid, work, compiler))


if __name__ == "__main__":
    unittest.main()
