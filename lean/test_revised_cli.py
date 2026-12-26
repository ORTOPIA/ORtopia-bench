"""Exercise the explicit R20 and mixed interfaces without requiring a Lean installation."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import evaluate
from unified import r20, structured20
from whole import replay_interfaces


class RevisedCliTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def cli(self, *args, error=None):
        run = subprocess.run(
            [sys.executable, "-B", evaluate.HERE / "evaluate.py", *args],
            cwd=self.root,
            capture_output=True,
        )
        diagnostic = run.stderr.decode(errors="replace")
        self.assertEqual(run.returncode, 0 if error is None else 2, diagnostic)
        if error is not None:
            self.assertIn(error, diagnostic)
        elif run.stdout:
            return json.loads(run.stdout)

    def test_examples_are_opt_in_and_separate_from_ordinary_inputs(self):
        self.cli("P0473", "--example", error="require --interface r20")
        self.cli("--interface", "revised", "--export-examples", self.root / "examples",
                 error="require --interface r20")
        self.cli("--interface", "r20", "P0450", "--example", error="Expected a registered")
        expected = structured20.example("P0473")
        self.assertEqual(self.cli("--interface", "r20", "P0473", "--example"), expected)
        single = self.root / "single.json"
        self.cli("--interface", "r20", "P0473", "--example", "--out", single)
        self.assertEqual(json.loads(single.read_bytes()), expected)
        blind = self.cli("P0473", "--input")
        self.assertEqual(set(blind), {"problem", "language", "statement", "version"})
        for mode in ("r20", "revised"):
            self.assertEqual(self.cli("--interface", mode, "P0473", "--input"), blind)
        self.assertEqual(self.cli("--interface", "revised", "P0473", "--schema"),
                         self.cli("--interface", "r20", "P0473", "--schema"))
        self.assertEqual(self.cli("--interface", "revised", "P0450", "--schema"),
                         self.cli("P0450", "--schema"))

    def test_mixed_batch_round_trip_and_per_problem_receipts(self):
        original = set(self.cli("--list"))
        alternate = set(self.cli("--interface", "r20", "--list"))
        self.assertEqual(set(self.cli("--interface", "revised", "--list")), original)
        self.assertEqual(alternate, r20.supported())
        self.assertEqual((len(alternate), len(original - alternate)), (40, 210))
        cases = self.root / "cases"
        exported = self.cli("--interface", "r20", "--export-examples", cases)
        self.assertEqual(exported["exported"], 40)
        self.assertEqual({p.stem for p in cases.glob("*.json")}, alternate)
        for pid in alternate:
            self.assertEqual(json.loads((cases / f"{pid}.json").read_bytes()),
                             structured20.example(pid))
        self.cli("--interface", "r20", "--export-examples", cases, error="new writable directory")

        # The other 210 documents are syntax controls only. No model is scored.
        control = json.dumps(replay_interfaces.control("min")).encode()
        for pid in original - alternate:
            (cases / f"{pid}.json").write_bytes(control)
        receipts, summary = self.root / "receipts", self.root / "summary.json"
        self.cli("--interface", "revised", "--batch", cases, "--jobs", "4", "--require-all",
                 "--validate-only", "--receipts", receipts, "--out", summary)
        report = json.loads(summary.read_bytes())
        self.assertEqual(report["interface"], "revised")
        self.assertEqual(report["interface_counts"], {"default": 210, "r20": 40})
        self.assertEqual(report["stage_counts"], {"valid-syntax": 250})
        self.assertEqual(report["whole_counts"], {"not-graded": 250})
        self.assertEqual([r["problem"] for r in report["results"]], sorted(original))
        self.assertEqual({p.name for p in receipts.iterdir()}, {f"{p}.json" for p in original})
        for receipt in report["results"]:
            pid = receipt["problem"]
            self.assertEqual(receipt["requested_interface"], "revised")
            self.assertEqual(receipt["interface"], "r20" if pid in alternate else "default")
            self.assertEqual(json.loads((receipts / f"{pid}.json").read_bytes()), receipt)
            if pid in alternate:
                self.assertEqual(receipt["edited_fields"], [])

    def test_original_and_independent_r20_submissions_still_work(self):
        original = evaluate.HERE / "whole/examples/P0450.json"
        standalone = evaluate.HERE / "unified/examples/r20/P0473.json"
        for pid, path, mode in (("P0450", original, "default"), ("P0473", standalone, "r20")):
            flags = [] if mode == "default" else ["--interface", mode]
            receipt = self.cli(*flags, pid, path, "--validate-only")
            self.assertEqual(receipt["stage"], "valid-syntax", receipt)
            self.assertEqual((receipt["requested_interface"], receipt["interface"]), (mode, mode))
            mixed = self.cli("--interface", "revised", pid, path, "--validate-only")
            self.assertEqual(mixed["interface"], mode)
            self.assertEqual(mixed["requested_interface"], "revised")
            self.assertEqual(mixed["stage"], "valid-syntax", mixed)
        # Supplying R20 data to the original contract must never switch contracts implicitly.
        sample = self.root / "P0473.json"
        sample.write_bytes(json.dumps(structured20.example("P0473")).encode())
        receipt = self.cli("P0473", sample, "--validate-only")
        self.assertEqual((receipt["interface"], receipt["stage"]), ("default", "invalid-submission"))
        for mode in ("r20", "revised"):
            for flag in ("--capabilities", "--verify-routes", "--verify-adaptations"):
                self.cli("--interface", mode, flag, error="require --interface default")

    def test_receipts_never_replace_submissions_or_other_receipts(self):
        cases = self.root / "cases"
        cases.mkdir()
        source = cases / "P0450.json"
        source.write_bytes(b"{}")
        folder = self.root / "saved"
        path = folder / source.name
        self.cli("P0450", source, "--validate-only", "--receipts", folder, error="requires --batch")
        batch = ("--batch", cases, "--validate-only", "--receipts")
        self.cli(*batch, cases, error="already in use")
        self.cli(*batch, folder, "--out", path, error="already in use")
        self.assertEqual(source.read_bytes(), b"{}")

        def attempt(number):
            try:
                evaluate.write_receipt(path, {"attempt": number})
            except FileExistsError:
                return None
            return number

        folder.mkdir(exist_ok=True)
        with ThreadPoolExecutor(max_workers=4) as pool:
            winners = [n for n in pool.map(attempt, range(12)) if n is not None]
        self.assertEqual(len(winners), 1)
        self.cli(*batch, folder, error="already in use")
        self.assertEqual(json.loads(path.read_bytes()), {"attempt": winners[0]})
        self.assertEqual(list(folder.iterdir()), [path])


if __name__ == "__main__":
    unittest.main()
