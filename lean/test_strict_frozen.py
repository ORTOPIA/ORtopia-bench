"""Keep source selection separate from the Lean goal and the original score."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from whole import pair_proofs as pairs


class StrictFrozen(unittest.TestCase):
    def test_manifest_entries_match_exact_sources(self):
        root = Path(pairs.__file__).with_name("strict_frozen")
        entries = json.loads((root / "index.json").read_bytes())
        self.assertNotIn("P0486", entries)  # the original fails type checking
        self.assertNotIn("P0485", entries)  # separate toolchain needed
        for pid, spec in entries.items():
            with self.subTest(pid=pid):
                source = (root / (pid + ".lean")).read_bytes().replace(b"\r\n",b"\n")
                self.assertEqual(pairs.digest(source), spec["proof"])
                self.assertIn("#print axioms " + spec["theorem"] + "\n", source.decode())

    def test_exact_source_selector_requires_both_modules(self):
        with TemporaryDirectory() as tmp, patch.object(pairs, "__file__", str(Path(tmp) / "pair_proofs.py")), \
                patch.object(pairs, "_templates", return_value=[]):
            root = Path(tmp) / "strict_frozen"
            root.mkdir()
            spec = dict(reference=pairs.digest(b"a"), compiled=pairs.digest(b"b"),
                        verdict="different", theorem="Example.diff", proof=pairs.digest(b"c"))
            (root / "index.json").write_text(json.dumps({"P0010": spec}))
            for pid, ref, sub in [("P0011", b"a", b"b"), ("P0010", b"x", b"b"),
                                  ("P0010", b"a", b"x"), ("../P0010", b"a", b"b")]:
                self.assertEqual(list(pairs._bound_templates(pid,ref,sub)), [])
            self.assertEqual(len(list(pairs._bound_templates("P0010", b"a", b"b"))), 1)
            (Path(tmp) / "WholeReference.lean").write_bytes(b"a")
            (Path(tmp) / "Submission.lean").write_bytes(b"b")
            (root / "P0010.lean").write_bytes(b"modified")
            with patch.object(pairs.basis.rows, "run_lean") as run:
                self.assertIsNone(pairs.attempt("P0010",tmp,"lean"))
                run.assert_not_called()

    def test_goal_never_uses_a_decoder(self):
        goal = "∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)"
        for positive, expected in [(True,goal), (False,"¬ (" + goal + ")")]:
            actual = pairs._gated(b"", "P0010", "Example.thm", positive)
            self.assertIn(" : " + expected + " := Example.thm", actual)
            self.assertNotIn("checkedAlignedGraph", actual)
