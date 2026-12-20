"""Exercise the public prepare.py command without touching the user's inputs."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class PrepareTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        shutil.copyfile(ROOT / "prepare.py", self.work / "prepare.py")
        self.inputs = self.work / "inputs"

    def cli(self, *args, fail=False, root=None):
        proc = subprocess.run([sys.executable, "-B", str((root or self.work) / "prepare.py"), *args],
                              cwd=self.work, capture_output=True, timeout=30)
        self.assertEqual(proc.returncode == 0, not fail, (proc.stdout, proc.stderr))

    def fixture(self):
        relative = "optimization_problem_sets/domain/example"
        index = self.work / "tools/generators/problem_index.json"
        index.parent.mkdir(parents=True)
        index.write_text(json.dumps({"P0001": relative}), encoding="utf8")
        problem = self.work / relative
        statements = problem / "problem_description/with_symbols"
        statements.mkdir(parents=True)
        (statements / "problem_statement_symbolic_CN.md").write_text("中文 $x$", encoding="utf8")
        (statements / "problem_statement_symbolic.md").write_bytes(b"English $x$")
        case = problem / "data_instances/small/I001"
        (case / "parts").mkdir(parents=True)
        (case / "instance.json").write_bytes(b'{"n": 2}\n')
        (case / "parts/data.bin").write_bytes(b"\x00\xff\r\n")
        (case.parent / "I002").mkdir()
        (case.parent / "I002/private.txt").write_bytes(b"other case")
        (problem / "solution_template.json").write_bytes(b'{"default": null}')
        (problem / "solutions/small/I001").mkdir(parents=True)
        (problem / "solutions/small/I001/optimal_solution.json").write_bytes(b'{"answer": 1}')
        return problem, case

    def test_all_and_only_selected_files(self):
        problem, case = self.fixture()
        for _ in range(2):
            self.cli("P0001", "small", "I001")
        expected = {"problem.md": b"English $x$",
                    "solution_template.json": (problem / "solution_template.json").read_bytes(),
                    "instance.json": (case / "instance.json").read_bytes(),
                    "parts/data.bin": (case / "parts/data.bin").read_bytes()}
        actual = {p.relative_to(self.inputs).as_posix(): p.read_bytes()
                  for p in self.inputs.rglob("*") if p.is_file()}
        self.assertEqual(actual, expected)

    def test_english_and_instance_template(self):
        _, case = self.fixture()
        (case / "solution_template.json").write_bytes(b'{"specific": null}')
        dest = self.work / "english"
        self.cli("P0001", "small", "I001", "--lang", "en", "--out", dest)
        self.assertEqual((dest / "problem.md").read_bytes(), b"English $x$")
        self.assertEqual(json.loads((dest / "solution_template.json").read_bytes()), {"specific": None})

    def test_switch_language_preserves_first_export(self):
        self.fixture()
        self.cli("P0001", "small", "I001")
        self.cli("P0001", "small", "I001", "--lang", "zh")
        other = self.work / "inputs-P0001-small-I001-zh"
        self.assertEqual((other / "problem.md").read_text(encoding="utf8"), "中文 $x$")
        self.assertEqual((self.inputs / "problem.md").read_bytes(), b"English $x$")

    def test_missing_inputs_leave_no_partial_files(self):
        problem, _ = self.fixture()
        self.cli("P0001", "small", "I999", fail=True)
        self.assertFalse(self.inputs.exists())
        (problem / "solution_template.json").unlink()
        self.cli("P0001", "small", "I001", fail=True)
        self.assertFalse(self.inputs.exists())

    def test_preserve_existing_directory(self):
        _, case = self.fixture()
        self.cli("P0001", "small", "I001", "--out", case / "inputs", fail=True)
        self.assertFalse((case / "inputs").exists())
        self.inputs.mkdir()
        keep = self.inputs / "notes.txt"
        keep.write_bytes(b"keep")
        self.cli("P0001", "small", "I001", "--out", self.inputs, fail=True)
        self.assertEqual(list(self.inputs.iterdir()), [keep])
        self.assertEqual(keep.read_bytes(), b"keep")

    def test_p0543_small(self):
        index = json.loads((ROOT / "tools/generators/problem_index.json").read_bytes())
        statements = ROOT / index["P0543"] / "problem_description/with_symbols"
        for lang, args, suffix in [("en", (), ""), ("zh", ("--lang", "zh"), "_CN")]:
            with self.subTest(lang=lang):
                dest = self.work / lang
                self.cli("P0543", "small", "I001", *args, "--out", dest, root=ROOT)
                self.assertEqual({p.name for p in dest.iterdir()},
                                 {"problem.md", "instance.json", "solution_template.json"})
                source = statements / f"problem_statement_symbolic{suffix}.md"
                text = (dest / "problem.md").read_bytes()
                self.assertTrue(text.startswith(source.read_bytes().rstrip()))
                self.assertIn(b"PCG64", text)
                template = json.loads((dest / "solution_template.json").read_bytes())
                self.assertEqual(template["witness"], {"negative_group_signs_hex": ""})


if __name__ == "__main__":
    unittest.main()
