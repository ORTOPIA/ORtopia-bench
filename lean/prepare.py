"""Export the checker and its reviewed sources without changing the working tree."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Last paper revision matching the current Lean catalogue, including clinic and dispatch.
REFERENCE = "cbaa294fda349fb3542107937ab6395228ea0a23"
BASE = ":(glob)optimization_problem_sets/*/*/"
FILES = [
    "tools/generators/problem_index.json",
    BASE + "lean/**",
    BASE + "mathematical_model.tex",
    BASE + "problem_description/without_symbols/problem_statement_plain*.md",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="New output directory")
    dest = parser.parse_args().directory.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))

        def git(*args):
            return subprocess.check_output(
                ["git", "-c", "core.autocrlf=false", "-c", "core.sparseCheckout=false",
                 "--work-tree=" + str(dest), *args], cwd=ROOT, env=env,
            ).decode().strip()

        head = git("rev-parse", "--verify", "HEAD")
        try:
            git("cat-file", "-e", REFERENCE + "^{commit}")
        except subprocess.CalledProcessError:
            parser.error("Missing reviewed revision. Use a clone with history or git fetch origin " + REFERENCE)
        dest.mkdir(parents=True, exist_ok=False)
        for rev, paths in [(head, ["lean"]), (REFERENCE, FILES)]:
            git("restore", "--source=" + rev, "--worktree", "--ignore-skip-worktree-bits", "--", *paths)
    print(f"Checker {head}\nReviewed references {REFERENCE}\nReady in {dest}")


if __name__ == "__main__":
    main()
