"""Replay the Lean lemmas and semantic review for a frozen formulation supplement."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(data):
    return sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def verify(problem, submission, statement, reference, lean):
    """Compare frozen input bytes and run the trusted proof when all three match."""
    cases = json.loads((ROOT / "profiles.json").read_bytes())
    entry = cases.get(problem)
    if entry is None:
        return {"stage": "unregistered_supplement"}
    pins = {
        "submission": digest(submission),
        "statement": digest(statement),
        "reference": digest(reference),
    }
    differences = [name for name, value in pins.items() if entry[name] != value]
    if differences:
        return {"stage": "unmatched_supplement", "mismatched": differences}
    proof = ROOT / (problem + ".lean")
    argument = ROOT / (problem + ".md")
    if digest(proof.read_bytes()) != entry["proof"] or digest(argument.read_bytes()) != entry["argument"]:
        raise ValueError(f"{problem}: reviewed source changed")
    version = subprocess.run([lean, "--version"], capture_output=True, text=True,
                             check=True, timeout=15).stdout
    if not re.search(r"\bversion 4\.8\.0\b", version):
        raise ValueError(f"{problem}: use Lean 4.8.0")
    with tempfile.TemporaryDirectory(prefix="ortopia-supplement-") as temp:
        process = subprocess.run(
            [lean, "-M=2048", str(proof)], cwd=temp, capture_output=True,
            text=True, encoding="utf-8", timeout=180,
        )
    log = process.stdout + process.stderr
    if process.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log:
        raise RuntimeError(f"{problem}: Lean verification failed\n{log[-1800:]}")
    seen = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        seen[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        seen[name] = set()
    for theorem in entry["theorems"]:
        if theorem not in seen or not seen[theorem] <= AXIOMS:
            raise ValueError(f"{problem}: unverified theorem {theorem}")
    return {
        "stage": "lean_and_local_mathematical_review", "whole": entry["verdict"],
        "inputs": pins, "proof_sha256": entry["proof"], "argument_sha256": entry["argument"],
        "theorems": entry["theorems"], "finding": entry["finding"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem")
    for item in ["submission", "statement", "reference"]:
        parser.add_argument(item, type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    evidence = verify(args.problem, args.submission.read_bytes(), args.statement.read_bytes(),
                      args.reference.read_bytes(), args.lean)
    print(json.dumps(evidence, ensure_ascii=False, indent=2))
