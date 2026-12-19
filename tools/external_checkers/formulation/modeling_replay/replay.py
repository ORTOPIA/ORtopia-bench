"""Rebuild registered mathematical modeling proofs with Lean 4.8 and mathlib."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",
    re.M,
)


def registry(name):
    return json.loads((ROOT / name).read_bytes())


def checked_bytes(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Source digest mismatch for {path.name}")
    return data


def mathlib_path(root, build):
    paths = [
        root / ".lake/build/lib",
        *sorted(root.glob(".lake/packages/*/.lake/build/lib")),
    ]
    if not (paths[0] / "Mathlib.olean").is_file():
        raise ValueError("Expected a compiled mathlib4 v4.8.0 checkout")
    return os.pathsep.join(str(p.resolve()) for p in [build, *paths])


def run_lean(lean, args, build, search):
    result = subprocess.run(
        [lean, "-j1", *args],
        cwd=build,
        env={**os.environ, "LEAN_PATH": search},
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=600,
    )
    log = result.stdout + result.stderr
    if result.returncode or "sorryAx" in log or "declaration uses 'sorry'" in log:
        raise ValueError(f"Lean rejected {args[-1]}\n{log}")
    return log


def verify_targets(log, targets):
    if not targets:
        raise ValueError("No registered theorem")
    seen = {}
    for name, raw in AXIOM_LINE.findall(log):
        deps = {v.strip() for v in raw.split(",") if v.strip()}
        if deps - ALLOWED_AXIOMS:
            raise ValueError(
                f"Unexpected dependency of {name}: {sorted(deps - ALLOWED_AXIOMS)}"
            )
        seen[name] = sorted(deps)
    missing = set(targets) - seen.keys()
    if missing:
        raise ValueError(f"Missing axiom report for {sorted(missing)}")
    return {name: seen[name] for name in targets}


def bound_topic(args, record):
    if not args.submission:
        if args.statement or args.reference or args.instance_root:
            raise ValueError(
                "Binding requires a submission, statement and reference together"
            )
        return record["targets"]
    if not args.statement or not args.reference:
        raise ValueError("Supply --statement and --reference with --submission")
    digest = hashlib.sha256(args.submission.read_bytes()).hexdigest()
    binding = registry("topic_bindings.json").get(digest)
    if not binding or binding["problem"] != args.case:
        raise ValueError(
            "There is no reviewed transcription for these submission bytes and topic"
        )
    checked_bytes(args.statement, binding["statement"])
    checked_bytes(args.reference, binding["reference"])
    for witness in binding.get("witnesses", []):
        if not args.instance_root:
            raise ValueError("This binding also requires --instance-root")
        checked_bytes(args.instance_root / witness["file"], witness["sha256"])
    return binding["targets"]


def verify(args):
    lean_path = shutil.which(args.lean)
    if not lean_path:
        raise ValueError(f"Cannot find Lean executable: {args.lean}")
    args.lean = str(Path(lean_path).resolve())
    version = subprocess.check_output(
        [args.lean, "--version"], encoding="utf-8"
    ).strip()
    if not re.search(r"\bversion 4\.8\.0\b", version):
        raise ValueError(f"Expected Lean 4.8.0, got {version}")
    if args.archive:
        if any((args.submission, args.statement, args.reference, args.instance_root)):
            raise ValueError("The archive supplies its registered source inputs")
        record = registry("archive_bindings.json")[args.case]
        folder = args.archive / "inputs" / args.case
        for filename, key in [
            ("statement.md", "statement"),
            ("reference.tex", "reference"),
            ("formulation.json", "candidate"),
        ]:
            checked_bytes(folder / filename, record[key])
        source = checked_bytes(args.archive / record["file"], record["sha256"])
        dependencies = [
            (dep["module"], checked_bytes(args.archive / dep["file"], dep["sha256"]))
            for dep in record["dependencies"]
        ]
        targets = record["targets"]
    else:
        record = registry("modules.json")[args.case]
        source = checked_bytes(ROOT / record["file"], record["sha256"])
        dependencies = []
        if args.case in ("BusinessReformulation", "ObjectiveUnits"):
            judge = ROOT.parents[3] / "lean/lean_equivalence/ModelJudge.lean"
            model_judge = judge.read_bytes().replace(b"\r\n", b"\n")
            if (
                hashlib.sha256(model_judge).hexdigest()
                != "58ae8024092e81a989f5774be7ab914b73988e3f9268758932b4e31bc0d1988b"
            ):
                raise ValueError(
                    "The registered proof requires the matching ModelJudge source"
                )
            dependencies.append(("ModelJudge", model_judge))
        if args.case == "ObjectiveUnits":
            base = registry("modules.json")["BusinessReformulation"]
            dependencies.append(
                (
                    "BusinessReformulation",
                    checked_bytes(ROOT / base["file"], base["sha256"]),
                )
            )
        targets = bound_topic(args, record)
    with tempfile.TemporaryDirectory(prefix="ortopia-model-proof-") as scratch:
        build = Path(scratch)
        search = mathlib_path(args.mathlib, build)
        for module, data in dependencies:
            filename = module + ".lean"
            (build / filename).write_bytes(data)
            run_lean(args.lean, ["-o", module + ".olean", filename], build, search)
        trailer = "".join(f"\n#print axioms {name}" for name in targets)
        (build / "Reviewed.lean").write_bytes(source + (trailer + "\n").encode("utf-8"))
        log = run_lean(args.lean, ["Reviewed.lean"], build, search)
        return {
            "case": args.case,
            "lean": version,
            "source_sha256": record["sha256"],
            "bound_to_submission": bool(args.archive or args.submission),
            "theorems": verify_targets(log, targets),
        }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("case", help="Registered problem or lemma name")
    cli.add_argument("--lean", default="lean", help="Lean executable (4.8.0)")
    cli.add_argument(
        "--mathlib", type=Path, required=True, help="Built mathlib4 v4.8.0 checkout"
    )
    cli.add_argument(
        "--archive", type=Path, help="Original Harness226-Lean-20261208 directory"
    )
    cli.add_argument("--submission", type=Path)
    cli.add_argument("--statement", type=Path)
    cli.add_argument("--reference", type=Path)
    cli.add_argument(
        "--instance-root",
        type=Path,
        help="Problem release directory containing witness instances",
    )
    args = cli.parse_args()
    try:
        receipt = verify(args)
    except (KeyError, ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"Replay failed: {error}", file=sys.stderr)
        return 1
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
