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
        timeout=3600,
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
    modules = json.loads((ROOT / "modules.json").read_bytes())
    record = modules[args.case]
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
        base = modules["BusinessReformulation"]
        dependencies.append(
            (
                "BusinessReformulation",
                checked_bytes(ROOT / base["file"], base["sha256"]),
            )
        )
    targets = record["targets"]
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
            "theorems": verify_targets(log, targets),
        }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("case", help="Registered problem or lemma name")
    cli.add_argument("--lean", default="lean", help="Lean executable (4.8.0)")
    cli.add_argument(
        "--mathlib", type=Path, required=True, help="Built mathlib4 v4.8.0 checkout"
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
