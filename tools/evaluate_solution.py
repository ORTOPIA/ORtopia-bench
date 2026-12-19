"""Check a saved solution or replay a trusted single-file Python solver, then check its output."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def numeric(x):
    return type(x) in (int, float) and math.isfinite(x)


def replay(script, instance, solution, timeout):
    # A clean working directory keeps old outputs out of the run. It is not a sandbox.
    if solution.exists():
        raise ValueError("Choose a new --solution file for replay")
    with tempfile.TemporaryDirectory(prefix="ortopia-replay-") as temp:
        work = Path(temp)
        shutil.copytree(instance.parent, work / "input")
        shutil.copyfile(script, work / "solver.py")
        env = os.environ.copy()
        if timeout is not None:
            env["ORTOPIA_SECONDS_LEFT"] = str(timeout)
        subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", "solver.py", "input/instance.json", "answer.json"],
                       cwd=work, env=env, timeout=timeout, check=True, stdin=subprocess.DEVNULL, stdout=sys.stderr)
        output = work / "answer.json"
        if output.is_symlink() or not output.is_file():
            raise ValueError("Solver must write a regular JSON file to the requested output path")
        solution.parent.mkdir(parents=True, exist_ok=True)
        with output.open("rb") as src, solution.open("xb") as dest:
            shutil.copyfileobj(src, dest)


def check(checker, instance, solution, timeout):
    tier, case = instance.parent.parent.name, instance.parent.name
    with tempfile.TemporaryDirectory(prefix="ortopia-check-") as temp:
        run = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(checker), "--instance-file",
                              str(instance), "--scale", tier, "--case", case, "--solution", str(solution.resolve())],
                             cwd=temp, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, timeout=timeout)
    if not run.stdout:
        raise ValueError(f"Checker exited with code {run.returncode} without a report")
    report = json.loads(run.stdout)
    passed = report["passed"]
    if type(passed) not in (bool, type(None)) or run.returncode != {True: 0, False: 1, None: 2}[passed]:
        raise ValueError("Inconsistent checker response")
    return report


def compare(instance, reference, report):
    """Use the independent checker's numeric result and an instance-bound optimum only."""
    score = {"objective": None, "optimum": None, "gap": None}
    if report["passed"] is not True:
        return score
    value = report.get("objective", report.get("value"))
    if not numeric(value):
        return dict(score, reason="missing_verified_objective")
    kind = str(report.get("objective_kind", "")).lower().replace(" ", "_")
    if kind.endswith(("lower_bound", "upper_bound")) or report.get("bound_type"):
        return dict(score, reason="verified_bound_only")
    score["objective"] = value
    if not reference.is_file():
        return dict(score, reason="missing_optimum")
    ref = json.loads(reference.read_bytes())
    # The checker can restore Git line endings only if the result matches a registered hash.
    fingerprint = report["instance_sha256"] if report.get("line_endings_restored") else digest(instance)
    if ref.get("instance_sha256") != fingerprint:
        return dict(score, reason="reference_input_mismatch")
    if ref.get("array_sha256") and ref["array_sha256"] != digest(instance.with_name("data.npz")):
        return dict(score, reason="reference_array_mismatch")
    optimum = ref.get("objective_value")
    if ref.get("status", "optimal") != "optimal" or not numeric(optimum):
        return dict(score, reason="missing_optimum")
    if report.get("objective_sense") and ref.get("objective_sense") not in (None, report["objective_sense"]):
        return dict(score, reason="objective_sense_mismatch")
    score["optimum"] = optimum
    scope = ref.get("scope", ref.get("objective_scope"))
    if scope is not None:
        score["reference_scope"] = scope
    if optimum == 0 and value != 0:
        return dict(score, reason="zero_optimum")
    gap = 0.0 if value == optimum else abs(value - optimum) / abs(optimum)
    if not math.isfinite(gap):
        return dict(score, reason="gap_out_of_range")
    score["gap"] = gap
    return score


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", help="Problem ID, e.g. P0543")
    parser.add_argument("tier", choices=("small", "medium", "large", "real"))
    parser.add_argument("case", help="Instance directory name, e.g. I001")
    parser.add_argument("--solution", type=Path, required=True,
                        help="Existing answer to check, or a NEW output path with --solver")
    parser.add_argument("--solver", type=Path,
                        help="Replay a trusted Python file accepting INSTANCE_JSON OUTPUT_JSON. No sandbox.")
    parser.add_argument("--timeout", type=int, help="Optional time limit in seconds per subprocess")
    args = parser.parse_args()
    index = json.loads((ROOT / "tools/generators/problem_index.json").read_bytes())
    if args.problem not in index:
        parser.error("Unknown problem ID")
    if args.timeout is not None and args.timeout < 1:
        parser.error("--timeout must be positive")
    folder = ROOT / index[args.problem]
    cases = folder / "data_instances" / args.tier
    if not cases.is_dir() or args.case not in {p.name for p in cases.iterdir() if p.is_dir()}:
        parser.error("Unknown case for this problem and tier. Check the data_instances directory")
    instance = cases / args.case / "instance.json"
    checker = folder / "solver_code/check_feasibility.py"
    reference = folder / "solutions" / args.tier / args.case / "optimal_solution.json"
    result = {"problem": args.problem, "tier": args.tier, "case": args.case,
              "replayed": False, "passed": None, "gap": None}
    try:
        if not checker.is_file() or not instance.is_file():
            raise ValueError("Missing problem checker or input. Use the repository with the requested instance")
        if args.solver:
            if args.solution.resolve().is_relative_to((ROOT / "optimization_problem_sets").resolve()):
                raise ValueError("Save replay outputs outside the benchmark problem directories")
            replay(args.solver, instance, args.solution, args.timeout)
            result["replayed"] = True
        if not args.solution.is_file():
            raise ValueError("Missing solution file")
        report = check(checker, instance, args.solution, args.timeout)
        result.update(compare(instance, reference, report), passed=report["passed"], checker=report)
        text = json.dumps(result, ensure_ascii=False, allow_nan=False)
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError, OverflowError) as exc:
        text = json.dumps(dict(problem=args.problem, tier=args.tier, case=args.case, replayed=result["replayed"],
                               passed=None, gap=None, reason=str(exc)), ensure_ascii=False)
        result["passed"] = None
    sys.stdout.buffer.write((text + "\n").encode("utf8"))
    return {True: 0, False: 1, None: 2}[result["passed"]]


if __name__ == "__main__":
    sys.exit(main())
