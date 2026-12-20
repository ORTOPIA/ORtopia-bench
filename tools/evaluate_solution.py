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


def check(checker, instance, solution, timeout, options=()):
    tier, case = instance.parent.parent.name, instance.parent.name
    with tempfile.TemporaryDirectory(prefix="ortopia-check-") as temp:
        run = subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", str(checker), "--instance-file",
                              str(instance), "--scale", tier, "--case", case, "--solution", str(solution.resolve()), *options],
                             cwd=temp, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, timeout=timeout)
    if not run.stdout:
        raise ValueError(f"Checker exited with code {run.returncode} without a report")
    report = json.loads(run.stdout)
    passed = report["passed"]
    if type(passed) not in (bool, type(None)) or run.returncode != {True: 0, False: 1, None: 2}[passed]:
        raise ValueError("Inconsistent checker response")
    return report


def exact_scalar(value):
    """Preserve integers and rational objective values when comparing two records."""
    from fractions import Fraction
    import re
    if type(value) in (int, float):
        return Fraction(str(value)) if numeric(value) else None
    if isinstance(value, dict) and set(value) == {"numerator", "denominator"}:
        n, d = value["numerator"], value["denominator"]
        if type(n) is type(d) is int and d:
            return Fraction(n, d)
    if isinstance(value, str) and len(value) <= 200:
        value = value.strip()
        if re.fullmatch(r"[+-]?(?:\d+/[1-9]\d*|(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d{1,3})?)", value):
            return Fraction(value)
    return None


def scalar_json(q):
    if q.denominator == 1:
        return q.numerator
    return float(q)


def measure(report):
    if (report.get("feasibility_passed") is not True or report.get("objective_verified") is not True
            and report.get("verified_objective") is None
            or report.get("official_replay") is False or report.get("check_completed") is False
            or report.get("bound_type") or "bound" in str(report.get("objective_kind", "")).lower()):
        return None
    for name in ("objective_exact", "exact_objective", "exact_feasible_objective",
                 "exact_policy_value", "verified_objective"):
        value = exact_scalar(report.get(name))
        if value is not None:
            return value
    return None


def registered_score(instance, reference, report, recheck):
    """Never infer optimality from a filename alone or from a candidate's declared bounds."""
    if not reference.is_file():
        return None, "missing_optimum"
    ref = json.loads(reference.read_bytes())
    fingerprint = report["instance_sha256"] if report.get("line_endings_restored") else digest(instance)
    if ref.get("instance_sha256") != fingerprint:
        return None, "reference_input_mismatch"
    if ref.get("array_sha256"):
        archive = instance.with_name("data.npz")
        verified = report.get("array_sha256")
        if verified is None and archive.is_file():
            verified = digest(archive)
        if ref["array_sha256"] != verified:
            return None, "reference_array_mismatch"
    if ref.get("status", "optimal") != "optimal":
        return None, "not_an_optimal_reference"
    if report.get("objective_sense") and ref.get("objective_sense") not in (None, report["objective_sense"]):
        return None, "objective_sense_mismatch"
    optimum = exact_scalar(ref.get("objective_exact"))
    if optimum is None:
        optimum = exact_scalar(ref.get("objective_value"))
    if optimum is None and "decisions" in ref:
        # Empirical archives often contain decisions only. Re-evaluate the archived
        # decision under the same protocol; a failed or partial reference cannot score.
        other = recheck(reference)
        if (other.get("passed") is not True or other.get("instance_sha256") != fingerprint
                or other.get("optimality_passed") is False
                or other.get("scope") != report.get("scope")
                or other.get("objective_kind") != report.get("objective_kind")):
            return None, "reference_not_verified"
        optimum = exact_scalar(other.get("verified_optimum"))
        if optimum is not None:
            return optimum, "rechecked_registered_certificate"
        optimum = measure(other)
        if optimum is not None:
            if other.get("optimality_passed") is True:
                return optimum, "rechecked_registered_certificate"
            return optimum, "unproven_reference"
    if optimum is None:
        return None, "missing_scalar_optimum"
    if type(ref.get("objective_value")) is float and exact_scalar(ref.get("objective_exact")) is None:
        return optimum, "registered_rounded_optimum"
    return optimum, "registered_optimum"


def compare(instance, reference, report, recheck):
    score = {key: report.get(key) for key in (
        "format_passed", "instance_matched", "feasibility_passed", "objective_verified",
        "optimality_passed", "claim_verified")}
    score.update(objective=None, optimum=None, gap=None)
    if score["feasibility_passed"] is not True:
        return dict(score, optimality_passed=None, gap_reason="no_verified_feasible_decision")
    value = measure(report)
    if value is None:
        return dict(score, gap_reason="no_verified_scalar_objective")
    score["objective"] = scalar_json(value)
    if report.get("absolute_gap") is not None and exact_scalar(report["absolute_gap"]) not in (None, 0):
        return dict(score, gap_reason="certificate_has_residual_gap")
    optimum = exact_scalar(report.get("verified_optimum"))
    if optimum is None and report.get("optimal") is True:
        optimum = exact_scalar(report.get("original_optimum"))
    source = "independent_checker"
    if optimum is None and score["optimality_passed"] is True:
        optimum = value
    if optimum is None:
        try:
            optimum, source = registered_score(instance, reference, report, recheck)
        except (OSError, TypeError, ValueError, ArithmeticError, subprocess.SubprocessError):
            return dict(score, gap_reason="reference_check_incomplete")
        if optimum is None:
            return dict(score, gap_reason=source)
    if source == "unproven_reference":
        return dict(score, reference_value=scalar_json(optimum),
                    reference_source="rechecked_registered_decision",
                    gap_reason="reference_not_proven_optimal")
    direction = report.get("objective_sense")
    # Keep exact decisions exact. Only allow roundoff for real-valued comparisons.
    equal = value == optimum
    if not equal and (source == "registered_rounded_optimum" or
                      type(report.get("verified_optimum")) is float):
        equal = (value.denominator != 1 or optimum.denominator != 1) and float(value) == float(optimum)
    if not equal and not any(report.get(k) is not None for k in
                              ("objective_exact", "exact_objective", "exact_policy_value")):
        if value.denominator != 1 or optimum.denominator != 1:
            # Bound absolute drift too, so large objective magnitudes cannot hide whole units.
            equal = (optimum != 0 and value != 0 and abs(value - optimum) <= 1e-3
                     and math.isclose(value, optimum, abs_tol=1e-12, rel_tol=1e-11))
    if not equal and ((direction == "min" and value < optimum)
                      or (direction == "max" and value > optimum)):
        return dict(score, gap_reason="better_than_registered_optimum")
    if score["optimality_passed"] is False and equal:
        return dict(score, gap_reason="independent_optimality_check_failed")
    score.update(optimum=scalar_json(optimum), optimality_passed=equal, optimality_source=source)
    if source in ("registered_optimum", "registered_rounded_optimum"):
        ref = json.loads(reference.read_bytes())
        scope = ref.get("scope", ref.get("objective_scope"))
        if scope is not None:
            score["reference_scope"] = scope
    if report.get("optimality_claimed") and report["passed"] is True:
        score["claim_verified"] = equal
    if value == optimum:
        score["gap"] = 0.0
    elif optimum:
        score["gap"] = float(abs(value - optimum) / abs(optimum))
        if equal:
            score["equal_within_tolerance"] = True
    else:
        score["gap_reason"] = "zero_optimum"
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
    parser.add_argument("--strict", action="store_true", help="Require a registered instance")
    for option in ("empirical-dir", "oracle-file", "official-dir"):
        parser.add_argument("--" + option, type=Path, help="Supplemental instance data for the checker")
    args = parser.parse_args()
    options = ["--strict"] if args.strict else []
    for opt in ("empirical_dir", "oracle_file", "official_dir"):
        path = getattr(args, opt)
        if path is not None:
            options.extend(("--" + opt.replace("_", "-"), str(path.resolve())))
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
        def verify(path):
            return check(checker, instance, path, args.timeout, options)
        report = verify(args.solution)
        score = compare(instance, reference, report, verify)
        if score.get("optimality_source") is not None:
            report.update(optimality_passed=score["optimality_passed"], optimality_checked=True,
                          optimality_source=score["optimality_source"])
            if score.get("claim_verified") is not None:
                report["claim_verified"] = score["claim_verified"]
        result.update(score, passed=report["passed"], checker=report)
        text = json.dumps(result, ensure_ascii=False, allow_nan=False)
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError, OverflowError) as exc:
        text = json.dumps(dict(problem=args.problem, tier=args.tier, case=args.case, replayed=result["replayed"],
                               passed=None, feasibility_passed=None, optimality_passed=None,
                               gap=None, reason=str(exc)), ensure_ascii=False)
        result["passed"] = None
    sys.stdout.buffer.write((text + "\n").encode("utf8"))
    return {True: 0, False: 1, None: 2}[result["passed"]]


if __name__ == "__main__":
    sys.exit(main())

