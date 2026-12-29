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
    if isinstance(value, str) and len(value) <= 8192:
        value = value.strip()
        if re.fullmatch(r"[+-]?(?:\d+/[1-9]\d*|(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d{1,3})?)", value):
            return Fraction(value)
    return None


def scalar_json(q):
    if q.denominator == 1:
        return q.numerator
    return float(q)


def measure(report):
    """Use the checker's verified scalar, never a value from the submitted JSON."""
    if (report.get("feasibility_passed") is not True or report.get("instance_matched") is False
            or report.get("objective_verified") is False or report.get("official_replay") is False
            or report.get("check_completed") is False or report.get("bound_type")
            or "bound" in str(report.get("objective_kind", "")).lower()):
        return None
    if (report.get("objective_verified") is not True and report.get("verified_objective") is None
            and report.get("global_optimum_verified") is not True):
        return None
    for name in ("objective_exact", "exact_objective", "exact_feasible_objective",
                 "exact_policy_value", "verified_objective", "objective", "objective_value", "value"):
        value = exact_scalar(report.get(name))
        if value is not None:
            return value
    return None


def load_reference(instance, reference, report):
    """Read the registered case, including metadata stored separately from its decisions."""
    folder = reference.parent
    path = next((p for p in (reference, folder / "bounds.json", folder / "reference_solution.json")
                 if p.is_file()), None)
    proof = folder / "proof.json"
    if path is None and not proof.is_file():
        return None, None, None
    fingerprint = digest(instance)
    if report.get("line_endings_restored"):
        fingerprint = report["instance_sha256"]
    paired = (report.get("published_input_verified") is True
              and report.get("evaluation_input_verified") is True)
    checked_hash = (report.get("published_instance_sha256") if paired
                    else report.get("instance_sha256", fingerprint))
    if checked_hash != fingerprint:
        raise ValueError("reference_input_mismatch")

    def read(path):
        record = json.loads(path.read_bytes())
        if record.get("instance_sha256") != fingerprint:
            raise ValueError("reference_input_mismatch")
        if record.get("array_sha256"):
            archive = instance.with_name("data.npz")
            actual = report.get("published_array_sha256" if paired else "array_sha256")
            if actual is None and archive.is_file():
                actual = digest(archive)
            if actual != record["array_sha256"]:
                raise ValueError("reference_array_mismatch")
        return record

    ref = read(path) if path else {}
    meta = ref.get("benchmark")
    if meta is None and isinstance(ref.get("representation"), dict):
        meta = ref["representation"].get("benchmark")
    if meta is None and proof.is_file():
        meta = read(proof).get("benchmark")
    if meta is not None and not isinstance(meta, dict):
        raise ValueError("invalid_benchmark")
    # Treat older bounds files as optima only when every pair closes exactly.
    if (meta and meta.get("type") == "bounds"
            and meta.get("lower_bound") is not None and meta.get("upper_bound") is not None
            and all(lo == hi for lo, hi in component_pairs(meta["lower_bound"], meta["upper_bound"]))):
        meta = dict(meta, type="optimal", value=meta["lower_bound"])
    return path, ref, meta


def registered_score(instance, reference, report, recheck=None, *, loaded=None):
    """Return one comparison value, its status, the objective sense and the model scope."""
    path, ref, meta = loaded or load_reference(instance, reference, report)
    direction = report.get("objective_sense")
    if ref is None:
        return None, "missing_optimum", direction, None
    data = meta if meta is not None else ref
    sense = data.get("sense") or ref.get("objective_sense")
    if sense and direction and sense != direction:
        raise ValueError("objective_sense_mismatch")
    direction = sense or direction
    scope = data.get("scope") or ref.get("objective_scope") or ref.get("scope")
    # For P0458 a trajectory reward and an expected policy reward are
    # different quantities. Both expectations must be verified together.
    if (report.get("problem_id") == "P0458" and
            report.get("objective_scope") == "unconditional_online_policy"):
        if (report.get("policy_verified") is not True or report.get("passed") is not True
                or report.get("nonanticipativity_passed") is not True or direction != "max"):
            raise ValueError("unverified_policy_expectation")
        if data.get("type") == "reference":
            target = exact_scalar(report.get("reference_policy_exact"))
            if target is None:
                raise ValueError("unverified_policy_expectation")
            return target, "reference", direction, report["objective_scope"]
        if (data.get("type") != "optimal" or scope != report["objective_scope"]
                or exact_scalar(data.get("value")) is None):
            raise ValueError("unverified_policy_expectation")
    elif (report.get("problem_id") == "P0458" and scope == "unconditional_online_policy"):
        raise ValueError("objective_scope_mismatch")
    candidate_scope = report.get("objective_scope") or report.get("scope")
    if report.get("requires_explicit_objective_scope") is True and (not scope or not candidate_scope):
        raise ValueError("objective_scope_mismatch")
    if scope and candidate_scope and candidate_scope != scope:
        raise ValueError("objective_scope_mismatch")

    if meta is not None:
        kind = meta.get("type")
        if kind not in ("optimal", "bounds", "reference"):
            raise ValueError("invalid_benchmark")
        if kind == "optimal" and "value" in meta:
            raw = meta["value"]
            source = "registered_rounded_optimum" if type(raw) is float else "registered_optimum"
            return exact_scalar(raw), source, direction, scope
        if kind == "reference":
            return exact_scalar(meta.get("value")), "reference", direction, scope
        lo = exact_scalar(meta.get("lower_bound"))
        hi = exact_scalar(meta.get("upper_bound"))
        if lo is not None and hi is not None and lo > hi:
            raise ValueError("invalid_reference_interval")
        if kind == "optimal" and lo is not None and lo == hi:
            return lo, "registered_optimum", direction, scope
        if direction not in ("min", "max"):
            return None, "no_scalar_reference", direction, scope
        # A bound supplies the gap denominator, never a proof about the candidate.
        return (lo if direction == "min" else hi), "reference", direction, scope

    # Compatibility with earlier downloads that predate benchmark metadata.
    if path != reference or ref.get("status", "optimal") != "optimal":
        return None, "not_an_optimal_reference", direction, scope
    optimum = exact_scalar(ref.get("objective_exact"))
    source = "registered_optimum"
    if optimum is None:
        optimum = exact_scalar(ref.get("objective_value"))
        if type(ref.get("objective_value")) is float:
            source = "registered_rounded_optimum"
    if optimum is None and "decisions" in ref and recheck is not None:
        other = recheck(reference)
        if (other.get("passed") is not True or other.get("instance_sha256") != ref["instance_sha256"]
                or other.get("optimality_passed") is False or other.get("scope") != report.get("scope")
                or other.get("objective_kind") != report.get("objective_kind")):
            raise ValueError("reference_not_verified")
        optimum = exact_scalar(other.get("verified_optimum"))
        if optimum is None:
            optimum = measure(other)
            if other.get("optimality_passed") is not True:
                return optimum, "reference", direction, scope
        source = "rechecked_registered_certificate"
    return optimum, source, direction, scope


def relative_distance(value, target):
    if value == target:
        return 0.0
    return float(abs(value - target) / abs(target)) if target else None


def component_pairs(actual, targets):
    """Match named environments and ordered vectors without dropping any objective."""
    if isinstance(targets, dict) and exact_scalar(targets) is None:
        if not targets or not isinstance(actual, dict) or actual.keys() != targets.keys():
            raise ValueError("component_mismatch")
        for key, target in targets.items():
            yield from component_pairs(actual[key], target)
    elif isinstance(targets, list):
        if not targets or not isinstance(actual, list) or len(actual) != len(targets):
            raise ValueError("component_mismatch")
        for x, y in zip(actual, targets):
            yield from component_pairs(x, y)
    else:
        value, target = exact_scalar(actual), exact_scalar(targets)
        if value is None or target is None:
            raise ValueError("non_numeric_component")
        yield value, target


def narrow_bounds(meta, direction):
    """The widest component must be strictly below 1%, using exact arithmetic."""
    if not meta or meta.get("type") != "bounds" or direction not in ("min", "max"):
        return False
    if "lower_bound" not in meta or "upper_bound" not in meta:
        return False
    pairs = component_pairs(meta["lower_bound"], meta["upper_bound"])
    return all(lo <= hi and (lo == hi or 100 * (hi - lo) < max(abs(lo), abs(hi)))
               for lo, hi in pairs)


def within_float_roundoff(report, meta, target):
    """Only registered cases can allow a few units of float roundoff on replay."""
    ulps = meta.get("objective_tolerance_ulps")
    result = report.get("verified_objective")
    if type(ulps) is not int or ulps <= 0 or type(result) is not float:
        return False
    if any(report.get(k) is not None for k in
           ("objective_exact", "exact_objective", "exact_feasible_objective", "exact_policy_value")):
        return False
    threshold = float(target)
    return abs(result - threshold) <= ulps * math.ulp(threshold)


def meets_reference(value, reference, direction):
    """Return whether a feasible objective meets or improves a reference value."""
    if direction == "max":
        return value >= reference
    if direction == "min":
        return value <= reference
    return None


def structured_score(score, report, meta, target, direction, *, narrow=False):
    """Handle verified policies, vectors, estimates and enclosures separately."""
    if not meta or report.get("passed") is not True or report.get("check_completed") is False:
        return None
    pid = report.get("problem_id")
    if (report.get("verified_policy_match") is True and meta.get("type") == "optimal"
            and report.get("optimality_checked") is True and report.get("optimality_passed") is True):
        return dict(score, gap=0.0, gap_kind="certified_policy")
    if (pid == "P0019" and meta.get("sense") == "pathwise_vector"
            and report.get("pathwise_verified") is True):
        distance = exact_scalar(report.get("pathwise_gap_max"))
        if distance is not None and distance >= 0:
            return dict(score, gap=float(distance), gap_kind="max_pathwise")
    components = report.get("verified_components")
    interval = report.get("verified_objective_interval")
    if report.get("objective_verified") is True:
        data = report.get("evaluation")
        if pid in ("P0511", "P0518") and isinstance(data, dict) and "catalog_revenues" not in report:
            components = data
        elif pid in ("P0514", "P0516") and isinstance(data, dict) and "environments" in data:
            components = {str(i): item["value"] for i, item in enumerate(data["environments"])}
        elif pid == "P0519" and isinstance(data, dict):
            interval = data.get("interval_exact")
    if components is not None:
        if narrow:
            if report.get("objective_verified") is False:
                return dict(score, bound_reason="unverified_components")
            pairs = list(component_pairs(components, target))
            return dict(score, bound_passed=all(meets_reference(x, y, direction) for x, y in pairs))
        targets = meta.get("value")
        if meta.get("type") == "bounds" and direction in ("min", "max"):
            targets = meta.get("lower_bound" if direction == "min" else "upper_bound")
        if pid == "P0482" and report.get("paired_component_targets") is not None:
            # Closed-loop control changes the initial state at the next window.
            targets = report["paired_component_targets"]
        if not isinstance(targets, (dict, list)):
            raise ValueError("missing_component_reference")
        pairs = list(component_pairs(components, targets))
        if (meta.get("type") == "optimal" and report.get("objective_verified") is True
                and score.get("optimality_passed") is not False
                and meta.get("lower_bound") is not None and meta.get("upper_bound") is not None
                and all(a == b for a, b in component_pairs(meta["lower_bound"], meta["upper_bound"]))):
            score.update(optimality_passed=all(x == y for x, y in pairs),
                         optimality_source="registered_optimum", optimum=targets)
        gaps = [relative_distance(x, y) for x, y in pairs]
        if None in gaps:
            return dict(score, gap_reason="zero_component_reference")
        score.update(gap=max(gaps), gap_kind="max_component")
        if meta.get("type") == "reference":
            # Non-ordered objectives have no scalar direction of improvement.
            # Compare the verified equilibrium or branch values component by component.
            if report.get("scale") == "real" and (
                (pid == "P0475" and direction == "equilibrium" and meta.get("comparison") == "equilibrium")
                or (pid == "P0495" and direction == "multi" and meta.get("comparison") == "by_branch")
            ):
                return dict(score, reference_passed=all(
                    x == y for x, y in component_pairs(components, targets)
                ))
            score["reference_passed"] = all(
                meets_reference(x, y, direction)
                for x, y in component_pairs(components, targets)
            )
        return score
    if target is None:
        return None
    if narrow:
        target = exact_scalar(target)
        if target is None:
            return dict(score, bound_reason="missing_components")
    estimate = exact_scalar(report.get("verified_estimate"))
    if estimate is not None:
        if pid == "P0524":
            # A sample mean is not a population bound or a proof of attainment.
            ci = report.get("estimated_confidence_interval_99")
            score.update(objective_estimate=scalar_json(estimate),
                         estimate_verified=report.get("estimate_verified"),
                         estimated_confidence_interval_99=ci)
            if narrow:
                return dict(score, bound_passed=None, bound_reason="population_estimate_only")
            return dict(score, gap_kind="sample_mean", reference_value=scalar_json(target),
                        gap=relative_distance(estimate, target), reference_passed=None,
                        reference_reason="population_estimate_only")
        if narrow:
            return dict(score, objective_estimate=scalar_json(estimate),
                        bound_passed=meets_reference(estimate, target, direction))
        score.update(objective_estimate=scalar_json(estimate), gap_kind="sample_mean")
        result = estimate
    else:
        if interval is None:
            # Only these adapters prove a one-sided guarantee for a feasible policy.
            kind = report.get("objective_kind")
            if (pid, kind) in {("P0506", "feasible_upper_bound"),
                                ("P0467", "policy_cost_upper_bound"),
                                ("P0469", "worst_regret_upper_bound")}:
                interval = [None, report.get("objective")]
            elif (pid, kind) in {("P0508", "feasible_lower_bound"),
                                  ("P0450", "policy_reward_lower_bound"),
                                  ("P0468", "policy_reward_lower_bound"),
                                  ("P0472", "contract_profit_lower_bound")}:
                interval = [report.get("objective"), None]
            elif pid == "P0507" and kind == "policy_upper_bound":
                interval = [None, report.get("value")]
        if interval is None:
            return None
        if not isinstance(interval, (tuple, list)) or len(interval) != 2:
            raise ValueError("invalid_policy_interval")
        lo, hi = map(exact_scalar, interval)
        if any(v is not None and q is None for v, q in zip(interval, (lo, hi))):
            raise ValueError("invalid_policy_interval")
        if lo is not None and hi is not None and lo > hi:
            raise ValueError("invalid_policy_interval")
        if narrow:
            # Equality at the worst endpoint suffices. A straddling interval is inconclusive.
            worst, best = (lo, hi) if direction == "max" else (hi, lo)
            if worst is not None and meets_reference(worst, target, direction):
                return dict(score, bound_passed=True)
            if best is not None and not meets_reference(best, target, direction):
                return dict(score, bound_passed=False)
            return dict(score, bound_reason="inconclusive_interval")
        if lo is not None and hi is not None:
            result = max((lo, hi), key=lambda x: abs(x - target))
        else:
            result = hi if direction == "min" else lo if direction == "max" else None
            if result is None or meta.get("type") == "reference":
                if result is None:
                    return dict(score, gap_reason="incomparable_policy_interval")
                score["reference_passed"] = meets_reference(result, target, direction)
                return dict(score, gap_reason="incomparable_policy_interval")
        score.update(gap_kind="conservative")
    score["reference_value"] = scalar_json(target)
    score["gap"] = relative_distance(result, target)
    if meta.get("type") == "reference":
        score["reference_passed"] = meets_reference(result, target, direction)
    if score["gap"] is None:
        score.update(gap_reason="zero_reference", absolute_gap=scalar_json(abs(result - target)))
    return score


def compare(instance, reference, report, recheck=None):
    score = {key: report.get(key) for key in (
        "format_passed", "instance_matched", "feasibility_passed", "objective_verified",
        "optimality_passed", "claim_verified")}
    score.update(objective=None, optimum=None, gap=None)
    if score["feasibility_passed"] is not True or score["instance_matched"] is False:
        return dict(score, optimality_passed=None, gap_reason="no_verified_feasible_decision")
    value = measure(report)
    if value is not None:
        score["objective"] = scalar_json(value)
    try:
        loaded = load_reference(instance, reference, report)
        target, source, direction, scope = registered_score(
            instance, reference, report, recheck, loaded=loaded)
        meta = loaded[2]
        if narrow_bounds(meta, direction):
            threshold = meta["lower_bound" if direction == "max" else "upper_bound"]
            score.update(bound_passed=None, reference_value=threshold)
            if (report.get("passed") is not True or report.get("check_completed") is False
                    or report.get("format_passed") is False or report.get("official_replay") is False):
                return dict(score, bound_reason="unverified_result")
            limit = exact_scalar(threshold)
            if limit is not None:
                score["reference_value"] = scalar_json(limit)
                if value is not None:
                    # Some discrete timetables accumulate floating-point waiting times.
                    # Restore their objective grid only for a rounded checker value.
                    scale = meta.get("objective_scale")
                    if (type(scale) is int and scale > 0
                            and type(report.get("verified_objective")) is float
                            and not any(report.get(k) is not None for k in
                                        ("objective_exact", "exact_objective", "exact_feasible_objective",
                                         "exact_policy_value"))):
                        value = round(value * scale) / exact_scalar(scale)
                        score["objective"] = scalar_json(value)
                    if value != limit and within_float_roundoff(report, meta, limit):
                        return dict(score, bound_passed=True, equal_within_tolerance=True)
                    return dict(score, bound_passed=meets_reference(value, limit, direction))
            extra = structured_score(score, report, meta, threshold, direction, narrow=True)
            if extra is not None:
                return extra
            return dict(score, bound_reason="no_verified_objective")
        if value is None:
            extra = structured_score(score, report, loaded[2], target, direction)
            if extra is not None:
                return extra
            reason = ("supplemental_data_required" if report.get("scoring_requires_private_input")
                      else "no_verified_scalar_objective")
            return dict(score, gap_reason=reason)
    except (OSError, KeyError, TypeError, ValueError, ArithmeticError, subprocess.SubprocessError) as exc:
        reason = str(exc) if type(exc) is ValueError else "reference_check_incomplete"
        if "bound_passed" in score:
            return dict(score, bound_reason=reason)
        return dict(score, gap_reason=reason)
    certified = exact_scalar(report.get("verified_optimum"))
    if certified is None and report.get("optimal") is True:
        certified = exact_scalar(report.get("original_optimum"))
    if certified is not None and (target is None or source == "reference"):
        target, source = certified, "independent_checker"
        scope = report.get("objective_scope")
    if target is None:
        reason = "missing_optimum" if source == "missing_optimum" else "no_scalar_reference"
        return dict(score, gap_reason=reason)

    if source == "reference":
        if scope == "unconditional_online_policy":
            score.update(reference_scope=scope, gap_kind="expected_reward")
        score["reference_value"] = scalar_json(target)
        if meta and meta.get("type") == "reference":
            score["reference_passed"] = meets_reference(value, target, direction)
    else:
        score["optimum"] = scalar_json(target)
        equal = value == target
        if not equal and meta and "objective_tolerance_ulps" in meta:
            equal = within_float_roundoff(report, meta, target)
            if equal:
                # Keep the raw objective in the report, but score a numerical tie as zero gap.
                score["equal_within_tolerance"] = True
                value = target
        elif not equal and (value.denominator != 1 or target.denominator != 1):
            if source == "registered_rounded_optimum" or type(report.get("verified_optimum")) is float:
                equal = float(value) == float(target)
            if not equal and not any(report.get(k) is not None for k in
                                     ("objective_exact", "exact_objective", "exact_feasible_objective",
                                      "exact_policy_value")):
                equal = (target != 0 and value != 0 and abs(value - target) <= 1e-3
                         and math.isclose(value, target, abs_tol=1e-12, rel_tol=1e-11))
        if not equal and ((direction == "min" and value < target)
                          or (direction == "max" and value > target)):
            return dict(score, gap_reason="better_than_registered_optimum")
        if score["optimality_passed"] is not False:
            score.update(optimality_passed=equal, optimality_source=source)
            if report.get("optimality_claimed") and report.get("passed") is True:
                score["claim_verified"] = equal
        if equal and value != target:
            score["equal_within_tolerance"] = True
        if scope is not None:
            score["reference_scope"] = scope

    score["gap"] = relative_distance(value, target)
    if score["gap"] is None:
        score["absolute_gap"] = scalar_json(abs(value - target))
        score["gap_reason"] = "zero_optimum" if source != "reference" else "zero_reference"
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
    parser.add_argument("--policy-solver", type=Path,
                        help="Replay a trusted P0458 policy against a saved answer. No sandbox.")
    parser.add_argument("--timeout", type=int, help="Optional time limit in seconds per subprocess")
    parser.add_argument("--strict", action="store_true", help="Require a registered instance")
    for option in ("empirical-dir", "oracle-file", "official-dir"):
        parser.add_argument("--" + option, type=Path, help="Supplemental instance data for the checker")
    parser.add_argument("--verify-fixed", action="store_true", help="Check omitted columns only if the model proves them fixed at zero")
    parser.add_argument("--name-map", type=Path, help="Candidate variable or field mapping JSON")
    parser.add_argument("--strict-names", action="store_true", help="Disable automatic spelling aliases on the candidate")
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
    online = args.problem == "P0458" and args.tier in ("small", "medium")
    if args.policy_solver and (not online or args.solver):
        parser.error("--policy-solver requires a saved P0458 small/medium solution without --solver")
    if online and (args.solver or args.policy_solver) and args.timeout is None:
        args.timeout = 3600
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
        # A registered reference has its own names and must not inherit candidate rules.
        candidate_options = list(options)
        if online and (args.solver or args.policy_solver):
            candidate_options.extend(("--policy-solver", str((args.solver or args.policy_solver).resolve()),
                                      "--policy-timeout", str(args.timeout)))
        if args.name_map is not None:
            candidate_options.extend(("--name-map", str(args.name_map.resolve())))
        if args.strict_names:
            candidate_options.append("--strict-names")
        if args.verify_fixed:
            candidate_options.append("--verify-fixed")
        report = check(checker, instance, args.solution, args.timeout, candidate_options)
        if online and report.get("policy_solver_sha256"):
            result["policy_replayed"] = True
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

