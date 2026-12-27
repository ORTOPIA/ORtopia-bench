"""Run the registered per-paper feasibility and objective checks."""

from pathlib import Path
import sys
from types import SimpleNamespace


def _candidate(runtime, row, solution):
    data = runtime.read(solution)
    fingerprint = row["files"]["instance.json"]
    if "instance_sha256" in data:
        runtime.require(
            data["instance_sha256"] == fingerprint, "Candidate refers to a different instance"
        )
    if "objective_value" not in data:
        return data
    if "value" in data:
        raise ValueError("Choose one candidate format, value or objective_value")
    if (
        "sense" not in data
        and "objective_sense" not in data
        and ("scope" not in data or "instance_sha256" not in data)
    ):
        raise ValueError("Missing objective sense or archive identity")

    # Public solutions split the native certificate into a witness and proof.
    value = data["objective_value"]
    runtime.require(data.get("objective_sense", "max") == "max", "Wrong objective sense")
    runtime.require(data.get("scope", "finite_instance") == "finite_instance", "Wrong claim scope")
    runtime.require(data.get("status", "optimal") == "optimal", "Wrong solution status")
    metadata = {}
    # A compact public certificate can use the matching archived proof only.
    # Never consult files adjacent to an arbitrary submission.
    archive = runtime.ROOT / "solutions" / row["tier"] / row["id"]
    proof_file = archive / "proof.json"
    ref = archive / "optimal_solution.json"
    if (
        proof_file.is_file()
        and ref.is_file()
        and runtime.json_hash(data) == runtime.json_hash(runtime.read(ref))
    ):
        metadata = runtime.read(proof_file)
        runtime.require(
            metadata.get("instance_sha256", fingerprint) == fingerprint,
            "Proof refers to a different instance",
        )
        runtime.require(metadata.get("sense", "max") == "max", "Wrong proof sense")
    bounds = data.get("objective_interval")
    if bounds is None:
        bounds = (metadata.get("lower_bound", value), metadata.get("upper_bound", value))
    low, high = bounds
    candidate = {
        "sense": "max",
        "claim": "finite_optimal",
        "value": value,
        "lower_bound": low,
        "upper_bound": high,
        "witness": data["witness"],
    }
    for key, expected in candidate.items():
        if key in data:
            runtime.require(data[key] == expected, f"Inconsistent candidate field: {key}")
    return candidate


def _verify_claims(candidate):
    import math

    w = candidate["witness"]
    if not isinstance(w, dict) or not w:
        raise ValueError("A nonempty witness is required")
    if candidate["sense"] != "max":
        raise ValueError("Expected sense=max")
    if candidate["claim"] not in ("finite_optimal", "feasible"):
        raise ValueError("Expected claim=feasible or finite_optimal")
    for key in ("value", "lower_bound", "upper_bound"):
        if key != "value" and candidate["claim"] == "feasible" and candidate.get(key) is None:
            candidate[key] = None
            continue
        num = candidate[key]
        if type(num) not in (int, float) or not math.isfinite(num):
            raise ValueError("Expected a finite numeric " + key)
    if candidate.get("objective_sense", "max") != "max":
        raise ValueError("Inconsistent objective_sense")
    if candidate.get("scope", "finite_instance") != "finite_instance":
        raise ValueError("Inconsistent objective scope")
    if candidate.get("status", "feasible") not in ("feasible", "optimal"):
        raise ValueError("Inconsistent candidate status")
    if "objective" in candidate and candidate["objective"] != candidate["value"]:
        raise ValueError("Conflicting objective fields")
    if "objective_interval" in candidate and candidate["objective_interval"] != [
        candidate["lower_bound"],
        candidate["upper_bound"],
    ]:
        raise ValueError("Conflicting objective interval")


def _submitted_mix(problem, candidate):
    # The seven-state format includes the initial belief in addition to
    # six reset beliefs. It is a legal stationary strategy even when its
    # stopping-horizon value and the uniform game value differ.
    w = candidate["witness"]
    denom, policy = w["stationary_denominator"], w["stationary"]
    if type(denom) is not int or denom <= 0 or type(policy) is not list or len(policy) != 7:
        raise ValueError("Invalid stationary denominator or number of beliefs")
    for i, pair in enumerate(policy):
        if type(pair) is dict:
            if set(pair)=={"x","y"}:
                pair = [pair["x"],pair["y"]]
            elif set(pair)=={"row","column"}:
                pair = [pair["row"],pair["column"]]
        if type(pair) is not list or len(pair)!=2:
            raise ValueError("Expected a pair of row and column strategies")
        for dist, size in zip(pair,(3,2)):
            if type(dist) is not list or len(dist)!=size or any(type(v) is not int for v in dist):
                raise ValueError("Incorrect number of pure actions or nonintegral weights")
            if min(dist)<0 or sum(dist)!=denom:
                return dict(passed=False, feasibility_passed=False, reason=f"Invalid probabilities at belief {i}")
    return dict(passed=None, feasibility_passed=True, objective_verified=False,
                optimality_passed=None, category="policy_only",
                verification_scope="Stationary mixed actions at initial and all six reset beliefs",
                reason="Legal stationary strategies. The uniform value is not a verified finite-horizon objective.")


def _assess(problem, candidate):
    from verify import verify

    # This compact rule is itself a decision-and-proof certificate.
    policy = dict(candidate, claim="finite_optimal")
    report = verify(problem, policy, [])
    if report.get("passed") is not True:
        issues = report.get("issues") or ["Decision certificate failed verification"]
        return dict(
            passed=False,
            feasibility_passed=None,
            optimality_passed=None,
            reason="; ".join(issues),
            issues=issues,
        )
    if problem["variables"] != report["variables"] or problem["constraints"] != report["constraints"]:
        raise ValueError("Recomputed dimensions differ")
    import math

    if not math.isclose(report["value"], candidate["value"], rel_tol=1e-9, abs_tol=1e-9):
        raise ValueError("Recomputed objective differs")
    report.update(
        feasibility_passed=True,
        objective_sense=candidate["sense"],
        objective_verified=True,
        optimality_passed=True,
    )
    return report


def check(pid, instance: Path, solution: Path, scratch: Path):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver_code"))
    import runtime

    manifest = runtime.read(runtime.DATA / "instances_manifest.json")
    rows = runtime.case_paths(manifest, SimpleNamespace(case=None, all=True))
    fingerprint = runtime.sha(instance)
    row = next((r for r in rows if r["files"]["instance.json"] == fingerprint), None)
    problem = runtime.read(instance)
    if row is None:
        # A re-serialized archived input may retain exactly the same model.
        for record in rows:
            path = runtime.DATA / record["tier"] / record["id"] / "instance.json"
            if path.is_file() and runtime.sha(path) == record["files"]["instance.json"]:
                if runtime.json_hash(problem) == runtime.json_hash(runtime.read(path)):
                    row = record
                    break
        if row is None:
            return _generated(instance, solution, problem, fingerprint)
    try:
        candidate = _candidate(runtime, row, solution)
        witness = candidate.get("witness")
        if isinstance(witness,dict) and isinstance(witness.get("stationary"),list) and len(witness["stationary"])==7:
            return _submitted_mix(problem, candidate)
        _verify_claims(candidate)
        return _assess(problem, candidate)
    except (
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        ArithmeticError,
        AssertionError,
        AttributeError,
    ) as error:
        reason = f"Missing field {error}" if isinstance(error, KeyError) else str(error)[:600]
        return {
            "passed": False,
            "feasibility_passed": None,
            "optimality_passed": None,
            "reason": reason,
            "issues": [reason],
        }


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _number(value):
    import math

    _require(type(value) in (int, float) and math.isfinite(value), "Expected a finite real number")
    return value


def _numbers(values, n):
    _require(isinstance(values, list) and len(values) == n, f"Expected {n} entries")
    return [_number(v) for v in values]


def _generated(instance, solution, d, fingerprint):
    """Check a declared policy class on new inputs, separately from archive verification."""
    import json
    import math

    if not ("initial" in d and "transition" in d and "action_index" in d):
        return {"passed": None, "category": "unsupported_input", "reason": "Unrecognized input model"}
    try:
        packet = json.loads(solution.read_bytes())
        _require(isinstance(packet, dict), "Expected a JSON object")
        if "instance_sha256" in packet:
            _require(packet["instance_sha256"] == fingerprint, "Different input fingerprint")
        _require(
            set(packet) <= {"instance_sha256", "decisions"}, "Submit the generated model's decisions"
        )
        v = packet["decisions"]
        _require(
            isinstance(v, dict) and set(v) == {"row", "column"},
            "Expected exactly the documented decision fields",
        )
        result = {
            "passed": True,
            "category": "feasible",
            "scope": "stationary mixed strategy pair",
            "optimality_checked": False,
        }
        for name, n in (("row", 3), ("column", 2)):
            probs = _numbers(v[name], n)
            _require(
                min(probs) >= 0 and max(probs) <= 1 and abs(math.fsum(probs) - 1) <= 1e-10,
                "Each strategy must be a probability distribution",
            )
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
