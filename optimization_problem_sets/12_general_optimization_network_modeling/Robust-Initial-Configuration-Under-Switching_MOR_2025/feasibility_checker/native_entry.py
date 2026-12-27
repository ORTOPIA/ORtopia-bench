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
    runtime.require(data.get("objective_sense", "min") == "min", "Wrong objective sense")
    runtime.require(data.get("scope", "original_instance") == "original_instance", "Wrong claim scope")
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
        runtime.require(metadata.get("sense", "min") == "min", "Wrong proof sense")
    bounds = data.get("objective_interval")
    if bounds is None:
        bounds = (metadata.get("lower_bound", value), metadata.get("upper_bound", value))
    low, high = bounds
    candidate = {
        "sense": "min",
        "claim": "original_optimal",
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
    if candidate["sense"] != "min":
        raise ValueError("Expected sense=min")
    if candidate["claim"] not in ("original_optimal", "feasible"):
        raise ValueError("Expected claim=feasible or original_optimal")
    for key in ("value", "lower_bound", "upper_bound"):
        if key != "value" and candidate["claim"] == "feasible" and candidate.get(key) is None:
            candidate[key] = None
            continue
        num = candidate[key]
        if type(num) not in (int, float) or not math.isfinite(num):
            raise ValueError("Expected a finite numeric " + key)
    if candidate.get("objective_sense", "min") != "min":
        raise ValueError("Inconsistent objective_sense")
    if candidate.get("scope", "original_instance") != "original_instance":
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


def _assess(problem, candidate):
    from native_decision import evaluate

    report = evaluate(problem, candidate)
    if "attained" not in report:
        return dict(
            passed=False,
            feasibility_passed=None,
            optimality_passed=None,
            reason="Malformed decision or incomplete witness",
            issues=report.get("issues", []),
        )
    attained = report["attained"]
    if problem["variables"] != report["variables"] or problem["constraints"] != report["constraints"]:
        raise ValueError("Recomputed dimensions differ")
    feasible = bool(report["feasible"])
    optimal = report["optimal"] if feasible else None
    verified = bool(attained == candidate["value"] and report["consistent"])
    claims_optimum = candidate["claim"] != "feasible"
    issues = []
    if not feasible:
        issues.append(report["violation"])
    if attained != candidate["value"]:
        issues.append("Reported value differs from recomputed objective")
    if not report["consistent"]:
        issues.append("Inconsistent supplemental witness fields")
    lower, upper = candidate["lower_bound"], candidate["upper_bound"]
    bounds_ok = True
    if claims_optimum:
        if lower != attained or upper != attained:
            issues.append("Claimed optimality bounds differ from recomputed objective")
            bounds_ok = False
    else:
        if lower is not None and lower > attained:
            issues.append("Lower bound exceeds attained objective")
            bounds_ok = False
        if upper is not None and upper < attained:
            issues.append("Upper bound below attained objective")
            bounds_ok = False
        if report["optimum"] is not None:
            if lower is not None and lower > report["optimum"]:
                issues.append("Lower bound exceeds verified optimum")
                bounds_ok = False
            if upper is not None and upper < report["optimum"]:
                issues.append("Upper bound below verified optimum")
                bounds_ok = False
    passed = feasible and verified and bounds_ok and (not claims_optimum or optimal is True)
    out = dict(
        passed=passed,
        feasibility_passed=feasible,
        optimality_passed=optimal,
        objective_verified=verified,
        objective_sense=candidate["sense"],
        value=attained,
        objective_recomputed=attained if feasible else None,
        claim_verified=(optimal if claims_optimum else feasible) if passed else False,
        verified_objective=attained if feasible and report["consistent"] else None,
        variables=report["variables"],
        constraints=report["constraints"],
        issues=issues,
    )
    if issues:
        out["reason"] = "; ".join(issues)
    if claims_optimum and feasible and optimal is not True:
        out["claim_reason"] = "The witness does not certify the claimed optimum"
    if report["optimum"] is not None:
        out["verified_optimum"] = report["optimum"]
    return out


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
        try:
            _verify_claims(candidate)
        except (ValueError, KeyError, TypeError, ArithmeticError) as problem_with_claim:
            if not isinstance(candidate.get("witness"), dict) or not candidate["witness"]:
                raise
            from native_decision import evaluate
            report = evaluate(problem, candidate)
            if "attained" not in report:
                raise ValueError("Incomplete or unsupported decision witness: " +
                                 str(report.get("issues", problem_with_claim)))
            if (report["variables"], report["constraints"]) != (problem["variables"], problem["constraints"]):
                raise ValueError("Recomputed decision dimensions differ")
            valid = bool(report["feasible"])
            return dict(passed=False, feasibility_passed=valid, claim_verified=False,
                        objective_verified=False, objective_recomputed=report["attained"] if valid else None,
                        optimality_passed=None, verification_scope="Registered decision constraints only",
                        category="claim_rejected" if valid else "constraint_violation",
                        reason=str(problem_with_claim) if valid else report["violation"])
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


def _arrays(instance, d):
    import hashlib
    import numpy as np

    path = instance.with_name("data.npz")
    if not path.is_file():
        return None
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
    if h.hexdigest() != d["array_sha256"]:
        return None
    with np.load(path, allow_pickle=False) as f:
        return {key: f[key] for key in f.files}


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

    if not (d.get("problem") == "P0542" and "dimension" in d and "modes" in d and "array_sha256" in d):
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
            isinstance(v, dict) and set(v) == {"x"}, "Expected exactly the documented decision fields"
        )
        result = {
            "passed": True,
            "category": "feasible",
            "scope": "all finite rotation and reflection words",
            "optimality_checked": False,
        }
        import numpy as np

        m = d["dimension"] // 2
        _require(isinstance(v["x"], list) and len(v["x"]) == m, "Wrong vector length")
        x = np.array([_numbers(pair, 2) for pair in v["x"]], dtype=float)
        a, b, c = d["rotation"]
        if a * a + b * b != c * c or 2 * a in (-2 * c, -c, 0, c, 2 * c):
            return {"passed": None, "reason": "Unrecognized rotation group"}
        data = _arrays(instance, d)
        if data is None:
            return {"passed": None, "reason": "Expected matching coefficients in data.npz"}
        # Irrational-angle rotations are dense. J^2=I and JR=R^-1 J, so the two
        # orbits of x and Jx suffice. Conjugation leaves every real-row norm unchanged.
        u = data["reflector"].astype(float)
        _require(np.abs(x).max() <= 1 + 1e-10, "Coordinate outside the unit interval")
        reflected = x - 2 * np.outer(u, (u @ x) / (u @ u))
        for image in (x, reflected):
            _require(
                np.max(np.linalg.norm(image, axis=1)) <= 1 + 1e-10,
                "Rotation violates coordinate safety",
            )
            z = np.einsum("ij,ijk->ik", data["weight100"], image[data["indices"]])
            _require(
                np.all(np.linalg.norm(z, axis=1) <= data["budget100"] + 1e-8),
                "A triple-row constraint is violated",
            )
        result["value"] = float(np.sum(data["cost1000"] * x) / 1000)
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
