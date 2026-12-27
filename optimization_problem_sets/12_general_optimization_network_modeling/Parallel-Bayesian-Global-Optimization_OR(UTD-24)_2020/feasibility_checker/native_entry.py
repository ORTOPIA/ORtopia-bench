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
    from verify import verify

    # This compact rule is itself a decision-and-proof certificate.
    if type(candidate["witness"]["cutoff"]) is not int:
        raise ValueError("Expected integer cutoff")
    policy = dict(candidate, claim="original_optimal")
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
            return {
                "passed": None,
                "category": "unsupported_input",
                "reason": "Expected an archived native certificate or the array model with data.npz",
            }
    try:
        candidate = _candidate(runtime, row, solution)
        w = candidate.get("witness")
        if (isinstance(w,dict) and isinstance(w.get("chosen_rule"),str)
                and isinstance(w.get("first_batch"),list) and w["first_batch"]
                and isinstance(w["first_batch"][0],list)):
            # Explicit, nonadaptive batches are already queries. Their
            # feasibility does not depend on a latent-slope certificate.
            from fractions import Fraction
            batches = [w["first_batch"], w["last_batch"]]
            if (w.get("startup") not in (None,[]) or
                    any(type(batch) is not list or len(batch)!=problem["batch"] for batch in batches)
                    or w["new_queries"] != sum(map(len,batches)) or w["new_queries"] > problem["new_budget"]):
                raise ValueError("Inconsistent probe count or query budget")
            for j, row in enumerate(batches[0]+batches[1]):
                if (type(row) is not list or len(row)!=2*problem["pairs"]
                        or any(type(v) not in (int,float) for v in row)):
                    raise ValueError("Expected a complete numeric probe per query")
                v=[Fraction(str(t)) for t in row]
                if min(v)<0 or sum(v)>problem["units"] or any(a+b>1 for a,b in zip(v[::2],v[1::2])):
                    return dict(passed=False,feasibility_passed=False,reason=f"Probe {j} violates design constraints")
            return dict(passed=None,feasibility_passed=True,objective_verified=False,optimality_passed=None,
                        verification_scope="Submitted nonadaptive probes, pair and aggregate capacity, batch budget",
                        reason="Feasible probe sequence. No certified numerical observation or score.")
        if isinstance(w,dict) and isinstance(w.get("chosen_rule"),list):
            from fractions import Fraction
            import math
            design = w["chosen_rule"]
            if len(design) != 2*problem["pairs"] or any(type(t) not in (int,float) or not math.isfinite(t) for t in design):
                raise ValueError("Expected a complete numeric design")
            vals = [Fraction(t) for t in design]
            valid = (min(vals)>=0 and sum(vals)<=problem["units"] and
                     all(a+b<=1 for a,b in zip(vals[::2],vals[1::2])))
            return dict(passed=None if valid else False,feasibility_passed=valid,
                        objective_verified=False, optimality_passed=None,
                        verification_scope="Realized design, all pair constraints and global capacity",
                        reason="Design only, no verified adaptive query transcript" if valid else "Design violates a pair or budget constraint")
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
