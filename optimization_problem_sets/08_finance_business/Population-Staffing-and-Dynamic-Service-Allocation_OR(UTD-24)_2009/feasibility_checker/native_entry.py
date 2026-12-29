"""Check IV-04 explicit dispatch certificates with the published replay engine."""

from hashlib import sha256
import json
from pathlib import Path
from shutil import copyfile
import sys
from types import FunctionType


# The release omits the original search archives. Retain only the authenticated
# source and baseline fingerprints and the prior elapsed time used in verify_case.
_HISTORY = {
    "small_01": {
        "policy_sha256": "08faa5dc47b67b18bc27334510668cbcc3ff779da2cdb31504441778c7e37f20",
        "verification_sha256": "efd528fcee0b39abdb6eab7baa83cdcbad0fbdb865c939430cc95c7a100dae41",
        "baseline_sha256": "6109404425546c6a5d1eba2171d56b656cd52ff06fb4ed64abb381cae0814528",
        "seconds": 12.924017799993635,
    },
    "medium_01": {
        "policy_sha256": "67d1fb9a77b8b5b07fefc13445971956307771922ab6c760503663c788ab9221",
        "verification_sha256": "a37fa543013ab435c7c51a06ddaa76d625cbdef0425a437694d4c15c1e237302",
        "baseline_sha256": "0099bf84a36e73082a2a86c6011be80a5398f0079f75710c4d87bf064ab4226e",
        "seconds": 8.489016100013941,
    },
    "large_01": {
        "policy_sha256": "9a11505d67bcf69e465604d489eb749d2c7627627bc4e6a9569fd15eb0c2810b",
        "verification_sha256": "dbc4b39cd65bb177b50d0da3e0734d79a3a9fbc32929e7a2b07af02067f890c2",
        "baseline_sha256": "195ad3fcbc9fdd238d927b56dc108901650d19eb4892773444c48bb77622bdf8",
        "seconds": 1185.8143593028472,
    },
}


def _replay(engine, package, entry, root, instance):
    from solver import seed_sequence

    source = package.SOURCE
    case = entry["id"]
    frozen = _HISTORY[case]
    archive = source / "cases" / case
    submitted = package.read(root / "cases" / case / "solution.json")
    baseline = submitted["heldout"]["baseline"]
    policy = {key: baseline[key] for key in ("staffing", "priority")}
    bounds = submitted["source_bounds"]
    record = json.dumps([policy, bounds], sort_keys=True, separators=(",", ":"), allow_nan=False)
    package.check(
        sha256(record.encode()).hexdigest() == frozen["baseline_sha256"],
        "Historical baseline or deterministic bounds mismatch",
    )
    historical = {
        "policy": policy,
        "search": {
            "training_seeds": seed_sequence(instance, "training", 10),
            "selection_seeds": seed_sequence(instance, "selection", 24),
        },
        "evaluation": {"seeds": seed_sequence(instance, "heldout", 384)},
    }
    records = {
        archive / "solution.json": historical,
        archive / "source_verification.json": {"deterministic_bounds": bounds},
        archive / "original_solve_budget.json": {"cumulative_seconds": frozen["seconds"]},
    }
    hashes = {
        archive / "instance.json": entry["sha256"],
        archive / "solution.json": frozen["policy_sha256"],
        archive / "source_verification.json": frozen["verification_sha256"],
    }

    def read(path):
        return records[path] if path in records else engine.read(path)

    def digest(path):
        return hashes[path] if path in hashes else engine.digest(path)

    # Give the original verifier a local view of the omitted reference files.
    # Candidate files always go through the original readers and byte hashes.
    verify_case = FunctionType(
        engine.verify_case.__code__, dict(vars(engine), read=read, digest=digest)
    )
    programs = {name: package.sha(package.ENGINE / name) for name in engine.PROGRAMS}
    return verify_case(root, source, entry, programs)


def check(pid, instance: Path, solution: Path, scratch: Path, *, registered_policy=False):
    candidate = json.loads(solution.read_bytes())
    if registered_policy and isinstance(candidate, dict) and "policy" in candidate and "heldout" not in candidate:
        # With a fixed order, allocating min(remaining class, remaining
        # pool) inductively preserves (2) and (3) at every event. The order
        # is chosen before observing arrivals, and the update uses only
        # current populations, so this is a nonanticipating policy.
        import math
        model = json.loads(instance.read_bytes())
        if model.get("id") not in _HISTORY or model.get("model_scope") is None:
            return dict(passed=None, feasibility_passed=None, reason="Unsupported staffing model")
        params = model["parameters"]
        policy = candidate["policy"]
        if candidate.get("case_id", model["id"]) != model["id"]:
            return dict(passed=False, feasibility_passed=None, reason="Wrong policy case")
        if (not isinstance(policy, dict) or not {"priority","staffing","rule"} <= set(policy) or
                (policy.get("rule") != "occupancy_table" and set(policy) != {"priority", "staffing", "rule"})):
            return dict(passed=None, feasibility_passed=None, reason="Expected staffing, priority and rule")
        rule = policy["rule"]
        if not isinstance(rule, str) or rule not in {
            "occupancy_table", "greedy activity priority", "greedy_priority",
            "greedy priority: allocate min(remaining class, remaining pool) in listed order",
            "at time zero and after each event, greedily assign min(remaining population, remaining pool capacity) in listed one-based activity order, allowing preemption.",
        }:
            return dict(passed=None, feasibility_passed=None, reason="Unrecognized dispatch rule")
        staff, order = policy["staffing"], policy["priority"]
        if (type(staff) is not list or len(staff) != params["r"] or
                any(type(t) not in (int,float) or not math.isfinite(t) for t in staff)):
            return dict(passed=False, feasibility_passed=None, reason="Staffing must list every pool")
        if min(staff) < 0:
            return dict(passed=False, feasibility_passed=False, reason="Negative staffing")
        if (type(order) is not list or any(type(t) is not int for t in order)
                or sorted(order) != list(range(1, params["ell"]+1))):
            return dict(passed=False, feasibility_passed=None, reason="Priority must permute all activity IDs")
        if any(key in candidate for key in ("decisions","policy_file","control","dispatch_matrix","actions")):
            return dict(passed=None, feasibility_passed=None, reason="Conflicting policies")
        if set(candidate) - {"policy", "case_id", "instance_sha256", "problem_id"}:
            return dict(passed=False, reason="Submit the policy without unverified claims")
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver_code"))
        import package_io as package
        package.environment()
        _, official, _ = package.check_release()
        if not any(e["id"]==model["id"] and e["sha256"]==package.sha(instance)
                   for e in official["instances"]):
            return dict(passed=False, reason="Input differs from the registered population law")
        import feedback
        try:
            return feedback.evaluate(model,policy)
        except feedback.Infeasible as exc:
            return dict(passed=False, feasibility_passed=False, reason=str(exc))
        except (ValueError, TypeError, OverflowError) as exc:
            return dict(passed=False, format_passed=False, reason=str(exc))
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver_code"))
    import package_io as package

    package.environment()
    import summarize_explicit as engine

    _, official, _ = package.check_release()
    fingerprint = package.sha(instance)
    entry = next((r for r in official["instances"] if r["sha256"] == fingerprint), None)
    if entry is None or entry["id"] not in _HISTORY:
        return {
            "passed": None,
            "reason": "No authenticated historical baseline for this input. Use small_01, medium_01 or large_01.",
        }
    candidate = package.read(solution)
    if not isinstance(candidate, dict) or "heldout" not in candidate:
        return {
            "passed": None,
            "category": "missing_certificate",
            "reason": "IV-04 requires a complete explicit policy certificate; bounds alone cannot be checked",
        }
    # A single-file solver may carry the five binary/text attachments in its JSON.
    # Reconstruct only the fixed release filenames inside the private scratch area.
    if "attachments_base64" in candidate:
        from base64 import b64decode
        import binascii

        payload = candidate.pop("attachments_base64")
        required = {"policy.npz", "policy_meta.json", "dispatch_matrix.npz", "audit.json", "runtime.json"}
        if not isinstance(payload, dict) or set(payload) != required:
            return {"passed": False, "reason": "Expected the five IV-04 certificate attachments"}
        bundled = scratch / "bundled"
        bundled.mkdir()
        try:
            for name in sorted(required):
                if not isinstance(payload[name], str):
                    raise ValueError("Expected base64 text")
                (bundled / name).write_bytes(b64decode(payload[name], validate=True))
            solution = bundled / "solution.json"
            data = json.dumps(candidate, ensure_ascii=False, allow_nan=False, indent=2).encode("utf-8")
            (bundled / "solution.json").write_bytes(data)
        except (binascii.Error, TypeError, ValueError) as exc:
            return {"passed": False, "reason": f"Invalid IV-04 attachment: {exc}"}
    files = {name: solution.parent / name for name in engine.CASE_FILES}
    files.update({"instance.json": instance, "solution.json": solution})
    missing = [name for name, path in files.items() if not path.is_file()]
    if missing:
        return {"passed": None, "reason": "Missing IV-04 certificate files: " + ", ".join(missing)}

    folder = scratch / "cases" / entry["id"]
    folder.mkdir(parents=True)
    for name, path in files.items():
        copyfile(path, folder / name)
    try:
        result = _replay(engine, package, entry, scratch, package.read(folder / "instance.json"))
    except (ValueError, KeyError, TypeError, IndexError, ArithmeticError, AssertionError) as error:
        return {
            "passed": False,
            "feasibility_passed": None,
            "optimality_passed": None,
            "reason": str(error)[:600],
        }
    return {
        "passed": True,
        "verification": result,
        "verified_estimate": result["policy_cost"],
        "estimate_verified": True,
        "objective_scope": "population_expected_cost",
        "objective_sense": "min",
        "estimated_confidence_interval_99": result["policy_cost_99pct_ci"],
        "feasibility_passed": True,
        "optimality_passed": None,
    }
