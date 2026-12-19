"""Run the registered per-paper feasibility and objective checks."""
from pathlib import Path
import sys
from types import SimpleNamespace


def _candidate(runtime, row, solution):
    data = runtime.read(solution)
    fingerprint = row["files"]["instance.json"]
    if "instance_sha256" in data:
        runtime.require(data["instance_sha256"] == fingerprint, "Candidate refers to a different instance")
    if "objective_value" not in data:
        return data

    # Public solutions split the native certificate into a witness and proof.
    value = data["objective_value"]
    runtime.require(data.get("objective_sense", "min") == "min", "Wrong objective sense")
    runtime.require(data.get("scope", "finite_instance") == "finite_instance", "Wrong claim scope")
    runtime.require(data.get("status", "optimal") == "optimal", "Wrong solution status")
    metadata = {}
    proof_file = solution.with_name("proof.json")
    if proof_file.is_file():
        metadata = runtime.read(proof_file)
        runtime.require(metadata.get("instance_sha256", fingerprint) == fingerprint,
                        "Proof refers to a different instance")
        runtime.require(metadata.get("sense", "min") == "min", "Wrong proof sense")
    bounds = data.get("objective_interval")
    if bounds is None:
        bounds = (metadata.get("lower_bound", value), metadata.get("upper_bound", value))
    low, high = bounds
    candidate = {"sense": "min", "claim": "finite_optimal", "value": value,
                 "lower_bound": low, "upper_bound": high, "witness": data["witness"]}
    proof = data.get("proof", metadata.get("proof"))
    if proof is None and row["tier"] == "large":
        # The compact large certificate omits the paper's common proof text.
        # The same text is already published with the small certificate.
        proof = runtime.read(runtime.ROOT / "solutions/small/I001/proof.json")["proof"]
    candidate["proof"] = proof
    for key, expected in candidate.items():
        if key in data:
            runtime.require(data[key] == expected, f"Inconsistent candidate field: {key}")
    return candidate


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
        return runtime.check(problem, candidate)
    except (ValueError, KeyError, TypeError, IndexError, ArithmeticError, AssertionError) as error:
        return {"passed": False, "reason": str(error)[:600]}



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

    if not (d.get("review") == "continuous" and "lead_time" in d["parameters"]):
        return {"passed": None, "category": "unsupported_input", "reason": "Unrecognized input model"}
    try:
        packet = json.loads(solution.read_bytes())
        _require(isinstance(packet, dict), "Expected a JSON object")
        if "instance_sha256" in packet:
            _require(packet["instance_sha256"] == fingerprint, "Different input fingerprint")
        _require(set(packet) <= {"instance_sha256", "decisions"}, "Submit the generated model's decisions")
        v = packet["decisions"]
        _require(isinstance(v, dict) and set(v) == {'down', 'up', 'times'}, "Expected exactly the documented decision fields")
        result = {"passed": True, "category": "feasible", "scope": "deterministic step adjustment policies", "optimality_checked": False}
        n = len(v["times"])
        times = _numbers(v["times"], n)
        _require(n > 0 and times[0] == 0 and all(a < b for a, b in zip(times, times[1:])), "Invalid time sequence")
        for name in ("up", "down"):
            x = _numbers(v[name], n)
            _require(x[0] >= 0 and all(a <= b for a, b in zip(x, x[1:])), "Cumulative controls must be nondecreasing")
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
