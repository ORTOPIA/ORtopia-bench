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
    runtime.require(data.get("scope", "original_instance") == "original_instance", "Wrong claim scope")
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
    candidate = {"sense": "min", "claim": "original_optimal", "value": value,
                 "lower_bound": low, "upper_bound": high, "witness": data["witness"]}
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
        _require(set(packet) <= {"instance_sha256", "decisions"}, "Submit the generated model's decisions")
        v = packet["decisions"]
        _require(isinstance(v, dict) and set(v) == {'x'}, "Expected exactly the documented decision fields")
        result = {"passed": True, "category": "feasible", "scope": "all finite rotation and reflection words", "optimality_checked": False}
        import numpy as np
        m = d["dimension"] // 2
        _require(isinstance(v["x"], list) and len(v["x"]) == m, "Wrong vector length")
        x = np.array([_numbers(pair, 2) for pair in v["x"]], dtype=float)
        a, b, c = d["rotation"]
        if a*a + b*b != c*c or 2*a in (-2*c, -c, 0, c, 2*c):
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
            _require(np.max(np.linalg.norm(image, axis=1)) <= 1 + 1e-10, "Rotation violates coordinate safety")
            z = np.einsum("ij,ijk->ik", data["weight100"], image[data["indices"]])
            _require(np.all(np.linalg.norm(z, axis=1) <= data["budget100"] + 1e-8), "A triple-row constraint is violated")
        result["value"] = float(np.sum(data["cost1000"] * x) / 1000)
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
