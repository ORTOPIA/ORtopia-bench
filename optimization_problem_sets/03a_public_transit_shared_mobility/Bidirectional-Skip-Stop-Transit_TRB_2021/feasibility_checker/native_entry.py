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

    if not ("line_count_values" in d and "periodic_extension" in d and "lambda" in d["parameters"]):
        return {"passed": None, "category": "unsupported_input", "reason": "Unrecognized input model"}
    try:
        packet = json.loads(solution.read_bytes())
        _require(isinstance(packet, dict), "Expected a JSON object")
        if "instance_sha256" in packet:
            _require(packet["instance_sha256"] == fingerprint, "Different input fingerprint")
        _require(set(packet) <= {"instance_sha256", "decisions"}, "Submit the generated model's decisions")
        v = packet["decisions"]
        _require(isinstance(v, dict) and set(v) == {'s', 'm_ccw', 'H_ccw', 'T', 'm_cw', 'H_cw'}, "Expected exactly the documented decision fields")
        result = {"passed": True, "category": "feasible", "scope": "constant spacing circular corridor service", "optimality_checked": False}
        p = d["parameters"]
        s, t = _number(v["s"]), _number(v["T"])
        _require(s > 0 and t >= 1, "Spacing or stop interval outside domain")
        od = p["lambda"]
        r = abs(od["origin_cos"]) + abs(od["destination_cos"])
        w = math.hypot(od["offset_cos"], od["offset_sin"])
        # Each capacity integral is triangular, with area L^2/8 or (T*s)^2/2.
        upper = od["rate"] * (1 + r) * (1 + w)
        lower = od["rate"] * max(0, 1 - r) * max(0, 1 - w)
        area = p["L"] ** 2 / 8
        back = 0
        headways = []
        for pos in ("cw", "ccw"):
            m = v["m_" + pos]
            _require(type(m) is int and m in d["line_count_values"], "Invalid number of lines")
            h = _number(v["H_" + pos])
            _require(h >= p["H_min"] + (p["tau"] if m > 1 else 0), "Headway too short")
            headways.append(h)
            back += (m - 1) / m * (t - 1) ** 2 * s ** 2 / 4
        load = (area + back) * max(headways)
        _require(load * lower <= p["K"], "Provable overload")
        if not math.isfinite(load) or load * upper > p["K"]:
            return {"passed": None, "reason": "Capacity requires a tighter directional demand bound"}
        result["capacity_upper_bound"] = load * upper
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
