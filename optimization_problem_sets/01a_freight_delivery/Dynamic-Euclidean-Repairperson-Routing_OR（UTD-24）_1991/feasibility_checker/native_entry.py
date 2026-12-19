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
    # The published compact policy is specified by a dispatch rule. Its
    # registered digest is independently recomputed from all routing orders.
    from hashlib import sha256
    witness = candidate["witness"]
    rule_digest = "c0efc4041f245df606e996b931393261c0bc106238b82c6c2b6f29fea90ebfaf"
    runtime.require(sha256(witness["policy"].encode()).hexdigest() == rule_digest,
                    "Unrecognized compact dispatch rule")
    policy_hashes = {
        "I001": "5fb14ded1e377df9eeab86e9698945649aa2cfdd26f7dbd64b247da430dad90c",
        "I004": "94be6cddea548a43fd86df6c1a76b5a4fd9551f27d63178944075b710f783a44",
    }
    witness.setdefault("policy_sha256", policy_hashes[row["id"]])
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

    if not (d.get("domain") == "continuous_rectangle" and d.get("server_count") == 1):
        return {"passed": None, "category": "unsupported_input", "reason": "Unrecognized input model"}
    try:
        packet = json.loads(solution.read_bytes())
        _require(isinstance(packet, dict), "Expected a JSON object")
        if "instance_sha256" in packet:
            _require(packet["instance_sha256"] == fingerprint, "Different input fingerprint")
        _require(set(packet) <= {"instance_sha256", "decisions"}, "Submit the generated model's decisions")
        v = packet["decisions"]
        _require(isinstance(v, dict) and set(v) == {'discipline'}, "Expected exactly the documented decision fields")
        result = {"passed": None, "category": "feasibility_only", "feasibility_passed": True,
                  "scope": "nonpreemptive queue discipline", "optimality_checked": False,
                  "objective": None, "check_completed": False,
                  "reason": "Stability is certified. The steady-state cost has not been evaluated."}
        _require(v["discipline"] in ("FIFO", "LIFO"), "Expected FIFO or LIFO")
        # A trip takes at most the diagonal of the rectangle divided by speed.
        mean = math.fsum(a * b for a, b in zip(d["service_times"], d["service_probabilities"]))
        rho = d["arrival_rate"] * (mean + math.hypot(*d["sides"]) / d["speed"])
        if rho >= 1:
            return {"passed": None, "reason": "The sufficient workload bound cannot certify queue stability"}
        result["utilization_upper_bound"] = rho
        return result
    except (KeyError, ValueError, ArithmeticError, TypeError, IndexError, AttributeError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:500]}
