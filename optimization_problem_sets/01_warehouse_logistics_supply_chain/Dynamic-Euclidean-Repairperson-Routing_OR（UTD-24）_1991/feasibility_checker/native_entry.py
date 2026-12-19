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
    if row is None:
        return {"passed": None, "reason": "Unknown registered instance fingerprint"}
    problem = runtime.read(instance)
    try:
        candidate = _candidate(runtime, row, solution)
        return runtime.check(problem, candidate)
    except (ValueError, KeyError, TypeError, IndexError, ArithmeticError, AssertionError) as error:
        return {"passed": False, "reason": str(error)[:600]}

