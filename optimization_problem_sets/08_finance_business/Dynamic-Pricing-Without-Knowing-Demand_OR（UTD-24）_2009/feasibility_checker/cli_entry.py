"""Check native decisions for P0522 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys
from fractions import Fraction

PROBLEM_ID = "P0522"
SOLVER = Path(__file__).resolve().parents[1] / "solver_code"


def _read(path):
    def unique(pairs):
        values = dict(pairs)
        if len(values) != len(pairs):
            raise ValueError("Duplicate JSON property")
        return values

    def invalid(value):
        raise ValueError("Invalid JSON number " + value)

    def finite(value):
        x = float(value)
        if not math.isfinite(x):
            raise ValueError("Nonfinite number")
        return x

    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique,
                      parse_constant=invalid, parse_float=finite)


def _candidate(instance, solution):
    raw = _read(solution)
    if type(raw) is not dict:
        raise ValueError("Expected a submission object")
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if raw.get("instance_sha256", digest) != digest or raw.get("problem_id", PROBLEM_ID) != PROBLEM_ID:
        raise ValueError("Wrong problem or instance identity")
    if not any(key in raw for key in ("schema_version", "contract_sha256", "representation", "template")):
        return raw, False
    fields = {"schema_version", "problem_id", "instance_sha256", "decisions"}
    if raw.get("schema_version") == "benchmark.template.v1":
        if not fields <= raw.keys() <= fields | {"instructions"}:
            raise ValueError("Fill the template and remove its blank marker")
    else:
        raise ValueError("Supply native decisions or a completed benchmark.template.v1")
    if type(raw["decisions"]) is not dict or not raw["decisions"]:
        raise ValueError("Missing decision object")
    return raw["decisions"], True


def check(pid, instance, solution, scratch):
    if pid != PROBLEM_ID:
        raise ValueError("Wrong problem")
    if not __debug__:
        raise RuntimeError("Enable Python assertions for mathematical verification")
    try:
        row, wrapped = _candidate(instance, solution)
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        return {**report, "problem_id": pid}
    except (OSError, ImportError) as exc:
        return {"passed": None, "problem_id": pid, "category": "check_error",
                "reason": f"{type(exc).__name__}: {exc}"}
    except (ValueError, KeyError, TypeError, ArithmeticError, IndexError, AttributeError, AssertionError) as exc:
        return {"passed": False, "problem_id": pid, "error": f"{type(exc).__name__}: {exc}"}


def require(condition, message):
    if not condition:
        raise ValueError(message)

def decode_policy(node, period, stock, batches):
    if not stock or period == len(batches):
        require(node is None, "Expected terminal policy node")
        return
    require(type(node) is list and len(node) == 3, "Expected three entries per decision")
    action, no_sale, sale = node
    require(type(action) is int and action in (0, 1, 2), "Invalid price decision")
    decode_policy(no_sale, period + 1, stock, batches)
    if action < 2:
        decode_policy(sale, period + 1, max(0, stock - batches[period]), batches)
    else:
        require(sale is None, "A shutoff quotation cannot generate sales")


def _verify(path, solution, scratch, candidate, wrapped):
    sys.path.insert(0, str(SOLVER / "methods"))
    from finite_model import ROOT, digest, read, data, evaluate
    from original_check import validate as validate_original
    from small_exact import exact_value
    from verify_reference import verify
    instance = _read(path)
    identifier = instance["instance_id"]
    tier = instance["size"]
    folder = path.parent
    evidence = {'original_instance.json': '8cd640d94c6c5df1cd28df6ddb7fbac435700a86362098f60730be2361778239', 'original_reference.json': '7d494db55b3343d1ef1f8e807fe3681ea8ca73a0273f82aaa624535f9b98cb7e', 'reference.json': '41726b90688e56ebb17c0cf1b28edcb670e864b54b8f7769375e7dca09cfcefd'}
    for name in ("original_instance.json", "original_reference.json"):
        require(digest(folder / name) == evidence[name], "Original certificate binding differs")
    original = read(folder / "original_reference.json")
    original_input = read(folder / "original_instance.json")
    model_sha = digest(ROOT / "mathematical_model.tex")
    require(original_input["parameters"] == instance["original_parameters"], "Different underlying market")
    validate_original(folder / "original_instance.json", folder / "original_reference.json", model_sha)
    problem_id = PROBLEM_ID
    default_path = path
    same_case = True  # The entry point verifies the registered instance digest.
    metadata = candidate.get("solver_metadata")
    if metadata is not None:
        require(metadata["instance_sha256"] == digest(path) and metadata["original_model_sha256"] == model_sha,
                "Metadata identifies another instance or model")
        require(metadata["original_reference_sha256"] == digest(folder / "original_reference.json"),
                "Original certificate identity differs")
    require(candidate["instance_id"] == identifier, "Different instance ID")
    stock, batches, _, benchmarks = data(instance)
    policy = candidate["variables"]["policy_tree"]
    decode_policy(policy, 0, stock, batches)
    revenues, ratios = evaluate(policy, instance)
    regret = 1 - min(ratios)
    evaluation = candidate["reference_evaluation"]
    require(evaluation["value_type"] == "finite_policy_worst_relative_regret", "Different objective scope")
    require(Fraction(evaluation["value"]) == regret, "Incorrect rational regret")
    objective = candidate["objective_value"]
    require(type(objective) in (int, float) and math.isclose(objective, float(regret), abs_tol=1e-12, rel_tol=0),
            "Incorrect objective")
    require(tuple(map(Fraction, evaluation["curve_specific_expected_revenue"])) == tuple(revenues),
            "Incorrect per-market expected revenues")
    require(evaluation["original_eq8_optimum"] is None and evaluation["original_eq8_regret_bounds"] ==
            [original["lower_bound"], original["upper_bound"]], "Original model claim differs from its certificate")
    claim = candidate.get("status", "FEASIBLE_POLICY")
    if claim == "EXACT_RATIONAL_OPTIMUM":
        require(tier == "small" and regret == exact_value(instance)[0], "Exact finite optimality not certified")
    elif claim == "GUROBI_OPTIMAL_WITHIN_TOLERANCE":
        require(same_case, "Validate optimality using the registered reference for this market and calendar")
        require(digest(folder / "reference.json") == evidence["reference.json"], "Optimality certificate binding differs")
        summary = verify(default_path, folder / "reference.json")
        require("OPTIMAL" in (summary["full_mip_status"], summary["reduced_mip_status"]) and
                abs(float(regret) - summary["finite_regret"]) < 1e-7, "Claim exceeds the native optimality certificate")
    else:
        require(claim in ("FEASIBLE_POLICY", "BOUNDED"), "Unknown solver status")
    return {"passed": True, "feasible": True, "check_completed": True, "state": "verified", "violations": [],
            "problem_id": problem_id, "instance_id": identifier, "objective_value": float(regret),
            "reference_evaluation": evaluation, "verified_status": claim}
