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
        if not strict_mode():
            result = public(instance, solution, row, scratch)
            if result is not None:
                return {**result, "problem_id": pid}
        report = _verify(instance, solution, scratch, row, wrapped)
        if type(report) is not dict or type(report.get("passed")) is not bool:
            raise RuntimeError("Mathematical checker gave no verdict")
        return {**report, "problem_id": pid}
    except Unsupported as exc:
        return dict(passed=None, problem_id=pid, state="unsupported_policy", check_completed=False, reason=str(exc))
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


class Unsupported(Exception):
    pass


def strict_mode():
    import os
    return os.getenv("ORTOPIA_STRICT") == "1" or bool(os.getenv("ORTOPIA_OFFICIAL_DIR"))


def require_public(ok, message):
    if not ok:
        raise ValueError(message)


def support(ok, message):
    if not ok:
        raise Unsupported(message)


def public(instance, solution, row, scratch):
    d = _read(instance)
    v = row["variables"]
    require_public(row.get("instance_id",d["instance_id"]) == d["instance_id"], "Wrong market identifier")
    if "diagnostic_calendar" in d:
        support(set(v) in ({"price"},{"prices"}), "Supply a constant or a predetermined price by calendar interval")
        low,high = map(Fraction,d["price_interval"])
        prices = [v["price"]] if "price" in v else v["prices"]
        if "prices" in v:
            require_public(len(prices)==len(d["diagnostic_calendar"]),"Missing prices")
        for price in prices:
            if price == d["shutoff_price"]:
                continue
            require_public(type(price) in (int,float,str) and low<=Fraction(str(price))<=high, "Price outside market")
        support(row.get("objective_value") is None and not row.get("reference_evaluation"),
                "The nonparametric objective is not determined by diagnostic demand curves")
        return dict(passed=True, feasible=True, objective_verified=False,
                    verification_scope="Nonanticipating calendar prices and shutdown on stockout")
    if row.get("solver_metadata") or row.get("reference_evaluation"):
        if all(instance.with_name(name).exists() for name in ("original_instance.json","original_reference.json")):
            return None
    sys.path.insert(0,str(SOLVER / "methods"))
    from finite_model import data,evaluate
    require_public(set(v)=={"policy_tree"}, "Missing or extra decision fields")
    stock,batches,_,_ = data(d)
    policy = v["policy_tree"]
    decode_policy(policy,0,stock,batches)
    revenues,ratios = evaluate(policy,d)
    regret = 1-min(ratios)
    if row.get("objective_value") is not None:
        require_public(type(row["objective_value"]) in (int,float) and
                       math.isclose(float(regret),row["objective_value"],rel_tol=0,abs_tol=1e-12), "Incorrect finite regret")
    if row.get("reference_evaluation"):
        e = row["reference_evaluation"]
        if isinstance(e,dict) and set(e)=={"expected_revenues","relative_regrets","worst_case_regret"}:
            def vector(xs):
                require_public(type(xs) is list and all(type(t) in (str,int) for t in xs),
                               "Expected an array of exact revenue or regret fractions")
                return list(map(Fraction,xs))
            if not (type(e["worst_case_regret"]) in (str,int) and Fraction(e["worst_case_regret"]) == regret
                    and vector(e["expected_revenues"]) == list(revenues)
                    and vector(e["relative_regrets"]) == [1-r for r in ratios]):
                return dict(passed=False,feasible=True,objective_verified=False,objective_value=float(regret),
                            objective_exact=str(regret),reason="Incorrect curve revenues or relative regrets")
        else:
            require_public(Fraction(e["value"])==regret and list(map(Fraction,e["curve_specific_expected_revenue"]))==list(revenues),
                           "Incorrect finite evaluation")
        if "original_eq8_regret_bounds" in e or e.get("original_eq8_optimum") is not None:
            return dict(passed=None,feasible=True,objective_value=float(regret),state="missing_certificate",
                        reason="Finite policy verified. Original Eq. 8 claims require the original market and certificate.")
    return dict(passed=True,feasible=True,objective_value=float(regret),objective_exact=str(regret),
                verification_scope="Finite policy tree and exact expected revenues over the supplied market laws")
