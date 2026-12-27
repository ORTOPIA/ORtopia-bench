"""Check native decisions for P0520 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys
from fractions import Fraction

PROBLEM_ID = "P0520"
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
    elif raw.get("schema_version") == "benchmark.solution.v1":
        if (raw.keys() != fields | {"contract_sha256", "representation"}
                or raw["representation"] != "native_decisions"
                or raw["contract_sha256"] != "d521144efe7d9e4924681bfb72898691e6178add95dbafbe7b351d0b4a7ba776"):
            raise ValueError("Incorrect solution contract")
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


def _evaluation_matches(data, policy, submitted, value, canonical):
    """Accept exact equivalent reports only after checking both cost components."""
    import base64

    if submitted == canonical:
        return True
    if type(submitted) is not dict:
        return False
    fields = set(submitted)
    pair = {"numerator", "denominator"}
    parts = {"expansion_cost", "operating_cost"}
    optional = {"objective_value", "node_order", "selector_encoding"}
    if fields - optional - parts not in (pair, {"objective_exact"}):
        return False
    if fields & parts and not parts <= fields:
        return False
    if ("node_order" in fields and submitted["node_order"] != "heap labels 1 through N"
            or "selector_encoding" in fields and (
                submitted["selector_encoding"] != "zero-based root-first binary request word"
                or policy.get("selector_encoding") != "indices_1based")):
        return False
    if pair <= fields:
        if any(type(submitted[k]) is not int for k in pair) or submitted["denominator"] <= 0:
            return False
        total = Fraction(submitted["numerator"], submitted["denominator"])
    else:
        literal = submitted["objective_exact"]
        if type(literal) is not str or len(literal) > 256:
            return False
        num, slash, den = literal.partition("/")
        if not num.isascii() or not num.isdigit() or (slash and not (den.isascii() and den.isdigit() and int(den) > 0)):
            return False
        total = Fraction(literal)
    if total != value or ("objective_value" in fields and (
            type(submitted["objective_value"]) not in (int, float)
            or Fraction(submitted["objective_value"]) != value)):
        return False
    if parts <= fields:
        if any(type(submitted[k]) not in (int, float) for k in parts):
            return False
        grants = base64.b64decode(policy["grant_bits_base64"], validate=True)
        expansion = Fraction()
        for level, stage in enumerate(data["levels"]):
            first = (1 << level) - 1
            expense = sum(cost for i, cost in enumerate(stage["expansion_cost"], first)
                          if grants[i // 8] & (1 << (i % 8)))
            expansion += Fraction(expense, 1 << level)
        if (Fraction(submitted["expansion_cost"]) != expansion
                or Fraction(submitted["operating_cost"]) != value - expansion):
            return False
    return True


def _verify(instance, solution, scratch, row, wrapped):
    sys.path.insert(0, str(SOLVER / "methods"))
    from policy import evaluate, evaluation
    from proof import verify
    data = _read(instance)
    if wrapped and row.keys() != {"instance_id", "objective_value", "variables", "reference_evaluation"}:
        raise ValueError("Missing or unexpected decisions")
    public = {"instance_sha256", "objective_sense", "status", "objective_value", "variables"}
    value = evaluate(data, row["variables"])
    # Public benchmark metadata is not an additional decision variable.
    if (row.keys() == public or (row.keys()==public|{"benchmark"} and isinstance(row["benchmark"],dict))) and row["status"] == "optimal" and not wrapped:
        if row.get("objective_sense")!="min":
            raise ValueError("Expected cost minimization")
        row = dict(row, instance_id=data["instance_id"], status="OPTIMAL", reference_evaluation=evaluation(value))
    if row["instance_id"] != data["instance_id"]:
        raise ValueError("Wrong instance identifier")
    issues = []
    if type(row.get("objective_value")) not in (int, float) or Fraction(row["objective_value"]) != value:
        issues.append("Reported objective differs from recomputed policy cost or is missing")
    if not _evaluation_matches(data, row["variables"], row.get("reference_evaluation"), value, evaluation(value)):
        issues.append("Exact policy evaluation or its component breakdown is missing or inconsistent")
    if issues:
        return dict(passed=False, feasibility_passed=True, objective_verified=False,
                    claim_verified=False, check_completed=True, issues=issues, reason="; ".join(issues),
                    recomputed_policy_cost=str(value), instance_id=data["instance_id"])
    cert = instance.with_name("scaled_solution.json")
    if cert.is_file():
        if hashlib.sha256(cert.read_bytes()).hexdigest() != "f4d63c1a9e6dacc83c7de8b6551d041fbc04ff393b0823aa515fcc39f884bba3":
            raise ValueError("Unexpected certificate file")
        lower = Fraction(verify(instance, cert)["lower_bound"])
    else:
        lower = _policy_lower_bound(data)
    if value < lower or row.get("status") == "OPTIMAL" and value != lower:
        raise ValueError("Cost does not agree with the claimed optimum")
    return {"passed": True, "feasible": True, "check_completed": True, "state": "verified",
            "instance_id": row["instance_id"], "objective_value": float(value), "optimal": value == lower,
            "exact_policy_value": str(value), "original_optimum": str(lower), "reference_evaluation": evaluation(value)}


def _policy_lower_bound(data):
    """Re-evaluate the exact inequalities in proof.verify when the dual table is absent."""
    import numpy as np
    child = None
    stages = data["stages"]
    for t in range(stages, 0, -1):
        stage = data["levels"][t-1]
        d, a, b, c = (np.asarray(stage[key], dtype=np.int64) for key in
                      ("demand", "productive_cost", "fallback_cost", "expansion_cost"))
        bound = np.empty((len(d), t), dtype=np.int64)
        for k in range(t):
            options = []
            for grant in (0, 1):
                cost = (1 << (stages-t)) * (grant*c + b*d - (b-a)*np.minimum(d, k+grant))
                if child is not None:
                    cost += child[0::2, k+grant] + child[1::2, k+grant]
                options.append(cost)
            bound[:, k] = np.minimum(*options)
        child = bound
    return Fraction(int(child[0, 0]), 1 << (stages-1))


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
    if d.get("schema") != "multi-facility-MP-v2":
        if "reference_evaluation" in row or "status" in row:
            return None
        sys.path.insert(0, str(SOLVER / "methods"))
        from policy import evaluate
        require_public(row.get("instance_id", d["instance_id"]) == d["instance_id"], "Wrong instance identifier")
        cost = evaluate(d, row["variables"])
        if "objective_value" in row:
            require_public(type(row["objective_value"]) in (int,float) and Fraction(row["objective_value"]) == cost,
                           "Incorrect policy cost")
        return dict(passed=True, feasible=True, objective_value=float(cost), exact_policy_value=str(cost),
                    verification_scope="Grant feasibility, selectors and expected cost")
    import numpy as np
    v = row["variables"]
    require_public(row.get("instance_id", d["instance_id"]) == d["instance_id"], "Wrong instance identifier")
    support(set(v) in ({"grants","flow","fallback"},{"grants","requests","flow","fallback"}),
            "Expected grants, productive flow and fallback in heap order, with optional request bits")
    def array(key, shape, binary=False):
        a = np.asarray(v[key])
        require_public(a.shape==shape and a.dtype.kind in "iuf" and np.isfinite(a).all() and np.min(a)>=0,
                       "Invalid entries or dimensions for "+key)
        if binary:
            require_public(np.isin(a,[0,1]).all(), "Nonbinary grant")
        return a.astype(float)
    levels = d["levels"]
    n = 2**len(levels)-1
    grants = array("grants",(n,2),True)
    flow = array("flow",(n,2,2))
    fallback = array("fallback",(n,2))
    requests = v.get("requests")
    if requests is not None:
        require_public(len(requests)==n, "Request count differs")
    value = 0.
    for t,stage in enumerate(levels):
        count = 1<<t
        ids = np.arange(count-1,2*count-1)
        capacity = np.zeros((count,2))
        if requests is not None:
            req = np.asarray(requests[count-1:2*count-1])
            require_public(req.shape==(count,t+1,2) and req.dtype.kind in "iuf" and np.isin(req,[0,1]).all(),
                           "Invalid request word")
        for h in range(t+1):
            elapsed = t-h
            ancestor = ((ids+1)>>elapsed)-1
            local = ancestor+1-(1<<h)
            choices = grants[ancestor] if requests is None else req[:,h]
            require_public(np.all(choices<=grants[ancestor]), "Request without a grant")
            parent = levels[h]
            age = elapsed-np.asarray(parent["delay"])[local]
            active = (age>=0)&(age<np.asarray(parent["life"])[local])
            capacity += choices*active*np.asarray(parent["unit_capacity"])[local]
        supply = flow[ids].sum(axis=1)+fallback[ids]
        require_public(np.max(abs(supply-stage["demand"]))<=1e-7, "Demand imbalance")
        require_public(np.max(flow[ids].sum(axis=2)-capacity)<=1e-7, "Facility capacity exceeded")
        value += (np.sum(grants[ids]*stage["expansion_cost"])+np.sum(flow[ids]*stage["productive_cost"])+
                  np.sum(fallback[ids]*stage["fallback_cost"]))/count
    if "objective_value" in row:
        require_public(type(row["objective_value"]) in (float,int) and math.isclose(value,row["objective_value"],
                       rel_tol=1e-10, abs_tol=1e-7),"Incorrect policy cost")
    return dict(passed=True, feasible=True, objective_value=float(value),
                verification_scope="Feasible explicit operating flows, grant paths, delays, lifetimes and expected cost")
