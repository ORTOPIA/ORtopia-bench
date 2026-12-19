"""Check native decisions for P0521 on the registered input."""
import hashlib
import json
import math
from pathlib import Path
import sys
import numpy as np

PROBLEM_ID = "P0521"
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
                or raw["contract_sha256"] != "ab3f646c87d1cd6c672dcb00e4d4a848e4252f1ebfc6bdebd67eee127655951e"):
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


def checksum(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _verify(instance, solution, scratch, sol, wrapped):
    raw = _read(instance)
    if wrapped:
        if sol.keys() != {"instance_id", "objective_value", "returned_original_policy", "point_sha256"}:
            raise ValueError("Missing or unexpected decisions")
        sol = dict(sol, instance_sha256=checksum(instance))
    public = {"instance_sha256", "objective_sense", "status", "objective_value", "npz_base64"}
    if sol.keys() == public and sol["status"] == "optimal" and not wrapped:
        import base64
        policy_file = scratch / "policy.npz"
        policy_file.write_bytes(base64.b64decode(sol["npz_base64"], validate=True))
        sol = dict(sol, instance_id=raw["metadata"]["instance_id"],
                   returned_original_policy=policy_file.name, point_sha256=checksum(policy_file))
        solution = scratch / "submission.json"
    if sol["instance_id"] != raw["metadata"]["instance_id"] or checksum(instance) != sol["instance_sha256"]:
        raise ValueError("Instance identity or hash mismatch")
    name = sol["returned_original_policy"]
    if not isinstance(name, str) or Path(name).name != name or Path(name).suffix != ".npz":
        raise ValueError("Expected a sibling NPZ archive")
    path = (solution.parent / name).resolve()
    if path.parent != solution.parent.resolve() or checksum(path) != sol["point_sha256"]:
        raise ValueError("Invalid policy path or checksum")
    tree, period, risk = raw["tree"], raw["period"], raw["risk"]
    m, j, t = (raw[key] for key in ("M", "N", "T"))
    k = len(tree["demand"])
    if k != 2**t-1:
        raise ValueError("Unexpected scenario tree")
    with np.load(path, allow_pickle=False) as policy:
        x, y, eta, u = (policy[key] for key in ("x", "y", "eta", "u"))
    for array, shape in zip((x,y,eta,u), ((k,m),(k,m,j),(k//2,),(k-1,))):
        if array.shape != shape or array.dtype.kind not in "fiu" or not np.isfinite(array).all():
            raise ValueError("Invalid decision array")
    tol = 1e-5
    if min(x.min(),y.min(),u.min()) < -tol or np.max(np.abs(x-np.rint(x))) > tol:
        raise ValueError("Variable domain violation")
    rates = np.asarray(period["service_cost"]).reshape(t,m,j)
    fees = np.asarray(period["maintenance_cost"])
    capacities = np.asarray(period["unit_capacity"])
    stock = x.astype(float,copy=True)
    costs = np.zeros(k)
    probs = {int(n):a/b for n,(a,b) in tree["leaf_probability"].items()}
    for n in range(k,1,-1):
        parent = tree["parent"][str(n)]
        probs[parent] = probs.get(parent,0)+probs[n]
    value = 0.
    for i in range(k):
        n = i+1
        stage = n.bit_length()-1
        parent = tree["parent"].get(str(n))
        if parent is not None:
            stock[i] += stock[parent-1]
        if np.max(np.abs(y[i].sum(axis=0)-np.asarray(tree["demand"][i]))) > tol:
            raise ValueError(f"Demand balance at node {n}")
        if np.max(y[i].sum(axis=1)/capacities[stage]-stock[i]) > tol:
            raise ValueError(f"Capacity at node {n}")
        costs[i] = fees[stage] @ stock[i] + np.sum(rates[stage]*y[i])
        weight = risk["weight"][stage-1] if stage else 0.
        value += probs[n]*(1-weight)*costs[i]
        if parent is not None:
            if costs[i]-eta[parent-1]-u[i-1] > tol:
                raise ValueError(f"Tail excess at node {n}")
            value += probs[n]*weight*u[i-1]/(1-risk["confidence"][stage-1])
        if i<k//2:
            value += probs[n]*risk["weight"][stage]*eta[i]
    declared = sol["objective_value"]
    if isinstance(declared,bool) or not isinstance(declared,(float,int)) or not np.isfinite(declared) or abs(value-declared)>tol:
        raise ValueError("Incorrect objective value")
    return {"passed": True, "feasible": True, "check_completed": True, "objective_value": float(value),
            "scope": "original-model feasibility and objective"}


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
    if "variables" not in row:
        return None
    v = row["variables"]
    d = _read(instance)
    require_public(row.get("instance_id",d["metadata"]["instance_id"])==d["metadata"]["instance_id"], "Wrong instance")
    require_public(set(v)=={"x","y","eta","u"}, "Expected all original policy coordinates")
    arrays = {name:np.asarray(a) for name,a in v.items()}
    require_public(all(a.dtype.kind in "iuf" and np.isfinite(a).all() for a in arrays.values()),
                   "Non-numeric or nonfinite policy")
    path = scratch / "policy_arrays.npz"
    np.savez(path,**arrays)
    packet = dict(instance_id=d["metadata"]["instance_id"], instance_sha256=checksum(instance),
                  returned_original_policy=path.name, point_sha256=checksum(path), objective_value=row.get("objective_value"))
    return _verify(instance, scratch/"candidate.json", scratch, packet, False)
