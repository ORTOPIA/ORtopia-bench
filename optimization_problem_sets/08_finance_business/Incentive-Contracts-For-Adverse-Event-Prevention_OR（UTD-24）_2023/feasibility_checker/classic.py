"""Check archived small and medium policy submissions against their exact input identities."""
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sys

PID = "P0508"
ARCHIVED = ('1d4db7f7709c6acb485d10ea0d4f5098ecc809c6ff24377c5a0476616ec61bca', '62293ce10e66eb53fe1c3bfdc7a398c16505429dc5c6c830b013cd05f733c75c')


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def unique(pairs):
    result = dict(pairs)
    need(len(pairs)==len(result), "Duplicate JSON fields")
    return result


def invalid(value):
    raise ValueError("Invalid number " + value)


def check(pid, instance, solution, scratch):
    digest = hashlib.sha256(instance.read_bytes()).hexdigest()
    if digest not in ARCHIVED or pid != PID:
        return dict(passed=None, state="unsupported_input", reason="Expected an archived small or medium instance")
    if not __debug__:
        return dict(passed=None, state="check_error", reason="Enable Python assertions")
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"solver_code"/"methods"))
    try:
        d = json.loads(instance.read_bytes())
        row = json.loads(solution.read_bytes(), object_pairs_hook=unique, parse_constant=invalid)
        need(type(row) is dict and row.get("instance_sha256",digest)==digest and row.get("problem_id",PID)==PID,
             "Incorrect submission identity")
        if "schema_version" in row:
            need(row.get("schema_version")=="benchmark.template.v1" and "template" not in row and
                 row["instance_sha256"]==digest and row["problem_id"]==PID, "Incorrect template")
            row = row["decisions"]
        need(type(row) is dict and row.get("instance_id",d.get("id",d.get("case")))==d.get("id",d.get("case")),
             "Incorrect instance ID")
        v = row["variables"]
        need(type(v) is dict and v, "Missing decisions")
        objective, scope = evaluate(d,v)
        if row.get("objective_value") is not None:
            if objective is None:
                return dict(passed=None, feasible=True, state="evaluation_unavailable",
                            reason="No scalar objective certificate for this input")
            need(type(row["objective_value"]) in (int,float) and
                 math.isclose(row["objective_value"],objective,rel_tol=1e-10,abs_tol=1e-10), "Objective mismatch")
        return dict(passed=True,feasible=True,objective_value=objective,verification_scope=scope,problem_id=pid)
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,ArithmeticError,AssertionError) as exc:
        return dict(passed=False,problem_id=pid,error=f"{type(exc).__name__}: {exc}")


def evaluate(d,v):
    from layout import policy_for
    from model import allocation
    need(type(v.get("rotation_salt")) is int and type(v.get("rotation_multiplier")) is int,
         "Rotation parameters must be integers")
    n = d["n_agents"]
    adjusted = dict(d,rotation_salt=v["rotation_salt"]%(n+1),rotation_multiplier=v["rotation_multiplier"]%(n+1))
    expected = policy_for(dict(d, rotation_salt=v["rotation_salt"], rotation_multiplier=v["rotation_multiplier"]),{}, {})
    need(v==expected, "Invalid rotation policy, wage or agent count")
    r = allocation(adjusted)
    return r["original_optimal_value"], "Resource balance, promises, deviations and discounted payoff"
