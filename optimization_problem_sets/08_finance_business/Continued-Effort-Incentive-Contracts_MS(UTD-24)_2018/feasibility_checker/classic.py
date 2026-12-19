"""Check archived small and medium policy submissions against their exact input identities."""
import hashlib
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sys

PID = "P0513"
ARCHIVED = ('d4eee812ecb8a75da8b5981438db69da7ee527191a598d9587fb6f73625bdb36', 'cb79920479b2dc99f9e05643814e2c221a60ecbf3e03e657c3c75d2d3da0a165')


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
    w = v["optimal_initial_promise"]
    need(type(w) in (int,float) and math.isfinite(w), "Invalid initial promise")
    need(v==policy_for(d,{"result":{"original_optimal_initial_promise":w}},{}), "Unexpected contract rule")
    r,mu,low,c,R = [d[k] for k in ("r","mu","mu_low","c","R")]
    beta = c/(mu-low)
    cap = (mu*beta-c)/r
    need(beta>=cap>0 and d["rho"]==r and 0<=w<=cap, "Promise or incentive constraint violated")
    upper = (mu*R-c)/r
    lower = low*R/r
    result = upper-(upper-lower)*(1-w/cap)**(1+mu/r)-w
    return result, "Continuation promise, incentive bound and discounted first-success payoff"
