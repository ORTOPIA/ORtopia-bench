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
            if (type(row["objective_value"]) not in (int,float) or
                    not math.isclose(row["objective_value"],objective,rel_tol=1e-10,abs_tol=1e-10)):
                return dict(passed=False, feasibility_passed=True, objective_verified=False,
                            objective_recomputed=objective, claim_verified=False, reason="Objective mismatch")
        return dict(passed=True,feasible=True,feasibility_passed=True,objective_verified=True,objective_recomputed=objective,objective_value=objective,verification_scope=scope,problem_id=pid)
    except ContractViolation as exc:
        return dict(passed=False,feasibility_passed=False,reason=str(exc),category="constraint_violation")
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,ArithmeticError,AssertionError) as exc:
        return dict(passed=False,problem_id=pid,error=f"{type(exc).__name__}: {exc}")


class ContractViolation(ValueError):
    """A full policy has a violated contract equation."""


def explicit_policy(d, v):
    import numpy as np
    n = d["n_agents"]
    fields = {"X", "W", "l", "I", "next_state", "initial_state"}
    need(fields <= v.keys() and not v.keys() - fields - {"indexing", "H_rule"},
         "Expected allocations, promises, payments and a complete transition table")
    need(type(v["initial_state"]) is int and v["initial_state"] == 0, "Initial state must be zero")
    if "indexing" in v:
        need(v["indexing"] == "Rows: 0 initially, j after an event at agent j (1..n). Columns: agents 1..n.",
             "Unknown state indexing")
    if "H_rule" in v:
        need(v["H_rule"] == "H_ij(s) = W_i(s) - W_i(j); states remain constant between events.",
             "Unsupported promise jump convention")

    def matrix(name):
        rows = v[name]
        need(type(rows) is list and len(rows) == n+1 and
             all(type(a) is list and len(a) == n for a in rows), "Invalid shape of " + name)
        need(all(type(t) in (int, float) and math.isfinite(t) for a in rows for t in a),
             "Expected finite numeric entries in " + name)
        return np.asarray(rows, dtype=float)

    x, promise, flow, instant, jump = (matrix(key) for key in ("X","W","l","I","next_state"))
    need(np.all(jump == np.arange(1, n+1)), "Only last-event state transitions supported")
    need(np.all(instant == 0), "Only zero lump-sum contracts are supported")
    r, lam, high, b = (d[k] for k in ("rho","lambda_effort","lambda_shirk","b"))
    def enforce(test, why):
        if not test:
            raise ContractViolation(why)

    tol = 1e-9
    enforce(np.all(x >= 0) and np.all(flow >= 0), "Negative allocation or flow payment")
    enforce(np.max(np.abs(x.sum(axis=1) - 1)) <= tol, "Allocation does not sum to one")
    enforce(np.all(promise >= 0) and np.all(promise <= d["W_max"]), "Promise outside allowed interval")
    # Each event j resets the promised vector to row j. The diagonal is
    # the own-event continuation used in the unilateral incentive inequality.
    post = promise[1:]
    drift = r*promise - d["R_agent"]*x - flow + lam*(n*promise - post.sum(axis=0))
    enforce(np.max(np.abs(drift)) <= tol, "Promise-keeping equation failed")
    enforce(np.min((high-lam)*(promise - np.diag(post)) - b*x) >= -tol,
            "Unilateral incentive constraint failed")
    # With identical arrival rates each last-event row has probability 1/n
    # after a first event. Integrate the initial and subsequent flow rates.
    payment = (flow[0].sum() + lam*flow[1:].sum()/r)/(r+n*lam)
    payoff = (d["R_principal"]-lam*d["C"])/r - payment
    need(math.isfinite(payoff), "Nonfinite policy payoff")
    return float(payoff), "All public last-event states, transitions, resources, incentive, promise and payment rows"


def evaluate(d,v):
    if "X" in v or "W" in v:
        return explicit_policy(d,v)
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
