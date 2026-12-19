"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as R


def near(x,y):
    return math.isclose(float(x),float(y),rel_tol=1e-12,abs_tol=1e-12)


def evaluate(x, s):
    lam = list(map(R,x["arrival_rates"]))
    h = list(map(R,x["holding_costs"]))
    a = R(x["discount_per_minute"])

    v = [list(map(R,row)) for row in x["service_rates"]]
    record = s["selected"]
    roots = record["geometric_roots"]
    assignments = record["server_per_class_zero_based"]
    assert len(roots) == 2 and sorted(assignments) == [0,1] and all(type(i) is int for i in assignments)
    for i,r in enumerate(roots):
        m = v[i][assignments[i]]
        assert 0 < r < 1 and near(float(m)*r*r - float(lam[i]+m+a)*r + float(lam[i]), 0), "Invalid discounted queue root"
    cost = sum(float(holding/a)*r/(1-r) for holding,r in zip(h,roots,strict=True))
    assert near(record["cost"],cost) and near(s["finite_n1_feasible_cost"],cost)
    return cost



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'empirical_01') != 'empirical_01':
        return {"passed": False, "category": "input_mismatch", "reason": "Wrong empirical instance"}
    decisions = packet.get("decisions")
    if not isinstance(decisions, dict) or not decisions:
        return {"passed": False, "category": "format_error", "reason": "Supply a nonempty decisions object"}
    if not __debug__:
        return {"passed": None, "category": "check_error", "reason": "Run Python without -O"}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError("Nonfinite objective")
    except (NotImplementedError) as exc:
        return {"passed": None, "category": "unsupported_policy", "reason": str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, RecursionError) as exc:
        return {"passed": False, "category": "invalid_candidate", "reason": str(exc)[:300] or "A mathematical constraint failed"}
    return {"passed": True, "category": "verified", "scope": "Dedicated server assignment and finite discounted queue costs",
            "optimality_checked": False, "value": score}
