"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c, s):
    target, reserve = s["target"], s["reserve"]
    assert type(target) is int and 0 <= target <= c["customer_buffer_kg"]
    assert type(reserve) is int and 0 <= reserve <= c["supplier_buffer_kg"]
    dist = {int(k):v for k,v in c["demand_days"].items()}
    dispatch_cost = c["fixed_dispatch_cost"] + 2*c["one_way_distance_in_route_units"]*c["variable_cost_per_route_unit"]
    g = F(s["average_cost"])
    H = {tuple(map(int,k.split(","))):F(v) for k,v in s["reachable_bias"].items()}
    assert len(H) == len(s["reachable_bias"])
    visited, queue = set(), [tuple(c["initial_kg"])]
    while queue:
        state = queue.pop()
        if state in visited:
            continue
        visited.add(state)
        a,b = state
        sent = min(a,c["shipment_kg"],max(0,target-b))
        sold = max(0,a-sent-reserve)
        u,v = a-sent-sold, b+sent
        assert 0 <= u <= a and 0 <= v <= c["customer_buffer_kg"]
        total = F(0)
        for o,p in zip(c["supply_kg"], c["supply_probabilities"], strict=True):
            for dem,count in dist.items():
                inv = min(c["supplier_buffer_kg"],u+o), max(0,v-dem)
                assert inv in H, "Missing reachable inventory bias"
                queue.append(inv)
                net = (dispatch_cost*int(sent>0) + F(c["holding_customer"])*inv[1]
                       + F(c["holding_supplier"])*inv[0] + F(c["lost_sale"])*max(0,dem-v)
                       - F(c["external_sale_per_kg"])*(sold+max(0,u+o-c["supplier_buffer_kg"])))
                total += F(p)*F(count,sum(dist.values()))*(net+H[inv])
        assert total == g+H[state], "Average cost balance violated"
    assert visited == set(H), "Unreachable bias states"
    return g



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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
