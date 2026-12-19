"""Independent primal checks for the registered empirical instance."""
import json
import math

from fractions import Fraction as F


def evaluate(c, s):
    tau = s["shared_pooling_interval"]
    window = c["rate_estimation_window_minutes"]
    assert 0 < tau <= c["horizon_minutes"], "Invalid pooling interval"
    assert len(s["zones"]) == len(c["zones"]), "Incomplete zonal policy"
    cost = 0
    for z, pol in zip(c["zones"], s["zones"]):
        m, n, V = z["initial_demand"], z["initial_supply"], z["volume"]
        assert pol["id"] == z["id"] and 0 <= pol["radius"] <= 1, "Invalid zone or radius"
        assert tau * z["observed_trip_count"] >= window, "Pooling interval too short"
        if pol["radius"] != 1 or tau * z["observed_trip_count"] != m * window or m != n:
            raise NotImplementedError("A nonstationary policy requires the complete matching state trajectory")
        assert math.isclose(pol["probability"], 1, rel_tol=1e-12)
        # Under full coverage the stationary match rate equals the
        # observed inflow. Evaluate the discrete distance-rank moments.
        expect = F(0)
        for i in range(1, m+1):
            for j in range(1, i+1):
                q = F(i-1,n)
                w = q**(j-1)*(1-q if j < i else 1)/m
                ratio = F(j*math.comb(2*j,j)*4**(n+1), (n+1)*math.comb(2*n+2,n+1)*4**j)
                expect += w*ratio
        distance = math.sqrt(V/math.pi)*float(expect)
        travel = c["horizon_minutes"]*m*distance/(V*tau)
        wait = c["horizon_minutes"]*m/(2*V)
        for name, value in [("travel", travel), ("wait",wait), ("terminal",m+n), ("mean_distance",distance)]:
            if name in pol:
                assert math.isclose(value, pol[name], rel_tol=1e-10), name
        cost += m+n+travel+wait
    if "objective" in s:
        assert math.isclose(cost,s["objective"], rel_tol=1e-10)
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
    return {"passed": True, "category": "verified", "scope": "empirical primal constraints",
            "optimality_checked": False, "value": score}
