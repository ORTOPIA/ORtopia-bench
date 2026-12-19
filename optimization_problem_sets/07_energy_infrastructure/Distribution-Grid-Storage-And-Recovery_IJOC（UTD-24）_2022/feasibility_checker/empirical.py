"""Independent primal checks for the registered empirical instance."""
import json
import math


def event_probabilities(model):
    """Sum path weights over histories with the same active event and hour."""
    horizon = model["T"]
    renewals = [0.0] * (horizon + 1)
    renewals[1] = 1.0
    occupied = {}
    for t in range(1, horizon + 1):
        for delay, p in enumerate(model["wait_probability"], 1):
            start = t + delay
            if start > horizon:
                break
            for event, q in enumerate(model["omega_probability"]):
                end = start + model["edge"][event]["repair_h"] - 1
                mass = renewals[t] * p * q
                if end <= horizon:
                    renewals[end] += mass
                for hour in range(start, min(end, horizon) + 1):
                    key = (hour, event)
                    occupied[key] = occupied.get(key, 0.0) + mass
    for t in range(1, horizon + 1):
        occupied[t, -1] = 1.0 - math.fsum(occupied.get((t, event), 0.0) for event in range(len(model["edge"])))
    return occupied


def scalar(x):
    if type(x) not in (int, float) or not math.isfinite(x):
        raise ValueError("Expected a finite scalar")
    return x


def evaluate(model, decisions):
    # In this public format both battery control and state are identically
    # zero. The same dispatch is used at every history sharing (hour, event).
    supported = ("All shared investments and battery control/state variables zero. "
                 "All negative mismatch zero. Positive mismatch, generation, flows and "
                 "voltages are stored for each actual t/active-event pair.")
    if not isinstance(decisions.get("dispatch_by_period_event"), list):
        raise ValueError("Expected a dispatch list indexed by hour and active event")
    if set(decisions) - {"policy", "indices", "dispatch_by_period_event"} or decisions.get("policy", supported) != supported:
        raise NotImplementedError("Use the zero-storage, nonnegative-mismatch dispatch format")
    assert decisions.get("indices", "edge and block zero-based; -1 none; periods and buses one-based") == "edge and block zero-based; -1 none; periods and buses one-based", "Wrong dispatch indexing"
    source = model["source"]
    assert model["battery"]["initial_MWh"] == 0
    # The registered generator ramp covers the entire output range. Thus
    # every admissible pair of consecutive dispatches also obeys both ramps.
    span = source["pmax"] - source["pmin"]
    assert source["ramp_up"] >= span and source["ramp_down"] <= -span
    buses, edges = model["bus"], model["edge"]
    weights = event_probabilities(model)
    n, m = len(buses), len(edges)
    eps = 1e-8
    cost = []
    for row in decisions["dispatch_by_period_event"]:
        assert isinstance(row, dict) and not set(row) - {"t", "event", "sp", "sq", "P", "Q", "V", "Lp_plus", "Lq_plus", "stage_cost"}, "Unexpected dispatch fields"
        t, event = row["t"], row["event"]
        assert type(t) is int and type(event) is int and (t, event) in weights, "Invalid or duplicate event"
        weight = weights.pop((t, event))
        for name in ("P", "Q", "V", "Lp_plus", "Lq_plus"):
            assert isinstance(row[name], list) and len(row[name]) == (m if name in ("P", "Q") else n), "Invalid dispatch dimension"
            for x in row[name]:
                scalar(x)
        sp, sq = scalar(row["sp"]), scalar(row["sq"])
        assert source["pmin"] - eps <= sp <= source["pmax"] + eps, "Active supply limit"
        assert source["qmin"] - eps <= sq <= source["qmax"] + eps, "Reactive supply limit"
        v, lp, lq = row["V"], row["Lp_plus"], row["Lq_plus"]
        assert min(lp) >= -eps and min(lq) >= -eps, "Negative mismatch"
        active, reactive = lp.copy(), lq.copy()
        active[source["bus"]-1] += sp
        reactive[source["bus"]-1] += sq
        for e, edge in enumerate(edges):
            i, j = edge["f"]-1, edge["t"]-1
            p, q = row["P"][e], row["Q"][e]
            if e == event:
                assert abs(p) <= eps and abs(q) <= eps, "Flow on interrupted line"
                continue
            assert math.hypot(p, q) <= edge["rate"] + eps, "Thermal line limit"
            assert abs(v[j]-v[i] + 2*(p*edge["r"] + q*edge["x"])) <= eps, "Voltage drop"
            active[i] -= p
            active[j] += p
            reactive[i] -= q
            reactive[j] += q
        for i, bus in enumerate(buses):
            assert bus["lo"] - eps <= v[i] <= bus["hi"] + eps, "Voltage outside bounds"
            assert abs(active[i] - model["demand_P"][t-1][i]) <= eps, "Nodal active balance"
            assert abs(reactive[i] - model["demand_Q"][t-1][i]) <= eps, "Nodal reactive balance"
        stage = source["c1"] * sp + model["loss_penalty"] * (sum(lp) + sum(lq))
        if "stage_cost" in row:
            assert math.isclose(stage, scalar(row["stage_cost"]), rel_tol=1e-12, abs_tol=eps), "Stage cost mismatch"
        cost.append(weight * stage)
    assert not weights, "Missing dispatch states"
    return math.fsum(cost)



def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {"passed": False, "category": "format_error", "reason": "Expected a JSON object"}
    if packet.get("instance_id", 'P0436-CINELDI-20180101-8H') != 'P0436-CINELDI-20180101-8H':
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
