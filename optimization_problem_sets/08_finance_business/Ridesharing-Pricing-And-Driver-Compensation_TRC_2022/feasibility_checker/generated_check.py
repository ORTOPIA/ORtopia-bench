"""Feasibility checks for freshly generated instances."""

import math
import numpy as np


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def finite(value):
    value = float(value)
    require(math.isfinite(value), "Nonfinite objective")
    return value


def result(value, kind="feasible_value"):
    return dict(passed=True, feasibility_passed=True, objective=finite(value),
                objective_kind=kind, category="verified", verification_scope="generated_instance")


def verify(d, a, s, instance, scratch):
    prices = s["policy_action_index"]
    require(set(s) == {"policy_action_index"} and prices.dtype.kind in "iu", "Expected one integer action per state")
    if "shared_premium_reserve" in d:
        import rideshare_budget as budget
        spec=budget.arrays(d)
        clock, B = spec[:2]
        require(prices.shape == (sum(map(len,clock)), B+1), "Expected actions indexed by state and remaining reserve")
        coords = (f"{state}|reserve={b}" for hour in clock for state in hour for b in range(B+1))
        p = dict(zip(coords,map(int,prices.ravel())))
        report = budget.check_submission(d,{"policy_action_index":p})
        require(report["passed"], "Invalid shared reserve allocation")
        return result(report["objective_recomputed"])
    model = d["model_data"]
    reward = model["transition_reward"]
    keys = [v["id"] for v in model["states"] if v["id"] in reward]
    require(prices.shape == (len(keys),), "Expected one price action per nonterminal state")
    values = {"terminal":0.}
    for state, i in reversed(list(zip(keys,map(int,prices)))):
        require(0 <= i < len(reward[state]), "Action index out of range")
        action = reward[state][i]
        continuation = sum(row["probability"]*values[row["state"]] for row in action["next"])
        values[state] = action["reward"] + model["gamma"]*continuation
    return result(sum(values[state]*weight for state,weight in model["initial_distribution"].items()))
