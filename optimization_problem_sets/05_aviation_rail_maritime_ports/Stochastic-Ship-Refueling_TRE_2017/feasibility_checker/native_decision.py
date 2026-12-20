"""Replay the submitted policy independently of its optimality claim."""

from fractions import Fraction
import numpy as np


def evaluate(x, p):
    legs = x["legs"]
    v = x["tank_ticks"]
    fuel = np.arange(v + 1, dtype=object)
    den = 1
    opt = {}
    prev = {}
    nv = nc = 0
    ok = True
    rules = p["witness"]["thresholds"]
    if len(rules) != len(legs):
        return {"passed": False}
    for t in reversed(range(len(legs))):
        atoms = legs[t]
        dmax = max(z[0] for z in atoms)
        prices = [x["first_price_ticks"]] if t == 0 else sorted(set(z[1] for z in legs[t - 1]))
        if any(len(a) != 2 or any(type(v) is not int for v in a) for a in rules[t]) or len(
            prices
        ) != len(rules[t]):
            raise ValueError("Expected one integer threshold per price")
        choices = dict(rules[t])
        ok &= sorted(choices) == prices and sum(z[2] for z in atoms) == 4
        costs = np.zeros(v - dmax + 1, dtype=object)
        if prev:
            for d, s, m in atoms:
                costs += m * prev[s][dmax - d : v + 1 - d]
        optcost = np.zeros(v - dmax + 1, dtype=object)
        if opt:
            for d, s, m in atoms:
                optcost += m * opt[s][dmax - d : v + 1 - d]
        opt = {}
        den *= 4
        statevalues = {}
        for s in prices:
            g = costs + s * den * x["fuel_unit"] * fuel[dmax:]
            alt = optcost + s * den * x["fuel_unit"] * fuel[dmax:]
            best = np.minimum.accumulate(alt[::-1])[::-1]
            opt[s] = best[np.maximum(0, np.arange(v + 1) - dmax)] - s * den * x["fuel_unit"] * fuel
            post = np.maximum(np.arange(v + 1), choices[s])
            if not dmax <= choices[s] <= v:
                raise ValueError("Infeasible tank threshold")
            statevalues[s] = g[post - dmax] - s * den * x["fuel_unit"] * fuel
            if t == 0:
                nv += 1
                nc += v - max(dmax, x["initial_fuel_ticks"]) + 1
            else:
                nv += v + 1
                nc += sum(v - max(dmax, j) + 1 for j in range(v + 1))
        prev = statevalues
    exact = Fraction(
        prev[x["first_price_ticks"]][x["initial_fuel_ticks"]], den * x["price_denominator"]
    )
    optimum = Fraction(
        opt[x["first_price_ticks"]][x["initial_fuel_ticks"]], den * x["price_denominator"]
    )
    return decision(
        float(exact),
        ok,
        exact == optimum,
        Fraction(p["witness"]["expected_cost_exact"]) == exact,
        nv,
        nc,
        "Tank threshold, reserve, or transition violation",
        float(optimum),
    )


def decision(value, feasible, optimal, consistent, variables, constraints, violation, optimum=None):
    return dict(
        attained=value,
        feasible=bool(feasible),
        consistent=bool(consistent),
        optimal=None if optimal is None else bool(optimal),
        variables=variables,
        constraints=constraints,
        violation=violation,
        optimum=optimum,
    )
