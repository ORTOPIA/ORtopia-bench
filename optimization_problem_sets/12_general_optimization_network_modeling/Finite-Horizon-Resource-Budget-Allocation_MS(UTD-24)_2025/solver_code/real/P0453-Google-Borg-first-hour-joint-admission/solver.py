"""Solve the offline residence-interval allocation LP and export row decisions."""

import hashlib
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction
from pathlib import Path


HALF = Fraction(1, 2)


def load_model(instance):
    fields = {name: index for index, name in enumerate(instance["fields"])}
    left, right = instance["window"]
    capacity = instance["capacity"]
    intervals, weights, demands = [], [], []
    for row in instance["requests"]:
        start = max(left, row[fields["start_clipped_us"]])
        end = min(right, row[fields["end_clipped_us"]])
        priority = row[fields["priority_0_to_11"]]
        intervals.append((start, end))
        weights.append(Fraction((priority + 1) * max(0, end - start), 12 * (right - left)))
        demands.append((row[fields["cpu_scaled"]], row[fields["memory_scaled"]]))

    events = sorted({start for start, end in intervals if start < end})
    constraints = {}
    for event in events:
        for resource, limit in enumerate(capacity):
            coefficients = tuple(
                demand[resource] if start <= event < end else 0
                for (start, end), demand in zip(intervals, demands)
            )
            if any(coefficients):
                constraints[coefficients] = min(constraints.get(coefficients, limit), limit)
    return weights, list(constraints.items())


def actual_reward(actions, weights):
    return sum(
        weight * (4 * min(action, HALF) + 2 * max(0, action - HALF)) / 3
        for action, weight in zip(map(Fraction, actions), weights)
    )


def export(path, instance_hash, problem_id, actions, objective):
    record = {
        "schema_version": "benchmark.template.v1",
        "problem_id": problem_id,
        "instance_sha256": instance_hash,
        "decisions": {"x": actions},
        "objective": float(objective),
    }
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(record, allow_nan=False, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def make_feasible(actions, constraints):
    exact = [Fraction(action) for action in actions]
    factor = Fraction(1)
    safety = 1 - Fraction(1, 2**50)
    for coefficients, limit in constraints:
        load = sum(coefficient * action for coefficient, action in zip(coefficients, exact)
                   if coefficient and action)
        if load:
            factor = min(factor, safety * limit / load)
    if factor == 1:
        return actions

    repaired = []
    for action in exact:
        target = action * factor
        rounded = float(target)
        if rounded > target:
            rounded = math.nextafter(rounded, 0.0)
        repaired.append(rounded)
    return repaired


def upper_bound(weights, constraints, multipliers, unit):
    """Evaluate a rational Lagrangian upper bound from nonnegative LP prices."""
    prices = [Fraction(max(0.0, -float(value))) / unit for value in multipliers]
    bound = sum(price * limit for price, (_, limit) in zip(prices, constraints))
    for index, weight in enumerate(weights):
        charge = sum(price * row[index] for price, (row, _) in zip(prices, constraints))
        bound += HALF * (max(0, weight * 4 / 3 - charge) + max(0, weight * 2 / 3 - charge))
    return bound


def main():
    invocation = time.monotonic()
    try:
        seconds_left = int(os.environ["ORTOPIA_SECONDS_LEFT"])
    except KeyError:
        seconds_left = 10
    for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
        os.environ[variable] = "2"

    input_path, output_path = map(Path, sys.argv[1:])
    raw = input_path.read_bytes()
    instance = json.loads(raw)
    instance_hash = hashlib.sha256(raw).hexdigest()
    problem_id = instance["model"]
    weights, constraints = load_model(instance)
    unit = instance["resource_unit"]
    if any(limit < 0 for limit in instance["capacity"]):
        raise ValueError("Negative capacity is infeasible")
    export(output_path, instance_hash, problem_id, [0.0] * len(weights), 0)
    if not weights or seconds_left <= 0:
        return

    from scipy.optimize import OptimizeWarning, linprog

    # Equal resource use and decreasing slopes make these two blocks equivalent to x.
    costs = [-float(weight * slope / 3) for weight in weights for slope in (4, 2)]
    matrix = [[coefficient / unit for coefficient in row for _ in range(2)]
              for row, _ in constraints]
    limits = [limit / unit for _, limit in constraints]
    solve_time = max(0.01, seconds_left - (time.monotonic() - invocation) - 0.5)
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", message="Unrecognized options.*threads", category=OptimizeWarning)
        result = linprog(
            costs, A_ub=matrix or None, b_ub=limits or None, bounds=(0.0, 0.5),
            method="highs-ds", options={"time_limit": solve_time, "threads": 2,
                                       "primal_feasibility_tolerance": 1e-10,
                                       "dual_feasibility_tolerance": 1e-10},
        )
    if result.x is None:
        print(f"Retained zero incumbent: {result.message}", file=sys.stderr)
        return

    actions = [max(0.0, min(1.0, float(first + second)))
               for first, second in zip(result.x[::2], result.x[1::2])]
    actions = make_feasible(actions, constraints)
    objective = actual_reward(actions, weights)
    export(output_path, instance_hash, problem_id, actions, objective)

    if result.success:
        bound = upper_bound(weights, constraints, result.ineqlin.marginals, unit)
        print(f"Objective {float(objective):.16g}; certified gap <= {float(bound - objective):.3g}",
              file=sys.stderr)


if __name__ == "__main__":
    main()
