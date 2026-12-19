"""Exact expected cost and valid population bounds for a frozen synthetic appointment instance."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


def charge(completion, appointment, underage, overage):
    return overage * max(0, completion - appointment) + underage * max(0, appointment - completion)


def evaluate(parameters, schedule):
    n = parameters["n"]
    maxima = parameters["duration_maxima"]
    under = list(map(lambda v: Fraction(str(v)), parameters["underage_rates"]))
    over = list(map(lambda v: Fraction(str(v)), parameters["overage_rates"]))
    law = parameters["synthetic_joint_law"]
    if set(law) != {"uniform_integer_lower", "product_uniform_weight", "all_maxima_atom_weight"}:
        raise ValueError("The exact evaluator supports the registered two-component mixture")
    lower_duration = law["uniform_integer_lower"]
    weight_product = Fraction(*law["product_uniform_weight"])
    weight_max = Fraction(*law["all_maxima_atom_weight"])
    if (type(n) is not int or n < 1 or len(schedule) != n + 1 or schedule[0] != 0
            or any(type(time) is not int for time in schedule)
            or not (len(maxima) == len(under) == len(over) == n)
            or type(lower_duration) is not int or lower_duration < 0
            or any(type(v) is not int or v < lower_duration for v in maxima)
            or any(v < 0 for v in under + over) or not 0 <= weight_product <= 1
            or weight_product + weight_max != 1 or parameters["dummy_duration"] != 0):
        raise ValueError("The recorded schedule or law is outside the original supported domain")

    mass = Counter({0: 1})
    paths = 1
    max_completion = 0
    lower_parts, product_costs, atom_costs = [], [], []
    for i, (limit, u, o) in enumerate(zip(maxima, under, over)):
        durations = range(lower_duration, limit + 1)
        next_mass = Counter()
        for completion, count in mass.items():
            actual_start = max(schedule[i], completion)
            for duration in durations:
                next_mass[actual_start + duration] += count
        paths *= len(durations)
        if sum(next_mass.values()) != paths:
            raise RuntimeError("Population recursion failed to conserve probability")
        product_expected = sum(count * charge(completion, schedule[i+1], u, o)
                               for completion, count in next_mass.items()) / paths
        product_costs.append(product_expected)
        max_completion = max(schedule[i], max_completion) + limit
        atom_costs.append(charge(max_completion, schedule[i+1], u, o))
        # Conditional on the previous durations in the independent-product
        # component, actual start is known. Allow the relative next
        # appointment to be chosen separately in each such state for a bound.
        relaxed = min(sum(charge(duration, target, u, o) for duration in durations)
                      for target in durations) / len(durations)
        lower_parts.append(relaxed)
        mass = next_mass

    upper = weight_product * sum(product_costs) + weight_max * sum(atom_costs)
    lower = weight_product * sum(lower_parts)
    if not lower <= upper:
        raise RuntimeError("The certified interval does not contain the feasible objective")
    return {
        "appointments": schedule,
        "population_lower_bound_exact": str(lower),
        "feasible_population_objective_exact": str(upper),
        "population_upper_bound_exact": str(upper),
        "product_branch_costs": [str(x) for x in product_costs],
        "maxima_atom_costs": [str(x) for x in atom_costs],
        "conditional_relaxation_costs": [str(x) for x in lower_parts],
        "full_domain": "all integer appointment vectors with the first appointment fixed at zero",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("proposal", type=Path)
    args = parser.parse_args()
    params = json.loads(args.instance.read_bytes())["parameters"]
    appointments = json.loads(args.proposal.read_bytes())["evidence"]["appointments"]
    print(json.dumps(evaluate(params, appointments), indent=2))


if __name__ == "__main__":
    main()
