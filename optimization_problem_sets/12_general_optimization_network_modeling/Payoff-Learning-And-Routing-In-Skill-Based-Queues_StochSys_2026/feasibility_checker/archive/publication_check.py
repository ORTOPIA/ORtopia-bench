"""Validate limiting FCFS flows and evaluate them separately from optimality."""
import importlib.util
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NAMES = {
    "vanishing_exploration_adaptive_fcfs",
    "adaptive_fcfs_vanishing_exploration",
    "adaptive FCFS with fixed initial assignments and vanishing exploration",
}


def module(name):
    path = ROOT / name
    spec = importlib.util.spec_from_file_location("_validate_" + path.stem, path)
    mod = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(ROOT))
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.path.remove(str(ROOT))
    return mod


def numbers(values):
    if not isinstance(values, list) or any(type(x) not in (int, float, str) for x in values):
        raise ValueError("Use an array of finite rates or rational strings")
    return [F(str(x)) for x in values]


def vector(v, size, denominator, geo):
    if isinstance(v, list):
        if len(v) == 1 and isinstance(v[0], list):
            v = v[0]
        if len(v) != size:
            raise ValueError("Wrong route count")
        return numbers(v)
    # For compatibility with exact packed route vectors in the archive.
    return [F(int(x), denominator) for x in geo.read_flows(v, size, denominator)]


def from_queue_limits(q, lam, mu, eps):
    """Invert the two-server queue equations for uniquely identified rational flows."""
    if len(q) != 2 or min(q) < 0:
        raise ValueError("Two nonnegative queue limits required")
    # Residual rates a,b satisfy a+b=h and mu[0]/a+mu[1]/b=sum(q)+2.
    h = sum(mu) - sum(lam)
    c = sum(q) + 2
    bcoef = mu[0] - mu[1] + c * h
    disc = bcoef**2 - 4 * c * mu[0] * h
    if disc < 0:
        raise ValueError("Inconsistent queue limits")
    root = F(math.isqrt(disc.numerator), math.isqrt(disc.denominator))
    if root**2 != disc:
        raise ValueError("For irrational implied rates submit the flows explicitly")
    candidates = set()
    for a in {(bcoef + root) / (2 * c), (bcoef - root) / (2 * c)}:
        b = h - a
        if min(a, b) < eps:
            continue
        if a == b:
            if all(qi * a == li for qi, li in zip(q, lam)):
                raise ValueError("Queue limits alone do not identify the route flows")
            continue
        rates = []
        for qi, li in zip(q, lam):
            left = (b * qi - li) * a / (b - a)
            rates.extend([left, li - left])
        if min(rates) >= 0 and rates[0] + rates[2] == mu[0] - a:
            candidates.add(tuple(rates))
    if len(candidates) != 1:
        raise ValueError("Queue limits must identify one feasible flow vector")
    return list(candidates.pop())


def evaluate(d, s):
    submitted = s.get("attaining_admissible_online_policy", {})
    if s.get("policy", submitted.get("name")) not in NAMES:
        raise ValueError("Unrecognized FCFS policy")
    for item in (s, submitted):
        if (item.get("true_payoffs_hidden_from_policy", True) is not True
                or item.get("uses_true_payoff_means", False) is not False or "iid" in item):
            raise ValueError("Use arrival marking with vanishing exploration and hidden means")
    queues = submitted.get("constraint_7_limit_by_type", s.get("constraint_7_limit_by_type"))
    if queues is not None:
        queues = numbers(queues)
    flow = s.get("limiting_route_flows", s.get("auxiliary_lp", {}).get("optimal_flow"))
    routing = submitted.get("limiting_routing_probabilities", s.get("limiting_routing_probabilities"))
    if "server_profile" in d:
        geo = module("geometry54.py")
        caps, ranks, unit, unused, lam, eps = geo.star_inputs(d)
        n = len(caps)
        rates = vector(flow, n, unit, geo) if flow is not None else None
        if routing is not None:
            prob = vector(routing, n, int(caps.sum()) - unused, geo)
            implied = [v * lam for v in prob]
            if rates is not None and implied != rates:
                raise ValueError("Conflicting probabilities and flows")
            rates = implied
        capacities = [F(int(cap), unit) for cap in caps]
        if rates is None or sum(rates) != lam or any(
                not 0 <= x <= c for x, c in zip(rates, capacities)):
            raise ValueError("Route flow conservation or capacity violation")
        if queues is not None and queues != [sum(x / (eps + c - x) for x, c in zip(rates, capacities))]:
            raise ValueError("Inconsistent queue limit")
        for branch, mode in (("original_algorithm_1", "original"), ("attaining_admissible_online_policy", "adaptive")):
            sample = s.get(branch, {}).get("time_40_sample")
            if sample is not None and sample != geo.star_trace(d, caps, ranks, unit, unused, lam, eps, mode):
                raise ValueError("Inconsistent sample path")
        # For a fixed total load, the unused capacity has reward at least min(theta).
        value = sum(x * int(rank) for x, rank in zip(rates, ranks)) / (n + 1)
        upper = F(sum(int(c) * int(r) for c, r in zip(caps, ranks)) - unused * int(min(ranks)),
                  unit * (n + 1))
    else:
        lam, mu, eps = numbers(d["lambda"]), numbers(d["mu"]), F(str(d["epsilon"]))
        rates = numbers(flow) if flow is not None else None
        if routing is not None:
            implied = [p * x for p, x in zip(numbers(routing), (lam[0], lam[0], lam[1], lam[1]), strict=True)]
            if rates is not None and implied != rates:
                raise ValueError("Inconsistent routing probabilities")
            rates = implied
        if rates is None and queues is not None:
            rates = from_queue_limits(queues, lam, mu, eps)
        if (rates is None or len(rates) != 4 or min(rates) < 0
                or [sum(rates[:2]), sum(rates[2:])] != lam):
            raise ValueError("Route count or flow conservation violation")
        slack = [mu[j] - rates[j] - rates[j + 2] for j in range(2)]
        if min(slack) < eps:
            raise ValueError("Insufficient service slack")
        if queues is not None and queues != [
                sum(rates[i + j] / slack[j] for j in range(2)) for i in (0, 2)]:
            raise ValueError("Inconsistent queue limits")
        value = sum(x * r for x, r in zip(rates, d["theta_numerator"])) / d["theta_denominator"]
        upper = F(module("inspect54.py").independently(d)["objective_rate"])
    if "objective_value" in s and not math.isclose(float(F(str(s["objective_value"]))), float(value),
                                                    rel_tol=1e-12, abs_tol=1e-12):
        raise ValueError("Incorrect reported reward rate")
    if "exact_long_run_expected_reward_rate" in s and F(s["exact_long_run_expected_reward_rate"]) != value:
        raise ValueError("Incorrect exact reward rate")
    return dict(passed=True, feasibility_passed=True, value=float(value), objective_exact=str(value),
                optimality_checked=True, optimality_passed=value == upper, optimality_scope="fluid_allocation",
                feasibility_scope="FCFS limiting rates and capacity; solver information access is not observable")


def check(instance_path, solution_path):
    try:
        d = json.loads(Path(instance_path).read_bytes())
        v = json.loads(Path(solution_path).read_bytes())
        s = v.get("decisions", v.get("decision_variables", v.get("solution", v)))
        return evaluate(d, s)
    except (AssertionError, KeyError, TypeError, ValueError, IndexError, ArithmeticError, OSError, AttributeError) as exc:
        return dict(passed=False, reason=str(exc)[:180])
