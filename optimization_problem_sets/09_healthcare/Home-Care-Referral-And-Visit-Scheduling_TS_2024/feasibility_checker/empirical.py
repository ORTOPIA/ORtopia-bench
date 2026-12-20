"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0452-UPPSALA-HOME-VISITS') != 'P0452-UPPSALA-HOME-VISITS':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value, bound, dual_valid = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    # Feasible occupancy measures do not need dual prices. Only a valid
    # price certificate with zero primal-dual gap proves optimality.
    result = dict(passed=True, category="verified", scope="Primal support and state balance",
                  feasibility_passed=True, objective_verified=True, value=score,
                  optimality_checked=False, optimality_passed=None)
    if bound is not None:
        result["certificate_verified"] = dual_valid
        if not dual_valid:
            result.update(passed=False, category="invalid_certificate",
                          reason="A submitted dual price violates the pricing inequalities")
        elif value == bound:
            result.update(optimality_checked=True, optimality_passed=True,
                          verified_optimum=score)
    return result
from fractions import Fraction as F
import itertools

def verify(model, sol):

    def exact(v):
        if isinstance(v, dict):
            return {k: exact(t) for k, t in v.items()}
        if isinstance(v, list):
            return list(map(exact, v))
        return F(str(v)) if type(v) is float else v
    data = exact(model)
    pmf = data['visit_count_pmf'][0][1:]
    assert data['visit_count_pmf'] == [[0] + pmf] and sum(pmf) == 1
    a = F(round(F(103, 365) * 100), 100)
    arrivals = [(1 - a) ** 2, 2 * a * (1 - a), a * a]
    assert data['arrival_laws'] == [[{'family': 'finite_pmf', 'probabilities': arrivals}]]
    mu = 2 * a
    assert (data['K'], data['L'], data['max_visits'], data['h'], data['first_visit_target']) == (1, 1, [4], [1], [2])
    assert data['travel_time'] == [[0, F(1, 4)], [F(1, 4), 0]] and data['M'] == 64
    assert data['x_max'] == [[[[2, 4, 4, 4]]], [[[0, 0, 0, 0]]]] and data['y_max'] == [[2]]
    assert data['service_time'] == [1] and data['shift_length'] == 3 and (data['overtime_limit'] == 1)
    assert data['weights'] == dict(rejection=4, diversion=F(5, 2), overtime=F(3, 2), travel=1)
    m = sum(((i + 1) * v for i, v in enumerate(pmf)))
    continuation = [sum(pmf[i + 1:]) / sum(pmf[i:]) for i in range(3)]
    gamma, epsilon = (data['gamma'], data['epsilon'])
    assert 0 < gamma < 1 and 0 < epsilon < 1
    supplied = "prices" in sol or "structural_zero_prices" in sol
    if supplied:
        prices = sol["prices"]
        if (sol["structural_zero_prices"] != [0] * 4 or type(prices) is not list
                or len(prices) != 6 or any(type(p) not in (str, float, int) for p in prices)):
            raise ValueError("Expected six prices and four structural zeros")
        eta, *multipliers = map(F, prices)
    else:
        eta, multipliers = F(0), [F(0)] * 5
    dual_valid = min(multipliers) >= 0
    tau = multipliers[:4]
    rho = multipliers[-1]
    dot = lambda xs, ys: sum((x * y for x, y in zip(xs, ys)))
    support = {(tuple(q['state']), tuple(map(F, q['action']))): F(q['mass']) for q in sol['support']}
    assert len(support) == len(sol['support']) and min(support.values()) > 0
    seen = set()
    balance = [F(0)] * 6
    primal = F(0)
    records = allocations = 0
    for state in itertools.product(range(3), range(5), range(5), range(5), range(3)):
        *x, y = state
        before = eta + dot(x, tau) + rho * y
        least = None
        for rejected in range(y + 1):
            for later in range(y - rejected + 1):
                today = y - rejected - later
                allocations += 1
                maximum_next = [later, x[0] + today, x[1], x[2]]
                assert all((v <= bound for v, bound in zip(maximum_next, [2, 4, 4, 4])))
                future = [later] + [n * p for n, p in zip(maximum_next[1:], continuation)]
                after = eta + dot(future, tau) + rho * mu
                due = sum(x) + today
                for served in range(due + 1):
                    diverted = due - served
                    travel = F(1, 2) if served else F(0)
                    overtime = max(0, travel + served - 3)
                    if overtime > 1:
                        continue
                    act = (today, later, rejected, diverted, overtime, travel)
                    records += 1
                    w = int(bool(served))
                    f = F(1, 4)
                    assert served <= 64 * w and f + F(1, 4) <= travel + 64 * (1 - w)
                    assert travel + served <= 3 + overtime
                    cost = 4 * m * rejected + F(5, 2) * diverted + F(3, 2) * overtime + travel
                    score = cost + gamma * after
                    if before > score:
                        dual_valid = False
                    least = score if least is None else min(least, score)
                    k = (state, act)
                    if k in support:
                        seen.add(k)
                        mass = support[k]
                        primal += cost * mass
                        coeff = [1 - gamma] + [xx - gamma * ff for xx, ff in zip(x, future)] + [y - gamma * mu]
                        balance = [v + mass * vv for v, vv in zip(balance, coeff)]
    assert seen == set(support)
    bound = eta + epsilon * sum(tau) + rho * mu
    assert balance[0] == 1 and min(balance[1:5]) >= epsilon and (balance[-1] >= mu)
    return primal, bound if supplied else None, dual_valid
