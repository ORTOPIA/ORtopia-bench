"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0084-REAL45-R3') != 'P0084-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value, optimum = verify84(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    # Relaxing the number of vehicles gives a lower bound. An attaining
    # partition within the fleet limit also gives an exact optimum.
    result = dict(passed=True, category="verified", scope="empirical primal constraints",
                  feasibility_passed=True, objective_verified=True, value=score,
                  optimality_checked=optimum is not None,
                  optimality_passed=None if optimum is None else value==optimum)
    if optimum is not None:
        result["verified_optimum"] = float(optimum)
    return result
from fractions import Fraction as Q
import numpy as np
import itertools

def verify84(x, d):
    n = x['n']
    L = x['L']
    routes = d['routes']
    dem = x['demand']
    Qcap = x['Q']
    mats = x['theta']
    assert n == 18 and len(routes) == L and (x['terminal'] == 0) and (len(mats) == x['T'])
    assert x['rho'] == 1 and x['intercept'] == 0 and (x['tau'] > 0)
    if type(routes) is not list or any(type(t) is not list or any(type(i) is not int for i in t) for t in routes):
        raise ValueError("Use a list of routes containing integer customer IDs")
    assert sorted(itertools.chain.from_iterable(routes)) == list(range(1, n + 1))
    assert all((len(a) >= len(b) for a, b in itertools.pairwise(routes)))
    assert min(dem) > 0 and max(dem) <= Qcap
    numer = 0
    exit_arc = [0] * n
    for trip in routes:
        assert sum((dem[i - 1] for i in trip)) <= Qcap
        for a, b in zip(trip, trip[1:]):
            exit_arc[a - 1] = 1 << b - 1
        for M in mats:
            duration = 0
            loc = 0
            for cust in trip:
                duration += M[loc][cust]
                loc = cust
            numer += max(0, duration + x['terminal'] + x['intercept'] - x['tau'])
    masks = np.arange(1, 1 << n, dtype=np.int64)
    cuts = np.zeros_like(masks)
    weight = cuts.copy()
    for i, b in enumerate(exit_arc):
        inside = masks >> i & 1
        cuts += inside * (masks & b == 0)
        weight += inside * dem[i]
    assert np.all(cuts * Qcap >= weight)
    A = np.array(mats, np.int64)
    routecost = {}

    def extend(last, bits, room, times):
        if bits:
            price = int(np.maximum(0, times - x['tau']).sum())
            routecost[bits] = min(price, routecost.get(bits, 10 ** 16))
        for j, r in enumerate(dem):
            if room >= r and (not bits >> j & 1):
                extend(j + 1, bits | 1 << j, room - r, times + A[:, last, j + 1])
    extend(0, 0, Qcap, np.zeros(len(mats), np.int64))
    R = [[] for _ in range(n)]
    for b, c in routecost.items():
        for j in range(n):
            if b >> j & 1:
                R[j].append((b, c))
    # Minimize fleet usage among tied minimum-cost partitions. Reordering
    # routes by length and padding with empty routes preserves their cost.
    best = [(0, 0)] * (1 << n)
    for z in range(1, len(best)):
        best[z] = min((best[z ^ b][0] + c, best[z ^ b][1] + 1)
                      for b, c in R[z.bit_length() - 1] if z & b == b)
    lower, vehicles = best[-1]
    optimum = Q(lower, len(mats) + 1) if vehicles <= L or numer == lower else None
    return Q(numer, len(mats) + 1), optimum
