"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0468-USBANK-FIRST-CONTACT-20020701') != 'P0468-USBANK-FIRST-CONTACT-20020701':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value, optimal = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Fluid allocation and accounting for the submitted FCFS trajectory, excluding a stochastic path proof', 'optimality_checked': True, 'optimality_scope': 'fluid_allocation', 'optimality_passed': optimal, 'value': score}
from fractions import Fraction as F
from itertools import combinations

def verify(d, s):
    theta = [F(x, d['theta_denominator']) for x in d['theta_numerator']]
    assert all((0 < t < 1 for t in theta))
    lam = d['lambda']
    mu = d['mu']
    eps = d['epsilon']
    caps = [u - eps for u in mu]
    lines = [(1, 0, 0), (1, 0, lam[0]), (0, 1, 0), (0, 1, lam[1]), (1, 1, caps[0]), (1, 1, sum(lam) - caps[1])]
    vertices = set()
    for (a, b, c), (u, v, w) in combinations(lines, 2):
        det = a * v - b * u
        if det == 0:
            continue
        x = F(c * v - b * w, det)
        y = F(a * w - c * u, det)
        flow = (x, lam[0] - x, y, lam[1] - y)
        if min(flow) >= 0 and x + y <= caps[0] and (sum(lam) - x - y <= caps[1]):
            vertices.add(flow)

    def reward(x):
        return sum((v * q for v, q in zip(x, theta)))
    policy = s['attaining_admissible_online_policy']
    if policy['name'] != 'adaptive FCFS with fixed initial assignments and vanishing exploration':
        raise NotImplementedError('Unknown online service policy')
    assert policy['true_payoffs_hidden_from_policy'] is True
    limits = list(map(F, policy['constraint_7_limit_by_type']))
    assert len(limits) == len(lam) and all((v >= 0 for v in limits))

    def compatible(flow):
        load = [flow[0] + flow[2], flow[1] + flow[3]]
        return all((sum((flow[2 * i + j] / (mu[j] - load[j]) for j in range(2))) == limits[i] for i in range(2)))
    submitted = s.get('limiting_route_flows', s.get('auxiliary_lp', {}).get('optimal_flow'))
    if submitted is not None:
        assert isinstance(submitted, list) and len(submitted) == 4 and not any(isinstance(x, bool) for x in submitted)
        flow = tuple(F(str(x)) for x in submitted)
        assert min(flow) >= 0
        assert [sum(flow[2*i:2*i+2]) for i in range(2)] == lam
        assert all(flow[j] + flow[j+2] <= caps[j] for j in range(2))
        assert compatible(flow)
    else:
        flows = [v for v in vertices if compatible(v)]
        if len(flows) != 1:
            raise NotImplementedError('Supply limiting_route_flows to identify a unique allocation')
        flow = flows[0]
    optimal = all(reward(v) <= reward(flow) for v in vertices)
    assert sum(caps) > sum(lam) > max(caps) and min((m - l for m, l in zip(mu, lam))) > eps
    assert all((any((v[k] > 0 for v in vertices)) for k in range(4)))
    assert d['alpha'] >= max((F(7 * m, eps * eps) for m in mu)) and d['beta'] > 1 and (d['H0'] >= 4)
    load = [flow[0] + flow[2], flow[1] + flow[3]]
    means = [sum((flow[i * 2 + j] / (mu[j] - load[j]) for j in range(2))) for i in range(2)]
    policy = s['attaining_admissible_online_policy']
    assert list(map(F, policy['constraint_7_limit_by_type'])) == means
    a = policy['time_40_sample']
    assert [v - w for v, w in zip(a['first_assignments'], a['completions'])] == a['in_system']
    assert [sum(a['first_assignments'][k:k + 2]) for k in (0, 2)] == a['arrivals']
    assert all((0 <= x <= y for x, y in zip(a['payoff'], a['completions'])))
    assert all((type(x) is int and x >= 0 for key in ('arrivals', 'first_assignments', 'completions', 'payoff', 'in_system') for x in a[key]))
    assert len(a['first_assignments']) == len(a['completions']) == len(a['payoff']) == len(a['in_system']) == 4
    return reward(flow), optimal
