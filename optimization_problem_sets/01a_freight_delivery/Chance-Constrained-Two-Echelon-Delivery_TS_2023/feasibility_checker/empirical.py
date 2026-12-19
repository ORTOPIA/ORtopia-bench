"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'lockernyc_two_echelon') != 'lockernyc_two_echelon':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(ins, sol):
    W = ins['edge_cost_metres']
    customers = ins['nodes'][2:]
    n = len(customers)
    probs = list(map(F, ins['probabilities']))
    theta = ins['capacity_first'] // ins['capacity_second']
    seen = []
    witness = 0
    for group in sol['trees']:
        assert 1 <= len(group) <= theta
        edges = {(0, 1)}
        for route in group:
            assert route and len(route) == len(set(route)) and all((type(i) is int and 0 <= i < n for i in route))
            loads = [sum((customers[i]['parcels'][s] for i in route)) for s in range(len(probs))]
            assert sum((p for p, load in zip(probs, loads) if load <= ins['capacity_second'])) >= F(ins['reliability'])
            walk = [1] + [i + 2 for i in route] + [1]
            edges.update((tuple(sorted(pair)) for pair in zip(walk, walk[1:])))
            seen.extend(route)
        witness += sum((W[i][j] for i, j in edges))
    assert sorted(seen) == list(range(n)) and sol['trees']
    return witness
