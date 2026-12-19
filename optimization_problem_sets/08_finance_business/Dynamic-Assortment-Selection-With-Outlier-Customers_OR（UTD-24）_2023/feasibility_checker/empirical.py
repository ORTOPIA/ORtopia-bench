"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'field_case_20261207') != 'field_case_20261207':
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

def verify(c, s):
    A = c['training_counts']
    B = c['evaluation_counts']
    p = c['prices_cents']
    i = c['brands'].index(s['fixed_offer'])
    N = c['periods']
    assert all((n > 0 for n in A + B)) and all((0 < F(n, max(B)) <= 1 for n in B))

    def revenue(j, counts):
        return F(counts[j] * p[j], (max(counts) + counts[j]) * max(p))
    assert revenue(i, A) == max((revenue(j, A) for j in (0, 1)))
    target = max([F(0)] + [revenue(j, B) for j in (0, 1)])
    return N * (target - revenue(i, B))
