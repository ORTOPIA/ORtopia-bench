"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'IV-08') != 'IV-08':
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
    n = c['joint_counts']
    mass = list(map(sum, n))
    p = [F(k, sum(mass)) for k in mass]
    x0 = c['initial_observed']
    b = F(c['discount'])

    def E(x, a, k):
        return sum((F(w, mass[x]) * c['cost_action_by_hidden'][a][j] ** k for j, w in enumerate(n[x])))

    def policy_value(policy):
        avg = sum((p[i] * E(i, policy[i], 1) for i in range(2)))
        sq = sum((p[i] * E(i, policy[i], 2) for i in range(2)))
        mean_f = b * avg / (1 - b)
        var_f = b * b * (sq - avg ** 2) / (1 - b * b)
        return E(x0, policy[x0], 2) + 2 * E(x0, policy[x0], 1) * mean_f + var_f + mean_f ** 2
    policy = s['policy_by_observation']
    assert len(policy) == len(n) and all((type(a) is int and 0 <= a < len(c['cost_action_by_hidden']) for a in policy))
    return policy_value(policy)
