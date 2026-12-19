"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'III-06') != 'III-06':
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
    t = float(s['threshold'])
    assert math.isfinite(t) and t >= 0
    assert F(s['policy']['below_threshold']) == F(c['theta_low'])
    assert F(s['policy']['at_or_above_threshold']) == F(c['theta_high'])
    a, rate, b, h, cost = map(lambda key: float(F(c[key])), ('A', 'discount', 'theta_high', 'holding_cost', 'control_cost'))
    g = math.sqrt(2 * rate / a)
    k = 2 * rate / (math.sqrt(b * b + 2 * a * rate) + b)
    H = h / rate
    assert abs(H + (cost - H) * math.cosh(g * t) + (H - cost) * k / g * math.sinh(-g * t)) <= 1e-07
    return a * ((cost - H) * g * math.sinh(g * t) + (H - cost) * k * math.cosh(g * t)) / (2 * rate)
