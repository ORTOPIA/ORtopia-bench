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
    eta = float(F(c['elasticity_at_reference']))
    assert eta > 0
    rate = float(F(c['reference_units'], c['reference_weeks']))*math.exp(eta-1)
    price = float(F(c['reference_price_cents'], 100))/eta
    size = c['inventory']
    t = c['horizon_weeks']
    poly = [F(1)]
    for n in range(1, size + 1):
        old = poly
        poly = [F(1)] + [rate * v / (j + 1) for j, v in enumerate(old)]
        assert all(math.isclose(j*poly[j],rate*old[j-1],rel_tol=1e-14) for j in range(1,n+1))
    total = sum((v * t ** i for i, v in enumerate(poly)))
    prior = sum((v * t ** i for i, v in enumerate(old)))
    assert abs(s['initial_price'] - float(price) * (1 + math.log(total / prior))) < 1e-10
    return float(price) * math.log(total)
