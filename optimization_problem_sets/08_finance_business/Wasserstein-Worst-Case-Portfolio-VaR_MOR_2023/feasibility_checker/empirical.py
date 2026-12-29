"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'III-09') != 'III-09':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Normal loss fit and Wasserstein transport law with an implicit quantile', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(c, s):
    vreturn = F(c['return_variance'])
    mreturn = F(c['return_mean'])
    assert vreturn > 0
    from statistics import NormalDist
    if not all((text in s['optimal_law'] for text in ('transport every y in [a,q) to q', 'leave the rest unchanged', 'integral_a^q (q-y) phi_m,sigma(y)dy=theta', 'Strict quantile'))):
        raise NotImplementedError('Unsupported transport rule')
    assert c['portfolio'] == [1] and c['norm'] == 'absolute' and 0<F(c['alpha'])<1 and F(c['W1_radius'])>0
    sd = math.sqrt(vreturn)
    mu = -float(mreturn)
    z = NormalDist().inv_cdf(1 - F(c['alpha']))
    theta = float(F(c['W1_radius']))
    assert math.isclose(s['loss_mean'], mu, rel_tol=1e-12) and math.isclose(s['loss_sd'], sd, rel_tol=1e-12)
    normal = NormalDist()
    a = normal.inv_cdf(1 - F(c['alpha']))

    def transport(q):
        return sd * (q * (normal.cdf(q) - normal.cdf(a)) - normal.pdf(a) + normal.pdf(q))
    left = a
    right = a + 1
    while transport(right) < theta:
        right = a + 2*(right-a)
    for _ in range(80):
        middle = (left + right) / 2
        if transport(middle) > theta:
            right = middle
        else:
            left = middle
    assert left > a and transport(left) <= theta and (abs(transport(left) - theta) <= 1e-12)
    return mu + sd * left
