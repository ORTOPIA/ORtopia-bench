"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'IV-04') != 'IV-04':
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
    assert type(s['staff']) is int and s['staff'] >= 0
    assert s['policy'] == 'Serve min(population, staffing) at all times.'
    assert F(c['mu_per_min']) == F(c['gamma_per_min'])
    from scipy.integrate import quad
    from scipy.stats import poisson
    staff = s['staff']
    mu = float(F(c['mu_per_min']))
    duration = c['minutes']
    assert staff <= 100000000

    def expected(count):

        def cost(t):
            m = count / (duration * mu) * -math.expm1(-mu * t)
            return mu * (m * poisson.sf(staff - 1, m) - staff * poisson.sf(staff, m))
        return quad(cost, 0, duration)[0]
    values = c['arrival_counts_by_day'].values()
    return float(F(c['staff_cost'])) * staff + float(F(c['loss_per_abandon'])) * math.fsum(map(expected, values)) / len(values)
