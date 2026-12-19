"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'contract_milling_workload') != 'contract_milling_workload':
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

def verify(j, s):
    R = F
    m = [F(u['m_workyears']) for u in j['classes']]
    variance_ratio = [F(u['scv']) for u in j['classes']]
    assert m[0] < m[1]
    a = 1 / sum(m)
    scale = 2 * a
    M = [v * scale for v in m]
    assert sum((v * a for v in m)) == 1
    A = 2 * R(j['price_at_unconstrained_peak'])
    alpha = A / sum((v * v for v in M))
    V = sum((v * v * (1 + cv) / 2 for v, cv in zip(M, variance_ratio)))
    lead = R(j['guarantee_workyears'])
    fee = R(j['expedite_fee_per_order'])
    W2 = scale * lead ** 2
    beta2 = (fee / m[-1]) ** 2 / scale
    betaW = fee * lead / m[-1]
    t = s['normalized_root_approx']
    W = s['workload_width']
    assert 0 < t < math.pi / 2 and math.isclose(W ** 2, float(W2), rel_tol=1e-09)
    assert math.isclose(2 * float(alpha * V) * t * math.tan(t), float(betaW), rel_tol=1e-09)
    assert math.sqrt(beta2) <= 2 * alpha * F(j['max_drift'])
    assert s['policy'] == 'psi(w)=V*(t/W)*tan(t*w/W)'
    return float(alpha * V ** 2 / W2) * t * t
