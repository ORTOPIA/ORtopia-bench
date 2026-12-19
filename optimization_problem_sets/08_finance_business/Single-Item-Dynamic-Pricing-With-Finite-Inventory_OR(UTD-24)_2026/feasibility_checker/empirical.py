"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0466-REAL45-R3') != 'P0466-REAL45-R3':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Price and value tables on the 32-point interface grid with tolerance 2e-7', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
import numpy as np

def verify(x, dec):
    Q = F
    from scipy.integrate import solve_ivp
    M = x['initial_units']
    U = x['uniform_value_upper_USD']
    tau = Q(x['entry_sessions'] * x['horizon_days'], x['exposure_days'])

    def f(t, v):
        loss = v - np.r_[0.0, v[:-1]]
        z = np.clip((1 + loss) * 0.5, 0.0, 1.0)
        return (1 - z) * (z - loss)
    tr = solve_ivp(f, (0, float(tau)), np.zeros(M), method='DOP853', max_step=0.2, atol=2e-13, rtol=5e-14, t_eval=np.linspace(0, float(tau), 33)[1:])
    assert tr.success and tr.y.shape == (M, 32)
    theory = tr.y * U
    prices = (U + theory - np.vstack([np.zeros(32), theory[:-1]])) * 0.5
    assert np.shape(dec['values']) == np.shape(dec['prices']) == (M, 32)
    err = max(float(np.max(abs(theory - dec['values']))), float(np.max(abs(prices - dec['prices']))))
    assert err < 2e-07 and np.min(dec['prices']) >= 0 and (np.max(dec['prices']) <= U), err
    assert math.isclose(dec['objective_value'], float(theory[-1, -1]), abs_tol=2e-07, rel_tol=0)
    return float(theory[-1, -1])
