"""P0437 registered large-instance feasibility checks."""

import math

import numpy as np

def _array(sol, name, shape=None, low=0, high=2 ** 31 - 1, *, real=False):
    if name not in sol:
        raise ValueError(f'Missing array {name}')
    v = np.asarray(sol[name])
    if v.dtype.kind not in ('biuf' if real else 'biu'):
        raise ValueError(f'{name} must be a real numeric array' if real else f'{name} must use integer or boolean dtype')
    if shape is not None and v.shape != shape:
        raise ValueError(f'{name} must have shape {shape}')
    if real:
        v = v.astype(np.float64)
        if not np.isfinite(v).all():
            raise ValueError(f'{name} must contain finite numbers')
        return v
    if v.size and (int(v.min()) < low or int(v.max()) > high):
        raise ValueError(f'{name} must lie in [{low}, {high}]')
    return v.astype(np.int64, copy=False)

def _ok(value, **details):
    x = float(value)
    if not math.isfinite(x):
        raise ArithmeticError('Objective not finite')
    return dict(passed=True, objective=x, **details)

def _bound(value, up=False):
    x = float(value)
    if x < value if up else x > value:
        x = math.nextafter(x, math.inf if up else -math.inf)
    return _ok(x, value_kind='feasible_upper_bound' if up else 'feasible_lower_bound')

def _grade(pid, d, a, sol):
    from cohort437_verify import portfolio
    u = _array(sol, 'treatment', high=3)
    if u.ndim != 3 or u.shape[1:] != (d['steps'], 3) or (not 1 <= len(u) <= d['patients']):
        raise ValueError('Expected treatment (K,steps,3) with 1<=K<=patients')
    pick = _array(sol, 'assignment', (d['patients'],), high=len(u) - 1)
    distinct, new = np.unique(u[pick], axis=0, return_inverse=True)
    value, _ = portfolio(d, a, distinct, new.reshape(-1))
    return _bound(value, up=True)

def grade(pid, d, arrays, sol):
    """Do not treat an unavailable verifier as evidence of an infeasible solution."""
    if d.get('problem', pid) != pid:
        return dict(passed=None, objective=None, reason='Unknown or mismatched problem')
    try:
        data = {k: arrays[k] for k in arrays}
    except Exception as exc:
        return dict(passed=None, objective=None, reason='Instance data unavailable: ' + type(exc).__name__)
    try:
        return _grade(pid, d, data, sol)
    except (ValueError, ArithmeticError, RecursionError) as exc:
        return dict(passed=False, objective=None, reason=str(exc)[:240] or 'Invalid decision or infeasible policy')
    except Exception as exc:
        return dict(passed=None, objective=None, reason='Check trusted replay dependencies and instance schema: ' + type(exc).__name__)
