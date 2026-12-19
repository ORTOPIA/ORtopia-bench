"""P0465 registered large-instance feasibility checks."""

from fractions import Fraction

import json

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

def _scalar(sol, name, low=0, high=2 ** 31 - 1):
    v = _array(sol, name, None, low, high)
    if v.shape not in ((), (1,)):
        raise ValueError(f'{name} must have shape (1,) or be scalar')
    return int(v.item())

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

def _cycle(d, sol):
    from retail465_receipt import verify_policy
    if 'policy_bytes' in sol:
        if any((k in sol for k in ('length', 'target', 'prices', 'cut'))):
            raise ValueError('Submit only one representation of the policy')
        raw = _array(sol, 'policy_bytes', high=255)
        if raw.ndim != 1 or not 0 < raw.size <= 65536:
            raise ValueError('Expected a short UTF-8 policy vector')
        doc = json.loads(raw.astype('u1').tobytes().decode('utf-8'))
        if not isinstance(doc, dict):
            raise ValueError('Expected a policy object')
        sol = doc.get('policy', doc)
        if not isinstance(sol, dict):
            raise ValueError('Expected a policy object')
    length = _scalar(sol, 'length', 1, 8)
    target = _array(sol, 'target', (2,), -2 ** 31).tolist()
    prices = _array(sol, 'prices', (2, length), high=1024).tolist()
    cut = _scalar(sol, 'cut', -2 ** 31)
    if Fraction(min(target), 1024) <= Fraction(d['initial_stock']):
        raise ValueError('Minimum order target must exceed initial_stock')
    if Fraction(max(target) - min(target), 1024) >= length * Fraction(d['public_demand_range'][0]):
        raise ValueError('Target spread must be below cycle minimum demand')
    band, _ = verify_policy(d, dict(length=length, target=target, prices=prices, cut=cut))
    return _bound(band[0])

def _grade(pid, d, a, sol):
    return _cycle(d, sol)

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
