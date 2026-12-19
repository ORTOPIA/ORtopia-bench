"""P0476 registered large-instance feasibility checks."""

import math

from fractions import Fraction

import numpy as np

def _check(ok, reason):
    if not ok:
        raise ValueError(reason)

def _fields(obj, required, optional=''):
    req = set(required.split())
    _check(isinstance(obj, dict) and req <= obj.keys() <= req.union(optional.split()), 'Missing or unexpected fields. Required fields are ' + required)

def _ints(x, shape, lo=-(1 << 63), hi=(1 << 63) - 1):
    x = np.asarray(x)
    _check(x.dtype.kind in 'iu' and x.dtype.itemsize <= 8 and (x.shape == shape), f'Expected integer array of shape {shape}')
    _check(not x.size or (int(x.min()) >= lo and int(x.max()) <= hi), f'Integer out of range [{lo},{hi}]')
    return x.astype('i8', copy=False)

def _scalar(x, lo=-(1 << 63), hi=(1 << 63) - 1):
    x = np.asarray(x)
    _check(x.shape in ((), (1,)), 'Expected integer scalar')
    return int(_ints(x.reshape(()), (), lo, hi).item())

def _result(q, *, maximize=False, kind='feasible_value'):
    q = Fraction(q)
    f = float(q)
    _check(math.isfinite(f), 'Nonfinite objective')
    if maximize and Fraction(f) > q or (not maximize and Fraction(f) < q):
        f = math.nextafter(f, -math.inf if maximize else math.inf)
    return dict(passed=True, objective=f, objective_kind=kind, objective_sense='max' if maximize else 'min')

def _grade(pid, d, a, sol):
    from trajectory476 import raw_wave_replay
    _fields(sol, 'control', 'exact_double_scenario_sum')
    w, t, c = (d['scenarios'], d['periods'], d['common_periods'])
    u = _ints(sol['control'], (w, t), 0, d['legal_speed'])
    _check(np.all(u[:, :c] == u[0, :c]), 'Common controls disagree')
    positions = np.zeros_like(u)
    positions[:, 1:] = 2 * np.cumsum(u[:, :-1], axis=1)
    costs, _ = raw_wave_replay(d, a, np.arange(w), positions, u)
    total = int(costs.sum())
    if 'exact_double_scenario_sum' in sol:
        _check(_scalar(sol['exact_double_scenario_sum']) == total, 'Submitted scenario sum does not match the controls')
    return _result(Fraction(total, 2 * w))

def grade(pid, d, arrays, sol):
    """Receive only the original problem input and the actual submitted arrays."""
    if d.get('problem', pid) != pid:
        return dict(passed=None, objective=None, reason='Restore the matching instance and data files')
    try:
        try:
            data = dict(arrays)
        except (KeyError, ValueError, TypeError, OSError):
            return dict(passed=None, objective=None, reason='Restore the trusted input arrays and retry')
        return _grade(pid, d, data, sol)
    except (ValueError, TypeError, IndexError, RecursionError, OverflowError) as exc:
        return dict(passed=False, objective=None, reason=str(exc)[:200] or 'Invalid decision')
    except Exception as exc:
        return dict(passed=None, objective=None, reason=f'Offline replay failed ({type(exc).__name__}). Check trusted batch dependencies and input integrity, then replay the submission.')
