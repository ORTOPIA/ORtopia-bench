"""P0467 registered large-instance feasibility checks."""

import math

import tempfile

from fractions import Fraction

from pathlib import Path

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

def _result(q, *, maximize=False, kind='feasible_value'):
    q = Fraction(q)
    f = float(q)
    _check(math.isfinite(f), 'Nonfinite objective')
    if maximize and Fraction(f) > q or (not maximize and Fraction(f) < q):
        f = math.nextafter(f, -math.inf if maximize else math.inf)
    return dict(passed=True, objective=f, objective_kind=kind, objective_sense='max' if maximize else 'min')

def _folder_grade(pid, d, a, sol):
    with tempfile.TemporaryDirectory(prefix='trial-grade-') as tmp:
        folder = Path(tmp)
        np.savez(folder / 'data.npz', **a)
        from modqueue467_math import verify_policy
        _fields(sol, 'positive_share_weights')
        w = _ints(sol['positive_share_weights'], (d['classes'],), 0, 1000000)
        _check(w.any(), 'Weights must have positive sum')
        np.savez(folder / 'solution.npz', positive_share_weights=w.astype('<i4'))
        _, upper, _ = verify_policy(folder, d)
        return _result(upper, kind='policy_cost_upper_bound')

def _grade(pid, d, a, sol):
    return _folder_grade(pid, d, a, sol)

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
