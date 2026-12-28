"""P0468 registered large-instance feasibility checks."""

import json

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

def _scalar(x, lo=-(1 << 63), hi=(1 << 63) - 1):
    x = np.asarray(x)
    _check(x.shape in ((), (1,)), 'Expected integer scalar')
    return int(_ints(x.reshape(()), (), lo, hi).item())

def _json_policy(sol, key):
    _fields(sol, key)
    x = np.asarray(sol[key])
    _check(x.ndim == 1 and x.dtype == np.uint8 and (0 < x.size <= 1024 * 1024), 'Expected one UTF-8 JSON policy as a uint8 vector of up to 1 MiB')

    def pairs(items):
        out = dict(items)
        _check(len(out) == len(items), 'Duplicate JSON field')
        return out

    def validate(y, level=0):
        _check(level <= 12, 'Nested policy exceeds expected depth')
        if type(y) is int:
            _check(-(1 << 63) <= y < 1 << 63, 'Integer outside int64')
        else:
            _check(type(y) in (dict, list), 'Only JSON lists, objects and integers are allowed')
            for v in y.values() if isinstance(y, dict) else y:
                validate(v, level + 1)
    p = json.loads(x.tobytes().decode('utf8'), object_pairs_hook=pairs)
    validate(p)
    _check(type(p) is dict, 'Expected a JSON object')
    return p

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
        from queue468_receipt import math_bounds
        p = _json_policy(sol, 'policy_bytes') if 'policy_bytes' in sol else sol
        _fields(p, 'seed observations pilot', 'bin_bits dual_price')
        k = _scalar(p['observations'], 1, d['measurement_time'] // 8)
        params = dict(seed=_scalar(p['seed'], 0, 2 ** 30), observations=k, pilot=_scalar(p['pilot'], 8 * k, d['measurement_time'] - 1), bin_bits=_scalar(p.get('bin_bits', 12), 1, 12), dual_price=_scalar(p.get('dual_price', 0), 0, d['payoff_denominator'] - 1))
        lower, _, _ = math_bounds(d, folder, params,details=False)
        return _result(lower, maximize=True, kind='policy_reward_lower_bound')

def _grade(pid, d, a, sol):
    return _folder_grade(pid, d, a, sol)

def grade(pid, d, arrays, sol):
    """Receive only the original problem input and the actual submitted arrays."""
    if d.get('problem', pid) != pid:
        return dict(passed=None, objective=None, reason='Restore the matching instance and data files')
    if not {'unknown_line_0', 'unknown_line_1'} <= set(arrays):
        return dict(passed=None, objective=None, reason='Restore judge-only input before grading this policy')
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
