"""P0473 registered large-instance feasibility checks."""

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
        from subsidy473_verify import verify
        _fields(sol, 'sales_ticks', 'dual_ticks')
        shape = (d['markets'],)
        s = _ints(sol['sales_ticks'], shape, 0)
        lam = _ints(sol['dual_ticks'], shape, 0) if 'dual_ticks' in sol else np.zeros(shape, '<i8')
        (folder / 'instance.json').write_text(json.dumps(d), encoding='utf8')
        np.savez(folder / 'solution.npz', sales_ticks=s, dual_ticks=lam)
        cert = verify(folder)
        # Each independently recomputed market contribution was rounded up by
        # less than one tick. The dual bound is for the global optimum.
        lo = Fraction(cert['upper_ticks'] - cert['verified_supplier_responses'], cert['scale'])
        hi = Fraction(cert['upper_ticks'], cert['scale'])
        return dict(_result(hi, kind='subsidy_upper_bound'),
                    verified_objective_interval=[str(lo), str(hi)])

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
