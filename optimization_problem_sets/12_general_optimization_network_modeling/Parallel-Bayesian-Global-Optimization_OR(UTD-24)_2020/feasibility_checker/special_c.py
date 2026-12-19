"""P0537 registered large-instance feasibility checks."""

import math

from fractions import Fraction as F

import numpy as np

class _Invalid(ValueError):
    pass

def _check(ok, message):
    if not ok:
        raise _Invalid(message)

def _result(value, kind):
    x = float(value)
    if kind == 'lower_bound' and F(x) > value:
        x = math.nextafter(x, -math.inf)
    if kind == 'upper_bound' and F(x) < value:
        x = math.nextafter(x, math.inf)
    return dict(passed=True, objective=x, objective_kind=kind)

def _p0537(d, a, s, oracle_file):
    import hashlib, io
    x = np.asarray(s.get('x'))
    _check(x.shape == (d['pairs'], 2) and x.dtype.kind in 'biuf', 'invalid design x')
    scale = np.asarray(s.get('scale', 1))
    _check(scale.shape in ((), (1,)) and scale.dtype.kind in 'biuf' and np.isfinite(scale).all() and (scale.item() > 0), 'invalid design scale')
    z = x.astype('f8') / float(scale.item())
    _check(np.isfinite(z).all() and z.min() >= 0 and np.all(z.sum(axis=1) <= 1 + 1e-12) and (z.sum() <= d['resource'] + 1e-08), 'infeasible design')
    unavailable = dict(passed=None, feasibility_passed=True, objective=None, reason='Design is feasible. Recomputing its objective requires the matching original design-oracle.npz.')
    try:
        with oracle_file.open('rb') as stream:
            raw = stream.read(256 * 1024 ** 2 + 1)
    except OSError:
        return unavailable
    if len(raw) > 256 * 1024 ** 2 or hashlib.sha256(raw).hexdigest() != d.get('oracle_sha256'):
        return unavailable
    with np.load(io.BytesIO(raw), allow_pickle=False) as f:
        residual = f['residual']
    lin = a['linear'].astype('i8') + residual[:2].T
    edges = a['coupling'].astype('i8') + residual[2]
    total = (lin * z).sum() + (edges * z[:, 0] * np.roll(z[:, 1], -1)).sum()
    return _result(total, 'terminal_design_value')

def grade(pid, d, arrays, sol, oracle_file):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0537(d, arrays, sol, oracle_file)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
