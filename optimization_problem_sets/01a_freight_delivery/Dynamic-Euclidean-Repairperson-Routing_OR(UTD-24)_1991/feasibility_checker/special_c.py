"""P0527 registered large-instance feasibility checks."""

import json

import math

import tempfile

from contextlib import contextmanager

from fractions import Fraction as F

from pathlib import Path

import numpy as np

class _Invalid(ValueError):
    pass

def _check(ok, message):
    if not ok:
        raise _Invalid(message)

def _ints(s, name, shape, low, high):
    _check(name in s, f'missing {name}')
    x = np.asarray(s[name])
    _check(x.shape == shape, f'{name} must have shape {shape}')
    _check(x.dtype.kind in 'biuf', f'{name} must be numeric')
    if x.dtype.kind == 'f':
        _check(np.isfinite(x).all() and np.equal(x, np.floor(x)).all(), f'{name} must be integral')
    _check(not x.size or (int(x.min()) >= low and int(x.max()) <= high), f'{name} must lie in [{low},{high}]')
    return x

def _result(value, kind):
    x = float(value)
    if kind == 'lower_bound' and F(x) > value:
        x = math.nextafter(x, -math.inf)
    if kind == 'upper_bound' and F(x) < value:
        x = math.nextafter(x, math.inf)
    return dict(passed=True, objective=x, objective_kind=kind)

@contextmanager
def _inputs(d, a):
    with tempfile.TemporaryDirectory(prefix='policy-replay-') as tmp:
        root = Path(tmp)
        (root / 'instance.json').write_text(json.dumps(d), encoding='utf-8')
        np.savez(root / 'data.npz', **dict(a))
        yield root

def _p0527(d, a, s):
    from repair527_verify import verify
    hub = list(map(int, _ints(s, 'policy_hub', (2,), 0, d['coordinate_denominator'])))
    with _inputs(d, a) as root:
        out = verify(root, hub, hub)
    lo, hi = [F(out[name], out['scale']) for name in ('policy_cost_lower_ticks', 'upper_ticks')]
    return dict(_result(hi, 'upper_bound'), verified_objective_interval=[str(lo), str(hi)])

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0527(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
