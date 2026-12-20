"""P0498 registered large-instance feasibility checks."""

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

def _p0498(d, a, s):
    from private498_math import expected
    n = d['periods'] - d['exploration_periods']
    proof = []
    for i in range(6):
        depth = _ints(s, f'depth_{i}', (n,), 0, 255).astype('u1', copy=False)
        _check(np.all((depth == 0) | (depth >= 5) & (depth % 2 == 1)), 'invalid cover depth')
        proof.append(depth.tobytes())
    if 'unknown_theta_ticks' not in d:
        return dict(passed=None, reason='Restore the private simulator parameter in the trusted grader only.')
    with _inputs(d, a) as root:
        try:
            lo, hi, _ = expected(root, d, 17, proof)
        except ValueError:
            raise _Invalid('a claimed band elimination failed independent projection coverage')
    return dict(_result(lo, 'lower_bound'),
                verified_objective_interval=[str(lo), str(hi)])

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0498(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
