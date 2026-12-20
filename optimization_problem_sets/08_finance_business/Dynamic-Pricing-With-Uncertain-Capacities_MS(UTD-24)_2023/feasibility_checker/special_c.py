"""P0496 registered large-instance feasibility checks."""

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

def _p0496(d, a, s):
    from capacity496_math import Signal, economy
    from capacity496_strategy import curve
    bins, bits, tick, grid, steps = map(int, _ints(s, 'posterior_calculation', (5,), 1, max(d['signals'], 8192)))
    prior, cap = (F(d['capacity_prior']), F(tick, 4096))
    _check(bins <= d['signals'] and 30 <= bits <= 8192 and (prior < cap < 1) and (4 <= grid <= 512) and (4 <= steps <= 256), 'invalid equilibrium parameters')
    with _inputs(d, a) as root:
        model = Signal(root, d)
    low, _, proof = economy(d, model, bins, bits)
    try:
        curve(model, prior, cap, grid, steps)
    except (ValueError, ZeroDivisionError):
        raise _Invalid('posterior support and mixing bounds were not certified')
    return dict(_result(low, 'lower_bound'),
                verified_objective_interval=proof['pooled_PBE_profit_interval'])

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0496(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
