"""P0540 registered large-instance feasibility checks."""

import math

from fractions import Fraction as F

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

def _scalar(s, name, low, high):
    shape = np.shape(s.get(name))
    _check(shape in ((), (1,)), f'{name} must be scalar')
    return int(_ints(s, name, shape, low, high).item())

def _result(value, kind):
    x = float(value)
    if kind == 'lower_bound' and F(x) > value:
        x = math.nextafter(x, -math.inf)
    if kind == 'upper_bound' and F(x) < value:
        x = math.nextafter(x, math.inf)
    return dict(passed=True, objective=x, objective_kind=kind)

def _p0540(d, a, s):
    import belief540 as kernel
    from belief540_verify import replay
    n = d['public_modes']
    g = _scalar(s, 'g', 4, 128)
    _check(g % 4 == 0, 'g must be a multiple of four')
    action = _ints(s, 'action', (n, g + 1), 0, 1).astype('u1', copy=False)
    a = dict(a)
    if g == 4 and 'values' not in s and ('scale' not in s):
        scale = 4096
        values = np.full((n, g + 1, 2), 18 * 1024 * scale, 'i4')
        channels = kernel.outcomes(a, g)
        for _ in range(24):
            after = np.empty_like(values)
            for i in range(0, n, 32768):
                sl = slice(i, min(i + 32768, n))
                geom = kernel.geometry(d, a, np.arange(sl.start, sl.stop))
                after[sl] = kernel.upper_backup(a, g, scale, values, action[sl], geom, channels)
            values = after
    else:
        scale = _scalar(s, 'scale', 1, 4096)
        values = _ints(s, 'values', (n, g + 1, 2), 0, 18 * 1024 * scale).astype('i4', copy=False)
    try:
        bound = replay(d, a, g, scale, values, action)
    except ValueError as exc:
        raise _Invalid(str(exc))
    return _result(bound, 'upper_bound')

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0540(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
