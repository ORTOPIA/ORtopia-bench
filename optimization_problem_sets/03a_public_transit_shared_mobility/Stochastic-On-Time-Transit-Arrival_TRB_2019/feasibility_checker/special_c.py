"""P0503 registered large-instance feasibility checks."""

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

def _result(value, kind):
    x = float(value)
    if kind == 'lower_bound' and F(x) > value:
        x = math.nextafter(x, -math.inf)
    if kind == 'upper_bound' and F(x) < value:
        x = math.nextafter(x, math.inf)
    return dict(passed=True, objective=x, objective_kind=kind)

def _p0503(d, a, s):
    from transit503_verify import replay_policy, S
    step = F(*map(int, _ints(s, 'step', (2,), 1, 2 ** 31 - 1)))
    bins = math.ceil(F(d['deadline_numerator'], d['deadline_denominator']) / step)
    _check(step <= 2 and bins <= 1024, 'step outside replay grid range')
    shape = (len(a['profile']), bins + 1)
    policy = np.empty((2, *shape), 'u1')
    for i, name in enumerate(('mask', 'continue_mask')):
        policy[i] = _ints(s, name, shape, 1 - i, 15)
    return _result(F(replay_policy(d, dict(a), step, policy), S), 'lower_bound')

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0503(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
