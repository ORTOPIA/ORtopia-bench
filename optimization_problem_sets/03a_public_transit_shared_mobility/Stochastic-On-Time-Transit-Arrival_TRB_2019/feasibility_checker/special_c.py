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
    from transit503_verify import replay_policy, stationary_probability, S
    step = F(*map(int, _ints(s, 'step', (2,), 1, 2 ** 31 - 1)))
    bins = math.ceil(F(d['deadline_numerator'], d['deadline_denominator']) / step)
    _check(step <= 2 and bins <= 1024, 'step outside replay grid range')
    shape = (len(a['profile']), bins + 1)
    policy = np.empty((2, *shape), 'u1')
    for i, name in enumerate(('mask', 'continue_mask')):
        limit=31 if i==0 and 'outbound' in a else 15
        policy[i] = _ints(s, name, shape, 1 - i, limit)
    if 'outbound' in a:
        _check(not np.any((policy[0]&16)[a['outbound'][:,4]<0]),'Return service unavailable at this station')
    arrays = dict(a)
    lower = F(replay_policy(d, arrays, step, policy), S)
    exact = stationary_probability(d, arrays, policy)
    if exact is not None:
        _check(lower <= exact <= 1, 'Probability inconsistent with grid replay')
        return dict(passed=True, objective=float(exact), objective_exact=str(exact),
                    objective_kind='on_time_probability')
    return dict(_result(lower, 'lower_bound'),
                verified_objective_interval=[str(lower), None])

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0503(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
