"""P0492 registered large-instance feasibility checks."""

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

def _p0492(d, a, s):
    from inventory492_verify import fleet
    powers = [3 ** j for j in range(len(d['trip']))]
    m = 3 ** len(powers)
    dest = _ints(s, 'destination', (m,), 0, m - 1).astype('i4', copy=False)
    allowed = np.zeros(m, bool)
    for move in fleet(d):
        allowed[sum((x * p for x, p in zip(move, powers)))] = True
    states = np.arange(m, dtype='i4')
    _check(np.all(dest >= states) and np.all(allowed[dest - states]), 'fleet cannot deliver policy')
    law = d['joint_demand']
    weight = sum((e['weight'] for e in law))
    gamma = F(d['discount'])
    den = gamma.denominator * weight
    reward = np.zeros(m, dtype='i8')
    nxt = [dest.copy() for _ in law]
    for i, p in enumerate(powers):
        x, y = (states // p % 3, dest // p % 3)
        _check(np.all(y >= x), f'negative delivery at customer {i}')
        reward += weight * ((d['sale'][i] - d['trip_cost'][i]) * (y - x) - d['holding'][i] * y)
        for e, z in zip(law, nxt):
            u = e['units'][i]
            if u:
                reward -= e['weight'] * d['penalty'][i] * np.maximum(0, u - y)
                z -= p * np.minimum(u, y)
    scale = 1 << 30
    bound = max(abs(int(reward.min())), abs(int(reward.max())))
    if (bound * scale // weight + 2) * den / (1 - gamma) >= 2 ** 62:
        raise ArithmeticError('fixed-point range exceeded')
    stage = reward * (scale * gamma.denominator)
    v = np.zeros(m, dtype='i8')
    for iteration in range(160):
        rhs = stage.copy()
        for e, z in zip(law, nxt):
            rhs += gamma.numerator * e['weight'] * v[z]
        rhs //= den
        step = rhs - v
        lo, hi = (int(step.min()), int(step.max()))
        if hi - lo <= 2 or iteration == 159:
            break
        v = rhs
    start = sum((x * p for x, p in zip(d['initial'], powers)))
    # The integer backup rounded down. One tick encloses its discarded part.
    bounds = [(int(v[start]) + F(r) / (1 - gamma)) / scale for r in (lo, hi + 1)]
    return dict(_result(bounds[0], 'lower_bound'),
                verified_objective_interval=list(map(str, bounds)))

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0492(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
