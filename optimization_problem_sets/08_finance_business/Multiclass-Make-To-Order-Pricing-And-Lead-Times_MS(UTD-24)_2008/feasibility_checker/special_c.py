"""P0485 registered large-instance feasibility checks."""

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

def _vector(s, name, minlen, maxlen, low, high):
    shape = np.shape(s.get(name))
    _check(len(shape) == 1 and minlen <= shape[0] <= maxlen, f'invalid {name} length')
    return list(map(int, _ints(s, name, shape, low, high)))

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

def _p0485(d, a, s):
    import workload485_market as market
    from workload485_hjb import independently_replay
    from workload485_witness import coefficients
    limit = d['drift_limit'] * (1 << 22)
    controls = _vector(s, 'primal_controls', 2, 262144, -limit, limit)
    n = len(controls) + 1
    knots = _vector(s, 'primal_knots', n, n, 0, 1 << 32)
    _check(knots[0] == 0 and knots[-1] == 1 << 32 and all((y > x for x, y in zip(knots, knots[1:]))), 'invalid knot partition')
    with _inputs(d, a) as root:
        proof = market.Market(d, market.arrays(root)).solve()
        np.savez(root / 'workload-market-proof.npz', **proof)
        co, _ = coefficients(root, d)
    _, cost = independently_replay(co, d['drift_limit'], knots, controls)
    # Integrate the generator inequality for this control, not the
    # lower envelope over policies. The gradient is affine on each knot span.
    a0, _ = co['alpha']
    low, high = co['kappa']
    c0, c1 = co['boundary']
    count = len(controls)
    lower = None
    for j, tick in enumerate(controls):
        drift = F(int(tick), 1 << 22)
        left, right = low + drift, high + drift
        running = a0 * (0 if left <= 0 <= right else min(left**2, right**2))
        slope = F(1 << 32, count * (knots[j+1] - knots[j]))
        generator = slope * co['variance'][0] * c0 / (2 * co['width'][1])
        derivative = min(-drift*c0*j, -drift*c1*(j+1)) / count
        term = running + generator + derivative
        lower = term if lower is None else min(lower, term)
    return dict(_result(cost, 'upper_bound'),
                verified_objective_interval=[str(max(0, lower)), str(cost)])

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0485(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
