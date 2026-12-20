"""P0499 registered large-instance feasibility checks."""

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

def _p0499(d, a, s):
    from reference499_verify import value
    cycle = _vector(s, 'cycle', 1, 80, 0, 1 << 20)
    prefix = _vector(s, 'prefix', 0, 160, 0, 1 << 20) if 'prefix' in s else []
    revenue = value(d, cycle, prefix)
    report = dict(passed=True, objective=float(revenue), objective_kind='discounted_revenue')
    if max(revenue.numerator.bit_length(), revenue.denominator.bit_length()) < 13000:
        report['objective_exact'] = str(revenue)
    return report

def grade(pid, d, arrays, sol):
    if pid != d.get('problem'):
        return dict(passed=None, reason='Check instance and special grader routing.')
    try:
        return _p0499(d, arrays, sol)
    except _Invalid as exc:
        return dict(passed=False, reason=str(exc))
    except Exception as exc:
        return dict(passed=None, reason=f'{pid} trusted replay failed ({type(exc).__name__}). Check the frozen inputs, batch dependencies and grader resources, then retry the same submission.')
