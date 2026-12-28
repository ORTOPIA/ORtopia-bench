"""P0466 registered large-instance feasibility checks."""

from fractions import Fraction

import math

import numpy as np

def _array(sol, name, shape=None, low=0, high=2 ** 31 - 1, *, real=False):
    if name not in sol:
        raise ValueError(f'Missing array {name}')
    v = np.asarray(sol[name])
    if v.dtype.kind not in ('biuf' if real else 'biu'):
        raise ValueError(f'{name} must be a real numeric array' if real else f'{name} must use integer or boolean dtype')
    if shape is not None and v.shape != shape:
        raise ValueError(f'{name} must have shape {shape}')
    if real:
        v = v.astype(np.float64)
        if not np.isfinite(v).all():
            raise ValueError(f'{name} must contain finite numbers')
        return v
    if v.size and (int(v.min()) < low or int(v.max()) > high):
        raise ValueError(f'{name} must lie in [{low}, {high}]')
    return v.astype(np.int64, copy=False)

def _scalar(sol, name, low=0, high=2 ** 31 - 1):
    v = _array(sol, name, None, low, high)
    if v.shape not in ((), (1,)):
        raise ValueError(f'{name} must have shape (1,) or be scalar')
    return int(v.item())

def _ok(value, **details):
    x = float(value)
    if not math.isfinite(x):
        raise ArithmeticError('Objective not finite')
    return dict(passed=True, objective=x, **details)

def _bound(value, up=False):
    x = float(value)
    if x < value if up else x > value:
        x = math.nextafter(x, math.inf if up else -math.inf)
    return _ok(x, value_kind='feasible_upper_bound' if up else 'feasible_lower_bound')

def _stock(pid, d, sol):
    from stockprice_receipt import MONEY, TICKS, quote, poisson
    tick = _scalar(sol, 'first_tick', 1, TICKS)
    num, den = _array(sol, 'split', (2,), low=1).tolist()
    if num >= den:
        raise ValueError('split must be strictly between zero and one')
    frac = Fraction(num, den)
    radius = _scalar(sol, 'radius', 2, 32) if 'radius' in sol else 8
    prices = _array(sol, 'alternatives', None, 1, TICKS)
    if prices.ndim != 1 or not prices.size:
        raise ValueError('alternatives must be a nonempty vector')
    total, stock = (d['arrival_rate'] * d['horizon'], d['inventory'])
    rate, price = quote(d, tick)
    start, weights, norm = poisson(total * frac * rate, radius)
    if 'observed_min' in sol and _scalar(sol, 'observed_min') != start:
        raise ValueError(f'observed_min must equal {start}')
    if len(prices) == 1 and 'decision' not in sol:
        choices = np.zeros(1, dtype=np.int64)
    else:
        choices = _array(sol, 'decision', high=len(prices) - 1)
    if choices.shape == (1,):
        choices = np.broadcast_to(choices, (len(weights),))
    if choices.shape != (len(weights),):
        raise ValueError(f'decision must have shape ({len(weights)},) or (1,)')
    differing = np.flatnonzero(choices != choices[0])
    if differing.size:
        j = int(differing[0])
        return dict(passed=False, feasibility_passed=False, objective=None,
                    reason=f'Single second-stage decision violated at {start} and {start+j}: {choices[0]} != {choices[j]}')
    bins = {}
    earned = 0
    for j, weight in enumerate(weights):
        if not weight:
            continue
        sales = min(stock, start + j)
        earned += weight * (price.numerator * MONEY * sales // price.denominator)
        if sales < stock:
            bins.setdefault(int(prices[choices[j]]), []).append((stock - sales, weight))
    for second, entries in bins.items():
        rate2, price2 = quote(d, second)
        left, prob, z = poisson(total * (1 - frac) * rate2, radius)
        k = len(prob)
        units = sum(((left + i) * mass for i, mass in enumerate(prob)))
        tail = 0
        for cap, weight in entries:
            while k and left + k - 1 > cap:
                k -= 1
                units -= (left + k) * prob[k]
                tail += prob[k]
            sold = units + cap * tail
            earned += weight * (sold * price2.numerator * MONEY // (price2.denominator * z))
    return _bound(Fraction(earned, norm * MONEY))

def _grade(pid, d, a, sol):
    return _stock(pid, d, sol)

def grade(pid, d, arrays, sol):
    """Do not treat an unavailable verifier as evidence of an infeasible solution."""
    if d.get('problem', pid) != pid:
        return dict(passed=None, objective=None, reason='Unknown or mismatched problem')
    try:
        data = {k: arrays[k] for k in arrays}
    except Exception as exc:
        return dict(passed=None, objective=None, reason='Instance data unavailable: ' + type(exc).__name__)
    try:
        return _grade(pid, d, data, sol)
    except (ValueError, ArithmeticError, RecursionError) as exc:
        return dict(passed=False, objective=None, reason=str(exc)[:240] or 'Invalid decision or infeasible policy')
    except Exception as exc:
        return dict(passed=None, objective=None, reason='Check trusted replay dependencies and instance schema: ' + type(exc).__name__)
