"""P0475 registered large-instance feasibility checks."""

import math

from fractions import Fraction

import numpy as np

def _check(ok, reason):
    if not ok:
        raise ValueError(reason)

def _fields(obj, required, optional=''):
    req = set(required.split())
    _check(isinstance(obj, dict) and req <= obj.keys() <= req.union(optional.split()), 'Missing or unexpected fields. Required fields are ' + required)

def _ints(x, shape, lo=-(1 << 63), hi=(1 << 63) - 1):
    x = np.asarray(x)
    _check(x.dtype.kind in 'iu' and x.dtype.itemsize <= 8 and (x.shape == shape), f'Expected integer array of shape {shape}')
    _check(not x.size or (int(x.min()) >= lo and int(x.max()) <= hi), f'Integer out of range [{lo},{hi}]')
    return x.astype('i8', copy=False)

def _scalar(x, lo=-(1 << 63), hi=(1 << 63) - 1):
    x = np.asarray(x)
    _check(x.shape in ((), (1,)), 'Expected integer scalar')
    return int(_ints(x.reshape(()), (), lo, hi).item())

def _result(q, *, maximize=False, kind='feasible_value'):
    q = Fraction(q)
    f = float(q)
    _check(math.isfinite(f), 'Nonfinite objective')
    if maximize and Fraction(f) > q or (not maximize and Fraction(f) < q):
        f = math.nextafter(f, -math.inf if maximize else math.inf)
    return dict(passed=True, objective=f, objective_kind=kind, objective_sense='max' if maximize else 'min')

def _market(d, a, sol):
    from competition475 import Market
    _fields(sol, 'price shares')
    market = Market(a)
    price = _scalar(sol['price'], 0, market.cap)
    shares = _ints(sol['shares'], (d['manufacturers'],), 0).tolist()
    _check(sum(shares) > 0, 'Shares must have positive sum')
    if not all(market.checks().values()):
        return dict(passed=None, objective=None, reason='Market hypotheses failed. Check original input and market units.')
    low = int(market.cost.min())
    knots = sorted(set([market.cap, max(low, price), *map(int, market.cost)]))
    for _ in range(25):
        lo, hi, critical = market.regret(price, shares, knots, steps=12)
        top = max(hi)
        index = critical[hi.index(top)]
        middle = (knots[index] + knots[index + 1]) // 2
        if middle in knots or top == max(lo):
            break
        knots = sorted([*knots, middle])
    return dict(_result(top, kind='maximum_unilateral_gain_upper_bound'),
                verified_objective_interval=[str(max(lo)), str(top)], candidate_gain_lower=_result(max(lo), maximize=True)['objective'], price_evaluations=market.evals)

def _grade(pid, d, a, sol):
    return _market(d, a, sol)

def grade(pid, d, arrays, sol):
    """Receive only the original problem input and the actual submitted arrays."""
    if d.get('problem', pid) != pid:
        return dict(passed=None, objective=None, reason='Restore the matching instance and data files')
    try:
        try:
            data = dict(arrays)
        except (KeyError, ValueError, TypeError, OSError):
            return dict(passed=None, objective=None, reason='Restore the trusted input arrays and retry')
        return _grade(pid, d, data, sol)
    except (ValueError, TypeError, IndexError, RecursionError, OverflowError) as exc:
        return dict(passed=False, objective=None, reason=str(exc)[:200] or 'Invalid decision')
    except Exception as exc:
        return dict(passed=None, objective=None, reason=f'Offline replay failed ({type(exc).__name__}). Check trusted batch dependencies and input integrity, then replay the submission.')
