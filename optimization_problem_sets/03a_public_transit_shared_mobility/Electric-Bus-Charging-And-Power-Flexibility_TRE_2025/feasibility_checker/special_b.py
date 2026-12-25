"""P0481 registered large-instance feasibility checks."""

import json

import math

from fractions import Fraction

import numpy as np

def _check(ok, reason):
    if not ok:
        raise ValueError(reason)

def _fields(obj, required, optional=''):
    req = set(required.split())
    _check(isinstance(obj, dict) and req <= obj.keys() <= req.union(optional.split()), 'Missing or unexpected fields. Required fields are ' + required)

def _json_policy(sol, key):
    _fields(sol, key)
    x = np.asarray(sol[key])
    _check(x.ndim == 1 and x.dtype == np.uint8 and (0 < x.size <= 1024 * 1024), 'Expected one UTF-8 JSON policy as a uint8 vector of up to 1 MiB')

    def pairs(items):
        out = dict(items)
        _check(len(out) == len(items), 'Duplicate JSON field')
        return out

    def validate(y, level=0):
        _check(level <= 12, 'Nested policy exceeds expected depth')
        if type(y) is int:
            _check(-(1 << 63) <= y < 1 << 63, 'Integer outside int64')
        else:
            _check(type(y) in (dict, list), 'Only JSON lists, objects and integers are allowed')
            for v in y.values() if isinstance(y, dict) else y:
                validate(v, level + 1)
    p = json.loads(x.tobytes().decode('utf8'), object_pairs_hook=pairs)
    validate(p)
    _check(type(p) is dict, 'Expected a JSON object')
    return p

def _result(q, *, maximize=False, kind='feasible_value'):
    q = Fraction(q)
    f = float(q)
    _check(math.isfinite(f), 'Nonfinite objective')
    if maximize and Fraction(f) > q or (not maximize and Fraction(f) < q):
        f = math.nextafter(f, -math.inf if maximize else math.inf)
    return dict(passed=True, objective=f, objective_kind=kind, objective_sense='max' if maximize else 'min')

def _feeder(d, a, sol):
    from feeder481 import evaluate, evaluate_scenarios, schedule
    timetable, opps = schedule(d, a)
    if 'control_policy' not in sol and d.get('case') == 'H001':
        _fields(sol, 'charging capacitor offer cut shift pv', 'chains bus current')
        value = evaluate_scenarios(d, a, timetable, opps, sol)
        return dict(_result(value), objective_exact=str(value))
    p = _json_policy(sol, 'control_policy')
    _fields(p, 'charging price_weight shift_fraction pv_percent solar_export_allowance offer_bias shift_bias capacitor')
    charging = p['charging']
    _check(type(charging) is list and len(charging) == len(opps), 'Wrong charging fleet')
    for row, alloc in zip(opps, charging):
        _check(type(alloc) is list and len(row) == len(alloc), 'Missing charging windows')
        for choices in alloc:
            _check(type(choices) is list and all((type(x) is list and len(x) == 2 and all((type(k) is int for k in x)) for x in choices)), 'Expected [slot,power] pairs')
    value = evaluate(d, a, opps, p)
    _check(value is not None, 'Feeder voltage or current could not be certified')
    return _result(value[0])

def _grade(pid, d, a, sol):
    return _feeder(d, a, sol)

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
