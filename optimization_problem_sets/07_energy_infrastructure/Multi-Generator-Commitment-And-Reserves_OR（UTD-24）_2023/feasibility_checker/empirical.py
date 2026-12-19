"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0069-Chile-six-unit-CSF-20240703') != 'P0069-Chile-six-unit-CSF-20240703':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = evaluate(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Native generation, reserve adequacy, ramp and minimum-time constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as Q

def evaluate(v, d):
    schedule = d['solution']
    zero = Q(0)
    U = v['units']
    n = len(U)
    N = len(v['hours'])
    Demand = list(map(Q, v['D']))
    Req = list(map(Q, v['R']))
    for u in U:
        for key in ('m', 'M', 'RU', 'RD', 'SU', 'SD', 'p0', 'c', 'K', 'fixed_cost'):
            u[key] = Q(u[key])
        u['response'] = list(map(Q, u['response']))
    assert len(schedule) == N
    prev = tuple((u['x0'] for u in U))
    prevp = [u['p0'] for u in U]
    Uon = [[] for _ in U]
    Doff = [[] for _ in U]
    history = [[] for _ in U]
    money = zero
    for t, row in enumerate(schedule):
        on = tuple(row['x'])
        xs = list(map(Q, row['p']))
        rs = list(map(Q, row['reserve']))
        spins = Req[t]
        assert len(on) == len(xs) == len(rs) == n and min(rs) >= 0
        assert row['hour'] == t + 1 and all((b in (0, 1) for b in on))
        assert sum(xs) >= Demand[t] and sum(xs) + sum(rs) >= Demand[t] + spins
        for i, (u, b, p, r, last, lastp) in enumerate(zip(U, on, xs, rs, prev, prevp)):
            y = max(0, b - last)
            off = max(0, last - b)
            assert y - off == b - last and (not b or u['available'][t])
            fee = u['K'] * y if t else zero
            for k in range(1, t + 1):
                assert fee >= u['K'] * (b - sum(history[i][-k:]))
            Uon[i].append(y)
            Doff[i].append(off)
            history[i].append(b)
            if t + 1 >= u['L']:
                assert sum(Uon[i][-u['L']:]) <= b
            if t + 1 >= u['ell']:
                assert sum(Doff[i][-u['ell']:]) <= 1 - b
            assert p - lastp <= u['RU'] * last + u['SU'] * y, f'Ramp-up limit exceeded at hour {t + 1}, unit {i + 1}'
            assert lastp - p <= u['RD'] * b + u['SD'] * off, f'Ramp-down limit exceeded at hour {t + 1}, unit {i + 1}: {lastp - p}'
            assert u['m'] * b <= p <= p + r <= u['M'] * b
            money += u['c'] * p + u['fixed_cost'] * b + fee
        prevp = xs
        prev = on
    return money
