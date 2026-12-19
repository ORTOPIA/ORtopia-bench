"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'uci_order_admission_20261207') != 'uci_order_admission_20261207':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Sparse stock-action weights and dual inequalities over the registered demand masks', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(x, s):
    T = x['horizon']
    c = x['capacity']
    cl = x['classes']
    n = len(cl)
    A = 1 << n
    mass = sum((g['training_invoices'] for g in cl))
    counts = [g['training_invoices'] for g in cl]
    gross = [g['gross_pence'] for g in cl]
    fare = [F(z, k) for z, k in zip(gross, counts)]
    demand = [0] * A
    revenues = [0] * A
    for mask in range(1, A):
        bit = mask & -mask
        j = bit.bit_length() - 1
        demand[mask] = demand[mask ^ bit] + counts[j]
        revenues[mask] = revenues[mask ^ bit] + gross[j]
    cutoff = F(s['price_threshold_pence'])
    cross = s['first_tail_period']
    alpha = F(s['early_tie_fraction'])
    assert 0 <= alpha <= 1 and 1 < cross <= T
    dates = {q['t']: (F(q['bid']), F(q['next_bid']), F(q['offset_step'])) for q in s['tail']}
    assert len(dates) == len(s['tail']) and sorted(dates) == list(range(cross, T + 1))
    early = (cutoff, cutoff, F(s['early_dual_offset_step_pence']))
    shapes = set()
    primal = F(0)
    theta = F(0)
    mean = F(c)
    prev = None

    def legal(mu):
        floor = mu.numerator // mu.denominator
        if mu == floor:
            return [(floor, F(1))]
        return [(floor, 1 - (mu - floor)), (floor + 1, mu - floor)]
    for t in range(1, T + 1):
        v, w, b = dates.get(t, early)
        theta += b
        if prev is not None:
            assert prev == v
        prev = w
        stocks = legal(mean)
        if t == 1:
            assert stocks == [(c, F(1))]
        binary = sum((1 << j for j in range(n) if fare[j] > w))
        ties = sum((1 << j for j in range(n) if fare[j] == w))
        probs = [(binary | ties, alpha), (binary, 1 - alpha)] if t < cross else [(binary, F(1))]
        weights = {}
        for r, m in stocks:
            for mask, prob in probs:
                chosen = mask if r else 0
                weights[r, chosen] = weights.get((r, chosen), F(0)) + m * prob
        assert all((z >= 0 and 0 <= r <= c and (r or a == 0) for (r, a), z in weights.items())) and sum(weights.values()) == 1
        assert sum((r * z for (r, a), z in weights.items())) == mean
        primal += sum((z * revenues[a] / mass for (r, a), z in weights.items()))
        mean -= sum((z * demand[a] / mass for (r, a), z in weights.items()))
        assert 0 <= mean <= c
        shapes.add((t == 1, v, w, b))
    assert prev == 0
    for root, v, w, b in shapes:
        for r in {c} if root else {1, c}:
            intercept = mass * (b + (v - w) * r)
            from math import lcm
            wide = lcm(intercept.denominator, w.denominator)
            fixed = intercept.numerator * (wide // intercept.denominator)
            next_value = w.numerator * (wide // w.denominator)
            assert all((fixed + next_value * cnt >= wide * rev for cnt, rev in zip(demand, revenues)))
        if not root:
            assert b >= 0
    value = (theta + c * cutoff) / 100
    assert value == primal / 100
    assert F(s['early_mean_consumption']) == (sum((k for j, k in enumerate(counts) if fare[j] > cutoff)) + alpha * sum((k for j, k in enumerate(counts) if fare[j] == cutoff))) / mass
    return value
