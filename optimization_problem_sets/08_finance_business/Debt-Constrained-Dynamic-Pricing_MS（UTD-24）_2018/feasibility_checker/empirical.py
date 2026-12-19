"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0487-FOOD24-30-PERIOD') != 'P0487-FOOD24-30-PERIOD':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0487(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import defaultdict
from fractions import Fraction

class Violated(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def need(test, why):
    if not test:
        raise Unknown(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

class Unknown(Exception):
    pass

def c0487(x, d):
    bids = {int(k): v for k, v in x['empirical_bid_histogram_cents'].items()}
    N = sum(bids.values())
    if 'policy' in d:
        prices = {(r['remaining'], r['stock'], r['debt_cents']): r['price_cents'] for r in d['policy']}
    elif 'policy_entries' in d:
        prices = {tuple(row[:3]): row[3] for row in d['policy_entries']}
    elif 'price_table' in d and 'indexing' not in d:
        prices = {tuple(row[:3]): row[3] for row in d['price_table']}
    elif 'price_table' not in d:
        prices = {tuple(map(int, k.split(','))): v for k, v in d.items()}
    else:
        prices = {}
    states = {(x['inventory'], x['debt_cents']): 1}
    for t in range(x['horizon'], 0, -1):
        nxt = defaultdict(float)
        for (s, b), w in states.items():
            if not w:
                continue
            if not s:
                nxt[s, b] += w
                continue
            if 'indexing' in d:
                row = d['price_table'][t][s]
                need(all((row[i][0] < row[i + 1][0] for i in range(len(row) - 1))), 'price breakpoint order')
                price = next((p for z, p in reversed(row) if z <= max(0, b)))
            elif (t, s, b) in prices:
                price = prices[t, s, b]
            elif b <= 0 and 'nonpositive_debt_price_by_remaining_stock' in d:
                price = d['nonpositive_debt_price_by_remaining_stock'][f'{t},{s}']
            else:
                raise Unknown('missing reachable price state ' + str((t, s, b)))
            pr = n(price)
            req(pr >= 0, 'negative offer')
            a = sum((q for k, q in bids.items() if k >= pr)) / N
            nxt[s - 1, b - pr] += a * w
            nxt[s, b] += (1 - a) * w
        states = nxt
    return sum((w * max(0, -b) for (s, b), w in states.items()))
