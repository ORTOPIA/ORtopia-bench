"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0525-FAL3-14Legs-MGO-Markov') != 'P0525-FAL3-14Legs-MGO-Markov':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0525(model, decisions)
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

class Unknown(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise Unknown('missing ' + str(keys[0]))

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

def c0525(x, d):
    T = pick(d, 'order_up_to_mt', 'base_stock_mt')
    D = x['demand_mt']
    M = x['transition_weights']
    P = x['prices_cents']
    need(len(T) == len(D), 'threshold count')
    states = {(0, x['initial_mt']): 1}
    cost = 0.0
    for i, r in enumerate(D):
        nxt = defaultdict(float)
        need(len(T[i]) == len(P[i]), 'price dimension')
        for (j, s), w in states.items():
            z = max(s, n(T[i][j]))
            req(max(r) <= z <= x['capacity_mt'], 'burn safety or tank capacity')
            cost += w * P[i][j] * (z - s)
            if i + 1 == len(D):
                continue
            mv = M[i][j]
            tot = sum(mv) * len(r)
            for k, b in enumerate(mv):
                if b:
                    for q in r:
                        nxt[k, z - q] += w * b / tot
        states = nxt
    return cost / 100
