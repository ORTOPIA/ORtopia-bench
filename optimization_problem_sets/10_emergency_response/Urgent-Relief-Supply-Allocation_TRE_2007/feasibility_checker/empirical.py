"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0310-Tainan-shelter-stock-allocation') != 'P0310-Tainan-shelter-stock-allocation':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade310(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def num(x):
    if type(x) not in (int, float, str, F):
        raise ValueError('not a number')
    a = float(F(x)) if isinstance(x, str) else float(x)
    if not math.isfinite(a):
        raise ValueError('not finite')
    return a

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def grade310(x, d):
    a = x['stores']
    b = x['destinations']
    w = x['weight']
    s = x['slots']
    travel = Counter()
    sent = Counter()
    recv = Counter()
    v = 0
    for i, j, k, y in by(d, 'X', 'shipments'):
        assert i in range(len(a)) and j in range(len(b)) and (k in range(3))
        y = num(y)
        req(y >= -1e-07, 'nonnegative')
        travel[i] += s[k] * y
        sent[i, k] += y
        recv[j, k] += y
        v += 6 * w[b[j][1]] * (x['norm'] - x['setup'] - x['meter'][i][j]) * y
    req(all((y <= x['truck'] + 1e-06 for y in travel.values())), 'truck capacity')
    req(all((v <= a[i][1][k] + 1e-06 for (i, k), v in sent.items())), 'supply')
    req(all((v <= b[j][2] + 1e-06 for (j, k), v in recv.items())), 'demand')
    den = 12 * x['norm'] * sum((3 * q * w[g] for _, g, q in b))
    return v / den
