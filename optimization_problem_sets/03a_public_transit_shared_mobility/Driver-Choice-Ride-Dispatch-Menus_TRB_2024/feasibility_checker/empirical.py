"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0111-TLC-202004-prebook-network-v2') != 'P0111-TLC-202004-prebook-network-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter

def fail_if(bad, msg):
    if bad:
        raise ValueError(msg)

def array(xs, n, msg, lo=None, hi=None):
    fail_if(type(xs) != list or len(xs) != n, msg + ' length')
    if lo is not None:
        fail_if(any((type(x) != int or not lo <= x <= hi for x in xs)), msg + ' integer domain')

def evaluate(d, s):
    M = s['menus']
    O = d['orders']
    D = d['drivers']
    array(M, len(D), 'menus')
    oc = Counter((x[0] for x in O))
    dc = Counter((x[0] for x in D))
    n = len(d['slots'])
    m = sum((dc[w] * (oc[w] + oc[w + 1] + oc[w + 14]) for w in range(n)))
    fail_if(not all((dc[w] > d['a'] and oc[w] > d['b'] for w in range(n))), 'vacuous row')
    weight = [[F(v) for v in a] for a in d['weights']]
    exposure = [0] * len(O)
    no_accept = [F(1)] * len(O)
    for i, ((w, l, k, t0, v, g), js) in enumerate(zip(D, M)):
        fail_if(type(js) != list or len(js) > d['b'], f'menu size {i}')
        array(js, len(js), f'menu {i}', 0, len(O) - 1)
        fail_if(len(set(js)) != len(js), f'duplicate order {i}')
        terms = {}
        for j in js:
            y, t, o, z = O[j]
            fail_if(y - w not in (0, 1, 14), f'ineligible {i} {j}')
            exposure[j] += 1
            fail_if(exposure[j] > d['a'], f'exposure {j}')
            dead = 0 if o == l else d['travel_seconds'][l]
            Q = d['route_medians'][w // 14][2 * o + z]
            delta = abs(3600 * ((y - w) % 14) + t - t0)
            terms[j] = weight[k][int(o != z)] * F(600, 600 + dead) * F(10800, 10800 + delta) * F(1800 + v, 1800 + v + abs(v - Q)) * F(5 + (z == g), 5) * F(5 - (y == w + 14), 5)
        Z = 1 + sum(terms.values())
        for j, u in terms.items():
            no_accept[j] *= 1 - u / Z
    score = round(math.fsum((float(1 - prob) for prob in no_accept)), 9)
    return dict(objective=score)

def _candidate_score(d, v):
    return evaluate(d, v)['objective']
