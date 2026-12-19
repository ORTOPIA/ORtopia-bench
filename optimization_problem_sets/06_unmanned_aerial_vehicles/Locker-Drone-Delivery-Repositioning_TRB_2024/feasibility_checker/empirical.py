"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0408-SP-annual-single-pad') != 'P0408-SP-annual-single-pad':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0408(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter
from fractions import Fraction
EPS = 1e-07

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def vec(a):
    return [n(k) for k in a]

def req(test, why):
    if not test:
        raise Violated(why)

def need(test, why):
    if not test:
        raise Unknown(why)

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def c0408(x, d):
    P = [v for v, n0 in enumerate(x['parked']) for _ in range(n0)]
    T = x['tasks']
    C = x['parking_limit']
    R = x['metres']
    speed = x['metres_per_second']
    done = set()
    empty = Counter()
    obj = 0
    ts = 0
    for row in d['schedule']:
        k, i, u, v = ints(row[:4])
        h, dep, a, c = vec(row[4:])
        req(0 <= k < len(P) and P[k] == u and (0 <= v < len(C)) and (v != u), 'aircraft movement')
        if i == -1:
            empty[u, v] += 1
            ready = service = 0
            obj += R[u][v]
        else:
            req(0 <= i < len(T) and i not in done and (T[i][:2] == [u, v]), 'task assignment')
            ready = T[i][3] * speed
            service = x['load_seconds'] * speed
            done.add(i)
        req(h >= ready - EPS and abs(dep - h - service) <= EPS and (abs(a - dep - R[u][v]) <= EPS) and (abs(c - a - service) <= EPS), 'travel, loading, or task release')
        need(h >= ts - EPS, 'concurrent scheduling not serial')
        req(P.count(v) < C[v], 'parking capacity')
        ts = c
        P[k] = v
    req(len(done) == len(T), 'missing required tasks')
    req(sorted((ints(k) for k in d['empty_counts'])) == sorted(([i, j, m] for (i, j), m in empty.items())), 'empty flight counts')
    return obj
