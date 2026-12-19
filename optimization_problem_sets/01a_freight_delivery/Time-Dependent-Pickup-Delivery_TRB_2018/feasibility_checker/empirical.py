"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0415-Meituan-district1-24-orders') != 'P0415-Meituan-district1-24-orders':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0415(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
from bisect import bisect_right
EPS = 1e-07

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def vec(a):
    return [n(k) for k in a]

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

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def close(a, b, k='equality', tol=EPS):
    req(abs(n(a) - n(b)) <= tol + 1e-10 * abs(n(b)), k)

def c0415(x, d):
    N = x['n']
    sp = vec(x['speed_units_per_second'])
    cuts = vec(x['band_starts'])
    A = [0.0]
    for i in range(1, len(cuts)):
        A.append(A[-1] + sp[i - 1] * (cuts[i] - cuts[i - 1]))

    def arrtime(dep, src, dst):
        j = bisect_right(cuts, dep) - 1
        y = A[j] + sp[j] * (dep - cuts[j]) + x['distances'][src][dst]
        i = bisect_right(A, y) - 1
        return cuts[i] + (y - A[i]) / sp[i]
    W = [(0, 0)] + x['pickup_windows'] + x['delivery_windows']
    used = set()
    obj = 0
    req(len(d['routes']) <= x['vehicle_limit'], 'too many vehicles')
    for r in d['routes']:
        seq = ints(r['nodes'])
        t = vec(pick(r, 'service_start_seconds', 'service_start_times'))
        ret = n(r['return_seconds'])
        need(len(seq) == len(t), 'unaligned stop times')
        if seq[0] == 0:
            close(t[0], 0, 'depot departure')
            seq = seq[1:]
            t = t[1:]
        if seq[-1] == 2 * N + 1:
            close(t[-1], ret, 'depot return')
            seq = seq[:-1]
            t = t[:-1]
        dep = last = load = 0
        on = set()
        for node, s in zip(seq, t):
            req(1 <= node <= 2 * N, 'unknown stop')
            req(W[node][0] - EPS <= s <= W[node][1] + EPS and s >= arrtime(dep, last, node) - EPS, 'service window or travel infeasible')
            if node <= N:
                req(node not in used, 'repeated pickup')
                used.add(node)
                on.add(node)
                obj += x['rewards'][node - 1]
                load += x['request_loads'][node - 1]
            else:
                k = node - N
                req(k in on, 'wrong dropoff sequence')
                on.remove(k)
                load -= x['request_loads'][k - 1]
            req(0 <= load <= x['unit_capacity'], 'capacity')
            last = node
            dep = s + x['service_seconds'][node]
        req(not on and ret >= arrtime(dep, last, -1) - EPS, 'return infeasible')
        obj -= x['fixed_cost'] + ret * x['per_minute_cost'] / 60
    req(sorted(used) == sorted(ints(d['accepted_requests'])), 'accepted requests inconsistent')
    return obj
