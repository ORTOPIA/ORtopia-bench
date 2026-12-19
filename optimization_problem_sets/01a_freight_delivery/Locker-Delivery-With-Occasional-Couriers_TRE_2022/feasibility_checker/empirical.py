"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0331-SP-locker-couriers') != 'P0331-SP-locker-couriers':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0331(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction
import numpy as np
EPS = 1e-07

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def vec(a):
    return [n(k) for k in a]

def arr(a):
    v = np.asarray(a, dtype=float)
    req(bool(np.all(np.isfinite(v))), 'nonfinite decision')
    return v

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

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def equal(a, b, why, tol=EPS):
    aa, bb = (arr(a), arr(b))
    req(aa.shape == bb.shape and np.allclose(aa, bb, atol=tol, rtol=1e-10), why)

def c0331(x, d):
    L = dict(enumerate(x['locker_base'], 1))
    q = x['units']
    D = x['metres']
    served = []
    used = set()
    cost = 0
    for oi in pick(d, 'selected_offers', 'offers_used'):
        k = oi['offer_index'] if isinstance(oi, dict) else oi
        req(0 <= k < len(x['offers']), 'offer index')
        g, j, price = x['offers'][k]
        req(g not in used, 'duplicate carrier')
        used.add(g)
        cost += price
        served.append(j)
        L[x['pickup'][g][2]] += q[j]

    def km(h, seq):
        return sum((D[i][j] for i, j in zip([h] + seq, seq + [h])))
    local = d['local_routes']
    if isinstance(local, dict):
        local = [r for v in local.values() for r in (v['routes'] if isinstance(v, dict) else v)]
    for h0, records in enumerate((d['professional_routes'], local)):
        for v in records:
            h = pick(v, 'base_node', 'base')
            seq = ints(v['home_indices'])
            req((h in L if h0 else h == 0) and seq and all((0 <= j < len(q) for j in seq)), 'route domain')
            load = sum((q[j] for j in seq))
            req(load <= x['carrier_capacity'], 'home route exceeds carrier capacity')
            served.extend(seq)
            cost += x['cost_per_metre'][h] * km(h, [4 + i for i in seq])
            if h:
                L[h] += load
    req(sorted(served) == list(range(len(q))), 'home service')
    req(max(L.values()) <= x['locker_capacity'], 'locker capacity')
    visits = []
    for r in d['supply_routes']:
        seq = ints(pick(r, 'locker_indices', 'sequence_nodes', 'lockers'))
        req(seq and all((j in L for j in seq)) and (sum((L[j] for j in seq)) <= x['trunk_capacity']), 'supply route')
        visits.extend(seq)
        cost += x['supply_rate'] * km(0, seq)
        for key in ('delivered_units', 'delivery_units'):
            if key in r:
                equal(r[key], [L[j] for j in seq], 'supply demand')
    req(sorted(visits) == sorted(L), 'locker supply coverage')
    return cost
