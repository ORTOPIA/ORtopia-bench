"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0114-REAL45-R3') != 'P0114-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    from decimal import Decimal
    model = json.loads(instance.read_bytes(), parse_float=Decimal)
    decisions = json.loads(solution.read_bytes(), parse_float=Decimal)['decisions']
    try:
        value = audit114(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import Counter
from decimal import Decimal as D
EPS = D('1e-8')

def sequence(v, label, count=None):
    require(type(v) is list and (count is None or len(v) == count), label)
    return v

def require(test, label, *detail):
    if not test:
        raise ValueError(label + (' ' + repr(detail) if detail else ''))

def number(v, lo, hi, label):
    require(type(v) in (int, D) and lo <= v <= hi, label, v)
    return v

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def close(a, b, tag, *extra):
    require(type(a) in (int, D) and abs(a - b) <= EPS, tag, a, b, *extra)

def audit114(x, d):
    s, p = (x['sets'], x['parameters'])
    buses, routes, positions, slots = (s[name] for name in ('B', 'K', 'Q', 'YI'))
    v, M, delta = (p['v'], p['M'], D(p['v']) / len(slots))
    require(set(d['counts']) == set(d['headway']) == set(routes) and set(d['buses']) == set(buses), 'Route or bus coverage')
    assigned, served, markers = ({}, {}, Counter())
    for row in sequence(d['departures'], 'Assignments'):
        k, b = (row['route'], row['bus'])
        h = integer(row['position'], 1, max(positions), 'Position')
        require(k in routes and b in buses and (b not in assigned) and ((k, h) not in served), 'Route or position or duplicate bus', k, h, b)
        assigned[b] = (k, h)
        served[k, h] = row
        markers[k] += integer(row['service'], 0, 1, 'Service marker')
    S, A, pos = (0, 0, {})
    for k in routes:
        n = integer(d['counts'][k], 0, max(s['N']), 'Route count')
        head = D(v) / n if n else 0
        close(d['headway'][k], head, 'Route headway')
        S += abs(p['S_k'][k] - markers[k])
        A += abs(p['a_k'][k] - (n - markers[k]))
        for h in positions:
            entry = served.get((k, h))
            require((entry is not None) == (h <= n), 'Departure prefix', k, h)
            flag = entry['service'] if entry else 0
            require(h - M * (1 - flag) <= n and markers[k] <= n, 'Service prefix allowance', k, h)
            midpoint = head * (h - D('0.5'))
            t = midpoint if entry else v
            require(0 <= t <= M and abs(t - midpoint) <= M, 'Position time allowance', k, h)
            if entry:
                close(entry['departure'], t, 'Route departure time', k, h)
            need = p['zeta'] * ((1 + p['tau']) * p['mu_s'][k] * flag + p['mu_d'][k] * (1 - flag))
            pos[k, h] = (t, flag, need)
    occ, added, common = (Counter(), D(0), D(0))
    for b in buses:
        schedule = d['buses'][b]
        t = pos[assigned[b]][0] if b in assigned else v
        close(schedule['departure'], t, 'Bus time', b)
        change = number(schedule['added'], 0, 100 - p['beta_b'][b] + EPS, 'Charge added')
        added += change
        soc = p['beta_b'][b] + change
        arrival = p['lambda_b'][b]
        for key, (g, flag, need) in pos.items():
            on = int(assigned.get(b) == key)
            require(abs(g - t) <= M * (1 - on) + EPS and g >= arrival - M * (1 - on) - EPS, 'Assignment time allowance', b, key)
            require(soc >= need - M * (1 - on) - EPS, 'Departure energy', b, key)
            common = max(common, 100 - soc - M * (1 - (on - 2 * flag)))
        use = sequence(schedule['charging_slots'], 'Charging slots')
        require(len(use) == len(set(use)), 'Repeated charging slot', b)
        for i in use:
            integer(i, 1, len(slots), 'Charging cell')
            require(i in slots and (i - 1) * delta - arrival >= 1 - EPS and (t - i * delta >= 1 - EPS), 'One-minute margins', b, i)
            occ[i] += 1
        require(change <= delta * p['W'] * len(use) + EPS, 'Charging rate', b)
    require(max(occ.values(), default=0) <= len(s['Psi']), 'Charging point conflicts')
    shortfall = number(d['charge_shortfall'], 0, D('Infinity'), 'Shortfall')
    require(shortfall + EPS >= common, 'Common shortfall')
    c = p['penalty_coefficients']
    val = c['Cs'] * S + c['Cd'] * A - c['rho1'] * added + c['rho2'] * shortfall
    return val
