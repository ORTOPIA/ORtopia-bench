"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0018-REAL45-R3' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0018-REAL45-R3') != 'P0018-REAL45-R3':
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
        value = audit18(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from decimal import Decimal as D
from fractions import Fraction as F
from itertools import combinations

def sequence(v, label, count=None):
    require(type(v) is list and (count is None or len(v) == count), label)
    return v

def require(test, label, *detail):
    if not test:
        raise ValueError(label + (' ' + repr(detail) if detail else ''))

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def dec(v):
    if isinstance(v, F):
        return D(v.numerator) / v.denominator
    return D(v)

def audit18(x, d):
    n, k = (len(x['demands']), len(x['sites']))
    a = sequence(d['assignment_zero_based'], 'Locations', n)
    m = sequence(d['drones'], 'Site configurations', k)
    aux = sequence(d['station_load_U1_U2'], 'Station records', k)
    for q in m:
        integer(q, 0, 2, 'Drones per site')
    require(sum(m) == x['fleet'] and sum((q > 0 for q in m)) <= x['max_open'], 'Fleet or open count')
    rates = [F(v['events'], x['exposure_seconds']) for v in x['demands']]
    v = F(x['speed_m_per_second'])
    fixed = x['nonflight_seconds'] + x['seconds_per_takeoff_or_landing'] * (x['landings_per_round_trip'] + x['takeoffs_per_round_trip'])
    R = x['one_way_radius_m']
    U = F(x['upper_U_seconds'])
    for i, j in enumerate(a):
        integer(j, 0, k - 1, 'Station')
        require(m[j] > 0 and j in x['allowed_sites_zero_based'][i] and (x['distance_metres'][i][j] <= R), 'Invalid assignment', i, j)
    require(x['pairs'] == 'increasing alphabetical hood order, once per unordered pair', 'Pair index')
    travel = delay = F(0)
    pairs = assigned_pairs = 0
    for j, drones in enumerate(m):
        load, u, w = map(F, sequence(aux[j], 'Load, U1 and U2', 3))
        require(0 <= w <= u <= U * (drones > 0), 'U ordering or closed base', j)
        ids = sorted((i for i in range(n) if j in x['allowed_sites_zero_based'][i]), key=lambda i: x['demands'][i]['hood'])
        work = rhs1 = rhs2 = F(0)
        s = {}
        for i in ids:
            y = int(a[i] == j)
            duration = s[i] = fixed + x['round_trip_factor'] * x['distance_metres'][i][j] / v
            work += rates[i] * duration * y
            mu1, mu2 = (y * u, y * w)
            for mu, base in ((mu1, u), (mu2, w)):
                require(max(0, base - U * (1 - y)) <= mu <= min(base, U * y), 'Assigned workload')
            rhs1 += rates[i] * (mu1 * duration + y * duration ** 2)
            rhs2 += rates[i] ** 2 * duration * (mu2 * duration + y * duration ** 2)
            omega1 = mu1 if drones == 1 else 0
            require(max(0, mu1 - U * (drones != 1)) <= omega1 <= min(mu1, U * (drones == 1)), 'Configuration delay')
            travel += y * rates[i] * x['distance_metres'][i][j] / v
            delay += rates[i] * (omega1 + mu2) / 2
        for l, t in combinations(ids, 2):
            pairs += 1
            z = int(a[l] == j and a[t] == j)
            tau = z * w
            require(max(0, w - U * (1 - z)) <= tau <= min(w, U * z), 'Joint workload')
            if z:
                assigned_pairs += 1
                rhs2 += 2 * rates[l] * rates[t] * s[t] * (z * s[l] ** 2 + tau * s[l])
        require(work == load and work <= drones - F(x['stability_epsilon']), 'Stability', j)
        require(u == rhs1 and 4 * w == rhs2, 'Queue balance', j)
    return dec((travel + delay) / sum(rates))
