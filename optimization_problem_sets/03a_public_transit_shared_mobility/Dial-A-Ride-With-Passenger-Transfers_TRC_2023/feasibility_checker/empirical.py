"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0047-REAL45-R3') != 'P0047-REAL45-R3':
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
        value = audit47(model, decisions)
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

def audit47(x, d):
    v = sequence(d['vehicles'], 'Vehicles', x['vehicle_count'])
    pick, drop = (set(range(1, 52)), set(range(54, 105)))
    customers = pick | drop
    windows, q, t = (x['windows'], x['load'], x['road_seconds'])
    nodes, cap, M = (range(106), x['capacity'], x['big_m'])
    arcs = {tuple(a) for a in x['arcs']}
    total, covered, records, common = (0, Counter(), [], {})
    actual, perceived = ([], [])
    src, dst, changes = ({}, {}, [])
    for k, r in enumerate(v):
        route = sequence(r['nodes'], 'Vehicle route')
        for i in route:
            integer(i, 0, 105, 'Node')
        require(route[0] == 0 and route[-1] == 105 and (len(set(route)) == len(route)), 'Route endpoints or repeated node', k)
        cut = route.index(52)
        require(route[cut + 1] == 53 and cut >= 2 and (len(route) >= cut + 4), 'Two nonempty legs')
        ps, ds = (set(route[1:cut]), set(route[cut + 2:-1]))
        require(ps <= pick and ds <= drop, 'Pickup/delivery node type', k)
        for i in ps:
            src[i] = k
        for j in ds:
            dst[j - 53] = k
        dropped = {j - 53 for j in ds}
        outbound, inbound = (ps - dropped, dropped - ps)
        tr = r['transfers']
        if tr == []:
            require(not outbound and (not inbound), 'Unreported movement', k)
        else:
            require(isinstance(tr, dict) and set(tr) == {'out', 'in'}, 'Transfer format', k)
            for key, inferred in (('out', outbound), ('in', inbound)):
                ids = sequence(tr[key], 'Transfer list')
                for ident in ids:
                    integer(ident, 1, 51, 'Transfer order ID')
                require(Counter(ids) == Counter(inferred), 'Transfer order mismatch', k, key)

        def handling(orders):
            qty = sum((q[i] for i in orders))
            flag = int(bool(orders))
            require(len(orders) <= M * flag and flag <= len(orders), 'Transfer indicator', k)
            return flag * x['a'] + x['beta'] * qty
        covered.update(ps | ds)
        chosen = set(zip(route, route[1:])) - {(52, 53)}
        require(chosen <= arcs, 'Disallowed arc', k, chosen - arcs)
        for i, j in chosen:
            total += x['distance_microeur_per_m'] * x['road_meters'][i][j]
            total += x['drive_microeur_per_s'] * t[i][j]
        for zone in (ps, ds):
            require(sum((q[i] for i in zone)) <= cap, 'Passenger sum exceeds capacity', k)
        u = [w[0] for w in windows]
        p = u.copy()
        occ = [0] * len(nodes)
        for field, target in [('seconds', u), ('perceived_seconds', p), ('occupancy', occ)]:
            for i, val in zip(route, sequence(r[field], field, len(route))):
                target[i] = val
        mult = []
        for i in nodes:
            number(u[i], max(0, windows[i][0]), windows[i][1], 'Vehicle window')
            number(p[i], 0, D('Infinity'), 'Perceived time')
            integer(occ[i], 0, cap, 'Occupancy')
            excess = occ[i] - D(x['rho']) * cap
            g, bit = (max(0, excess), int(excess < 0))
            require(g <= min(excess + M * bit, M * (1 - bit)), 'Congestion allowance')
            mult.append(D(x['gamma']) * g)
        require(occ[0] == 0 and occ[53] == sum((q[i] for i in ds)), 'Initial loads')
        require(p[0] == u[0] and p[53] - u[53] == p[52] - u[52], 'Perception boundary')
        tau = u[52] + handling(outbound)
        ready = u[53] - handling(inbound)
        close(r['unload'], tau, 'Unloading completion', k)
        close(r['ready'], ready, 'Boarding availability', k)
        require(0 <= tau <= ready, 'Vehicle interchange timing', k)
        changes.append((outbound, inbound, tau, ready))
        require(max(u[52] - u[0], u[105] - u[53]) <= x['route_duration_limit'], 'Leg duration')
        for i in ps | ds:
            common[i] = (u[i], p[i])
        records.append((chosen, u, p, occ, mult))
    require(covered == Counter(customers), 'All requests must board and alight once')
    availability = {i: changes[src[i]][2] if src[i] != dst[i] else 0 for i in pick}
    for i, z in availability.items():
        for k, (outbound, inbound, tau, ready) in enumerate(changes):
            out, enter = (int(i in outbound), int(i in inbound))
            require(out + enter <= 1 and out - enter == int(src[i] == k) - int(dst[i] == k), 'Transfer balance', k, i)
            require(z >= tau - M * (1 - out) and ready >= z - M * (1 - enter), 'Transfer availability', i, k, z)
        actual.append(common[i + 53][0] - common[i][0])
        perceived.append(common[i + 53][1] - common[i][1])
        require(actual[-1] >= 0 and 0 <= perceived[-1] <= x['L'][i - 1], 'Ride duration', i)
    for k, (chosen, u, p, occ, mult) in enumerate(records):
        for i, j in arcs:
            allowance = M * int((i, j) not in chosen)
            require(u[j] >= u[i] + t[i][j] - allowance, 'Arc time', k, i, j)
            signed = q[j] if i in pick or i == 0 else -q[j]
            require(abs(occ[i] + signed - occ[j]) <= allowance, 'Occupancy deviation', k, i, j)
            dev = p[i] - u[i] + t[i][j] * mult[i] - (p[j] - u[j])
            require(abs(dev) <= allowance, 'Perceived deviation', k, i, j)
            if j in customers:
                require(abs(u[j] - common[j][0]) <= allowance and abs(p[j] - common[j][1]) <= allowance, 'Time link deviations', k, i, j)
                if not allowance:
                    require(u[j] >= max(windows[j][0], windows[i][0] + t[j][i]), 'Incoming reverse-time tightening', k, i, j)
            if i in customers and (not allowance):
                require(u[i] <= windows[i][1] + max(0, windows[i][1] - windows[j][1] + t[i][j]), 'Outbound window tightening', k, i, j)
    return total
