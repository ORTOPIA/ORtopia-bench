"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0470-SP-Clock-Optimal') != 'P0470-SP-Clock-Optimal':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Truck and drone sequence in all 12 travel scenarios, with missing departure reconstructed from the first drone time window', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(a, s):
    assert a['n']==15 and a['K']==3 and a['M']==1000000 and all(a[k]>0 for k in ('payload_g','truck_g','deployment','truck_cost_km'))
    Z = 150000000
    M = 1000000 * Z
    speed = a['speeds_kmh']

    def mat(p):
        return [row + [row[0]] for row in p] + [p[0] + [p[0][0]]]
    R = mat(a['truck_m'])
    Flt = mat([[u * (60 * Z // 1000000 // a["flight_kmh"]) for u in row] for row in a['flight_mm']])
    travel = [mat([[d * (60 * Z // 1000 // v) for d, v in zip(row, t)] for row, t in zip(a['truck_m'], s)]) for s in speed]
    lo, hi = [list(map(lambda x: x * Z, t)) for t in zip(*a['window_min'])]
    D = a['delivery_g']
    C = range(1, 16)
    N = range(17)
    J = range(1, 17)
    O = range(16)
    G = a['eligible']
    A = [(i, j) for i in O for j in J if i != j]
    assert G == [i for i in C if D[i] <= a['payload_g']] and hi[0] > 0

    def blank():
        return [0] * 17

    def build(route, skip):
        truck = [0]
        flights = {}
        for item in route:
            if item > 0:
                truck.append(item)
            else:
                flights.setdefault(truck[-1], []).append(-item)
        truck.append(16)
        x = set(zip(truck, truck[1:]))
        y = set()
        f = set()
        z = set()
        e = blank()
        w = blank()
        ret = {}
        launch = {}
        for t, items in flights.items():
            k = truck.index(t)
            end = k + 1
            for r in range(skip[items[0]]):
                if end >= len(truck) - 1 or truck[end] in flights:
                    break
                end += 1
            for edge in zip(truck[k:end], truck[k + 1:end + 1]):
                x.remove(edge)
                y.add(edge)
            v = truck[end]
            ret[v] = t
            launch[t] = v
            path = [t] + items + [v]
            z.update(items)
            w[t] = sum((D[i] for i in items))
            for i, j in zip(path, path[1:]):
                f.add((i, j))
                if j != v:
                    e[j] = e[i] + Flt[i][j] + 2 * Z
                    w[j] = w[i] - D[j]
        inc = lambda p, v: sum((j == v for i, j in p))
        out = lambda p, u: sum((i == u for i, j in p))
        X = x | y
        H = x | f
        assert len(x) + len(y) == len(X) and len(x) + len(f) == len(H)
        assert out(X, 0) == out(H, 0) == inc(X, 16) == inc(H, 16) == 1
        for i in C:
            assert inc(X, i) == out(X, i) and inc(H, i) == out(H, i)
            assert out(f, i) - int(i in z) <= out(y, i) and inc(f, i) - int(i in z) <= inc(y, i)
            if i in G:
                assert 2 * int(i in z) <= inc(f, i) + out(f, i)
        assert z <= set(G) and sum((D[i] * (inc(X, i) + int(i in z)) for i in C)) <= a['truck_g']
        assert len(route) <= 15 * int(bool(route))
        assert 0 <= min(w) <= max(w) <= a['payload_g'] and 0 <= min(e) <= max(e) <= a['battery_min'] * Z
        for i in O:
            assert e[i] <= a['battery_min'] * Z * (2 - out(y, i) - sum(((i, j) in f for j in G)))
        for i, j in A:
            if j in G:
                m = 2 - int((i, j) in f) - int(j in z)
                assert abs(w[j] - w[i] + D[j]) <= 1000000 * m
                assert abs(e[i] + Flt[i][j] + 2 * Z - e[j]) <= M * m
            if i in G:
                m = 2 - inc(y, j) - int((i, j) in f)
                assert w[i] <= 1000000 * m and e[i] + Flt[i][j] - M * m <= a['battery_min'] * Z
        base = sum((R[i][j] * (Z // 500) for i, j in X)) + sum((Flt[i][j] for i, j in f)) + 2 * Z * len(z) + a['deployment'] * Z * bool(route)
        return (truck, flights, ret, launch, X, y, f, z, base)

    def reconstruct(P, scenario, depart, no_wait=False):
        phi = blank()
        phi[0] = depart
        alltimes = []
        total = 0
        for truck, flights, ret, launch, X, y, f, z, base in P:
            tau = blank()
            hat = blank()
            bar = blank()
            wait = blank()
            for i, u in enumerate(truck[:-1]):
                nxt = truck[i + 1]
                if u and (not no_wait):
                    left = [lo[u]]
                    right = [hi[u]]
                    offset = (a['truck_min']+2 + 2 * (u in ret)) * Z
                    prev = u
                    for node in flights.get(u, []):
                        offset += Flt[prev][node]
                        left.append(lo[node] - offset)
                        right.append(hi[node] - offset)
                        offset += 2 * Z
                        prev = node
                    adj = sorted(left + right + right)[len(left) - 1]
                    if hat[u] > adj + a['truck_min'] * Z:
                        adj = lo[u]
                    wait[truck[i - 1]] = max(0, adj - tau[u])
                    tau[u] += wait[truck[i - 1]]
                    phi[u] = tau[u]
                elif u:
                    phi[u] = tau[u]
                bar[u] = max(hat[u], tau[u] + a['truck_min'] * Z) if u else 0
                start = (bar[u] if u else phi[0]) + 2 * Z * ((u in ret) + (u in flights))
                tau[nxt] = start + travel[scenario][u][nxt]
                if u in flights:
                    v = u
                    now = start
                    for t in flights[u]:
                        now += Flt[v][t]
                        hat[t] = phi[t] = now
                        now += 2 * Z
                        v = t
                    hat[launch[u]] = now + Flt[v][launch[u]]
            for u in C:
                bar[u] = max(tau[u] + a['truck_min'] * Z, hat[u])
            back = max(0, hat[16] - hi[0], tau[16] - hi[0])
            total += a['late_depot'] * back
            alltimes.append((tau, hat, bar, wait, back))
        for j in C:
            de = max(0, lo[j] - phi[j])
            dl = max(0, phi[j] - hi[j])
            total += de + 2 * dl
            assert 0 <= phi[j] < M and de + dl <= M and (not (dl and de))
        for r, (_, _, _, _, X, y, f, z, _) in enumerate(P):
            tau, hat, bar, wait, back = alltimes[r]
            for i in C:
                assert abs(phi[i] - tau[i]) <= M * (1 - sum((j == i for k, j in X)))
                if i in G:
                    assert abs(phi[i] - hat[i]) <= M * (1 - int(i in z))
                assert 0 <= bar[i] == max(tau[i] + a['truck_min'] * Z, hat[i]) < M
            for i, j in A:
                hit = int((i, j) in f)
                road = int((i, j) in X)
                arrival = sum(((k, i) in f for k in G))
                alone = sum((k == i for k, t in y))
                fire = sum(((i, k) in f for k in G))
                if i in G:
                    assert abs(phi[i] + 2 * Z + Flt[i][j] - hat[j]) <= M * (2 - hit - int(i in z))
                service = a['truck_min'] * Z * bool(i)
                if j in G:
                    assert abs(bar[i] + 4 * Z + Flt[i][j] - hat[j]) <= M * (3 - alone - hit - arrival)
                    assert abs(phi[i] + service + 2 * Z + Flt[i][j] - hat[j]) <= M * (2 - alone - hit + arrival)
                b = tau[j] - travel[scenario][i][j] - wait[i] - fire * 2 * Z
                assert abs(b - bar[i] - 2 * Z) <= M * (2 - road - arrival)
                assert abs(b - phi[i] - service) <= M * (1 - road + arrival)
        return (total, tuple((t for rec in alltimes for t in rec[3])))
    assert len(s['recovery_skip']) == 16 and all((type(k) is int and 0 <= k <= 15 for k in s['recovery_skip']))
    assert all((type(k) is int for k in s['sequence']))
    seq = s['sequence']
    assert sorted(map(abs, seq)) == [0] + list(O)
    routes = [[]]
    for u in seq:
        if u:
            routes[-1].append(u)
        else:
            routes.append([])
    P = [build(row, s['recovery_skip']) for row in routes]
    for j in C:
        assert sum((int(j in z) + int(j in t) for t, _, _, _, _, _, _, z, _ in P)) == 1
        assert sum((a == j for r in P for a, b in r[6])) <= 1 and sum((b == j for r in P for a, b in r[6])) <= 1
    first_departure = 0
    for _, flights, *_ in P:
        if 0 in flights:
            node = flights[0][0]
            first_departure = max(first_departure, lo[node] - Flt[0][node] - a['launch_min'] * Z)
    departure = s.get('common_origin_ticks', first_departure)
    assert type(departure) is int and 0 <= departure <= hi[0]
    penalties = [reconstruct(P, t, departure)[0] for t in range(len(travel))]
    return F(sum((p[-1] for p in P)) * len(travel) + sum(penalties), Z * len(travel))
