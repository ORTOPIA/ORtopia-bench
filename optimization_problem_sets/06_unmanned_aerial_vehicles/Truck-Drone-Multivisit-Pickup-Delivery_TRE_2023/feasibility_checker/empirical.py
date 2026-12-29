"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0041-SP-Pickup-Delivery') != 'P0041-SP-Pickup-Delivery':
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
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
import collections

def verify(a, s):
    assert a['n']==14 and a['K']==3 and a['M']==1000000 and all(a[k]>0 for k in ('payload_g','truck_g','deployment','truck_cost_km'))
    sec = a['flight_denominator_g_mm_per_s']
    M = 1000000
    Q = a['truck_g']
    W = a['payload_g']
    E = a['battery_s'] * sec
    n = 14
    end = n + 1
    N = list(range(n + 2))
    C = N[1:-1]
    D = a['eligible']
    O = N[:-1]
    J = N[1:]
    A = [(i, j) for i in O for j in J if i != j]
    y = [x + [0] for x in [a['delivery_g'], a['pickup_g'], a['truck_service_s'], a['air_service_s']]]
    dem, pick, tu, du = y
    assert D == [i for i in C if max(dem[i], pick[i]) <= W]
    R = {(i, j): a['truck_m'][i % end][j % end] for i, j in A}
    L = {(i, j): a['flight_mm'][i % end][j % end] for i, j in A}
    for (i, j), r in R.items():
        x, z = a['xy_m'][i % end]
        xx, zz = a['xy_m'][j % end]
        assert r == abs(x - xx) + abs(z - zz) and L[i, j] == round(math.hypot(x - xx, z - zz) * 1000)

    def forward(plans, cap):
        total = 0
        used = collections.Counter()
        events = collections.Counter()
        arcs = collections.Counter()
        hover = []
        peak = 0
        for k in range(3):
            paid = k < len(plans)
            route = plans[k] if paid else [[[0], []]]
            zeros = lambda: [0] * (n + 2)
            z1, z2, s1, b1, s2, b2, en, w, wd, v, hv, l, flags = [zeros() for _ in range(13)]
            x0, x1, x2 = [collections.Counter() for _ in range(3)]
            edge = collections.Counter()
            i = 0
            pos = 0
            v[0] = sum((dem[u] for u in set((u for g in route for path in g for u in path)))) - sum((dem[u] for u in route[0][1]))
            clock = 0
            rec = 0
            for truck, drone in route:
                j = truck[-1] or end
                first = i
                clock = max(clock, s2[i]) + rec * a['BR_s'] * sec if rec else clock
                if i:
                    clock = max(clock, s1[i] + (tu[i] + rec * a['BR_s']) * sec)
                b1[i] = clock
                if drone:
                    b2[i] = clock
                    wd[i] = w[i] = sum((dem[u] for u in drone))
                    p = i
                    uclock = clock
                    for t in drone + [j]:
                        x2[p, t] += 1
                        flight = (a['drone_g'] + w[p]) * L[p, t]
                        edge[p, t] = flight
                        uclock += flight
                        s2[t] = uclock
                        if t != j:
                            assert t in D
                            z2[t] = 1
                            uclock += du[t] * sec
                            b2[t] = uclock
                            en[t] = uclock - clock
                            wd[t] = wd[p] - dem[t]
                            w[t] = w[p] + pick[t] - dem[t]
                            b1[t] = a['BR_s'] * sec
                        p = t
                    ret = w[drone[-1]]
                else:
                    ret = 0
                if i == j and i:
                    assert drone and truck == [i] and (sum((x0[t, i] for t in O)) == 1)
                    v[i] += ret - w[i]
                    clock = s1[i]
                    rec = True
                    hover.append(0)
                    continue
                p = i
                for t in truck:
                    t = t or end
                    (x1 if drone else x0)[p, t] += 1
                    s1[t] = b1[p] + R[p, t] * (sec * 36 // (10*a['speed_kmh']))
                    if t != end:
                        pos += 1
                        l[t] = pos
                        z1[t] = 1
                        v[t] = v[p] + pick[t] - dem[t] + (ret if t == j else 0)
                        b1[t] = s1[t] + tu[t] * sec
                        if not drone or t != j:
                            s2[t] = s1[t]
                    p = t
                if i != 0 and drone:
                    v[i] -= w[i]
                if i != 0 and drone:
                    for u in truck:
                        if u:
                            v[u] -= w[i]
                if j != end and drone:
                    hv[j] = max(0, s1[j] - s2[j])
                    flags[j] = int(hv[j] > 0)
                    hover.append(hv[j])
                clock = s1[j]
                rec = bool(drone)
                i = j
            assert i == end
            for u in C:
                l[u] = l[u] or 1
            out = lambda x, i, S=sum: sum((x[i, j] for j in J))
            inc = lambda x, j: sum((x[i, j] for i in O))
            tr = x0 + x1
            fb = x0 + x2
            assert out(tr, 0) == out(fb, 0) == inc(tr, end) == inc(fb, end) == 1 and x0[0, end] == 1 - int(paid)
            for x in (x0, x1, x2):
                arcs.update(x)
            for j in C:
                assert out(tr, j) == inc(tr, j) == z1[j] and out(fb, j) == inc(fb, j)
                assert 2 * z2[j] <= inc(x2, j) + out(x2, j)
                assert z1[j] + z2[j] >= max(out(x2, j), inc(x2, j))
                assert not z2[j] or j in D
                used[j] += z1[j] + z2[j]
                events[j, 'launch'] += out(x2, j)
                events[j, 'retrieve'] += inc(x2, j)
                assert not x0[0, end] or z1[j] + z2[j] == 0
            for i in N:
                assert 0 <= w[i] <= W and 0 <= wd[i] <= W and (0 <= v[i] <= cap) and (0 <= en[i] <= E)
                assert min(b1[i], s1[i], b2[i], s2[i]) >= 0
            peak = max(peak, max(v))
            mn = M * sec
            for i in O:
                a0 = sum((x2[t, i] for t in D))
                a1 = sum((x2[i, t] for t in D))
                assert b1[i] >= b2[i] - mn * (2 - out(tr, i) - a1)
                assert en[i] <= E * (2 - out(tr, i) - out(x2, i)) and abs(wd[i] - w[i]) <= W * (2 - out(tr, i) - out(x2, i))
                if not i:
                    continue
                assert b1[i] >= s1[i] + sec * (tu[i] * z1[i] + a['BR_s'] * a0)
                if i in D:
                    assert abs(b2[i] - s2[i] - sec * du[i]) <= mn * (1 - z2[i])
                assert b2[i] >= s2[i] + a['BR_s'] * sec - mn * (3 - inc(x1, i) - a0 - a1)
                assert s2[i] >= b2[i] - mn * (3 - inc(x0, i) - a0 - a1)
                assert b2[i] >= s1[i] + a['BR_s'] * sec * a0 - mn * (2 - z1[i] - a1)
                assert b1[i] >= s2[i] + a['BR_s'] * sec - mn * (2 - z1[i] - a0)
                assert hv[i] <= E * flags[i] and -mn * (1 - flags[i]) <= s1[i] - s2[i] <= mn * flags[i]
                assert abs(hv[i] - s1[i] + s2[i]) <= mn * (1 - flags[i])
            assert sum(((z1[u] + z2[u]) * dem[u] for u in C)) - w[0] * sum((x2[0, q] for q in D)) <= v[0] <= cap * sum((tr[0, q] for q in C))
            for i, j in A:
                f = x2[i, j]
                e = edge[i, j]
                eg = (a['drone_g'] + w[i]) * L[i, j]
                assert abs(s1[j] - b1[i] - R[i, j] * (sec * 36 // (10*a['speed_kmh']))) <= mn * (1 - tr[i, j])
                assert abs(s2[j] - b2[i] - e) <= mn * (1 - f)
                assert 0 <= e <= E * f and eg - max(L.values()) * (a['drone_g']+W) * (1 - f) <= e <= eg
                if i in D:
                    assert en[i] + e + hv[j] * z1[j] - mn * (2 - f - inc(tr, j)) <= E
                    assert wd[i] <= W * (2 - f - inc(tr, j))
                if j in D:
                    assert en[i] + e + du[j] * sec - mn * (2 - f - z2[j]) <= en[j]
                    assert abs(wd[i] - dem[j] - wd[j]) <= M * (2 - f - z2[j]) and abs(w[i] - dem[j] + pick[j] - w[j]) <= M * (2 - f - z2[j])
                if j in C:
                    assert z2[j] >= f + out(tr, i) - 1
                    if i:
                        assert l[j] >= l[i] + 1 - (n + 1) * (1 - tr[i, j])
                    diff = v[j] - v[i] - pick[j] + dem[j]
                    leave = sum((x2[j, t] for t in D))
                    arr = sum((x2[t, j] for t in D))
                    assert abs(diff) <= M * (1 + leave + arr - tr[i, j]) and abs(diff + w[j]) <= M * (2 + arr - leave - x0[i, j])
                    for u in D:
                        if u != j:
                            assert abs(diff - w[u]) <= M * (2 + leave - x2[u, j] - x1[i, j]), (k, i, j, u, diff, w[u], v, w)
                            assert abs(diff - w[u] + w[j]) <= M * (3 - x2[u, j] - leave - tr[i, j])
            total += a['truck_cost_km'] * sec * sum((tr[t] * R[t] for t in A)) + a['flight_cost_millis_per_s'] * (sum(edge.values()) + sec * sum((du[t] * z2[t] for t in D)) + sum(hv)) + 1000 * a['deployment'] * sec * paid
        assert all((used[i] == 1 for i in C)) and max(events.values()) <= 1 and all((v <= 1 or a == (0, end) for a, v in arcs.items()))
        return (total, peak, [str(F(t, sec)) for t in hover])
    plans = s['plans']
    assert 0 < len(plans) <= a['K']
    assert all((type(i) is int and 0 <= i <= n for route in plans for pair in route for path in pair for i in path))
    return F(forward(plans, Q)[0], 1000 * sec)
