"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0123-London-c2c-Oyster-2009') != 'P0123-London-c2c-Oyster-2009':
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
from collections import Counter

def verify(r, s):
    Fraction = F

    def fixed(r, base, choice):
        shift, y1, y2 = choice
        stop = (1, y1, y2, 1)
        arr, dep = ([], [])
        for u in range(4):
            now = base + shift if u == 0 else dep[-1] + r['travel'][u - 1]
            arr.append(now)
            dep.append(now + stop[u] * r['stop_dwell'][u])
        return (arr, dep, stop)
    assert set(s['scenarios']) == set(r['days']) and len(s['timetable']) == len(r['base_depart'])
    assert r['wait_cost'] == 10 and r['ride_cost'] == 5 and (r['fixed_vehicle_cost'] == 11) and (r['module_cost'] == 7)
    assert r['unit_cost_denominator'] == 20 and sum((Fraction(str(v)) for v in r['weights'])) == 1
    assert r['stock0'] == [0, 0] and r['capacity'] == 406 and (r['max_modules'] == 3)
    tt = []
    for i, z in enumerate(s['timetable']):
        shift = z['shift']
        assert shift in r['allowed_shifts']
        st = z['calls']
        assert all((x in [0, 1] for x in st))
        times = fixed(r, r['base_depart'][i], (shift, st[1], st[2]))
        assert times == (z['arrival'], z['departure'], tuple(st))
        tt.append(times)
    assert all((tt[1][1][i] - tt[0][1][i] >= r['headway'] for i in range(4)))
    totals = {}
    extra = {}
    trips = 0
    for day, people in r['scenario_passengers'].items():
        plan = s['scenarios'][day]
        forms = plan['formations']
        trips += len(plan['dispatches'])
        assert len(forms) == 2 and all((len(m) == 3 and all((type(x) == int and 1 <= x <= 3 for x in m)) for m in forms))
        delta = Counter()
        alternatives = []
        op = 0
        wait = 0
        ridecost = 0
        for i, ((aa, dd, yy), ms) in enumerate(zip(tt, forms)):
            for u, v in ((0, 1), (1, 2), (2, 3)):
                op += (11 + 7 * ms[u]) * r['travel'][u]
                delta[v, aa[v]] += ms[u]
                delta[u, dd[u]] -= ms[u]
            for u in range(3):
                for v in range(u + 1, 4):
                    if yy[u] and yy[v]:
                        alternatives.append((u, v, dd[u], aa[v] - dd[u], ('F', i)))
        assert len(set((tuple(x) for x in plan['dispatches']))) == len(plan['dispatches'])
        amounts={}
        for row in plan['dispatches']:
            assert len(row) in (3,4) and all(type(n)==int for n in row)
            u,v,t=row[:3]
            m=row[3] if len(row)==4 else 1
            assert 1<=m<=r['max_modules'] and ('D',u,v,t) not in amounts
            amounts['D',u,v,t]=m
            dt = (v-u)*r['drt_minutes_per_segment']
            assert 0 <= u < v < 4 and 1 <= t <= r['T'] - dt
            delta[v, t + dt] += m
            delta[u, t] -= m
            op += (11+7*m)*dt
            alternatives.append((u, v, t, dt, ('D', u, v, t)))
        for u in (1, 2):
            count = r['stock0'][u - 1]
            for t in range(1, r['T'] + 1):
                count += delta[u, t]
                assert 0 <= count <= r['stockcap'][u - 1]
        check = {}
        load = Counter()
        for z in people:
            u, v, rd = (z['o'], z['v'], z['ready'])
            available = sorted(((t, d, tag) for a, b, t, d, tag in alternatives if (a, b) == (u, v) and t >= rd))
            assert available and (len(available) == 1 or available[0][0] < available[1][0])
            t, d, tag = available[0]
            check[z['id']] = [list(tag), t - rd, d]
            if tag[0] == 'F':
                for j in range(u, v):
                    load['F', tag[1], j] += 1
            else:
                load[tag] += 1
            wait += 10 * (t - rd)
            ridecost += 5 * d
        for k, n in load.items():
            assert n <= 406 * (forms[k[1]][k[2]] if k[0] == 'F' else amounts[k])
        assert len(plan['assignment']) == len(check) and check == {v[0]: v[1:] for v in plan['assignment']}
        assert op + wait + ridecost == plan['cost_units']
        totals[day] = op + wait + ridecost
    return sum((F(str(weight)) * totals[day] for day, weight in zip(r['days'], r['weights']))) / r['unit_cost_denominator']
