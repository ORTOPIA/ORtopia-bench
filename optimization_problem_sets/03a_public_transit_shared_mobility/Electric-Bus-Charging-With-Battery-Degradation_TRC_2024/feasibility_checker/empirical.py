"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I013') != 'I013':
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

def verify(c, sol):
    trips = c['trips']
    n = len(trips)
    vs = range(n)
    lo = c['lower_Wh'] * 2
    hi = c['upper_Wh'] * 2
    E = c['energy_Wh'] * 2
    bounds = [2 * x for x in c['bands_Wh']]
    weights = [100*F(t)for t in c['bands_SGD_per_kWh']]
    beta = 100*F(c['charging_SGD_per_kWh'])
    base = F(c['fixed_SGD'])
    assert len(weights)==len(bounds)-1==4 and min(weights)>0 and beta>0 and base>0
    if c.get('currency') is not None:
        assert c['currency']=='CNY' and c['fixed_CNY']==c['fixed_SGD'] and c['charging_CNY_per_kWh']==c['charging_SGD_per_kWh'] and c['bands_CNY_per_kWh']==c['bands_SGD_per_kWh']
    data = {}
    for i in vs:
        for j in range(i + 1, n):
            a, b = (trips[i]['end_terminal'], trips[j]['start_terminal'])
            data[i, j] = (4 * c['road_m'][a][b], 10 * (trips[j]['start'] - trips[i]['end'] - c['terminal_min_seconds']) - c['road_deciseconds'][a][b])
    drive = [2 * t['energy_Wh'] for t in trips]
    pull = [4 * c['road_m'][0][t['start_terminal']] for t in trips]
    x = {}
    start = {}
    end = {}
    pre = {}
    post = {}
    chg = {}
    selected = [r for r in sol['routes']]
    assert 0 < len(selected) <= 3
    for route in selected:
        idx = [r['trip'] for r in route]
        assert idx == sorted(set(idx))
        start[idx[0]] = 1
        end[idx[-1]] = 1
        for k, r in enumerate(route):
            i = r['trip']
            assert i not in pre
            pre[i] = r['pre_halfWh']
            post[i] = r['post_halfWh']
            if k + 1 < len(route):
                arc = (i, route[k + 1]['trip'])
                x[arc] = 1
                chg[arc] = r['charge_halfWh']
    assert sorted(pre) == list(vs)
    ct = Counter()

    def row(k, b):
        assert b, k
        ct[k] += 1
    row('fleet_departure', sum(start.values()) <= 3)
    row('fleet_return', sum(end.values()) <= 3)

    def B(name, Q, U, L, activation=None):
        nonlocal costs
        ss = []
        for a, b, w in zip(bounds, bounds[1:], weights):
            s = max(0, min(U, b) - max(L, a)) if activation is None or activation else 0
            flag = int(s > 0)
            ss.append(s)
            row('band_width', s <= (b - a) * flag)
            row('band_upper', s <= U - a + E * (1 - flag))
            row('band_lower', s <= b - L + E * (1 - flag))
            if activation is not None:
                row('band_gate', flag <= activation)
            if name != 'pull':
                costs += w * s
        row('band_sum', sum(ss) == Q)
    costs = sum(start.values()) * base * 200000
    for i in vs:
        incoming = start.get(i, 0) + sum((x.get((k, i), 0) for k in range(i)))
        outgoing = end.get(i, 0) + sum((x.get((i, j), 0) for j in range(i + 1, n)))
        row('flow', incoming == outgoing)
        row('coverage', incoming == 1)
        assert lo <= pre[i] <= hi and lo <= post[i] <= hi
        a = start.get(i, 0)
        M = 2 * c['big_M_energy_Wh']
        row('initial_lower', hi - pre[i] - pull[i] >= -M * (1 - a))
        row('initial_upper', hi - pre[i] - pull[i] <= M * (1 - a))
        row('service_energy', pre[i] - post[i] == drive[i] * incoming)
        B('service', drive[i], pre[i], post[i])
        B('pull', a * pull[i], hi, pre[i], a)
    for (i, j), (D, gap) in data.items():
        a = x.get((i, j), 0)
        ch = chg.get((i, j), 0)
        bill = ch
        t = F(ch, 15)
        M = 2 * c['big_M_energy_Wh']
        assert ch >= 0 and t >= 0 and (bill >= 0)
        row('time', gap - t >= c['big_M_time_deciseconds'] * (a - 1))
        z = pre[j] - post[i] - ch + a * D
        row('energy_lower', -M * (1 - a) <= z)
        row('energy_upper', z <= M * (1 - a))
        row('power', ch == 15 * t)
        row('charge_definition_lower', -M * (1 - a) <= -z)
        row('charge_definition_upper', -z <= M * (1 - a))
        row('charge_gate', ch <= M * a)
        row('billing_upper', bill <= ch)
        row('billing_lower', bill >= ch - M * (1 - a))
        costs += beta * bill
        B('charge', ch, pre[j] + D, post[i], a)
        B('deadhead', a * D, pre[j] + D, pre[j], a)
    return F(costs, 200000)
