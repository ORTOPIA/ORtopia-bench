"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='NYISO_APR2024_NONOVERLAP_48H' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'NYISO_APR2024_NONOVERLAP_48H') != 'NYISO_APR2024_NONOVERLAP_48H':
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

def verify(case, solution):

    def rational(x):
        return F(str(x))
    eps = F(1, 10 ** 6)
    nodes = case['nodes']
    byid = {n['id']: n for n in nodes}
    p = case['thermal']
    b = case['storage']
    h = rational(case['delta'])
    prob = lambda k: rational(byid[k]['p'])
    checked = Counter()

    def ck(label, condition):
        assert condition, label
        checked[label] += 1
    vals = {int(i): {k: rational(v) for k, v in elts.items()} for i, elts in solution['node_values'].items()}
    d = list(map(rational, solution['d']))
    ck('first-stage-index', len(d) == case['T'] and len(d) == len(case['da']))
    ck('node-index', len(vals) == len(solution['node_values']) == len(nodes) and set(vals) == set(byid))
    for v in d:
        ck('1m:day-ahead', v >= 0)
    prev0 = {k: rational(v) for k, v in [('y', p['initial_y']), ('x', p['initial_x']), ('s', b['initial'])]}
    ck('1k:initial-storage', prev0['s'] == 0)
    ck('1k:initial-on', prev0['y'] in (0, 1))
    ck('1k:initial-power', rational(p['minimum']) * prev0['y'] <= prev0['x'] <= rational(p['maximum']) * prev0['y'])
    for t in range(1, case['T'] + 1):
        ck('stage-probability', sum((prob(i) for i, n in byid.items() if n['t'] == t)) == 1)
    total = sum((h * x * rational(price) for x, price in zip(d, case['da'])))
    totals = Counter()
    totals['day_ahead'] = total
    knots = list(map(rational, p['knots']))
    costs = list(map(rational, p['costs']))
    children = {k: [n['id'] for n in nodes if n['parent'] == k] for k in byid}
    for n in nodes:
        i = n['id']
        v = vals[i]
        pr = vals[n['parent']] if n['parent'] else prev0
        ck('tree-stage', n['t'] == (byid[n['parent']]['t'] + 1 if n['parent'] else 1))
        ck('positive-node-weight', prob(i) > 0)
        if children[i]:
            ck('tree-flow', prob(i) == sum((prob(k) for k in children[i])))
        else:
            ck('1l-prime', v['s'] >= rational(b['terminal_min']))
        y, u, x, s, hc, hd, r, cf = [v[k] for k in ('y', 'u', 'x', 's', 'hc', 'hd', 'r', 'cf')]
        ck('1l:y-binary', y in (0, 1))
        ck('1l:u-binary', u in (0, 1))
        for k, m in byid.items():
            at = k
            while at and at != i:
                at = byid[at]['parent']
            if not at:
                continue
            gap = m['t'] - n['t']
            if 0 <= gap <= p['min_up'] - 1:
                ck('1a', y - pr['y'] <= vals[k]['y'])
            if 0 <= gap <= p['min_down'] - 1:
                ck('1b', pr['y'] - y <= 1 - vals[k]['y'])
        ck('1c', y - pr['y'] <= u)
        ck('1d-1', u <= y)
        ck('1d-2', u <= 1 - pr['y'])
        ck('1e-min', rational(p['minimum']) * y <= x)
        ck('1e-max', x <= rational(p['maximum']) * y)
        ck('1f', x - pr['x'] <= eps + h * (rational(p['normal_ramp']) * pr['y'] + rational(p['switch_ramp']) * (1 - pr['y'])))
        ck('1g', pr['x'] - x <= eps + h * (rational(p['normal_ramp']) * y + rational(p['switch_ramp']) * (1 - y)))
        ck('1h', abs(s - pr['s'] - h * (rational(b['eta_charge']) * hc - hd / rational(b['eta_discharge']))) <= eps)
        ck('1i', abs(d[n['t'] - 1] + r - x - rational(n['wind']) + hc - hd) <= eps)
        legal = [(a, b1, c1, c2) for a, b1, c1, c2 in zip(knots, knots[1:], costs, costs[1:]) if a - eps <= x <= b1 + eps]
        ck('1j', bool(legal) and all((abs(cf - c1 - (c2 - c1) * (x - a) / (b1 - a)) <= eps for a, b1, c1, c2 in legal)))
        ck('1l:real-time', r >= 0)
        ck('1l:charging', 0 <= hc <= eps + rational(b['charge_max']))
        ck('1l:discharging', 0 <= hd <= eps + rational(b['discharge_max']))
        ck('1l:inventory', 0 <= s <= eps + rational(b['capacity']))
        ck('1m:power', x >= 0)
        ck('1m:fuel', cf >= 0)
        assert v['shutdown_count'] == pr['y'] - y + u
        components = {'real_time': h * rational(n['rt']) * r, 'startup': -rational(p['startup']) * u, 'shutdown': -rational(p['shutdown']) * (pr['y'] - y + u), 'fuel': -cf, 'charging': -h * rational(b['charge_cost']) * hc, 'discharging': -h * rational(b['discharge_cost']) * hd}
        for k, v in components.items():
            totals[k] += prob(i) * v
    return sum(totals.values())
