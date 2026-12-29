"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0183-Renault-Cyclic-Inbound') != 'P0183-Renault-Cyclic-Inbound':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = g0183(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
import collections
from fractions import Fraction as F

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise KeyError(keys)

def num(v):
    if isinstance(v, bool):
        return int(v)
    if not isinstance(v, (int, float, str, F)):
        raise TypeError()
    y = float(F(v) if isinstance(v, str) else v)
    if not math.isfinite(y):
        raise Invalid('non-finite decision')
    return y

def integer(v):
    t = num(v)
    ck(abs(round(t) - t) < 1e-06, 'nonintegral control')
    return round(t)

def ck(cond, msg):
    if not cond:
        raise Invalid(msg)

def between(v, l, h, msg='range', eps=1e-06):
    ck(num(l) - eps <= num(v) <= num(h) + eps, msg)

class Invalid(Exception):
    pass

def _replay_math1(x, z):
    V = F(x['vehicle_volume'])
    W = x['vehicle_mass']
    quarter = F(1, 4)
    assert x['periods']==4 and x['events']==[1,2,4] and x['gate']>=1 and x['express']>=1
    assert len(x['ltl_borders'])==len(x['ces_borders'])==5
    assert x['ltl_borders'][0]==0 and x['ces_borders'][:2]==[0,0]
    assert x['ltl_borders']==sorted(set(x['ltl_borders'])) and x['ces_borders'][1:]==sorted(set(x['ces_borders'][1:]))
    assert F(x.get('frequency_fee',2))>=0
    assert len(x['ces_fees'])==4 and x['ces_fees'][0]==0 and min(x['ces_fees'][1:])>=0
    assert min(F(x[c]) for c in ('ftl_price','arrival_fee','min_volume','ltl_min','safety'))>0
    assert set(x['storage'])=={h for a in x['vendors'] for h in a['dock_volumes']}
    entries = [0] * 4
    courier = [0] * 4
    cube = [0] * 4
    mass = [0] * 4
    stock = [collections.Counter() for _ in range(4)]
    total = unlimited = F(0)
    dp = {0: F(0)}
    count = collections.Counter()
    nv = 124 * 144 + 4
    nr = 124 * 219 + 52
    rv = nv - 124 * (4 + 16)
    rr = nr - 124 * (4 + 32)
    assert len(x['vendors']) == len(z['choices']) == 124
    for v, a in zip(x['vendors'], z['choices']):
        assert v['code'] == a['code']
        d, m, e, r = [F(v[k]) for k in ('volume', 'mass', 'empty_volume', 'empty_mass')]
        assert 0 < m < 200000 and 0 < r < 200000 and (0 < e <= d)
        U = min(V / d, W / m)
        B = min(V / e, W / r)
        mn = F(x['min_volume']) / d
        assert len(v['ltl_rates'])==4 and min(map(F,v['ltl_rates']))>0
        for weight in (m, r):
            zero = sum((weight < k for k in x['ltl_borders'][1:-1]))
            rv -= 8 * zero
            rr -= 8 * zero
        if m > 4*x['ces_borders'][-1] or d < F(x['min_volume']):
            rv -= 1 + 4 * 6
            rr -= 4 * (3 + 1 + 3) + 1 + 4

        def base(n, t):
            return n * F(x['arrival_fee']) + t * F(x.get('frequency_fee',2)) + F(v['inventory'] * (4 - t), 2 * t)

        def freight(h):
            return min((h * F(rate) for lo, hi, rate in zip(x['ltl_borders'], x['ltl_borders'][1:], v['ltl_rates']) if lo <= h <= hi))
        q = list(map(F, a['q']))
        mde = a['mode']
        t = a['freq']
        s0 = F(a['s0'])
        pos = [i for i, u in enumerate(q) if u]
        n = len(pos)
        count[mde + str(n)] += 1
        assert mde in ('D', 'L', 'C') and len(q) == 4 and (abs(sum(q) - 1) <= 1e-09) and (min(q) >= 0) and (s0 >= 0)
        assert t in x['events'] and t <= sum((u >= quarter for u in q))
        assert n == 1 or sorted(((i + 2) % 4 for i in pos)) == pos, 'cycle'
        if mde == 'L' and n != 1:
            assert sum(q[:2]) <= sum(q[2:])
        c = base(n, t)
        for k, u in enumerate(q):
            y = s0 + sum(q[:k + 1]) - (k + 1) * quarter
            assert y >= -1e-09
            for h, f in v['dock_volumes'].items():
                stock[k][h] += F(f) * (y + F(x['safety']))
            if not u:
                continue
            if mde == 'L':
                assert u >= quarter and m * u >= F(x['ltl_min']), 'LTL minimum'
                cube[k] += u * d
                mass[k] += u * m
                c += freight(u * m) + freight(u * r)
            elif mde == 'D':
                assert u >= mn
                entries[k] += math.ceil(u / U)
                c += F(x['ftl_price']) * (math.ceil(u / U) + math.ceil(u / B))
            else:
                assert u >= mn and u * m <= x['ces_borders'][-1] + 1e-07
                courier[k] += 1
                c += min((p for top, p in zip(x['ces_borders'][2:], x['ces_fees'][1:]) if u * m <= top + 1e-07))
        total += c
    gates = [entries[i] + max(math.ceil(cube[i] / V), math.ceil(mass[i] / W)) for i in range(4)]
    peak = max((v / F(x['storage'][k]) for st in stock for k, v in st.items()))
    assert max(gates) <= x['gate'] and max(courier) <= x['express'] and (peak <= 1)
    return locals()

def g0183(x, d):
    if 'choices' in d:
        return _replay_math1(x=x, z=d)['total']
    a = d.get('vendors', d.get('suppliers', d))
    if isinstance(a, list):
        a = {k['code']: k for k in a}
    z = {'choices': []}
    toF = lambda v: F(str(v)).limit_denominator(10 ** 7)
    for v in x['vendors']:
        b = a[v['code']]

        def day_values(*keys):
            if 'days' in b:
                return [pick(day, *keys) for day in b['days']]
            return pick(b, *keys)
        if b['mode'] == 'FTL':
            L = day_values('loaded_trucks', 'ftl_loaded_trucks', 'loaded_ftl_trucks')
            H = day_values('empty_trucks', 'empty_return_trucks', 'ftl_empty_return_trucks', 'empty_ftl_trucks')
            for i, u in enumerate(b['q']):
                for prefix, counts in [('empty_', H), ('', L)]:
                    need = max(num(v[prefix + 'volume']) / num(x['vehicle_volume']), num(v[prefix + 'mass']) / num(x['vehicle_mass'])) * num(u)
                    ck(integer(counts[i]) >= need - 1e-07, 'truck capacity')
                    assert integer(counts[i]) == math.ceil(need - 1e-07)
        if b['mode'] == 'LTL':
            for keys, field in [('ltl_out_class ltl_class ltl_outbound_class ltl_outbound_weight_class', 'mass'), ('ltl_empty_class empty_class empty_return_class ltl_empty_weight_class', 'empty_mass')]:
                ticks = day_values(*keys.split())
                for i, u in enumerate(b['q']):
                    if u:
                        l = integer(ticks[i])
                        lo, hi = x['ltl_borders'][l:l + 2]
                        between(num(v[field]) * u, lo, hi, 'ticket class')
        if b['mode'] == 'CES':
            for i, l in enumerate(day_values('ces_class', 'ces_weight_class')):
                j = integer(l)
                lo, hi = x['ces_borders'][j:j + 2]
                between(num(v['mass']) * b['q'][i], lo, hi, 'courier class')
        z['choices'].append(dict(code=v['code'], mode={'FTL': 'D', 'LTL': 'L', 'CES': 'C'}[b['mode']], freq=integer(b['freq']), q=list(map(toF, b.get('q_exact', b['q']))), s0=toF(b.get('s0_exact', b['s0']))))
    try:
        return _replay_math1(x=x, z=z)['total']
    except AssertionError as e:
        raise Invalid('shipment rule L' + 'violation' + ' ' + str(e))
