"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0481-BOGOTA-ESCRITORIO-20220328') != 'P0481-BOGOTA-ESCRITORIO-20220328':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = check_P0481(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Invalid) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'Trip coverage, cyclic energy, charger use, aggregator response and distribution flow, reporting fleet size', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
import collections
Counter = collections.Counter

class Unknown(Exception):
    pass

class Invalid(Exception):
    pass

def take(d, *keys):
    return next((d[k] for k in keys if k in d))

def require(c, label):
    if not c:
        raise Invalid(label)

def number(x):
    if type(x) not in (int, float, str) or len(str(x)) > 100:
        raise Unknown('non-scalar')
    n = float(F(str(x)))
    known(math.isfinite(n), 'non-finite')
    return n

def near(x, y, eps=1e-06):
    return abs(x - y) <= eps

def known(c, label):
    if not c:
        raise Unknown(label)

def integer(x):
    y = number(x)
    require(near(y, round(y), 1e-07), 'integrality')
    return round(y)

def check_P0481(x, d):
    assert d['first_stage_fleet'] == len(d['chains'])
    T = x['slots']
    jobs = {j['id']: j for j in x['jobs']}
    H = x['depot_proxy_stop']
    legs = x['travel_Wh']
    times = x['travel_s']
    chains = d['chains']
    seen = []
    load = [0.0] * T
    for chain in chains:
        names = chain['trips']
        seen += names
        require(names and all((n in jobs for n in names)), 'empty chain or missing trip')
        js = [jobs[n] for n in names]
        start, finish = (js[0], js[-1])
        soc = x['max_soc_Wh'] - legs[H][start['origin']] - start['service_Wh']
        for prev, nxt in zip(js, js[1:]):
            require(prev['ready'] <= nxt['start'] and times[prev['destination']][nxt['origin']] <= prev['buffer'], 'chain compatibility')
            soc -= legs[prev['destination']][nxt['origin']] + nxt['service_Wh']
        soc -= legs[finish['destination']][H]
        require(soc >= x['min_soc_Wh'], 'minimum SOC')
        out = start['start'] - times[H][start['origin']]
        back = finish['end'] + times[finish['destination']][H]
        require(near(out, number(chain['depart_s'])) and near(back, number(chain['return_s'])), 'departure or return')
        occ = set()
        require(near(chain['energy_Wh'], x['max_soc_Wh'] - soc), 'energy draw')
        for key, val in chain['charging_Wh'].items():
            j = integer(key)
            q = number(val)
            p = 0.03 * q
            require(j not in occ and 0 <= j < T and (0 <= q <= 2500.00001) and near(p, 0.03 * q), 'charge slot or rate')
            require(any((back <= 120 * (j + day * T) and 120 * (j + 1 + day * T) <= 86400 + out for day in (-1, 0, 1, 2))), 'charging outside depot window')
            occ.add(j)
            load[j] += q
            soc += q
        require(near(soc, x['max_soc_Wh'], 0.0001), 'cycle SOC')
    require(Counter(seen) == Counter(jobs.keys()) and max(load) <= 405000.0001, 'job coverage or socket total')
    dr = d['response']
    assert number(dr['unserved_kWh']) == 0

    def series(*keys):
        a = take(dr, *keys)
        if not isinstance(a, list):
            a = [a] * T
        known(len(a) in (24, T), 'slot count')
        return [number(a[t if len(a) == T else t // 30]) for t in range(T)]
    prices = series('offer_COP_per_kWh_by_slot', 'offer_COP_per_kWh', 'offer_lambda_COP_per_kWh', 'hourly_offer_COP_per_kWh')
    C = series('load_curtailment_kW_hourly', 'curtail_kW', 'C_kW_by_slot', 'C_power_kW_by_slot', 'hourly_curtailed_kW', 'curtailment_kW')
    L = series('shifted_load_kW_hourly', 'shift_in_kW', 'S_kW_by_slot', 'S_power_kW_by_slot', 'hourly_shifted_in_kW', 'shifted_in_kW')
    bg = x['baseline_kW']
    known(all((near(p, x['energy_price_compensation_COP_per_kWh']) for p in prices)), 'positive follower rent not supported')
    require(near(sum(C), sum(L), 1e-05) and sum(C) <= sum(bg) * 3 + 1e-05 and all((-1e-07 <= v <= bg[t // 30] / 4 + 1e-07 for a in (C, L) for t, v in enumerate(a))), 'response feasibility')
    net = next((v for k, v in d.items() if 'network' in k or k == 'branch'))
    scale = x['sbase_kVA']
    r = x['r_ohm'] * scale / 1000 / x['kv'] ** 2
    y = x['x_ohm'] * scale / 1000 / x['kv'] ** 2
    cost = 0
    for t in range(T):
        require(len(net) == T, 'branch length')
        p0, q0, P, Q, I, V = map(number, net[t])
        h = t // 30
        p = (bg[h] + L[t] - C[t] + 0.03 * load[t]) / scale
        q = 0.6 * bg[h] / scale
        require(near(p0, p) and near(q0, q) and (I >= 0) and (0.81 <= V <= 1.21) and (max(map(abs, [P - r * I - p, Q - y * I - q, V - (1 - 2 * (r * P + y * Q) - (r * r + y * y) * I), I - P * P - Q * Q])) < 1e-06), 'branch balance')
        cost += (p * scale * x['price_COP_per_kWh'][h] + prices[t] * C[t]) / 30
    return len(chains)
