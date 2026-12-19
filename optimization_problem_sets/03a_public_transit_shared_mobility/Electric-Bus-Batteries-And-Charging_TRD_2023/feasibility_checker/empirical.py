"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0052-REAL45-R3') != 'P0052-REAL45-R3':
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
        value = audit52(model, decisions)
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
from fractions import Fraction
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

def audit52(x, d):
    p, routes, terms, roster = (x['parameters'], x['route'], x['terminal_order'], x['roster'])
    bats, plugs = (p['batteries'], p['chargers'])
    line, duties = (x['block_line'], x['duties'])
    require(set(d['battery']) == set(routes) and set(d['design']) == set(terms), 'Line or terminal keys')
    require(set(d['schedules']) == set(roster) and set(d['peak_off_on_kw']) == set(terms), 'Roster or peaks')
    delta = Fraction(p['delta']) * 3600
    require(delta == 15, 'Cell length')
    rate = D(p['discount'])

    def installment(principal, years):
        compound = (1 + rate) ** years
        return principal * rate * compound / (compound - 1)

    def ann(asset):
        return installment(asset['unit_cost_usd'], asset['lifetime_years']) + asset.get('annual_maintenance_usd', 0)
    battery, infra, bill, demand = [D(0)] * 4
    powers, count, capacities = ({}, {}, {})
    for r in routes:
        option = integer(d['battery'][r], 0, len(bats) - 1, 'Battery option')
        battery += ann(bats[option]) * sum((line[b] == r for b in roster))
        capacities[r] = bats[option]['capacity_kwh']
    for t in terms:
        plan = d['design'][t]
        serves = {line[b] for b in roster for h in duties[b] if h['dest'] == t}
        limit = sum((line[b] in serves for b in roster))
        if plan['charger'] is None:
            count[t] = integer(plan['count'], 0, 0, 'No selected type')
            powers[t] = 0
        else:
            opt = plugs[integer(plan['charger'], 0, len(plugs) - 1, 'Charger ID')]
            powers[t] = opt['power_kw']
            count[t] = integer(plan['count'], 0, limit, 'Terminal charger count')
            infra += installment(p['station_cost'], p['station_life']) + p['station_maintenance']
            infra += count[t] * ann(opt)
    legs = available = events = 0
    occ, kw, consumed = (Counter(), Counter(), Counter())
    margin = D('Infinity')
    errors = []
    for b in roster:
        cap = capacities[line[b]]
        low, high = (D(p['socmin']) * cap, D(p['socmax']) * cap)
        previous = high
        for h, row in zip(duties[b], sequence(d['schedules'][b], 'Schedule length', len(duties[b]))):
            t = h['dest']
            legs += 1
            allowed = {str(i): sec for i, sec in h['cells']}
            available += len(allowed)
            require(set(row['p_kw']) <= set(allowed), 'Unavailable charging cell', b, legs)
            arrival = previous - D(h['worst_Wh']) / 1000
            energy = D(0)
            for cell, power in row['p_kw'].items():
                i, sec = (int(cell), allowed[cell])
                number(power, 0, powers[t] + EPS, 'Individual power')
                require(0 < sec <= 15, 'Overlap duration')
                if power > 0:
                    occ[t, i] += 1
                    kw[t, i] += power
                    consumed[t, i] += D(power) * sec
                    energy += D(power) * sec / 3600
            events += int(energy > 0)
            previous = arrival + energy
            margin = min(margin, arrival - low, high - previous)
            require(margin >= -EPS, 'Battery limits', b, margin)
            for key, val in (('arrival', arrival), ('departure', previous)):
                close(row[key], val, 'Energy balance', b, legs, key)
                errors.append(abs(row[key] - val))
    peaks = {t: [0, 0] for t in terms}
    for (t, i), qty in consumed.items():
        require(occ[t, i] <= count[t] and kw[t, i] <= powers[t] * count[t] + EPS, 'Terminal resources', t, i)
        on = int((i - 1) * 15 // 3600 % 24 in p['peak_hours'])
        peaks[t][on] = max(peaks[t][on], qty / 15)
        bill += qty / 3600 * D(p['peak_price' if on else 'offpeak_price']) * 365
    for t in terms:
        for reported, needed, name in zip(sequence(d['peak_off_on_kw'][t], 'Demand peaks', 2), peaks[t], ('offpeak_demand', 'peak_demand')):
            number(reported, 0, D('Infinity'), 'Demand peak')
            require(reported + EPS >= needed, 'Understated terminal peak', t, name)
            demand += 12 * p[name] * reported
    return battery + infra + bill + demand
