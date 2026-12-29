"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0490-MARKVEND-9679-BUTTERFINGER-20W') != 'P0490-MARKVEND-9679-BUTTERFINGER-20W':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0490(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import defaultdict
from fractions import Fraction

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def pick(d, *keys):
    for k in keys:
        if k in d:
            return d[k]
    raise Unknown('missing ' + str(keys[0]))

def need(test, why):
    if not test:
        raise Unknown(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def c0490(x, d):
    req(x['lead_weeks']==3 and x['initial_inventory']==0 and x['initial_pipeline'] in ([],[0,0,0]),'opening stock or receipts')
    req(x['first_charged_week']==4 and x['last_charged_week']==x['order_weeks']+3,'charge horizon')
    if 'initial_state' in d:
        req(d['initial_state']==[0]*4,'incorrect opening state')
    if isinstance(d.get('table'),list):
        req(all(len(row)==6 for row in d['table']),'state columns')
        req(len({tuple(row[:5]) for row in d['table']})==len(d['table']),'duplicate state')

    if 'table' in d and isinstance(d['table'], list):
        T = {tuple(r[:5]): r[5] for r in d['table']}
        before = True
    elif 'table' in d:
        T = {(int(t), *map(int, k.split(','))): v for t, row in d['table'].items() for k, v in row.items()}
        before = False
    else:
        data = pick(d, 'order_table', 'reachable_state_policy')
        T = {(r['week'], r['stock'], *r['pipeline']): r['order'] for r in data}
        before = False
    states = {(x['initial_inventory'], 0, 0, 0): 1}
    value = 0
    D = x['demand_histogram']
    mass = sum((v for k, v in D))
    c = x['costs_cents']
    for t in range(1, x['last_charged_week'] + 1):
        nxt = defaultdict(float)
        for (i, j, k, l), w in states.items():
            on = i + j
            if t <= x['order_weeks']:
                state = (t, i, j, k, l) if before else (t, on, k, l)
                need(state in T, 'missing reachable order state ' + str(state))
                q = n(T[state])
                req(q >= 0, 'negative replenishment')
            else:
                q = 0
            for demand, num in D:
                rem = max(on - demand, 0)
                weight = w * num / mass
                if t >= x['first_charged_week']:
                    value += weight * (c['holding_per_unit_week'] * rem + c['lost_sale'] * max(0, demand - on))
                nxt[rem, k, l, q] += weight
        states = nxt
    return value
