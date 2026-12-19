"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0163-MAHER-MONROE-20190719-BYD-IMPORT') != 'P0163-MAHER-MONROE-20190719-BYD-IMPORT':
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

def verify(d, s):
    v, = d['vehicles']
    job, = d['transport_demands']
    nodes = {k['id']: k for k in d['nodes']}
    ed = {(k['from'], k['to']): k for k in d['edges']}
    depot, port = (v['designated_depot'], v['designated_port'])
    h = d['time_horizon']

    def frac(x):
        return F(str(x))

    def watt(x):
        return int(frac(x) * 1000)
    rate = watt(d['charging_parameters']['charging_rate_per_time_unit'])
    capacity = watt(v['battery_capacity'])
    initial = watt(v['initial_energy'])
    wage = F(2393, 6000)
    price = F(1264, 10000)
    charge_cost = price * rate / 1000
    assert abs(wage - float(d['cost_parameters']['driver_cost_per_time_unit'])) < 1e-12
    assert frac(d['cost_parameters']['charging_cost_per_energy_unit']) == price
    assert all((z == 1 for z in d['time_of_use_factors'].values())) and v['available_from'] == 0 and (job['quantity'] == 1)
    plans = s['plans'][v['id']]
    events = plans['events']
    pos = depot
    e = initial
    t = events[0]['start']
    start = t
    charged = 0
    assert start >= 0 and len(plans['trips']) == 2
    for k, tr in enumerate(plans['trips']):
        assert tr['path'][0] == (depot, port)[k] and tr['path'][-1] == (port, depot)[k] and (len(set(tr['path'])) == len(tr['path']))
        assert tr['job'] == (None, job['id'] + '_1')[k]
    for ev in events:
        assert ev['start'] == t and ev['end'] > t
        duration = ev['end'] - ev['start']
        typ = ev['kind']
        if typ == 'travel':
            edge = ed[pos, ev['to']]
            assert ev['from'] == pos and edge['travel_time'] == duration and (ev['loaded'] == bool(ev['trip']))
            assert watt(ev['energy_before']) == e
            e -= watt(edge['energy_consumption_loaded' if ev['loaded'] else 'energy_consumption_empty'])
            pos = ev['to']
        elif typ == 'charge':
            assert ev['node'] == pos == port and ev['trip'] == 0 and (nodes[pos]['num_chargers'] > 0)
            assert watt(ev['energy_before']) == e
            e += duration * rate
            charged += duration
        else:
            assert typ == 'wait' and ev['node'] == pos
        if typ != 'wait':
            assert watt(ev['energy_after']) == e
        assert 0 <= e <= capacity
        t = ev['end']
    assert pos == depot and t <= h
    value = (t - start - 1) * wage + charged * charge_cost + max(0, t - 1 - job['expected_delivery_time']) * wage
    return value
