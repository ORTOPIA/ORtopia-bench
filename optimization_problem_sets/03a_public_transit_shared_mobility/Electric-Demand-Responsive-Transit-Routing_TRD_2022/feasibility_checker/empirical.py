"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0152-REAL45-R3') != 'P0152-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0152(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def rng(a, b, c):
    less(a, b)
    less(b, c)

def less(a, b):
    assert math.isfinite(a - b) and a - b <= 1e-06

def eq(a, b):
    less(a, b)
    less(b, a)

def P0152(x, z):
    C, R, D0, L, U = map(float, x['lambda_'])
    out = 0.0
    served = []
    B = float(x['battery_kwh'])
    rate = float(x['theta_kwh_per_min'])
    assert len(z['vehicles']) == x['K']
    for k in z['vehicles']:
        prev = 0.0
        waiting = k['initial_wait_min']
        charge = 0.0
        bat = float(x['soc_up'])
        out += C
        assert 0 <= waiting <= x['M'] and len(k['trips']) <= x['pi_max']
        for trip in k['trips']:
            start = prev + waiting + charge
            eq(start, trip['departure'])
            eq(trip['departure_soc'], bat)
            rng(float(x['soc_lo']), bat, float(x['soc_up']))
            load = 0
            energy = 0.0
            clock = start
            seq = trip['route']
            assert seq[0] == seq[-1] == 0
            for j, (i, h) in enumerate(zip(seq, seq[1:])):
                assert i != h
                duration = x['travel_seconds'][i][h] / 60
                clock += duration
                eq(load, trip['load'][j])
                energy += duration / 60 * (float(x['alpha_kw_per_kg']) * (x['mass_empty_with_attendant_kg'] + load * x['passenger_kg']) + float(x['beta_kw']))
                if h:
                    eq(clock, trip['pickup'][j])
                    served.append(h)
                    load += x['s'][h - 1]
                    less(load, x['seats'])
                    if i:
                        less(z['mu'][str(i)] + 1, z['mu'][str(h)])
                    out += D0 * x['s'][h - 1] * abs(clock - x['b_seconds'][h - 1] / 60)
            less(clock - prev, x['T_max_min'])
            eq(clock, trip['depot_arrival'])
            eq(clock - start, trip['travel'])
            eq(energy, trip['energy_kWh'])
            prev = clock
            bat -= energy / B
            eq(bat, trip['arrival_soc'])
            rng(float(x['soc_lo']), bat, float(x['soc_up']))
            charging = trip['h']
            assert charging in (0, 1)
            waiting = trip['wait_after_min']
            charge = trip['charge_min']
            rng(0, waiting, x['M'] * charging)
            rng(0, charge, x['M'])
            rng(1 - charging, B * (float(x['soc_up']) - bat) / rate - charge, charging + x['M'] * (1 - charging))
            bat += rate * charge / B
            out += R + L * (clock - start) + U * charge
        eq(bat, k['terminal_soc'])
        rng(float(x['soc_lo']), bat, float(x['soc_up']))
    assert sorted(served) == list(range(1, len(x['s']) + 1))
    return out
