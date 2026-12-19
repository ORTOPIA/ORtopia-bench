"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0460-OHIO-CW-2013-PALLETS') != 'P0460-OHIO-CW-2013-PALLETS':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Oldest-first direct dispatch with residual transshipment over the registered arrival support', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(i, s):
    rule = s['rule'].lower()
    if not all((term in rule for term in ('oldest first', 'direct movement first', 'at o send remaining pallets by o-r up to capacity', 'at r hold any residue'))):
        raise NotImplementedError('Only oldest-first direct dispatch with residual transshipment is supported')
    capacity = i['movement_capacity_pallets_each_day']
    discount = F(i['discount'])
    reward = F(i['delivery_reward'])
    release = i['arrival_frequency_by_phase']
    steps = len(release)
    assert 0 < discount < 1 and i['movement_duration_operating_days'] == 1 and (i['demand_od'] == ['O', 'D'])
    assert i['demand_independent_across_dates_and_cycles'] and i['due_lag_operating_days'] >= 2
    assert i['S0']['day'] == 0 and i['S0']['all_other_inventory'] == 0

    def payoff(count, phase):
        direct = min(count, capacity['O-D'])
        transferred = min(count - direct, capacity['O-R'])
        remaining = count - direct - transferred
        if remaining or transferred > capacity['R-D']:
            raise NotImplementedError('Residual inventories need a longer policy replay')
        if transferred:
            following = release[str((phase + 1) % steps)]
            assert all((int(n) == 0 or p == 0 for n, p in following.items()))
        assert direct + transferred == count
        return reward * (direct + discount * transferred)
    weighted = []
    for phase in range(steps):
        arrivals = release[str(phase)]
        weighted.append(sum((payoff(int(n), phase) * mass for n, mass in arrivals.items())) / sum(arrivals.values()))
    assert weighted == list(map(F, s['probability_weighted_release_envelope_by_phase']))
    initial = payoff(i['S0']['O_to_D_due_Thursday'], 0)
    cycle = sum((discount ** t * weighted[t % steps] for t in range(1, steps + 1)))
    return initial + cycle / (1 - discount ** steps)
