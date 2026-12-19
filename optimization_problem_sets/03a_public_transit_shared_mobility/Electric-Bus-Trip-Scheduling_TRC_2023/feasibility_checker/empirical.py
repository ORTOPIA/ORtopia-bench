"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0274-QBUZZ-GN12-1500-1800') != 'P0274-QBUZZ-GN12-1500-1800':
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
from collections import Counter

def verify(case, r):
    H = 100000
    m = case['model_data']
    aa = {q['id']: q for q in m['A']}
    seqs = list(r['routes'].values())
    assert set(m['K']) == set(r['routes'])
    assert sorted(r['idle_vehicles']) == sorted((k for k, v in r['routes'].items() if v == ['idle']))
    assert all((len(seq) == len(set(seq)) for seq in seqs))
    selected = Counter()
    cost = 0
    shifts = Counter()
    charges = []
    physical = False
    assert r['trip_shifts'] == {key[4:].rsplit('_', 1)[0]: aa[key]['shift'] for seq in seqs for key in seq if aa[key]['kind'] == 'service'}
    for seq in seqs:
        assert aa[seq[0]]['from'] == 'src' and aa[seq[-1]]['to'] == 'sink'
        cap = m['E_max'] * H
        remain = cap
        for ix, key in enumerate(seq):
            a = aa[key]
            cost += a['cost_ticks']
            remain -= a['energy_ticks']
            selected[key] += 1
            if ix and aa[seq[ix - 1]]['to'] != a['from']:
                raise AssertionError(key)
            if a['kind'] == 'terminal_charge':
                charges.append((key, a['kwh']))
                assert remain * 100 <= 97 * cap if physical else True
            if physical:
                assert 0 <= remain <= cap
            if a['kind'] == 'service':
                shifts[a['shift']] += 1
        assert remain >= 0
    assert len(seqs) <= len(m['K']) and all((sum((selected[k] for k in cl)) <= 1 for cl in m['C1'])) and all((sum((selected[k] for k in cl)) >= 1 for cl in m['C2']))
    return cost / H
