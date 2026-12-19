"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I014') != 'I014':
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

def verify(model, submission):
    from datetime import datetime
    Q = F
    window = model['window']
    assert submission['start'] == window['start'] and submission['end'] == window['end']
    assert submission['duration_seconds'] == window['seconds']
    assert len(submission['blocks']) == len(model['tariff_blocks'])
    assert F(submission['charge_factor']) == F(model['alpha'])
    assert F(submission['discharge_efficiency']) * F(model['beta']) == 1
    assert F(submission['initial_percent']) == F(window['initial_soc']) and F(submission['target_percent']) == F(window['terminal_soc'])
    L = Q(326) * 30 / 100
    U = Q(326) * 95 / 100
    first = Q(326) * Q(submission['initial_percent']) / 100
    target = Q(326) * Q(submission['target_percent']) / 100
    s = first
    eta_i = Q(submission['charge_factor'])
    eta_o = Q(submission['discharge_efficiency'])
    assert 0 < eta_i <= 1 and 0 < eta_o <= 1
    primal = Q(0)
    dates = 0
    last = datetime.fromisoformat(submission['start'])
    for r, (duration, price) in zip(submission['blocks'], model['tariff_blocks']):
        assert r['seconds'] == duration and F(r['rate']) == F(price)
        begin = datetime.fromisoformat(r['start'])
        end = datetime.fromisoformat(r['end'])
        n = int((end - begin).total_seconds())
        assert begin == last and r['seconds'] == n > 0
        rate = Q(r['rate'])
        buy = rate / eta_i
        sell = rate * eta_o
        assert rate >= 0 and buy >= sell
        consumed = Q(r['charge_ac_kwh'])
        generated = Q(r['generation_ac_kwh'])
        new = Q(r['end_energy'])
        assert 0 <= consumed and 0 <= generated and (consumed * generated == 0) and (s == Q(r['previous_energy']))
        assert consumed * 3600 / n <= 90 and generated * 3600 / n <= 90
        assert s + eta_i * consumed - generated / eta_o == new
        assert L <= s <= U and L <= new <= U
        x = eta_i * consumed / n
        y = generated / eta_o / n
        for start_e in (s, new - x + y):
            assert start_e + x <= U and start_e - y >= L
        primal += rate * (generated - consumed)
        last = end
        dates += n
        s = new
    assert s == target and last == datetime.fromisoformat(submission['end']) and (dates == submission['duration_seconds'])
    return primal
