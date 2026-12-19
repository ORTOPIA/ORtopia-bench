"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'uci_probing_20261208') != 'uci_probing_20261208':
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
    return {'passed': True, 'category': 'verified', 'scope': 'Two-stage threshold rule capacity and expected return', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F

def verify(ins, s):
    cls = ins['classes']
    rule = s['optimal_online_rule']
    N = ins['training_retained_lines']
    if rule['first'] != 'inspect, accept iff gross reward >= continuation_pence' or rule['last'] != 'accept if capacity remains':
        raise NotImplementedError('Supply an inspection threshold followed by acceptance if a slot remains')
    assert ins['T'] == 2 and ins['fulfillment_slots'] == ins['inspection_slots'] == 1
    threshold = F(rule['continuation_pence'])
    last = F(sum((v * k for c in cls for v, k in c['outcomes'])), N)
    assert threshold == last
    expected = F(0)
    for c in cls:
        for reward, frequency in c['outcomes']:
            accept = reward >= threshold
            slots = ins['fulfillment_slots'] - accept
            assert slots in (0, 1)
            expected += F(frequency, N) * (reward if accept else last)
    return expected
