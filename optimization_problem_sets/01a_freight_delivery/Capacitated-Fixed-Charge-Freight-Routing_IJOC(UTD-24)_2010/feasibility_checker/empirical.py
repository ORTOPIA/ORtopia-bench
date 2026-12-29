"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0007-REAL45-R3' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0007-REAL45-R3') != 'P0007-REAL45-R3':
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
        value = audit7(model, decisions)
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

def sequence(v, label, count=None):
    require(type(v) is list and (count is None or len(v) == count), label)
    return v

def require(test, label, *detail):
    if not test:
        raise ValueError(label + (' ' + repr(detail) if detail else ''))

def integer(v, lo, hi, label):
    require(type(v) is int and lo <= v <= hi, label, v)
    return v

def audit7(x, d):
    trucks = x['trucks']
    classes = x['classes']
    loads, lane_loads = (Counter(), Counter())
    pieces = toll = 0
    for idx, (cl, assignment) in enumerate(zip(classes, sequence(d['assignments'], 'Class count', len(classes)))):
        sequence(assignment, 'Per-piece dispatch', cl['count'])
        for trip in assignment:
            integer(trip, 0, len(trucks) - 1, 'Truck index')
            require(trip in cl['eligible'], 'Ineligible carrier', idx, trip)
            pieces += 1
            gram = cl['payload_grams']
            loads[trip] += gram
            lane_loads[cl['lane'], trip] += gram
            toll += cl['earliness_charge_per_piece'][cl['eligible'].index(trip)]
    require(pieces == x['source_pieces'], 'Missing pieces')
    for t, w in loads.items():
        require(w <= trucks[t]['payload_limit_grams'], 'Shared truck capacity', t, w)
    for (lane, t), w in lane_loads.items():
        require(w <= trucks[t]['payload_limit_grams'], 'Lane capacity', lane, t, w)
    fixed = sum((trucks[t]['fixed_cost'] for t in loads))
    return fixed + toll
