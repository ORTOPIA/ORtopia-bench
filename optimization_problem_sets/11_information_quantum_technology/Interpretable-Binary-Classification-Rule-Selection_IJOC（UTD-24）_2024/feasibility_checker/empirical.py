"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I016') != 'I016':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        raw = instance.with_name('patterns.json').read_bytes()
        if hashlib.sha256(raw).hexdigest() != model['patterns_sha256']:
            return {'passed': None, 'reason': 'Different empirical pattern file'}
        model['_counts'] = json.loads(raw)
        value = verify(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def verify(x, s):
    clauses = s['clause_masks']
    assert len(clauses) == x['K']
    assert all((type(f) is int and 0 < f < 1 << len(x['genres']) and (1 <= f.bit_count() <= x['M']) for f in clauses))
    counts = {row[0]: row[1:] for row in x['_counts']}
    assignment = s['assignments']
    assert assignment[0] == ['mask', 't_bits', 'y'] and len(assignment) == len(counts) + 1
    hit = 0
    for code, used, value in assignment[1:]:
        mask = int(code)
        bits = sum((1 << j for j, f in enumerate(clauses) if mask & f == f))
        assert int(used) == bits and int(value) == int(bits != 0)
        negative, positive = counts.pop(mask)
        hit += positive if bits else negative
    assert not counts
    return hit
