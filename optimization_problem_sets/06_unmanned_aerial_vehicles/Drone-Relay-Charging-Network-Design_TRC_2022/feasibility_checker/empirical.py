"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0164-Malawi-results-relay-network') != 'P0164-Malawi-results-relay-network':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = grade164(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violation) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

class Violation(Exception):
    pass

def req(c, reason):
    if not c:
        raise Violation(reason)

def by(a, *ks):
    for k in ks:
        if k in a:
            return a[k]
    raise KeyError(ks)

def grade164(x, d):
    paths = [by(p, 'nodes', 'path') if isinstance(p, dict) else p for p in d['routes']]
    edges = {(i, j): c for i, j, c in x['arcs']}
    opened = set(d['open'])
    ends = set()
    length = 0
    for a in paths:
        assert all((isinstance(i, int) for i in a))
        req(len(a) >= 2 and len(set(a)) == len(a) and (a[0] in x['S']) and all((i in opened for i in a[1:])), 'path sites')
        req(all(((i, j) in edges for i, j in zip(a, a[1:]))), 'arcs')
        length += sum((edges[i, j] for i, j in zip(a, a[1:])))
        ends.add(a[-1])
    req(len(ends) == len(paths) and opened <= set(x['I']) and all((ends.intersection(g) for g in x['covers'])), 'coverage')
    assert opened == set((i for a in paths for i in a[1:]))
    return x['site_cost_m'] * len(opened) + length
