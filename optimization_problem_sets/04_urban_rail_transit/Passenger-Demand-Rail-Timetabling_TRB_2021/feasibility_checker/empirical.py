"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0412-Waterloo-Bank-Peak') != 'P0412-Waterloo-Bank-Peak':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0412(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction

def vec(a):
    return [n(k) for k in a]

class Violated(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def ints(a):
    q = vec(a)
    req(all((j.is_integer() for j in q)), 'integer decision required')
    return list(map(int, q))

def c0412(x, d):
    deps = ints(d['departures'])
    lo, hi = x['headway']
    tau = n(x['tau'])
    req(x['K'][0] <= len(deps) <= x['K'][1] and deps[-1] <= x['T'] and all((lo <= b - a <= hi for a, b in zip([0] + deps, deps))), 'headways, horizon or service count')
    value = x['c'] * len(deps)
    for prob, flow in zip(x['probabilities'], x['p']):
        q = 0
        wait = tau * sum(flow) / 2
        for t, u in enumerate(flow, 1):
            q += u
            if t in deps:
                q = max(0, q - x['C'])
            wait += q * (tau if t < x['T'] else x['epsilon'])
        value += n(prob) * x['mu'] * wait
    return value
