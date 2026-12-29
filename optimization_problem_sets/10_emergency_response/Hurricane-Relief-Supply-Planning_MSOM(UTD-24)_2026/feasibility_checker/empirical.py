"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    import hashlib
    if not __debug__:return dict(passed=False,reason='Run without -O')
    if not isinstance(packet,dict) or packet.get('problem_id')!=pid or packet.get('instance_sha256')!=hashlib.sha256(instance.read_bytes()).hexdigest() or packet.get('instance_id')!='P0009-REAL45-R3' or packet.get('template'):
        return dict(passed=False,category='input_mismatch',reason='Use the local input, id and SHA256')

    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0009-REAL45-R3') != 'P0009-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0009(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from collections import defaultdict

def ck(v):
    assert math.isfinite(v) and v <= 2e-06, 'constraint violation'

def integer(v, b=None):
    box(v, 0, b)
    eq(v, round(v))

def eq(a, b):
    ck(abs(a - b))

def dot(a, b):
    assert len(a) == len(b)
    return sum((i * j for i, j in zip(a, b)))

def box(v, a=0, b=None):
    ck(a - v)
    if b != None:
        ck(v - b)

def P0009(x, z):
    k = x['K']
    N = x['nodes']
    A = {}
    C = {}
    cost = 0.0
    raw = z['model']['decisions']
    var = defaultdict(float)
    for key, v in raw:
        box(v)
        assert tuple(key) not in var
        var[tuple(key)] = v
    for j, t in enumerate(N):
        p = t['parent']
        a = [var['start', j, l] for l in range(3)]
        for l, v in enumerate(a):
            integer(v, 1)
        A[j] = [v + (A[p][i] if j else 0) for i, v in enumerate(a)]
        box(sum(A[j]), 0, 1)
        C[j] = [C[p][b] + sum((k[u][b] * A[p][u] for u in range(3))) if j else x['C'][b] for b in range(4)]
        o = dot(A[j], x['cost'])
        for b in range(4):
            v = var['v', j, b]
            l = var['inventory', j, b]
            box(v, 0, C[j][b])
            eq((var['inventory', p, b] if j else x['I'][b]) + v, l + sum((var['y', j, i, b] for i in range(20))))
            o += l * x['holding'][b] + v * t['q'][b]
        for i, h in enumerate(t['d']):
            y = [var['y', j, i, b] for b in range(4)]
            w = var['w', j, i]
            box(sum(y) + w, h)
            o += dot(y, t['f'][i]) + w * x['penalty'][i]
        cost += o * t['mass']
    return cost / 1000000
