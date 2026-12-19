"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0199-REAL45-R3') != 'P0199-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0199(model, decisions)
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

def P0199(x, z):
    E = x['arcs']
    K = x['orders']
    B = z['beta']
    Y = z['Y']
    assert len(B) == len(Y) == len(E)
    P = x['prep'] * sum(B)
    S = [x['nominal']] + x['scenarios']
    mass = sum((a['days'] for a in S))
    assert len(S) == len(z['scenarios'])
    o = P
    for i, e in enumerate(E):
        integer(B[i], 1)
        integer(Y[i])
        o += Y[i] * (e['f'] + e['km'] * e['road'])
    for w, (s, a) in enumerate(zip(S, z['scenarios'])):
        G = a['gamma']
        assert len(G) == len(a['consolidation']) == len(a['total_use']) == len(E)
        assert all((len(a[l]) == len(K) for l in ['U', 'transfers', 'A', 'DL', 'X', 'Y_order', 'Z']))
        assert all((len(row) == len(E) for l in ['X', 'Y_order', 'Z'] for row in a[l]))
        r = x['recover'] * sum(G)
        box(P + r + (x['discount'] - x['recover']) * dot(B, G), 0, x['budget'])
        for i, e in enumerate(E):
            integer(G[i], int(w > 0))
            T = a['total_use'][i]
            C = a['consolidation'][i]
            integer(T, Y[i])
            integer(C)
            eq(C + T, sum((row[i] for row in a['Y_order'])))
            box(sum((row[i] for row in a['X'])), 0, min(T * e['v'], e['q'] * (1 - 0.001 * s['g'][i] + 0.2 * B[i] + 0.5 * G[i])))
            r += C * (e['cc'] + x['carbon'] * e['ec'])
        for j, k in enumerate(K):
            net = defaultdict(float)
            modes = defaultdict(float)
            t = x['implementation_minutes'] * sum(G)
            for i, e in enumerate(E):
                b = a['Z'][j][i]
                V = a['Y_order'][j][i]
                F = a['X'][j][i]
                integer(b, 1)
                integer(V)
                box(F, b, min(V * e['v'], k['quantity'] * b))
                u, v = e['arc']
                net[u] += F
                net[v] -= F
                modes[u, e['mode']] -= F
                modes[v, e['mode']] += F
                t += b * e['t'] * (1 + s['increase'][i] / 1000 * (0.3 if G[i] else 1))
                r += F * (e['c'] + e['km'] * (x['carbon'] * e['e'] + e['social']))
            U = a['U'][j]
            box(U, 0, k['quantity'])
            for i in x['nodes']:
                eq(net[i], (k['quantity'] - U) * (int(i == k['origin']) - int(i == k['destination'])))
                if i == k['destination']:
                    continue
                N = a['transfers'][j][i]
                integer(N)
                for h in set((e['mode'] for e in E)):
                    box(N, modes[i, h])
                t += N * x['transfer_minutes']
                r += N * (x['transfer_cost'] + x['carbon'] * x['transfer_emission'])
            A = a['A'][j]
            D = a['DL'][j]
            box(A, t)
            box(D, max(0, A - k['due_minutes']))
            r += x['lost'] * U + x['late_per_min'] * D
        o += r * s['days'] / mass
    return o * 0.001
