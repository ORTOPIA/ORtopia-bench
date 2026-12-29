"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0534-TSLA-CBOE-20230825-SEP01-PUT') != 'P0534-TSLA-CBOE-20230825-SEP01-PUT':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = c0534(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except Unknown as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError, Violated) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction

class Violated(Exception):
    pass

class Unknown(Exception):
    pass

def req(test, why):
    if not test:
        raise Violated(why)

def need(test, why):
    if not test:
        raise Unknown(why)

def n(v):
    if isinstance(v, bool):
        raise ValueError('boolean in numeric field')
    q = float(Fraction(v)) if type(v) == str else float(v)
    if not math.isfinite(q):
        raise ValueError('nonfinite')
    return q

def c0534(x, d):
    H = x['sessions']
    rho = Fraction(x.get('stock_variance_shock_correlation','-1/2'))
    req(-1 < rho < 1, 'positive eight-way transitions')
    req(H==5 and len(x['law']['discount_ticks'])==len(x['law']['stock_jump_ticks'])==2**H,'full horizon')
    req(all(0<a<x['law']['grid'] for a in x['law']['stock_jump_ticks'][1:]),'bounded up/down')
    req(all(a>0 for a in x['law']['discount_ticks'][1:]),'positive discount')
    if 'stock_variance_shock_correlation' in x and 'exercise' in d:
        rows=d['exercise']
        req(len(rows)==H+1 and all(len(row)==8**i and all(type(v)==int and v in (0,1) for v in row)for i,row in enumerate(rows)),'binary history table')
        for i,row in enumerate(rows[:-1]):
            for h,a in enumerate(row):
                if a:
                    for j in range(i+1,H+1):
                        m=8**(j-i)
                        req(not any(rows[j][h*m:(h+1)*m]),'only one exercise per history')
    A = x['law']
    q = A['grid']
    B = A['discount_ticks']
    J = A['stock_jump_ticks']
    if 'exercise' in d:
        T = d['exercise']
    elif 'exercise_table' in d:
        T = [{} for _ in range(H + 1)]
        for row in d['exercise_table']:
            index = 0
            need(len(row['history']) == row['t'], 'stopping history')
            for s, r, v in row['history']:
                index = 8 * index + 4 * s + 2 * r + v
            need(index not in T[row['t']], 'duplicate history')
            T[row['t']][index] = row['exercise']
    elif 'policy' in d:
        T = [{} for _ in range(H + 1)]
        for t, row in d['policy'].items():
            for key, v in row.items():
                h = key.replace('|', '')
                need(len(h) == 3 * int(t), 'stopping key length')
                T[int(t)][int(h or '0', 2)] = v
    else:
        T = [{} for _ in range(H + 1)]
        for key, v in d.items():
            t, k = map(int, key.split(':'))
            T[t][k] = v
    states = [(0, n(x['spot']), n(x['strike']), 1, 1, 1.0)]
    obj = 0.0
    for t in range(H + 1):
        nxt = []
        for i, z, k, r, v, w in states:
            a = T[t][i]
            req(a in (0, 1), 'nonbinary stopping decision')
            if a:
                obj += w * (k - z)
                continue
            if t == H:
                continue
            for j in range(8):
                s = j // 4
                b = j // 2 % 2
                g = j % 2
                nxt.append((8 * i + j, z * (1 + (2 * s - 1) * J[v] / q), k * B[r] / q, 2 * r + b, 2 * v + g, w * (1 + (1 if s == g else -1) * float(rho)) / 8))
        states = nxt
    return obj
