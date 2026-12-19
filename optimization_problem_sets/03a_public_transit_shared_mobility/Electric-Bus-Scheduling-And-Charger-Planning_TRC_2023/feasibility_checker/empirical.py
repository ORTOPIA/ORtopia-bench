"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0124-REAL45-R3') != 'P0124-REAL45-R3':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = P0124(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}

def rng(a, b, c):
    less(a, b)
    less(b, c)

def less(a, b):
    assert math.isfinite(a - b) and a - b <= 1e-06

def eq(a, b):
    less(a, b)
    less(b, a)

def P0124(x, z):
    d = x['model_data']
    Y = z['variables']
    T = d['T']
    K = d['K']
    C = d['C']
    N = d['N']
    M = d['M']
    val = 0
    seen = set()

    def key(name, *args):
        name = name + '[' + ','.join(map(str, args)) + ']'
        seen.add(name)
        return Y.get(name, 0.0)
    for name, r in Y.items():
        less(0, r)
        if name.split('[')[0] in {'X', 'Y', 'W', 'V', 'Z'}:
            assert r in [0, 1]
    for c in C:
        Z = key('Z', c)
        A = key('A', c)
        eq(A, round(A))
        less(A, d['charger_capacity'][c] * Z)
        val += Z * d['r1'][c] + A * d['r2'][c]
        less(sum((key('Y', i, c) for i in T)), min(M, len(T)) * Z)
        for n in N:
            less(sum((key('V', i, n, c) for i in T)), A)
        for k in K:
            starts = sum((key('X', d['start'][c], i, k) for i in T))
            eq(starts, sum((key('X', i, d['finish'][c], k) for i in T)))
            val += starts * d['l'][k]
    assert all((h == 0 for row in d['h'].values() for h in row.values()))
    for i in T:
        I = {k: sum((key('X', j, i, k) for j in d['Tprime_i'][i])) for k in K}
        eq(sum(I.values()), 1)
        B = key('B', i)
        less(B, sum((d['a_upp'] * d['D'][k] * h for k, h in I.items())))
        G = {}
        H = {}
        y = {}
        total = 0.0
        for c in C:
            g = 0.0
            tau = key('tau', i, c)
            less(tau, 1440)
            a = y[c] = key('Y', i, c)
            e = d['b'][i] + d['d'][i] + d['t_end'][i][c] + d['lambda']
            H[c] = tau + e * a
            val += d['Omega'] * a
            start = 0.0
            wmin = wmax = 0.0
            for n in N:
                v = key('G', i, n, c)
                w = key('W', i, n, c)
                start += w
                g += v
                val += v * d['p'][str(n)][c]
                less(key('V', i, n, c), start)
                if d['q_next'][str(n)] < e:
                    eq(w, 0)
                wmin += w * d['q'][str(n)]
                wmax += w * d['q_next'][str(n)]
                if w:
                    for k in K:
                        for r in N:
                            if r >= n:
                                less(H[c] + v / d['sigma'][k], d['q'][str(r)] + M * (key('V', i, r, c) - w + 2 - I[k]))
            eq(start, a)
            rng(wmin, H[c], wmax)
            less(g, d['D_max'] * a)
            G[c] = g
            total += g
        for n in N:
            less(sum((key('G', i, n, c) for c in C)), d['D_max'] * sum((key('W', i, n, c) for c in C)))
        less(sum(y.values()), 1)
        for k in K:
            C0 = d['D'][k]
            service = d['e_d'][i][k]
            out = sum((key('X', i, j, k) for j in d['Tf_i'][i]))
            eq(I[k], out)
            left = B - service - sum((d['e_end'][i][c][k] * y[c] for c in C))
            less(out * d['a_low'] * C0, left)
            rets = sum((key('X', i, d['finish'][c], k) for c in C))
            less(M * (rets - 1), left - d['a_upp'] * C0 + total)
            for c in C:
                less(B, C0 - d['e_start'][i][c][k] + M * (1 - key('X', d['start'][c], i, k)))
                less(key('X', i, d['finish'][c], k), y[c])
                less(B - service - d['e_end'][i][c][k] + G[c], C0 + M * (2 - I[k] - y[c]))
                less(H[c] + G[c] / d['sigma'][k], 1440 + M * (1 - I[k]))
            for j in d['T_i'][i]:
                r = key('X', i, j, k)
                u = key('T', i, j, k)
                less(u, M * r)
                less(d['b'][i] - d['b'][j] + d['d'][i] + u + total / d['sigma'][k] + d['lambda'] * sum(y.values()), M * (1 - r))
                need = sum((key('tau', i, c) + (d['t_end'][i][c] + d['t_start'][j][c]) * y[c] for c in C))
                less(M * (r - 1), u - need + d['u'][i][j] * (sum(y.values()) - 1))
                less(M * (r - 1), left - key('B', j) - sum((d['e_start'][j][c][k] * y[c] for c in C)) - d['e_u'][i][j][k] * (1 - sum(y.values())) + total)
    assert not set(Y) - seen
    return val
