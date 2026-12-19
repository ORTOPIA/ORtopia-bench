"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'I011') != 'I011':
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

def verify(data, sol):
    Q = F

    def require(test, detail):
        if not test:
            raise ValueError(detail)

    def exact(value):
        require(isinstance(value, (str, int)) and (not isinstance(value, bool)), ('expected exact scalar', value))
        return Q(value)

    def vector(values, length, title, single_segment=False):
        require(isinstance(values, list) and len(values) == length, ('bad vector size', title))
        if single_segment:
            values = [row[0] if isinstance(row, list) and len(row) == 1 else row for row in values]
        return [exact(entry) for entry in values]

    def matrix(values, rows, cols, title, single_segment=False):
        require(isinstance(values, list) and len(values) == rows, ('bad matrix size', title))
        return [vector(row, cols, title, single_segment) for row in values]
    P = data['products']
    nests = data['nests']
    C = data['coeff']
    m, N = (len(P), len(nests))
    ids = [p['id'] for p in P]
    require(len(set(ids)) == m and all((type(i) is int for i in ids)), 'unique integer product IDs')
    removable = data['removable']
    require(len(removable) == len(set(removable)) == 6 and set(removable) <= set(ids), 'six eligible observed products')
    price = [exact(p['price']) for p in P]
    v = [exact(p['v']) for p in P]
    require(all((r >= 0 for r in price)) and all((u > 0 for u in v)), 'invalid prices or attractions')
    index = {key: i for i, key in enumerate(ids)}
    L = [exact(n['L']) for n in nests]
    U = [exact(n['U']) for n in nests]
    sigma = [exact(n['sigma']) for n in nests]
    v0 = [exact(n['v0']) for n in nests]
    require(all((0 < l <= u for l, u in zip(L, U))) and all((0 < s <= 1 for s in sigma)), 'invalid interpolation range or nest scale')
    require(all((w >= 0 for w in v0)), 'negative outside attraction')
    for n in nests:
        require(all((int(k) in index and str(int(k)) == k for k in n['weights'])), ('unexpected weight key', n['name']))
        require(all((0 <= exact(z) <= 1 for z in n['weights'].values())), ('invalid allocation', n['name']))
    av = [[v[i] * exact(n['weights'].get(str(ids[i]), 0)) for n in nests] for i in range(m)]
    c = exact(C['c'])
    d = vector(C['d'], N, 'd', True)
    amat = matrix(C['a'], m, N, 'a')
    bmat = matrix(C['b'], m, N, 'b', True)
    require(c > 0 and all((h >= 0 for h in d)), 'invalid normalization coefficients')
    lo_w, hi_w = (1 / (c + sum(d)), 1 / c)
    x = vector(sol['x'], m, 'x')
    y = vector(sol['y'], N, 'y', True)
    w = exact(sol['w'])
    xt = vector(sol['xt'], m, 'xt')
    yt = vector(sol['yt'], N, 'yt', True)
    zt = vector(sol['zt'], N, 'zt', True)
    st = matrix(sol['st'], m, N, 'st', True)
    require(all((z in (0, 1) for z in x + y)) and lo_w <= w <= hi_w, '(14) binary or w bounds')
    require(c * w + sum((d[n] * zt[n] for n in range(N))) == 1, '(6a) normalization')
    require(sol['removed'] in removable and x[index[sol['removed']]] == 0, 'reported removal disagrees with witness')
    require(sum(x) == m - 1 and all((x[i] >= 1 for i in range(m) if ids[i] not in removable)), '(11) original feasible assortment')
    require(sum(xt) == (m - 1) * w and all((xt[i] >= w for i in range(m) if ids[i] not in removable)), '(11) scaled feasible assortment')
    for n in range(N):
        require(v0[n] * w + sum((av[i][n] * xt[i] for i in range(m))) == L[n] * w + (U[n] - L[n]) * zt[n], ('(6b)', n))
        require(w - hi_w * (1 - y[n]) <= yt[n] <= w and 0 <= yt[n] <= hi_w * y[n], ('(13)', n))
        require(0 <= zt[n] <= w, ('(15) z', n))
    for i in range(m):
        require(w - hi_w * (1 - x[i]) <= xt[i] <= w and 0 <= xt[i] <= hi_w * x[i], ('(12)', i))
        for n in range(N):
            q = st[i][n]
            require(q <= xt[i] and q <= zt[n], ('(9)', i, n))
            require(q >= xt[i] + zt[n] - w, ('(10)', i, n))
            require(0 <= q <= w, ('(15) s', i, n))
    value = sum((amat[i][n] * xt[i] + bmat[i][n] * st[i][n] for i in range(m) for n in range(N)))
    return value
