"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0456-real-contract-network-v2') != 'P0456-real-contract-network-v2':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        value = _candidate_score(model, decisions)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'empirical primal constraints', 'optimality_checked': False, 'value': score}
from fractions import Fraction as F
from collections import Counter
import re
number = re.compile('-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*|\\.[0-9]+)?')

def response(row, gamma):
    p, d, p2, d2, pd = [float(F(z)) for z in row['moments']]
    f = float(F(row['f']))
    sig = math.sqrt(d2 - d * d)
    beta = p2 / 4
    U = (p + (pd * d - sig * math.sqrt(p2 * d2 - pd * pd)) / d2) / 2
    require(f >= p / 4 - 1e-12 and U > f and (sig > 0) and (p2 > p * p), 'invalid response interval')

    def state(w):
        a = p / 2 - w
        h = math.sqrt(beta - a * a)
        q = d + sig * a / h
        profit = pd / 2 + d * a - sig * h
        L = sig * beta / h ** 3
        return ((1 - gamma) * q - (w - f) * L, q, profit)
    top, qtop, ptop = state(U)
    require(qtop > 0 and abs(ptop) < 1e-07, 'invalid participation endpoint')
    if gamma == 1:
        w = f
    elif top >= 0:
        w = U
    else:
        lo, hi = (f, U)
        for _ in range(55):
            mid = (lo + hi) / 2
            if state(mid)[0] > 0:
                lo = mid
            else:
                hi = mid
        w = (lo + hi) / 2
    derivative, q, profit = state(w)
    require(q > 0 and profit >= -1e-07 and (w == f and derivative <= 1e-08 or (w == U and derivative >= -1e-08) or abs(derivative) <= 1e-08), 'supplier optimality residual')
    return ((1 - gamma) * max(0.0, profit) if w != U else 0.0, q, f < w < U)

def ledger(a, r, x):
    terms = a['pooled_terms']
    w = F(r['volume'])
    y = x - F(r['cost_share'])
    return ((y,), {('portfolio', 0): w * (x - F(a['mean_share_cap'])), ('site_cap', r['site']): w * (y - F(terms['site_cap'])), ('supplier_floor', r['sku']): w * (F(terms['supplier_floor']) - y)})

def exact(x):
    if type(x) is int:
        require(abs(x) <= 10 ** 24, 'oversized integer')
        return F(x)
    if type(x) is F:
        return x
    require(type(x) is str and len(x) <= 64 and number.fullmatch(x), 'expected decimal, integer or rational')
    q = F(x)
    require(q.denominator <= 10 ** 18 and abs(q) <= 10 ** 24, 'number outside transport range')
    return q

def limits(a):
    return (F(a['max_gap']),)

def assess(a, r, x, i):
    x = exact(x)
    require(0 <= x <= 1, f'profit share {i}')
    profit, q, interior = response(r, float(x))
    y, z = ledger(a, r, x)
    return (y, z, profit, dict(interior_prices=int(interior), capacity=q, share_units=float(x * F(r['volume'])), units=float(F(r['volume']))))

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def evaluate(a, rows, E, X):
    from collections import defaultdict
    totals = defaultdict(F)
    counts = Counter()
    metrics, profits = ([], [])
    diag = Counter()
    for i, (r, x) in enumerate(zip(rows, X)):
        features, resource, value, info = assess(a, r, x, i)
        for key, amount in resource.items():
            totals[key] += amount
            counts[key] += 1
        metrics.append(features)
        profits.append(float(value))
        diag.update(info)
    gaps = limits(a)
    bound = [0] * len(gaps)
    for i, j in E:
        for k, g in enumerate(gaps):
            d = abs(metrics[i][k] - metrics[j][k])
            require(d <= g, f'link {k} {i} {j}')
            bound[k] += int(d == g)
    active = Counter()
    pools = Counter()
    for key, amount in totals.items():
        if counts[key] < 2:
            continue
        require(amount <= 0, 'pool ' + str(key))
        kind = key[0]
        active[kind] += int(amount == 0)
        pools[kind] += 1
    return (len(rows), len(E) + 1, math.fsum(profits), dict(summary=dict(diag), binding_links=bound, pool_rows=pools, binding_pools=active, distinct_contracts=len({str(x) for x in X}), objective_unit='cents'))

def _candidate_score(a, decisions):
    require(type(decisions) is list and len(decisions) == len(a['rows']), 'missing or extra decisions')
    return evaluate(a, a['rows'], a['edges'], decisions)[2]
