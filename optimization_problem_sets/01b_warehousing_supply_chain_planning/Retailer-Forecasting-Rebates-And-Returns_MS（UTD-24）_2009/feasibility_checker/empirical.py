"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0471-real-contract-network-v2') != 'P0471-real-contract-network-v2':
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

def ledger(a, r, q, rate, paid):
    terms = a['pooled_terms']
    v = F(r['volume'])
    ref = F(r['reference_rebate'])
    return ((q / v, rate / ref), {('volume_floor', r['site']): v * F(terms['inventory_floor']) - q, ('volume_cap', r['site']): q - v * F(terms['inventory_cap']), ('rate_floor', r['sku']): v * (ref * F(terms['min_rebate']) - rate), ('rate_cap', r['sku']): v * (rate - ref * F(terms['max_rebate'])), ('payout', 0): paid - v * ref * F(terms['payout_factor'])})

def contract(row, x, k, i, detail=False):
    require(type(x) is list and len(x) in (4, 7), f'contract fields {i}')
    h, l = (row['H'], row['L'])
    mH, mL = (sum((n for d, n in h)), sum((n for d, n in l)))
    lam = F(mH, mH + mL)
    scale = max((z[0] for z in h + l))
    p, c = (row['p'], F(row['c']))

    def plan(z):
        q, r, t = map(exact, z)
        require(0 <= q <= scale and min(r, t) >= 0 and (q != 0 or r == t == 0), f'contract domain {i}')
        H = sum((n * min(F(d), q) for d, n in h)) / mH
        L = sum((n * min(F(d), q) for d, n in l)) / mL
        N = lam * H + (1 - lam) * L
        utility = [(p + r) * s - t for s in (H, L, N)]
        profit = [t - c * q - r * s for s in (H, L, N)]
        return (utility, profit, q, r, [r * z for z in (H, L, N)])
    if x[0] == 'N' and len(x) == 4:
        u, s, q, r, T = plan(x[1:])
        require(u[2] >= 0, f'N IR {i}')
        require(u[2] >= lam * max(u[0], 0) + (1 - lam) * max(u[1], 0) - k, f'N IC {i}')
        return (s[2], q, r, T[2]) if detail else (s[2], q / scale, r / p)
    require(x[0] == 'F' and len(x) == 7, f'mode {i}')
    a, A, qa, ra, ta = plan(x[1:4])
    b, B, qb, rb, tb = plan(x[4:])
    require(qa > qb, f'forecast quantity order {i}')
    prior = lam * a[0] + (1 - lam) * b[1] - k
    slacks = (a[0] - b[0], b[1] - a[1], a[0], b[1], prior - a[2], prior - b[2], prior)
    for label, t in zip(('IC1', 'IC2', 'IR1', 'IR2', 'IC3', 'IC4', 'IR3'), slacks):
        require(t >= 0, f'forecast {label} {i}')
    if detail:
        return tuple((lam * v + (1 - lam) * u for v, u in zip((A[0], qa, ra, ta[0]), (B[1], qb, rb, tb[1]))))
    return (lam * A[0] + (1 - lam) * B[1], lam * qa + (1 - lam) * qb, lam * ra + (1 - lam) * rb)

def limits(a):
    return (F(a['quantity_gap']), F(a['rebate_gap']))

def assess(a, r, x, i):
    value, q, rate, paid = contract(r, x, a['forecast_cost'], i, True)
    y, z = ledger(a, r, q, rate, paid)
    return (y, z, value, {x[0]: 1, 'payout': float(paid), 'inventory': float(q), 'demand': float(F(r['volume']))})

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
    return (3 * len(rows), 2 * len(E), math.fsum(profits), dict(summary=dict(diag), binding_links=bound, pool_rows=pools, binding_pools=active, distinct_contracts=len({str(x) for x in X}), objective_unit='cents'))

def _candidate_score(a, decisions):
    require(type(decisions) is list and len(decisions) == len(a['rows']), 'missing or extra decisions')
    return evaluate(a, a['rows'], a['edges'], decisions)[2]
