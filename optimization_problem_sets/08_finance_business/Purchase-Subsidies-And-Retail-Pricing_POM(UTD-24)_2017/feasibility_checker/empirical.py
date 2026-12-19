"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0441-real-contract-network-v2') != 'P0441-real-contract-network-v2':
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
from functools import lru_cache
import re
number = re.compile('-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*|\\.[0-9]+)?')

@lru_cache(maxsize=32000)
def sales_curve(local, pooled, w):
    m = sum((n for _, n in pooled))
    h = sum((n for _, n in local))
    dmax = max((d for d, _ in pooled))
    cnt = [0] * (dmax + 1)
    for d, n in pooled:
        cnt[d] += n * w
    for d, n in local:
        cnt[d] += n * m
    den = (h + w) * m
    val = [0]
    tail = den
    for n in cnt[:-1]:
        tail -= n
        val.append(val[-1] + tail)
    return (den, val)

def response(row, prior, w, net, all_lines=False):
    curves = []
    for p in sorted(prior, key=int):
        den, vals = sales_curve(tuple(map(tuple, row['hist'][p])), tuple(map(tuple, prior[p])), w)
        curves.append((int(p), den, vals))
    dmax = max((len(z[2]) - 1 for z in curves))
    best = (F(0), -curves[0][0], 0)
    picked = (F(0), F(curves[0][0]), 0)
    lines = [picked]
    for q in range(1, dmax + 1):
        rn, rd, pn, pp, sn, sd = (0, 1, curves[0][0], 1, 0, 1)
        pl = None
        for price, den, vals in curves:
            y = vals[min(q, len(vals) - 1)]
            if pl is not None:
                A = price * yl * den - pl * y * dl
                B = yl * den - y * dl
                if B > 0 and 2 * pl * B < A < 2 * price * B:
                    diag = 2 * (price - pl) * den * dl
                    if A * A * rd > rn * 2 * B * diag:
                        rn, rd, pn, pp, sn, sd = (A * A, 2 * B * diag, A, 2 * B, A, diag)
            if y * price * rd > rn * den:
                rn, rd, pn, pp, sn, sd = (y * price, den, price, 1, y, den)
            pl, dl, yl = (price, den, y)
        if all_lines:
            lines.append((F(sn, sd), F(pn, pp), q))
        state = (F(rn, rd) - net * q, -F(pn, pp), -q)
        if state > best:
            best, picked = (state, (F(sn, sd), F(pn, pp), q))
    return lines if all_lines else picked

def ledger(a, r, x, q):
    c = F(r['c'])
    weight = c * r['median_refill']
    terms = a['pooled_terms']
    z = {('sponsor', 0): q * c * x - weight * F(a['budget_fraction'])}
    if r['priority'] == 'low':
        z['low_floor', r['sku']] = weight * (F(terms['low_floor']) - x)
    if r['priority'] == 'high':
        z['high_cap', r['sku']] = weight * (x - F(terms['high_cap']))
    return ((x,), z)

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
    require(0 <= x <= 1, f'subsidy rate {i}')
    prior = a['prior'][str(r['sku'])]
    sold, p, q = response(r, prior, a['prior_weight'], F(r['c']) * (1 - x))
    y, z = ledger(a, r, x, q)
    return (y, z, sold, dict(positive_orders=int(q > 0), interior_prices=int(str(p) not in prior), sponsor_spend=float(q * F(r['c']) * x), sponsor_cap=float(F(r['c']) * r['median_refill'] * F(a['budget_fraction']))))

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
    return (len(rows), len(E) + 1, math.fsum(profits), dict(summary=dict(diag), binding_links=bound, pool_rows=pools, binding_pools=active, distinct_contracts=len({str(x) for x in X}), objective_unit='units'))

def _candidate_score(a, decisions):
    require(type(decisions) is list and len(decisions) == len(a['rows']), 'missing or extra decisions')
    return evaluate(a, a['rows'], a['edges'], decisions)[2]
