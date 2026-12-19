"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'P0440-real-contract-network-v2') != 'P0440-real-contract-network-v2':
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

def bisect_zero(f, left, right):
    for _ in range(55):
        mid = (left + right) / 2
        if f(mid) > 0:
            left = mid
        else:
            right = mid
    return (left + right) / 2

def response(row, wc, wt, ab, at):
    k = row['shape']
    rate = k / float(F(row['volume']))
    K = rate * float(F(row['K']))
    c = float(F(row['c']))
    cash_gap = float(1 - wc)
    trade_gap = float(1 - wt)
    discount = float((wt - wc) / wt)
    wc, wt = (float(wc), float(wt))

    def tail(x):
        term = s = 1.0
        for j in range(1, k):
            term *= x / j
            s += term
        return math.exp(-x) * s
    fact = math.factorial(k)

    def cdf(x):
        if x >= k:
            return 1 - tail(x)
        term = total = math.exp(-x) * x ** k / fact
        j = k
        while term > total * 1e-16:
            j += 1
            term *= x / j
            total += term
        return total

    def discount_residual(x):
        return discount - cdf(x) - ab * math.exp(-x) * x ** k / (fact // k)

    def bank(x):
        term = s = 1.0
        integral_tail = float(k)
        for j in range(1, k):
            term *= x / j
            s += term
            integral_tail += (k - j) * term
        factor = math.exp(-x)
        S = factor * s
        I = k - factor * integral_tail
        phi = S - ab * x * term * factor
        return (S, I, phi, (1 - ab) * I + ab * x * S)

    def score(q, qc, b, t):
        St, It, _, _ = bank(t)
        Ib = bank(b)[1]
        return row['price'] * (wc * qc - c * q + (1 - at) * (It - Ib) + at * (t - b) * St) / rate
    if cash_gap == 0:
        return ('cash', 0.0)
    if cdf(K / wc) >= cash_gap:
        q = bisect_zero(lambda z: cash_gap - cdf(z), 0.0, K / wc)
        require(abs(cdf(q) - cash_gap) < 1e-10 and wc * q <= K + 1e-09, 'cash response residual')
        return ('cash', row['price'] * (wc - c) * q / rate)

    def residual(b):
        S, _, phi, B = bank(b)
        q = (K + B) / wc
        return (cash_gap - cdf(q)) * S - ab * b ** k * math.exp(-b) * tail(q) / (fact // k)
    b0 = 0.0 if discount == 0 else bisect_zero(discount_residual, 0.0, 100.0)
    if residual(b0) <= 0:
        b = bisect_zero(residual, 0.0, b0)
        S, _, phi, B = bank(b)
        q = (K + B) / wc
        require(abs(residual(b)) < 1e-09 and b <= q + 1e-09 and (phi + 1e-09 >= wc / wt), 'bank response residual')
        return ('bank', score(q, q, b, b))
    b = b0
    _, _, phi, B = bank(b)
    qc = (K + B) / wc

    def mixed(q):
        t = b + wt * (q - qc)
        return trade_gap + wt * cdf(t) - cdf(q) if q < k else tail(q) - wt * tail(t)
    require(mixed(qc) >= -1e-10 and mixed(100.0) < 0, 'trade bracket')
    q = bisect_zero(mixed, qc, 100.0)
    t = b + wt * (q - qc)
    require(abs(mixed(q)) < 1e-09 and abs(phi - wc / wt) < 1e-09 and (b <= t + 1e-09) and (t <= q + 1e-09), 'trade response residual')
    return ('mixed', score(q, qc, b, t))

def ledger(a, r, w, t):
    A = F(r['acquisition'])
    terms = a['pooled_terms']
    weight = r['price'] * F(r['volume'])
    return ((w - A, t - A), {('cash_budget', r['site']): weight * (w - F(terms['cash_factor']) * A), ('deferred_premium', r['site']): weight * (F(terms['premium_floor']) - t + w), ('trade_ceiling', r['sku']): weight * (t - F(terms['trade_factor']) * A), ('cash_floor', r['sku']): weight * (F(terms['cash_floor']) * A - w)})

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
    return (F(a['cash_spread']), F(a['trade_spread']))

def assess(a, r, x, i):
    require(type(x) is list and len(x) == 2, f'row {i} needs two quotes')
    w, t = map(exact, x)
    require(F(r['c']) <= w <= t <= 1, f'quote order or domain {i}')
    y, z = ledger(a, r, w, t)
    mode, value = response(r, w, t, float(F(a['alpha_b'])), float(F(a['alpha_t'])))
    return (y, z, value, {mode: 1})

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
    return (2 * len(rows), len(rows) + 2 * len(E), math.fsum(profits), dict(summary=dict(diag), binding_links=bound, pool_rows=pools, binding_pools=active, distinct_contracts=len({str(x) for x in X}), objective_unit='cents'))

def _candidate_score(a, decisions):
    require(type(decisions) is list and len(decisions) == len(a['rows']), 'missing or extra decisions')
    return evaluate(a, a['rows'], a['edges'], decisions)[2]
