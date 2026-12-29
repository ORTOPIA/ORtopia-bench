"""Feasibility checks for the registered empirical instance."""
import json
import math

def check(pid, instance, solution, scratch):
    packet = json.loads(solution.read_bytes())
    if not isinstance(packet, dict):
        return {'passed': False, 'category': 'format_error', 'reason': 'Expected a JSON object'}
    if packet.get('instance_id', 'iowa_spirits_competition') != 'iowa_spirits_competition':
        return {'passed': False, 'category': 'input_mismatch', 'reason': 'Wrong empirical instance'}
    decisions = packet.get('decisions')
    if not isinstance(decisions, (list, dict)) or not decisions:
        return {'passed': False, 'category': 'format_error', 'reason': 'Supply a nonempty decisions object or list'}
    if not __debug__:
        return {'passed': None, 'category': 'check_error', 'reason': 'Run Python without -O'}
    model = json.loads(instance.read_bytes())
    try:
        import hashlib
        raw = instance.with_name('retailers.json').read_bytes()
        if hashlib.sha256(raw).hexdigest() != '0a15922590942421d16a038d7251b724' + '87e7035e6ff1c88d02615c109f420287':
            return {'passed': None, 'reason': 'Unrecognized registered retailer data'}
        model['_shops'] = json.loads(raw)
        holdings = {}
        value = verify(model, decisions, holdings)
        score = float(value)
        if not math.isfinite(score):
            raise ValueError('Nonfinite objective')
    except NotImplementedError as exc:
        return {'passed': None, 'category': 'unsupported_policy', 'reason': str(exc)[:300]}
    except (AssertionError, ValueError, TypeError, KeyError, IndexError, ArithmeticError, AttributeError) as exc:
        return {'passed': False, 'category': 'invalid_candidate', 'reason': str(exc)[:300] or 'A mathematical constraint failed'}
    return {'passed': True, 'category': 'verified', 'scope': 'retailer complementarity and manufacturer best responses, with aggregate profit in USD', 'optimality_checked': False, 'aggregate_profit_usd': score, 'verified_components': holdings}
from collections import Counter
from fractions import Fraction as R

def verify(i, d, components=None):
    shops = i['_shops']
    s = d['products']
    eta = R(i['eta'])
    share = R(i['county_competition_share'])
    shock = list(map(R, i['shock']))
    weights = list(map(R, i['shock_probabilities']))
    assert sum(weights) == 1 and min(shock) > 0 and (min(weights) > 0) and (sum((a * b for a, b in zip(shock, weights))) == 1)
    variance = sum((b * (a - 1) ** 2 for a, b in zip(shock, weights)))
    assert 0 < eta < 1 and R(i['risk_aversion']) > 0 and ((1 - eta) ** 2 == R(i['risk_aversion']) ** 2 * variance) and (0 < share < 1)
    M = len(i['manufacturers'])
    N = len(shops)
    P = len(i['product_order'])
    assert len({r[0] for r in shops}) == N and set(s) == set(i['product_order'])
    cert = {}
    holdings = {v: 0 for v in i['manufacturers']}
    nonzero = 0
    supplier_active = 0
    deviations = 0
    for column, k in enumerate(i['product_order'], 2):
        point = s[k]
        v = R(point['price_cents'])
        c = {h: r[k] for h, r in i['supplier_cost_cents'].items()}
        Y = {h: R(z) for h, z in point['manufacturer_bottles'].items()}
        assert set(c) == set(Y) and min(Y.values()) >= 0
        supply = sum(Y.values())
        assert supply == R(point['total_bottles'])
        supplier_active += sum((y > 0 for y in Y.values()))
        base = Counter()
        purchases = Counter()
        bx = {g: r[k] for g, r in i['county_reference_cents'].items()}
        if 'reference_convention' in i:
            assert i['reference_convention']=='unadjusted_consumer_price_index'
            # Risk adjustment enters q=v/eta-a. Thus pre-risk inverse demand
            # uses a=2*reference and market thresholds are 2*eta*reference.
            bx={g:eta*value for g,value in bx.items()}
        multiplier = {g: R(z) for g, z in point['county_order_multiplier'].items()}
        assert set(bx) == set(multiplier)
        for row in shops:
            g = row[1]
            observed = row[column]
            assert observed > 0
            base[g] += observed
            purchases[g] += observed * multiplier[g]
        assert sum(purchases.values()) == supply
        for row in shops:
            g = row[1]
            q = row[column]
            x = q * multiplier[g]
            d = (1 - share) * bx[g] / (eta * q)
            spill = share * bx[g] / (eta * base[g])
            intercept = 2 * bx[g] / eta
            residual = v / eta - intercept + d * x + spill * purchases[g]
            assert d > 0 and spill > 0 and (x >= 0) and (residual >= 0) and (x * residual == 0)
            nonzero += int(x > 0)
        cuts = sorted({2 * z for z in bx.values()}, reverse=True)

        def demand(price):
            return sum((base[g] * max(0, 2 - R(price, bx[g])) for g in bx))
        breaks = [demand(z) for z in cuts]
        assert breaks[0] == 0 and breaks == sorted(breaks)
        best = {h: R(0) for h in Y}
        for j, high in enumerate(cuts):
            active = [g for g in bx if 2 * bx[g] >= high]
            intercept = 2 * sum((base[g] for g in active))
            K = sum((R(base[g], bx[g]) for g in active))
            for h, y0 in Y.items():
                rivals = supply - y0
                assert rivals > 0
                lo = max(R(0), breaks[j] - rivals)
                hi = breaks[j + 1] - rivals if j + 1 < len(cuts) else None
                if hi is not None and hi < lo:
                    continue
                y = max(lo, (intercept - rivals - c[h] * K) / 2)
                if hi is not None:
                    y = min(y, hi)
                profit = y * ((intercept - rivals - y) / K - c[h])
                best[h] = max(best[h], profit)
                deviations += 1
        for h, y in Y.items():
            assert best[h] == (v - c[h]) * y, (k, h, float(best[h] - (v - c[h]) * y))
            holdings[h] += best[h]
    if components is not None:
        components.update({firm: str(profit) for firm, profit in holdings.items()})
    return sum(holdings.values()) / 100
