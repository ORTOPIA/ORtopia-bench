import argparse
import json
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reject_constant(token):
    raise ValueError('Nonfinite JSON number ' + token)


def tensor(value, shape, name):
    if not shape:
        require(type(value) in (int, F), 'Expected a finite JSON number in ' + name)
        return F(value)
    require(isinstance(value, list) and len(value) == shape[0], 'Wrong shape for ' + name)
    return [tensor(v, shape[1:], name) for v in value]


def positive_pivots(matrix):
    size = len(matrix)
    work = [[(matrix[i][j] + matrix[j][i]) / 2 for j in range(size)] for i in range(size)]
    pivots = []
    for k in range(size):
        pivot = work[k][k]
        require(pivot > 0, 'Assumption 5.1 fails on the symmetric part of B_hat + H_hat')
        pivots.append(pivot)
        for i in range(k + 1, size):
            factor = work[i][k] / pivot
            if factor:
                for j in range(i, size):
                    work[i][j] -= factor * work[k][j]
                    work[j][i] = work[i][j]
    return pivots


class Model:
    def __init__(self, data):
        m, n, p = (data[key] for key in ('M', 'N', 'P'))
        require(all(type(d) is int and d > 0 for d in (m, n, p)), 'Invalid dimensions')
        self.m, self.n, self.p = m, n, p
        self.cost = tensor(data['c'], (m, p), 'c')
        self.a = tensor(data['a'], (n, p), 'a')
        own = tensor(data['H'], (n, p, p), 'H')
        gamma = tensor(data['gamma'], (n,), 'gamma')
        sigma = tensor(data['sigma'], (), 'sigma')
        require(sigma >= 0 and min(gamma) >= 0, 'Negative risk coefficient or standard deviation')
        self.eta = [1 - g * sigma for g in gamma]
        require(min(self.eta) > 0, 'Risk adjustment must be strictly positive')
        size = n * p
        derived = data['derived']
        require(isinstance(derived, dict), 'Expected derived object')
        require(tensor(derived['eta'], (n,), 'derived.eta') == self.eta, 'Inconsistent derived.eta')
        keys = {str(j + 1) for j in range(n)}
        cross = data['G']
        require(isinstance(cross, dict) and set(cross) == keys, 'Wrong outer keys in G')
        demand = [[F(0)] * size for _ in range(size)]
        own_stack = [[F(0)] * size for _ in range(size)]
        for j in range(n):
            key = str(j + 1)
            blocks = cross[key]
            require(isinstance(blocks, dict) and set(blocks) == keys - {key}, 'Wrong inner keys in G')
            for l in range(n):
                block = own[j] if j == l else tensor(blocks[str(l + 1)], (p, p), 'G')
                for k in range(p):
                    r = j * p + k
                    demand[r][l * p:(l + 1) * p] = block[k]
                    if j == l:
                        own_stack[r][l * p:(l + 1) * p] = block[k]
        for name, expected in [('B_hat', demand), ('H_hat', own_stack)]:
            require(tensor(derived[name], (size, size), name) == expected, 'Inconsistent derived.' + name)
        self.matrix = [[v + w for v, w in zip(row, diag)] for row, diag in zip(demand, own_stack)]
        self.pivots = positive_pivots(self.matrix)


class Market:
    def __init__(self, model, k):
        self.b = [e * row[k] for e, row in zip(model.eta, model.a)]
        self.d = []
        for j, e in enumerate(model.eta):
            r = j * model.p + k
            self.d.append(1 / (e * model.matrix[r][r]))
        levels = sorted(set(self.b), reverse=True)
        self.top = levels[0]
        self.segments = []
        weight = F(0)
        moment = F(0)
        left = F(0)
        for index, level in enumerate(levels):
            entering = sum(d for b, d in zip(self.b, self.d) if b == level)
            weight += entering
            moment += entering * level
            right = None
            if index + 1 < len(levels):
                right = moment - weight * levels[index + 1]
            self.segments.append((left, right, moment / weight, weight))
            left = right

    def orders(self, price):
        return [d * max(0, b - price) for d, b in zip(self.d, self.b)]

    def price(self, supply):
        for left, right, alpha, weight in self.segments:
            if supply >= left and (right is None or supply <= right):
                return alpha - supply / weight
        raise ArithmeticError('No inverse-demand segment for supply')

    def peaks(self, cost, rivals):
        for index, (left, right, alpha, weight) in enumerate(self.segments, 1):
            lower = max(F(0), left - rivals)
            upper = None if right is None else right - rivals
            if upper is not None and upper < lower:
                continue
            t = max(lower, (weight * (alpha - cost) - rivals) / 2)
            if upper is not None:
                t = min(t, upper)
            profit = t * (alpha - cost - (rivals + t) / weight)
            yield {'segment': index, 't_min': lower, 't_max': upper, 'argmax': t, 'maximum': profit}

    def candidate(self, costs):
        if min(costs) >= self.top:
            return self.top, [F(0)] * len(costs)
        sorted_costs = sorted(costs)
        for left, right, alpha, weight in self.segments:
            total = alpha
            price = alpha
            for count, cost in enumerate(sorted_costs, 1):
                if cost >= price:
                    break
                total += cost
                price = total / (count + 1)
            production = [weight * max(0, price - cost) for cost in costs]
            supply = sum(production)
            if supply <= 0 or supply < left or (right is not None and supply > right):
                continue
            if price != self.price(supply):
                continue
            for cost, output in zip(costs, production):
                bound = max(row['maximum'] for row in self.peaks(cost, supply - output))
                if (price - cost) * output != bound:
                    break
            else:
                return price, production
        return None


def feasibility(model, action):
    y, x, v = action['y'], action['x'], action['v']
    flat = [value for row in x for value in row]
    clearing = [sum(row[k] for row in y) - sum(row[k] for row in x) for k in range(model.p)]
    residual = []
    for r, row in enumerate(model.matrix):
        j, k = divmod(r, model.p)
        residual.append(v[k] / model.eta[j] - model.a[j][k] + sum(a * b for a, b in zip(row, flat)))
    products = [s * order for s, order in zip(residual, flat)]
    min_y = min(min(row) for row in y)
    feasible = (min_y >= 0 and min(flat) >= 0 and min(residual) >= 0
                and not any(clearing) and not any(products))
    return {'feasible': feasible, 'clearing_residual': clearing, 'min_y': min_y, 'min_x': min(flat),
            'retailer_residual_retailer_major': residual, 'complementarity_products': products}


def verify(model, markets, action):
    shared = feasibility(model, action)
    result = {'shared_constraints': shared, 'verdict': 'infeasible', 'manufacturers': []}
    if not shared['feasible']:
        return result
    y, prices = action['y'], action['v']
    supply = [sum(row[k] for row in y) for k in range(model.p)]
    result['verdict'] = 'certified_equilibrium'
    for i, costs in enumerate(model.cost):
        profit = sum((price - c) * t for price, c, t in zip(prices, costs, y[i]))
        upper = F(0)
        uniform_upper = F(0)
        product_bounds = []
        deviating_y = []
        deviating_v = []
        for k, market in enumerate(markets):
            rivals = supply[k] - y[i][k]
            peaks = list(market.peaks(costs[k], rivals))
            best = max(peaks, key=lambda row: row['maximum'])
            upper += best['maximum']
            uniform_upper += sum(market.d) * max(0, market.top - costs[k]) ** 2 / 4
            t = best['argmax']
            deviating_y.append(t)
            deviating_v.append(market.price(rivals + t))
            product_bounds.append({'rival_supply': rivals, 'interval_maxima': peaks,
                                   'product_upper_bound': best['maximum']})
        columns = [market.orders(price) for market, price in zip(markets, deviating_v)]
        deviating_x = [list(row) for row in zip(*columns)]
        deviation_y = y.copy()
        deviation_y[i] = deviating_y
        attained = sum((w - c) * t for w, c, t in zip(deviating_v, costs, deviating_y))
        deviation = {'y': deviation_y, 'x': deviating_x, 'v': deviating_v}
        if not feasibility(model, deviation)['feasible'] or attained != upper or upper < profit:
            raise ArithmeticError('Fixed-rivals maximum failed its attainment check')
        if upper > profit:
            result['verdict'] = 'feasible_profitable_deviation'
        result['manufacturers'].append({'manufacturer': i + 1, 'profit': profit,
            'fixed_rivals_upper_bound': upper, 'maximum_gain': upper - profit,
            'upper_bound_for_any_nonnegative_rivals': uniform_upper, 'products': product_bounds,
            'attaining_response': {'y_i': deviating_y, 'x': deviating_x, 'v': deviating_v}})
    return result


def control_checks(model, markets, action):
    checks = {}
    if any(any(row) for row in action['y']):
        zero = {'y': [[F(0)] * model.p for _ in range(model.m)],
                'x': [[F(0)] * model.p for _ in range(model.n)],
                'v': [market.top + 1 for market in markets]}
        check = verify(model, markets, zero)
        if check['verdict'] != 'feasible_profitable_deviation':
            raise ArithmeticError('Zero-production control was not refuted')
        checks['zero_production'] = {'verdict': check['verdict'], 'maximum_gains': [
            row['maximum_gain'] for row in check['manufacturers']]}
    for k, market in enumerate(markets):
        active = [i for i, row in enumerate(action['y']) if row[k] > 0]
        if len(active) < 2 or len(market.segments) != 1:
            continue
        first, second = active[:2]
        shifted = [row.copy() for row in action['y']]
        change = shifted[second][k] / 2
        shifted[first][k] += change
        shifted[second][k] -= change
        check = verify(model, markets, dict(action, y=shifted))
        expected = change ** 2 / (4 * sum(market.d))
        if (check['verdict'] != 'feasible_profitable_deviation'
                or check['manufacturers'][first]['maximum_gain'] != expected):
            raise ArithmeticError('Shifted-production control failed')
        checks['production_shift'] = {'from': second + 1, 'to': first + 1, 'product': k + 1,
                                      'shift': change, 'recipient_gain': expected, 'verdict': check['verdict']}
        break
    return checks


def numeric_view(value):
    if isinstance(value, dict):
        return {key: numeric_view(item) for key, item in value.items()}
    if isinstance(value, list):
        return [numeric_view(item) for item in value]
    return int(value) if value.denominator == 1 else float(value)


def solve(data, instance_id):
    model = Model(data)
    certificate = {'symmetric_part_LDL_pivots': model.pivots}
    result = {'instance_id': instance_id, 'status': 'unsupported_general_epec',
              'actions': None, 'certificates': certificate}
    if any(v != 0 for i, row in enumerate(model.matrix) for j, v in enumerate(row) if i != j):
        certificate['limitation'] = 'Cross-coordinate demand coupling requires a general EPEC construction.'
        return result
    markets = [Market(model, k) for k in range(model.p)]
    certificate['inverse_demand'] = [{'effective_intercepts': market.b, 'retailer_weights': market.d,
        'intervals': [{'Q_min': lo, 'Q_max': hi, 'alpha': alpha, 'D': weight}
                      for lo, hi, alpha, weight in market.segments]} for market in markets]
    y = [[] for _ in range(model.m)]
    x = [[] for _ in range(model.n)]
    prices = []
    for k, market in enumerate(markets):
        candidate = market.candidate([row[k] for row in model.cost])
        if candidate is None:
            result['status'] = 'equilibrium_not_certified'
            certificate['unresolved_product'] = k + 1
            return result
        price, production = candidate
        prices.append(price)
        for row, output in zip(y, production):
            row.append(output)
        for row, order in zip(x, market.orders(price)):
            row.append(order)
    exact = {'y': y, 'x': x, 'v': prices}
    checked = verify(model, markets, exact)
    certificate.update(checked)
    if checked['verdict'] != 'certified_equilibrium':
        result['status'] = 'candidate_failed_verification'
        return result
    certificate['exact_actions'] = exact
    certificate['exact_format'] = 'Rational values are integers or strings n or n/d. A null upper endpoint means +infinity.'
    certificate['tolerance'] = 0
    certificate['controls'] = control_checks(model, markets, exact)
    try:
        result['actions'] = numeric_view(exact)
        result['actions_format'] = 'JSON numbers, with exact values in certificates.exact_actions'
    except OverflowError:
        result['actions'] = exact
        result['actions_format'] = 'Exact rational values'
    result['status'] = 'certified_exact_equilibrium'
    return result


def diagonal_network(data):
    """Expand the positive diagonal demand weights of one market with a common wholesale price."""
    from fractions import Fraction as Q
    import math
    import numpy as np
    d=data["compact_diagonal_market"]
    n=data["N"];m=data["M"];a=d["retailer_stride"];off=d["retailer_offset"]
    if type(n) is not int or not 1<=n<100_000_000 or type(m) is not int or m<2 or data["P"]!=1 or len(data["c"])!=m or any(len(c)!=1 for c in data["c"]):
        raise ValueError("Invalid producer, retailer or product domain")
    b=Q(d["effective_intercept"]);costs=[Q(c[0]) for c in data["c"]]
    reduced=d["lower_intercept_retailer"]
    if min(costs)<0 or b<=0 or not (type(a) is int and type(off) is int and math.gcd(n,a)==1 and 0<=off<n and 0<a<n) or (reduced is not None and (type(reduced) is not int or not 0<=reduced<n)):
        raise ValueError("Invalid diagonal demand coefficients")
    if Q(data["sigma"])!=Q(1,2) or d["alternating_gamma"]!=["2/5","1/2"] or d["risk_offset"] not in (0,1):
        raise ValueError("Invalid retailer risk specification")
    # d_j=1/(2 eta_j H_jj). All cross-retailer entries of G are zero.
    # Iterating the modular progression avoids overflow in a*j.
    if n*a>=2**63:raise ValueError("Retailer coordinate exceeds the packed integer domain")
    weights=3*n+(a*np.arange(n,dtype=np.int64)+off)%n
    denom=8*n
    total=n*(7*n-1)//2
    by_level={b:Q(total,denom)}
    if reduced is not None:
        low=Q(int(weights[reduced]),denom)
        by_level[b]-=low;by_level[b/8]=low
    levels=sorted(by_level,reverse=True);segments=[];w=Q(0);moment=Q(0);left=Q(0)
    for i,level in enumerate(levels):
        w+=by_level[level];moment+=level*by_level[level]
        right=moment-w*levels[i+1] if i+1<len(levels) else None
        segments.append((left,right,moment/w,w));left=right
    return weights,denom,b,costs,reduced,segments


def compact_market_solution(data):
    import base64
    import math
    import numpy as np
    import zlib
    from fractions import Fraction as Q
    weights,den,b,costs,low,segments=diagonal_network(data)
    market=Market.__new__(Market);market.top=b;market.segments=segments
    result=market.candidate(costs)
    if not result:raise ArithmeticError("No certified equilibrium on the inverse-demand segments")
    price,y=result
    high_order=max(Q(0),b-price)/den
    low_order=max(Q(0),b/8-price)/den
    unit=math.lcm(high_order.denominator,low_order.denominator)
    high=int(high_order*unit);small=int(low_order*unit)
    if max(high,small)*int(weights.max())>=2**63:raise ArithmeticError("Retail order exceeds the exact packed integer range")
    orders=(weights*high).astype("<i8")
    if low is not None:orders[low]=int(weights[low])*small
    payload=base64.b64encode(zlib.compress(orders.tobytes(),6)).decode("ascii")
    if Q(sum(map(int,orders)),unit)!=sum(y):raise ArithmeticError("Wholesale supply does not clear retailer orders")
    return dict(instance_id=data["instance_id"],status="certified_exact_equilibrium",
                actions=dict(manufacturer_outputs=[str(v) for v in y],wholesale_price=str(price),
                             order_denominator=unit,retail_order_numerators_le64_zlib=payload),
                dimensions=dict(variables=len(weights)+len(y)+1,constraints_lower_bound=2*len(weights)+1),
                objective_kind="noncooperative equilibrium; profits reported separately by manufacturer",
                producer_profits=[str((price-cost)*v) for cost,v in zip(costs,y)])




def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    instance_id = None
    try:
        with args.instance.open(encoding='utf-8') as source:
            data = json.load(source, parse_float=F, parse_constant=reject_constant)
        require(isinstance(data, dict), 'Expected an instance object')
        instance_id = data.get('instance_id')
        if instance_id is None and isinstance(data.get('metadata'), dict):
            instance_id = data['metadata'].get('instance_id')
        require(isinstance(instance_id, str) and instance_id, 'Missing string instance_id')
        result = compact_market_solution(data) if 'compact_diagonal_market' in data else solve(data, instance_id)
    except (KeyError, TypeError, ValueError, OSError) as error:
        result = {'instance_id': instance_id, 'status': 'invalid_input', 'actions': None,
                  'certificates': {'reason': str(error)}}
    except ArithmeticError as error:
        result = {'instance_id': instance_id, 'status': 'certificate_check_failed', 'actions': None,
                  'certificates': {'reason': str(error)}}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('w', encoding='utf-8') as target:
        json.dump(result, target, default=str, allow_nan=False, separators=(',', ':'))
        target.write('\n')


if __name__ == '__main__':
    main()
