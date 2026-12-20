import json
from fractions import Fraction as F
from pathlib import Path


# Count, M, N, P, common coordinates, numeric entries, replicated rows.
TIERS = {
    'small': (3, 2, 2, 2, 10, 64, 20),
    'medium': (4, 4, 4, 3, 27, 468, 108),
    'large': (3, 8, 8, 4, 68, 3156, 544),
}
BYTE_BUDGET = 4 * 1024 ** 2
ZERO = F(0)


def need(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        need(key not in obj, 'Duplicate JSON key ' + key)
        obj[key] = value
    return obj


def reject_constant(token):
    raise ValueError('Nonfinite JSON number ' + token)


JSON_OPTIONS = dict(parse_float=F, parse_constant=reject_constant, object_pairs_hook=unique_object)


def number(value):
    need(type(value) in (int, F), 'Expected a finite JSON number')
    return F(value)


def exact(value):
    if type(value) is int:
        return F(value)
    need(type(value) is str, 'Expected an integer or rational string')
    num, slash, den = value.partition('/')
    digits = num[1:] if num.startswith('-') else num
    need(digits.isascii() and digits.isdigit(), 'Invalid rational numerator')
    if not slash:
        return F(int(num))
    need(den.isascii() and den.isdigit() and int(den) > 0, 'Invalid rational denominator')
    return F(int(num), int(den))


def array(value, shape, convert, path):
    if not shape:
        try:
            return convert(value)
        except (ValueError, ArithmeticError) as error:
            raise ValueError(f'{path}: {error}') from error
    need(type(value) is list and len(value) == shape[0], f'{path}: expected length {shape[0]}')
    return [array(item, shape[1:], convert, f'{path}[{i}]') for i, item in enumerate(value)]


def keys(value, expected, path):
    need(type(value) is dict and set(value) == set(expected), path + ': unexpected or missing fields')


def compare(value, expected, path):
    if type(expected) is dict:
        keys(value, expected, path)
        for key, item in expected.items():
            compare(value[key], item, path + '.' + key)
    elif type(expected) is list:
        need(type(value) is list and len(value) == len(expected), path + ': list length mismatch')
        for i, item in enumerate(expected):
            compare(value[i], item, f'{path}[{i}]')
    elif type(expected) is F:
        try:
            observed = exact(value)
        except ValueError as error:
            raise ValueError(f'{path}: {error}') from error
        need(observed == expected, f'{path}: expected {expected}, received {observed}')
    else:
        need(type(value) is type(expected) and value == expected, f'{path}: expected {expected!r}')


def numeric_leaves(value):
    if type(value) is dict:
        return sum(numeric_leaves(item) for item in value.values())
    if type(value) is list:
        return sum(numeric_leaves(item) for item in value)
    return int(type(value) in (int, F))


class PriceCurve:
    def __init__(self, intercepts, weights):
        self.b = intercepts
        self.d = weights
        levels = sorted(set(intercepts), reverse=True)
        self.top = levels[0]
        self.regions = []
        self.inverse_rows = []
        for i, high in enumerate(levels):
            low = levels[i + 1] if i + 1 < len(levels) else None
            active = [(b, d) for b, d in zip(intercepts, weights) if b >= high]
            slope = sum(d for b, d in active)
            moment = sum(b * d for b, d in active)
            self.regions.append((low, high, slope, moment))
            self.inverse_rows.append({'Q_min': self.quantity(high),
                                      'Q_max': None if low is None else self.quantity(low),
                                      'alpha': moment / slope, 'D': slope})

    def quantity(self, price):
        return sum(d * max(b - price, ZERO) for b, d in zip(self.b, self.d))

    def deviation_bounds(self, cost, rivals):
        # On this price interval Q(w)=moment-slope*w. The feasible output
        # Q(w)-rivals is nonnegative precisely when w <= zero_output_price.
        rows = []
        for index, (low, high, slope, moment) in enumerate(self.regions, 1):
            zero_output_price = (moment - rivals) / slope
            right = min(high, zero_output_price)
            if low is not None and right < low:
                continue
            prices = [right]
            if low is not None:
                prices.append(low)
            vertex = (cost + zero_output_price) / 2
            if vertex <= right and (low is None or vertex >= low):
                prices.append(vertex)
            # The quadratic coefficient is -slope < 0, including on the
            # final interval extending to minus infinity in price.
            def profit(price):
                return (price - cost) * (self.quantity(price) - rivals)
            best_price = max(prices, key=profit)
            rows.append({'segment': index, 't_min': self.quantity(right) - rivals,
                         't_max': None if low is None else self.quantity(low) - rivals,
                         'argmax': self.quantity(best_price) - rivals,
                         'maximum': profit(best_price)})
        need(bool(rows), 'No feasible price interval for fixed rival supply')
        upper = max(row['maximum'] for row in rows)
        # t=0 is feasible for every R. At R=0 the extra ray w>=top has
        # identically zero profit and its endpoint w=top is already included.
        need(upper >= 0, 'Price intervals missed the feasible zero-output value')
        return {'rival_supply': rivals, 'interval_maxima': rows, 'product_upper_bound': upper}


class Instance:
    def __init__(self, data, byte_count, checks):
        identifier = data['instance_id']
        need(type(identifier) is str, 'Missing string instance_id')
        tier, separator, suffix = identifier.partition('_')
        need(separator and tier in TIERS, 'Instance ID is outside the ten frozen cases')
        count, m, n, p, coordinates, entry_count, rows = TIERS[tier]
        if tier == 'small' and (data['M'], data['N'], data['P']) == (3, 50, 2):
            m, n, p, coordinates, entry_count, rows = 3, 50, 2, 108, 30210, 606
        need(suffix in [f'{i:02d}' for i in range(1, count + 1)], 'Instance index outside its tier')
        self.identifier = identifier
        self.m, self.n, self.p = m, n, p
        self.mixed = int(suffix) == count
        dims = [data[k] for k in ('M', 'N', 'P')]
        need(all(type(d) is int for d in dims) and dims == [m, n, p], 'Tier dimensions disagree')
        size = n * p
        self.cost = array(data['c'], (m, p), number, 'c')
        self.a = array(data['a'], (n, p), number, 'a')
        own = array(data['H'], (n, p, p), number, 'H')
        gamma = array(data['gamma'], (n,), number, 'gamma')
        sigma = number(data['sigma'])
        self.eta = [1 - g * sigma for g in gamma]
        need(sigma >= 0 and min(gamma) >= 0 and min(self.eta) > 0, 'Invalid risk parameters')
        derived = data['derived']
        need(array(derived['eta'], (n,), number, 'derived.eta') == self.eta, 'Incorrect derived.eta')
        retailers = {str(j + 1) for j in range(n)}
        cross = data['G']
        keys(cross, retailers, 'G')
        demand = [[ZERO] * size for j in range(size)]
        own_stack = [[ZERO] * size for j in range(size)]
        for j in range(n):
            key = str(j + 1)
            keys(cross[key], retailers - {key}, 'G.' + key)
            for l in range(n):
                other = str(l + 1)
                block = own[j] if j == l else array(cross[key][other], (p, p), number, f'G.{key}.{other}')
                for k in range(p):
                    row = j * p + k
                    demand[row][l*p:(l+1)*p] = block[k]
                    if l == j:
                        own_stack[row][l*p:(l+1)*p] = block[k]
        for field, matrix in [('B_hat', demand), ('H_hat', own_stack)]:
            stored = array(derived[field], (size, size), number, 'derived.' + field)
            need(stored == matrix, 'Incorrect derived.' + field)
        self.matrix = [[b + h for b, h in zip(br, hr)] for br, hr in zip(demand, own_stack)]
        actual_entries = numeric_leaves(data)
        actual_g = sum(len(blocks) for blocks in cross.values())
        measured = ((m + n + 1) * p, actual_entries, m * (p + 2 * size))
        need(measured == (coordinates, entry_count, rows), 'Frozen structural counts disagree')
        checks.append({'check': 'tier and serialized structure', 'tier': tier, 'index': int(suffix),
                       'scheduled_cases_in_tier': count, 'M_N_P': dims, 'NP': size,
                       'common_coordinates': measured[0], 'numeric_entries': actual_entries,
                       'ordered_G_blocks': actual_g, 'local_variables_per_firm': (n + 2) * p,
                       'algebraic_rows_per_firm': p + 2 * size, 'replicated_rows': measured[2],
                       'instance_bytes': byte_count, 'file_budget_bytes': BYTE_BUDGET,
                       'historical_planning_bytes': 256 * (entry_count + n*n + m + n + 1)})
        need(all(i == j or a == 0 for i, row in enumerate(self.matrix) for j, a in enumerate(row)),
             'Cross-coordinate coupling is outside the global deviation proof')
        self.pivots = [row[i] for i, row in enumerate(self.matrix)]
        need(min(self.pivots) > 0, 'The diagonal response matrix fails strict positive definiteness')
        checks.append({'check': 'derived arrays and Assumption 5.1', 'eta': self.eta,
                       'matrix_entries_compared': 2 * size * size, 'off_diagonal_nonzeros': 0,
                       'smallest_diagonal_quadratic_form_coefficient': min(self.pivots)})
        self.curves = []
        for k in range(p):
            intercepts = [self.eta[j] * self.a[j][k] for j in range(n)]
            weights = [1 / (self.eta[j] * self.pivots[j*p+k]) for j in range(n)]
            self.curves.append(PriceCurve(intercepts, weights))
        self.check_family(own, gamma, sigma, checks)

    def check_family(self, own, gamma, sigma, checks):
        m, n, p = self.m, self.n, self.p
        need(sigma == F(1, 2) and sorted(gamma) == [F(2, 5)] * (n//2) + [F(1, 2)] * (n//2),
             'Unexpected frozen risk coefficient or shock scale')
        # A compatible common shock witness. These are moments, not observations.
        support = [F(1, 2), F(3, 2)]
        mean = sum(support) / 2
        variance = sum((z - mean) ** 2 for z in support) / 2
        need(min(support) > 0 and mean == 1 and variance == sigma ** 2, 'Shock moments disagree')
        bases = [curve.top for curve in self.curves]
        need(len(set(bases)) == p, 'Expected distinct product base intercepts')
        self.reference_prices = []
        low_ids = []
        high_ids = []
        for k, curve in enumerate(self.curves):
            base = curve.top
            grid = 100 * base / 3
            need(grid.denominator == 1 and 67 <= grid <= 133, 'Base intercept outside frozen grid')
            h = [block[k][k] for block in own]
            need(len(set(h)) == n and all(1 <= v <= 2 and (100*v).denominator == 1 for v in h),
                 'Frozen slope range, grid or within-product distinctness failed')
            low = [j for j, b in enumerate(curve.b) if b != base]
            costs = [row[k] for row in self.cost]
            high = [i for i, c in enumerate(costs) if c == 3 * base / 4]
            need(len(low) == len(high) == int(self.mixed), 'Wrong number of mixed coefficients')
            if self.mixed:
                need(curve.b[low[0]] == base / 8, 'Wrong exceptional effective intercept')
                low_ids.append(low[0])
                high_ids.append(high[0])
            ordinary = [c for i, c in enumerate(costs) if i not in high]
            increments = [c - base / 4 for c in ordinary]
            need(len(set(ordinary)) == len(ordinary) and all(
                0 <= d <= base / (8 * (m + 1)) and (1000*d).denominator == 1 for d in increments),
                'Ordinary costs fail the frozen range, grid or distinctness check')
            self.reference_prices.append((base + sum(ordinary)) / (1 + len(ordinary)))
        if self.mixed:
            need(low_ids == [(low_ids[0] + k) % n for k in range(p)] and
                 high_ids == [(high_ids[0] + k) % m for k in range(p)], 'Exceptional indices do not rotate')
        if self.identifier == 'small_01' and (m, n, p) == (2, 2, 2):
            diag_h = [[block[k][k] for k in range(p)] for block in own]
            need(gamma == [F(2, 5), F(1, 2)] and bases == [F(12, 5), F(18, 5)] and
                 diag_h == [[1, F(3, 2)], [2, F(5, 4)]] and
                 self.cost == [[F(3, 5), F(1)], [F(13, 20), F(9, 10)]], 'Heterogeneous fixture mismatch')
            need(self.reference_prices == [F(73, 60), F(11, 6)], 'Fixture price anchor mismatch')
        checks.append({'check': 'frozen coefficient family and compatible common shock moments',
                       'family': 'mixed' if self.mixed else 'interior', 'sigma': sigma,
                       'gamma': gamma, 'compatible_mean': mean, 'compatible_variance': variance,
                       'base_intercepts': bases, 'low_intercept_retailers_one_based': [j+1 for j in low_ids],
                       'high_cost_firms_one_based': [i+1 for i in high_ids]})


def read_actions(value, model, convert, path):
    keys(value, ('y', 'x', 'v'), path)
    return (array(value['y'], (model.m, model.p), convert, path + '.y'),
            array(value['x'], (model.n, model.p), convert, path + '.x'),
            array(value['v'], (model.p,), convert, path + '.v'))


def shared(model, y, x, v, path):
    flat = [q for row in x for q in row]
    residual = []
    for r, row in enumerate(model.matrix):
        j, k = divmod(r, model.p)
        residual.append(v[k] / model.eta[j] - model.a[j][k] + sum(a*q for a, q in zip(row, flat)))
    clearing = [sum(row[k] for row in y) - sum(row[k] for row in x) for k in range(model.p)]
    products = [q*s for q, s in zip(flat, residual)]
    min_y = min(min(row) for row in y)
    need(min_y >= 0 and min(flat) >= 0 and min(residual) >= 0,
         f'{path}: minima y={min_y}, x={min(flat)}, residual={min(residual)}')
    need(not any(clearing), f'{path}: clearing errors {list(map(str, clearing))}')
    need(not any(products), f'{path}: maximum absolute complementarity product {max(map(abs, products))}')
    return {'feasible': True, 'clearing_residual': clearing, 'min_y': min_y, 'min_x': min(flat),
            'retailer_residual_retailer_major': residual, 'complementarity_products': products}


def firm_values(model, y, v, i):
    parts = []
    profit = sum((price - cost) * t for price, cost, t in zip(v, model.cost[i], y[i]))
    for k, curve in enumerate(model.curves):
        rivals = sum((row[k] for j, row in enumerate(y) if j != i), ZERO)
        parts.append(curve.deviation_bounds(model.cost[i][k], rivals))
    upper = sum(part['product_upper_bound'] for part in parts)
    return profit, upper, parts


def control_gains(model, y, x, v, path):
    shared(model, y, x, v, path)
    gains = []
    for i in range(model.m):
        profit, upper, parts = firm_values(model, y, v, i)
        need(upper >= profit, path + ': feasible profit exceeded global bound')
        gains.append(upper - profit)
    return gains


def check_controls(model, y, x, v, supplied, checks):
    zero_y = [[ZERO] * model.p for i in range(model.m)]
    zero_x = [[ZERO] * model.p for j in range(model.n)]
    zero_v = [curve.top + 1 for curve in model.curves]
    gains = control_gains(model, zero_y, zero_x, zero_v, 'zero-production control')
    need(max(gains) > 0, 'Zero-production control has no strictly profitable deviation')
    verdict = 'feasible_profitable_deviation'
    expected = {'zero_production': {'verdict': verdict, 'maximum_gains': gains}}
    for k, curve in enumerate(model.curves):
        active = [i for i, row in enumerate(y) if row[k] > 0]
        if len(curve.regions) != 1 or len(active) < 2:
            continue
        recipient, donor = active[:2]
        shift = y[donor][k] / 2
        changed = [row.copy() for row in y]
        changed[recipient][k] += shift
        changed[donor][k] -= shift
        shifted_gains = control_gains(model, changed, x, v, 'production-shift control')
        gain = shift ** 2 / (4 * sum(curve.d))
        need(shifted_gains[recipient] == gain and gain > 0, 'Shift control fails exact gain identity')
        expected['production_shift'] = {'from': donor + 1, 'to': recipient + 1, 'product': k + 1,
                                        'shift': shift, 'recipient_gain': gain, 'verdict': verdict}
        break
    compare(supplied, expected, 'controls')
    checks.append({'check': 'feasible controls refuted by unilateral deviations', 'results': expected})


def verify(model, solution, checks):
    keys(solution, ('instance_id', 'status', 'actions', 'actions_format', 'certificates'), 'solution')
    compare(solution['instance_id'], model.identifier, 'solution.instance_id')
    compare(solution['status'], 'certified_exact_equilibrium', 'solution.status')
    cert = solution['certificates']
    keys(cert, ('symmetric_part_LDL_pivots', 'inverse_demand', 'shared_constraints', 'verdict',
                'manufacturers', 'exact_actions', 'exact_format', 'tolerance', 'controls'), 'certificates')
    compare(cert['symmetric_part_LDL_pivots'], model.pivots, 'symmetric_part_LDL_pivots')
    curves = [{'effective_intercepts': c.b, 'retailer_weights': c.d, 'intervals': c.inverse_rows}
              for c in model.curves]
    compare(cert['inverse_demand'], curves, 'inverse_demand')
    compare(cert['tolerance'], 0, 'tolerance')
    compare(cert['exact_format'], 'Rational values are integers or strings n or n/d. A null upper endpoint means +infinity.', 'exact_format')
    y, x, v = read_actions(cert['exact_actions'], model, exact, 'exact_actions')
    shown_y, shown_x, shown_v = read_actions(solution['actions'], model, number, 'actions')
    compare(solution['actions_format'], 'JSON numbers, with exact values in certificates.exact_actions', 'actions_format')
    for group, displayed in [(y, shown_y), (x, shown_x), ([v], [shown_v])]:
        for row, displayed_row in zip(group, displayed):
            for q, shown in zip(row, displayed_row):
                projection = q if q.denominator == 1 else F(repr(float(q)))
                need(shown == projection, f'Numeric action view disagrees with exact action {q}')
    stats = shared(model, y, x, v, 'common candidate')
    compare(cert['shared_constraints'], stats, 'shared_constraints')
    need(v == model.reference_prices, 'Common price disagrees with the frozen-family analytic price')
    inactive_orders = [sum(row[k] == 0 for row in x) for k in range(model.p)]
    inactive_firms = [sum(row[k] == 0 for row in y) for k in range(model.p)]
    positive_residuals = [sum(s > 0 for s in stats['retailer_residual_retailer_major'][k::model.p])
                          for k in range(model.p)]
    need(inactive_orders == inactive_firms == positive_residuals == [int(model.mixed)] * model.p,
         'The claimed activity pattern disagrees with the candidate')
    checks.append({'check': 'common candidate, analytic price and numeric action view', 'prices': v,
                   'common_coordinates_checked': (model.m + model.n + 1) * model.p,
                   'zero_orders_per_product': inactive_orders, 'zero_producers_per_product': inactive_firms,
                   'strictly_positive_residuals_per_product': positive_residuals,
                   'clearing_errors': stats['clearing_residual'], 'min_y': stats['min_y'],
                   'min_x': stats['min_x'], 'min_retailer_residual': min(stats['retailer_residual_retailer_major']),
                   'max_abs_complementarity_product': max(map(abs, stats['complementarity_products']))})
    firms = cert['manufacturers']
    need(type(firms) is list and len(firms) == model.m, 'Expected one certificate per manufacturer')
    for i, record in enumerate(firms):
        path = f'manufacturer[{i+1}]'
        keys(record, ('manufacturer', 'profit', 'fixed_rivals_upper_bound', 'maximum_gain',
                      'upper_bound_for_any_nonnegative_rivals', 'products', 'attaining_response'), path)
        profit, upper, parts = firm_values(model, y, v, i)
        need(profit == upper, f'{path}: candidate profit {profit}, exact fixed-rivals maximum {upper}')
        # For positive Q, Q <= sum(d)*(top-w). Using R>=0 gives the
        # global monopoly bound below. At Q=0 the profit is zero.
        uniform = sum(sum(c.d) * max(c.top - cost, ZERO) ** 2 / 4
                      for c, cost in zip(model.curves, model.cost[i]))
        need(upper <= uniform, path + ': fixed-rivals maximum exceeds the uniform bound')
        expected = {'manufacturer': i + 1, 'profit': profit, 'fixed_rivals_upper_bound': upper,
                    'maximum_gain': upper - profit, 'upper_bound_for_any_nonnegative_rivals': uniform,
                    'products': parts}
        for field, value in expected.items():
            compare(record[field], value, path + '.' + field)
        response = record['attaining_response']
        keys(response, ('y_i', 'x', 'v'), path + '.attaining_response')
        t = array(response['y_i'], (model.p,), exact, path + '.attaining_response.y_i')
        orders = array(response['x'], (model.n, model.p), exact, path + '.attaining_response.x')
        prices = array(response['v'], (model.p,), exact, path + '.attaining_response.v')
        fixed_rivals = y[:i] + [t] + y[i+1:]
        shared(model, fixed_rivals, orders, prices, path + '.attaining_response')
        attained = [(prices[k] - model.cost[i][k]) * t[k] for k in range(model.p)]
        need(attained == [part['product_upper_bound'] for part in parts], path + ': response misses an interval bound')
        checks.append({'check': 'global fixed-rivals optimum and feasible attaining response',
                       'manufacturer': i+1, 'profit': profit, 'attained_profit': sum(attained),
                       'exact_upper_bound': upper, 'maximum_gain': upper - profit,
                       'uniform_upper_bound': uniform, 'product_bounds': attained,
                       'feasible_price_intervals_checked': [len(part['interval_maxima']) for part in parts]})
    compare(cert['verdict'], 'certified_equilibrium', 'verdict')
    check_controls(model, y, x, v, cert['controls'], checks)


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


def verify_compact_market(data,solution):
    import base64
    import numpy as np
    import zlib
    from fractions import Fraction as Q
    weights,den,b,costs,low,intervals=diagonal_network(data);n=len(weights)
    if solution.get("status")!="certified_exact_equilibrium" or solution.get("instance_id")!=data["instance_id"]:raise ValueError("Different instance or claim")
    action=solution["actions"];y=list(map(Q,action["manufacturer_outputs"]));price=Q(action["wholesale_price"]);scale=action["order_denominator"]
    if len(y)!=len(costs) or min(y)<0 or type(scale) is not int or scale<=0:raise ValueError("Invalid production or order denominator")
    dec=zlib.decompressobj()
    raw=dec.decompress(base64.b64decode(action["retail_order_numerators_le64_zlib"],validate=True),8*n+1)
    if len(raw)!=8*n or not dec.eof or dec.unused_data:raise ValueError("Incomplete retailer order vector")
    orders=np.frombuffer(raw,dtype="<i8")
    # Retailer j's residual scaled by its positive risk adjustment is price-b_j+x_j/d_j.
    # Positive orders make the residual exactly zero. A zero order requires price>=b_j.
    for lo,hi,intercept in ((0,n,b),) if low is None else ((0,low,b),(low,low+1,b/8),(low+1,n,b)):
        gap=intercept-price
        if hi==lo:continue
        submitted=orders[lo:hi]
        if gap<=0:
            if np.any(submitted!=0):raise ValueError("Inactive retailer has a nonzero order")
        else:
            # Verify in bounded chunks with unbounded Python integers.
            for i in range(lo,hi,65536):
                end=min(hi,i+65536)
                lhs=orders[i:end].astype(object)*int(den*gap.denominator)
                rhs=weights[i:end].astype(object)*int(scale*gap.numerator)
                if np.any(lhs!=rhs):raise ValueError("Retailer first-order or complementarity condition failed")
    supply=sum(y)
    if Q(sum(map(int,orders)),scale)!=supply:raise ValueError("Market does not clear")
    profits=[(price-c)*v for c,v in zip(costs,y)]
    if list(map(Q,solution["producer_profits"]))!=profits:raise ValueError("Incorrect producer profits")
    for i,(cost,own) in enumerate(zip(costs,y)):
        rivals=supply-own
        for lower,upper,alpha,weight in intervals:
            left=max(Q(0),lower-rivals);right=None if upper is None else upper-rivals
            if right is not None and left>right:continue
            peak=max(left,(weight*(alpha-cost)-rivals)/2)
            if right is not None:peak=min(right,peak)
            if peak*(alpha-cost-(peak+rivals)/weight)>profits[i]:raise ValueError("A manufacturer has a profitable unilateral deviation")
    if solution.get("dimensions")!={"variables":n+len(y)+1,"constraints_lower_bound":2*n+1}:raise ValueError("Incorrect equilibrium dimension")
    return dict(check="Each retailer optimality condition and complementarity product, market clearing, and every producer's deviation profit",retailers=n,manufacturers=len(y),profits=list(map(str, profits)))


def verify_documents(instance, solution_doc):
    report = {'instance_id': None, 'passed': False, 'checks': [], 'limitations': [
        'Per-instance verification covers the named frozen diagonal benchmark and its certificate layout.',
        'A common shock moment witness establishes compatibility. The deterministic EPEC uses no sampled shock record.',
        'General cross-coordinate equilibrium construction, uniqueness, seed replay and corpus completeness are outside this check.']}
    try:
        with instance.open('rb') as source:
            raw = source.read(BYTE_BUDGET + 1)
        need(len(raw) <= BYTE_BUDGET, 'Instance exceeds the frozen 4 MiB budget')
        data = json.loads(raw.decode('utf-8'), **JSON_OPTIONS)
        need(type(data) is dict, 'Expected an instance object')
        if type(data.get('instance_id')) is str:
            report['instance_id'] = data['instance_id']
        with solution_doc.open(encoding='utf-8') as source:
            solution = json.load(source, **JSON_OPTIONS)
        if 'compact_diagonal_market' in data:
            result = verify_compact_market(data,solution)
            report['checks'].append(result)
            report['verified_components'] = result['profits']
        else:
            model = Instance(data,len(raw),report['checks'])
            verify(model,solution,report['checks'])
            report['verified_components'] = [str(row['profit']) for row in report['checks']
                                             if 'manufacturer' in row and 'attained_profit' in row]
        report['passed'] = True
    except (OSError, ValueError, KeyError, IndexError, TypeError, ArithmeticError, RecursionError) as error:
        report['checks'].append({'check': 'verification failed', 'error': str(error)})
    return json.loads(json.dumps(report, default=str, allow_nan=False))
