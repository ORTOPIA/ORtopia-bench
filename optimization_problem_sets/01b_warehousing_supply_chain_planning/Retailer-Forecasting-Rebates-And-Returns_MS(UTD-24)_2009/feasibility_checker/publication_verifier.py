import argparse
import json
from decimal import Decimal
from fractions import Fraction as Q
from pathlib import Path


SIZES = {'small': (4, 7, 8), 'medium': (16, 21, 27, 32), 'large': (64, 95, 128)}
RANGES = {'small': (4, 8), 'medium': (16, 32), 'large': (64, 128)}
CASES = {f'{tier}_{i:02d}': (tier, i, m) for tier, sizes in SIZES.items()
         for i, m in enumerate(sizes, 1)}
LIMITS = ['One designated generated-family instance and its solution per invocation.',
          'The instance carries no seed or random-draw transcript. Seed provenance and batch completeness require caller evidence.']


def demand(test, message):
    if not test:
        raise ValueError(message)


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        demand(key not in obj, 'duplicate JSON key ' + key)
        obj[key] = value
    return obj


def reject_constant(token):
    raise ValueError('nonfinite JSON number ' + token)


def decode(raw):
    return json.loads(raw.decode('utf-8'), parse_float=Decimal,
                      parse_constant=reject_constant, object_pairs_hook=unique_object)


def primitive(value):
    demand(type(value) in (int, Decimal), 'expected an ordinary JSON number')
    return Q(value)


def exact(value):
    if type(value) is int:
        return Q(value)
    demand(type(value) is str and value.count('/') == 1, 'expected an exact integer or fraction')
    result = Q(value)
    demand(result.denominator > 1 and str(result) == value, 'noncanonical output fraction')
    return result


def keys(value, names, location):
    demand(isinstance(value, dict) and set(value) == set(names), location + ' has unexpected or missing fields')


def match(actual, expected, location, read_num=exact):
    if isinstance(expected, dict):
        keys(actual, expected, location)
        for key, value in expected.items():
            match(actual[key], value, location + '.' + key, read_num)
    elif isinstance(expected, list):
        demand(isinstance(actual, list) and len(actual) == len(expected), location + ' array length mismatch')
        for i, value in enumerate(expected):
            match(actual[i], value, f'{location}[{i}]', read_num)
    elif type(expected) in (int, Q):
        result = read_num(actual)
        demand(result == expected, f'{location} expected {expected}, found {result}')
    else:
        demand(type(actual) is type(expected) and actual == expected, location + ' value mismatch')


def sales(law, q):
    return sum((w * min(x, q) for x, w in law), Q(0))


def inspect_instance(data, raw_size, checks):
    ident = data['instance_id']
    demand(ident in CASES, 'instance_id outside the ten-case verification scope')
    tier, index, m = CASES[ident]
    p, c, k, a = (primitive(data[key]) for key in ('p', 'c', 'k', 'lambda'))
    b = 1 - a
    demand(primitive(data['reservation_profit']) == 0, 'reservation profit differs from zero')
    demand(p in (12, 16, 20, 24, 28, 32) and c.denominator == 1 and 1 <= c < p / 4,
           'price or production cost outside generated profile')
    demand(a in (Q(1, 4), Q(1, 2), Q(3, 4)) and k > 0, 'signal weight or forecasting cost outside profile')
    keys(data['demand'], ('H', 'L'), 'demand')
    laws, graphs = {}, {}
    for state in ('H', 'L'):
        desc = data['demand'][state]
        keys(desc, ('kind', 'support', 'probabilities'), 'demand.' + state)
        demand(desc['kind'] == 'finite_discrete', 'requires a finite discrete law in ' + state)
        demand(isinstance(desc['support'], list) and isinstance(desc['probabilities'], list), 'expected atom arrays')
        x = list(map(primitive, desc['support']))
        w = list(map(primitive, desc['probabilities']))
        expected_count = m // 2 if state == 'L' else m - m // 2
        demand(len(x) == len(w) == expected_count and len(x) >= 2, state + ' atom count mismatch')
        demand(x[0] > 0 and all(v.denominator == 1 for v in x), state + ' invalid generated support')
        demand(all(1 <= v - u <= 3 for u, v in zip(x, x[1:])), state + ' invalid atom spacing')
        demand(sum(w) == 1 and all(v > 0 and (256 * v).denominator == 1 for v in w), state + ' invalid mass')
        law = list(zip(x, w))
        knots = [Q(0), *x, x[-1] + 1]
        laws[state] = law
        graphs[state] = {'kind': 'pwl', 'x': knots, 'y': [sales(law, q) for q in knots]}
    high, low = laws['H'], laws['L']
    first_high, last_low = high[0][0], low[-1][0]
    demand(1 <= low[0][0] <= 4 and 4 <= first_high - last_low <= 12, 'generated support separation mismatch')
    knots = sorted({Q(0), *(x for x, w in high), *(x for x, w in low)})
    cdf_slacks = [sum(w for x, w in low if x <= q) - sum(w for x, w in high if x <= q) for q in knots]
    demand(min(cdf_slacks) >= 0, 'conditional CDF dominance fails')
    mean_gap = sales(high, knots[-1]) - sales(low, knots[-1])
    demand(mean_gap > 0, 'expected demand does not strictly increase with H')
    mixture = {'kind': 'mixture', 'components': ['H', 'L'], 'weights': [a, b]}
    match(data['derived'], {'F_N': mixture, 'expected_sales': graphs}, 'derived', primitive)
    if index % 3 == 1:
        demand(k * 16384 in (1, 2, 3), 'small forecasting cost mismatch')
    elif index % 3 == 2:
        middle = (last_low + first_high) / 2
        demand(k == a * b * p * (sales(high, middle) - sales(low, middle)), 'intermediate cost mismatch')
    else:
        excess = k - p * knots[-1]
        demand(excess.denominator == 1 and 1 <= excess <= 7, 'large forecasting cost mismatch')
    actual_m = len(high) + len(low)
    lower, upper = RANGES[tier]
    demand(lower <= actual_m == m <= upper and raw_size <= 65536, 'tier or serialization budget exceeded')
    checks.append({'check': 'primitive laws, derived graphs, cost construction and historical tier',
                   'tier': tier, 'case': index, 'historical_atom_range': [lower, upper],
                   'atoms_H': len(high), 'atoms_L': len(low), 'total_atoms': actual_m,
                   'p': p, 'c': c, 'k': k, 'lambda': a, 'mass_sums': [sum(w for _, w in law) for law in (high, low)],
                   'support_separation': first_high - last_low, 'mean_gap': mean_gap,
                   'cdf_points_checked': len(knots), 'minimum_cdf_slack': min(cdf_slacks),
                   'conditional_graph_knot_counts': [len(graphs[s]['x']) for s in ('H', 'L')],
                   'payload_estimate_bytes': 32 * (4 * m + 8), 'instance_bytes': raw_size})
    return (p, c, k, a, laws), knots, index


def contract(q=0, r=0, t=0):
    return {'q': Q(q), 'r': Q(r), 't': Q(t)}


def read_actions(obj, regime):
    labels = ('N',) if regime == 'N' else ('H', 'L')
    keys(obj, labels, regime + ' actions')
    actions = {}
    for label in labels:
        keys(obj[label], ('q', 'r', 't'), label + ' contract')
        actions[label] = {name: exact(value) for name, value in obj[label].items()}
    return actions


def evaluate(model, actions):
    p, c, k, a, laws = model
    b = 1 - a
    amounts, pay, profit, surplus = {}, {}, {}, {}
    for label, triple in actions.items():
        q, r, t = (triple[key] for key in ('q', 'r', 't'))
        demand(min(q, r, t) >= 0, label + ' contract outside nonnegative domain')
        m = {s: sales(laws[s], q) for s in ('H', 'L')}
        m['N'] = a * m['H'] + b * m['L']
        amounts[label] = m
        pay[label] = {s: (p + r) * quantity - t for s, quantity in m.items()}
        v = pay[label]
        demand(v['N'] == a * v['H'] + b * v['L'], label + ' prior payoff identity failed')
        profit[label] = t - c * q - r * m[label]
        surplus[label] = p * m[label] - c * q
    detail = {'sales_by_contract_then_state': amounts, 'payoffs_by_contract_then_state': pay, 'tolerance': 0}
    if 'N' in actions:
        v = pay['N']
        accept = {s: max(v[s], 0) for s in ('H', 'L')}
        residual = {'IC': v['N'] - (a * accept['H'] + b * accept['L'] - k), 'IR': v['N']}
        detail['post_signal_accept_or_reject'] = accept
        obj = profit['N']
        demand(obj + v['N'] == surplus['N'], 'N joint surplus identity failed')
    else:
        hh, lh = pay['H']['H'], pay['H']['L']
        hl, ll = pay['L']['H'], pay['L']['L']
        net = a * hh + b * ll - k
        residual = {'IC1': hh - hl, 'IC2': ll - lh, 'IR1': hh, 'IR2': ll,
                    'IC3': net - pay['H']['N'], 'IC4': net - pay['L']['N'], 'IR3': net}
        detail['net_forecasting_payoff'] = net
        obj = a * profit['H'] + b * profit['L']
        demand(obj + net + k == a * surplus['H'] + b * surplus['L'], 'F joint surplus identity failed')
    for name, slack in residual.items():
        demand(slack >= 0, f'{name} violated by {-slack}')
    detail['residuals'] = residual
    return obj, detail


def witnesses(model, top, checks):
    p, c, k, a, laws = model
    b = 1 - a
    h, l = (sales(laws[s], top) for s in ('H', 'L'))
    rebate = max(0, k / (a * b * (h - l)) - p)
    menu = {'H': contract(top, rebate, (p + rebate) * h - k / a), 'L': contract()}
    for regime, actions, cap in [('N', {'N': contract()}, p * top), ('F', menu, p * top - k)]:
        obj, detail = evaluate(model, actions)
        demand(obj <= cap, regime + ' generation witness exceeds participation bound')
        residuals = detail['residuals']
        checks.append({'check': regime + ' generation witness', 'objective': obj, 'loose_upper_bound': cap,
                       'actions': actions, 'residuals': residuals, 'tolerance': 0,
                       'residuals_float_display': {name: float(v) for name, v in residuals.items()}})


def cell_upper(left_values, right_values):
    # A convex combination of the two profit ceilings bounds their minimum.
    # Its maximum on an affine cell is at an endpoint. Minimize that maximum
    # over weights by testing the extreme weights and the equal-endpoint weight.
    x0, y0 = left_values
    x1, y1 = right_values
    dx, dy = x1 - x0, y1 - y0
    weights = [Q(0), Q(1)]
    if dx != dy:
        weight = -dy / (dx - dy)
        if 0 < weight < 1:
            weights.append(weight)
    return min(max(y0 + w * (x0 - y0), y1 + w * (x1 - y1)) for w in weights)


def global_bounds(model, knots, checks):
    p, c, k, a, laws = model
    b = 1 - a
    area = {'H': Q(0), 'L': Q(0)}
    previous = knots[0]
    lines, f_rows = {}, []
    for q in knots:
        for state, law in laws.items():
            survival = sum(w for x, w in law if x > previous)
            area[state] += (q - previous) * survival
            demand(area[state] == sales(law, q), 'survival integral differs from atom sum at ' + str(q))
        h, l = area['H'], area['L']
        lines[q] = (p * (a * h + b * l) - c * q, p * l - c * q + k / b)
        f_rows.append([q, p * h - c * q, p * l - a * p * h - b * c * q])
        previous = q
    # N: IR gives the first ceiling. IC >= a*R(H,N)-k and d>=0
    # give the second after eliminating the unconditional rent.
    candidates = {q: min(pair) for q, pair in lines.items()}
    ceilings = []
    for left, right in zip(knots, knots[1:]):
        x0, y0 = lines[left]
        x1, y1 = lines[right]
        gap0, gap1 = x0 - y0, x1 - y1
        endpoint_best = max(min(x0, y0), min(x1, y1))
        if gap0 * gap1 < 0:
            ratio = gap0 / (gap0 - gap1)
            cross = left + ratio * (right - left)
            value = x0 + ratio * (x1 - x0)
            candidates[cross] = value
            endpoint_best = max(endpoint_best, value)
        ceiling = cell_upper(lines[left], lines[right])
        demand(ceiling == endpoint_best, 'N interval primal/dual mismatch')
        ceilings.append(ceiling)
    # F: net rent >= R(N,L) = R(L,L)+a*(p+r_L)*d(q_L) >= a*p*d(q_L).
    # Each separated term is affine on each closed cell, including low surplus
    # even when it is not concave. Sales are constant past the final atom.
    high_max = max(row[1] for row in f_rows)
    low_max = max(row[2] for row in f_rows)
    n_upper = max(ceilings)
    f_upper = a * high_max + low_max - k
    n_table = {'columns': ['q', 'N_pointwise_upper'], 'rows': [[q, candidates[q]] for q in sorted(candidates)],
               'tail_slope': -c}
    f_table = {'columns': ['q', 'high_surplus', 'low_adjusted_surplus'], 'rows': f_rows,
               'tail_slopes': [-c, -b * c], 'high_max': high_max, 'low_max': low_max,
               'deduction': k, 'bound': f_upper}
    checks.append({'check': 'global bounds over all quantities, rebates and transfers',
                   'closed_quantity_intervals': len(ceilings), 'N_interior_crossings': len(candidates) - len(knots),
                   'N_largest_interval_dual_bound': n_upper, 'F_high_max': high_max, 'F_low_max': low_max,
                   'F_upper': f_upper, 'N_H_L_tail_slopes': [-c, -c, -b * c]})
    return {'N': n_upper, 'F': f_upper}, {'N': n_table, 'F': f_table}


def check_record(regime, rec, model, upper, table, initial, checks):
    fields = ('status', 'termination', 'feasibility', 'incumbent', 'global_upper_bound', 'actions', 'certificate')
    keys(rec, fields, regime + ' result')
    actions = read_actions(rec['actions'], regime)
    obj, detail = evaluate(model, actions)
    demand(obj == upper, f'{regime} feasible profit {obj} differs from independent upper bound {upper}')
    for key, expected in [('incumbent', obj), ('global_upper_bound', upper), ('status', 'optimal'),
                          ('feasibility', 'feasible'), ('termination', 'exact_bound_attained')]:
        match(rec[key], expected, regime + '.' + key)
    cert = rec['certificate']
    table_name = 'quantity_bounds' if regime == 'N' else 'separable_bound'
    keys(cert, ('initial_bound', 'initial_bound_basis', 'primal', table_name), regime + ' certificate')
    match(cert['initial_bound'], initial, regime + ' mean-demand bound')
    demand(upper <= initial, regime + ' upper bound exceeds the independently computed mean-demand cap')
    basis = ('Sales do not exceed conditional mean demand. Production costs are nonnegative. '
             'IR bounds truthful rent below by zero in N and by max(0,k) before cost in F.')
    match(cert['initial_bound_basis'], basis, regime + ' initial bound basis')
    match(cert[table_name], table, regime + '.' + table_name)
    primal = cert['primal']
    keys(primal, set(detail) | {'residuals_float_display'}, regime + ' primal')
    for key, value in detail.items():
        match(primal[key], value, regime + '.' + key)
    residuals = detail['residuals']
    display = primal['residuals_float_display']
    keys(display, residuals, regime + ' residual display')
    for name, v in residuals.items():
        # The author's display is a binary float serialized as shortest decimal.
        # Feasibility above used the full rational value.
        demand(primitive(display[name]) == Q(str(float(v))), regime + ' incorrect float display for ' + name)
    checks.append({'check': regime + ' submitted contract attains independent upper bound',
                   'objective': obj, 'upper_bound': upper, 'exact_gap': upper - obj,
                   'initial_mean_bound': initial, 'table_rows_checked': len(table['rows']),
                   'residuals': residuals, 'signed_payoffs': detail['payoffs_by_contract_then_state'],
                   'sales': detail['sales_by_contract_then_state'], 'tolerance': 0})
    return actions, residuals


def verify(data, sol, raw_size, report):
    checks = report['checks']
    model, knots, index = inspect_instance(data, raw_size, checks)
    keys(sol, ('instance_id', 'status', 'selected_regime', 'objective', 'actions', 'regimes', 'certificate'), 'solution')
    match(sol['instance_id'], data['instance_id'], 'solution instance_id')
    keys(sol['regimes'], ('N', 'F'), 'regimes')
    witnesses(model, knots[-1], checks)
    bounds, tables = global_bounds(model, knots, checks)
    p, c, k, a, laws = model
    cap = p * (a * sales(laws['H'], knots[-1]) + (1 - a) * sales(laws['L'], knots[-1]))
    actions, slacks = {}, {}
    for regime in ('N', 'F'):
        initial = cap if regime == 'N' else cap - k
        actions[regime], slacks[regime] = check_record(regime, sol['regimes'][regime], model,
                                                        bounds[regime], tables[regime], initial, checks)
    margin = bounds['F'] - bounds['N']
    winner = 'F' if margin > 0 else 'N'
    match(sol['status'], 'optimal', 'overall status')
    match(sol['selected_regime'], winner, 'selected regime')
    match(sol['objective'], bounds[winner], 'selected objective')
    match(sol['actions'], actions[winner], 'selected actions')
    match(sol['certificate'], {'arithmetic': 'exact rational for finite laws',
          'comparison': 'Choose F for a certified strict improvement. Choose N at equality.'}, 'comparison certificate')
    if index % 3 == 1:
        demand(margin > 0 and slacks['F']['IC3'] > 0, 'small-cost strict F win or reported slack missing')
    elif index % 3 == 2:
        demand(slacks['N']['IC'] == slacks['N']['IR'] == 0, 'intermediate-cost N crossing not attained')
    else:
        demand(margin < 0 and slacks['N']['IC'] > 0 and slacks['F']['IC3'] == 0,
               'large-cost behavior differs from the claimed fixed-solver menu')
    checks.append({'check': 'endogenous regime comparison and cost-specific incentive behavior',
                   'F_minus_N': margin, 'winner': winner, 'selected_profit': bounds[winner],
                   'N_IC': slacks['N']['IC'], 'N_IR': slacks['N']['IR'], 'F_IC3': slacks['F']['IC3']})


def encode_rational(value):
    if isinstance(value, Q):
        return value.numerator if value.denominator == 1 else str(value)
    raise TypeError(type(value).__name__)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    for flag in ('instance', 'solution', 'output'):
        parser.add_argument('--' + flag, type=Path, required=True)
    args = parser.parse_args()
    report = {'instance_id': None, 'passed': False, 'checks': [], 'limitations': list(LIMITS)}
    try:
        with open(args.instance, 'rb') as stream:
            raw = stream.read(65537)
        demand(len(raw) <= 65536, 'instance exceeds the generated-family 64 KiB limit')
        data = decode(raw)
        demand(isinstance(data, dict) and type(data.get('instance_id')) is str, 'missing string instance_id')
        report['instance_id'] = data['instance_id']
        with open(args.solution, 'rb') as stream:
            sol = decode(stream.read())
        verify(data, sol, len(raw), report)
        report['passed'] = True
    except Exception as error:
        report['checks'].append({'check': 'verification failed', 'error_type': type(error).__name__, 'error': str(error)})
    with open(args.output, 'w', encoding='utf-8') as stream:
        json.dump(report, stream, default=encode_rational, allow_nan=False, indent=2)
        stream.write('\n')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
