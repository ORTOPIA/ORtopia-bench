import argparse
import json
import math
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path


NODE_SCALE = 10**14
REPORT_SCALE = 10**12
SPAN = 20
RELATIVE_DENOMINATOR = 100000


def number(v):
    if type(v) not in (int, Q):
        raise ValueError('expected a finite JSON number')
    return Q(v)


def vector(obj, key, order):
    v = obj[key]
    if not isinstance(v, list) or len(v) != order:
        raise ValueError('wrong vector dimension for ' + key)
    return [number(entry) for entry in v]


def check_derived(doc, a, b, w, r):
    derived = doc.get('derived', {})
    if not isinstance(derived, dict):
        raise ValueError('derived must be an object')
    if 'arrival_rate_law' in derived:
        law = derived['arrival_rate_law']
        if law['family'] != 'gamma_mixture_rate':
            raise ValueError('inconsistent arrival-rate family')
        for key, original in [('a_0', a), ('b_0', b), ('w_0', w)]:
            if vector(law, key, len(w)) != original:
                raise ValueError('inconsistent arrival-rate descriptor')
    if 'reservation_functions' in derived:
        f = derived['reservation_functions']
        if f['family'] != 'exponential' or number(f['r']) != r:
            raise ValueError('inconsistent reservation descriptor')
    mean = sum(wi * ai / bi for ai, bi, wi in zip(a, b, w))
    variance = sum(wi * (ai / bi**2 + (ai / bi - mean)**2) for ai, bi, wi in zip(a, b, w))
    for key, exact in [('mu_0', mean), ('lambda_variance', variance)]:
        if key in derived and abs(number(derived[key]) - exact) > max(1, abs(exact)) / Q(10**12):
            raise ValueError('inconsistent derived moment ' + key)


def pair(v):
    return [v.numerator, v.denominator]


def lower_ticks(v):
    return (v.numerator * REPORT_SCALE) // v.denominator


def upper_ticks(v):
    return -lower_ticks(-v)


def display(ticks):
    whole, rest = divmod(abs(ticks), REPORT_SCALE)
    sign = '-' if ticks < 0 else ''
    return f'{sign}{whole}.{rest:012d}'


def down(v):
    return display(lower_ticks(v))


def up(v):
    return display(upper_ticks(v))


def transcendental_box(v, function):
    if function == 'exp' and v == 0:
        return Q(1), Q(1)
    if function == 'exp' and v <= -64:
        return Q(0), Q(1, 2**64)
    if function == 'ln' and v == 1:
        return Q(0), Q(0)
    with localcontext() as ctx:
        ctx.prec = 48
        rounded = Decimal(v.numerator) / Decimal(v.denominator)
        left = rounded.next_minus()
        right = rounded.next_plus()
        if function == 'exp':
            low, high = left.exp(), right.exp()
        else:
            low, high = left.ln(), right.ln()
        return Q(low.next_minus()), Q(high.next_plus())


def propose_nodes(inventory, shape, start, per_unit):
    # Only the proposal uses binary floating point. Each stored integer fixes an exact knot datum.
    count = SPAN * per_unit
    h = 1.0 / per_unit
    shapes = [float(shape + n) for n in range(inventory)]
    end = float(start + SPAN)
    values = [a / (end * math.e) for a in shapes]
    table = [[None] * (count + 1) for _ in shapes]

    def slopes(s, v):
        result = []
        for n, a in enumerate(shapes):
            m = a / s
            after = v[n + 1] if n + 1 < inventory else 0.0
            result.append(m * (v[n] - after + 1.0 + math.log(v[n] / m)))
        return result

    for k in range(count, -1, -1):
        s = float(start) + k * h
        first = slopes(s, values)
        for n in range(inventory):
            table[n][k] = [round(NODE_SCALE * values[n]), round(NODE_SCALE * first[n])]
        if k:
            second = slopes(s - h / 2, [v - h * f / 2 for v, f in zip(values, first)])
            third = slopes(s - h / 2, [v - h * f / 2 for v, f in zip(values, second)])
            fourth = slopes(s - h, [v - h * f for v, f in zip(values, third)])
            values = [v - h * (f + 2*g + 2*j + t) / 6 for v, f, g, j, t in zip(values, first, second, third, fourth)]
    return table


def product(f, g):
    # Bernstein product on a common unit interval.
    m, n = len(f) - 1, len(g) - 1
    result = []
    for k in range(m + n + 1):
        total = Q(0)
        for i in range(max(0, k - n), min(m, k) + 1):
            total += math.comb(m, i) * math.comb(n, k - i) * f[i] * g[k-i]
        result.append(total / math.comb(m + n, k))
    return result


def elevate(poly, degree):
    extra = degree + 1 - len(poly)
    if extra == 0:
        return poly
    return product(poly, [Q(1)] * (extra + 1))


def cubic(row, k, step):
    v, dv = (Q(i, NODE_SCALE) for i in row[k])
    w, dw = (Q(i, NODE_SCALE) for i in row[k + 1])
    return [v, v + step * dv / 3, w - step * dw / 3, w]


def advantage(p, after, left, step, shape_now):
    derivative = [3 * (p[j + 1] - p[j]) / step for j in range(3)]
    direction = product([left, left + step], derivative)
    return [v - u + t / shape_now for v, u, t in zip(after, p, direction)]


def revenue_polynomial(d):
    low, high = min(d), max(d)
    if low >= 1:
        return d, Q(0)
    if high > 1:
        return d, (1 - low)**2 / 2
    center = (low + high) / 2
    radius = (high - low) / 2
    delta = [v - center for v in d]
    squared = product(delta, delta)
    linear = elevate([1 + v for v in delta], 6)
    el, eh = transcendental_box(center - 1, 'exp')
    mid = (el + eh) / 2
    poly = [mid * (t + u / 2) for t, u in zip(linear, squared)]
    error = radius**3 / 6 + (eh - el) * (1 + radius + radius**2 / 2) / 2
    return poly, error


def certify(table, per_unit, start, shape, inv_e_upper, discount_upper):
    inventory = len(table)
    step = Q(1, per_unit)
    residual_low = residual_high = Q(0)
    for k in range(SPAN * per_unit):
        left = start + k * step
        after = [Q(0)] * 4
        for n in reversed(range(inventory)):
            p = cubic(table[n], k, step)
            a = shape + n
            d = advantage(p, after, left, step, a)
            g, err = revenue_polynomial(d)
            sp = product([left, left + step], p)
            degree = max(len(g), len(sp)) - 1
            numer = [a*v - w for v, w in zip(elevate(g, degree), elevate(sp, degree))]
            residual_low = min(residual_low, min(Q(0), min(numer) - a * err) / left)
            residual_high = max(residual_high, max(Q(0), max(numer) + a * err) / left)
            after = p
    end = start + SPAN
    boundary_loss = boundary_gain = Q(0)
    for n, row in enumerate(table):
        terminal = Q(row[-1][0], NODE_SCALE)
        boundary_loss = max(boundary_loss, terminal)
        boundary_gain = max(boundary_gain, (shape + n) * inv_e_upper / end - terminal)
    initial = Q(table[0][0][0], NODE_SCALE)
    lower = initial + residual_low - discount_upper * boundary_loss
    upper = initial + residual_high + discount_upper * boundary_gain
    details = {
        'coordinate': 's = alpha * b_current[first_active_index_zero_based]',
        's_start_fraction': pair(start), 's_end_fraction': pair(end),
        'cells_per_unit_s': per_unit, 'integer_scale': NODE_SCALE,
        'interpolation': 'Uniform cubic Hermite. Rows are indexed by sale count n, columns by increasing knot. Each entry divided by integer_scale gives [P_n, dP_n/ds]. The depletion polynomial is identically zero.',
        'knot_data': table, 'residual_lower': down(residual_low),
        'residual_upper': up(residual_high), 'boundary_discount_upper': up(discount_upper),
        'discounted_boundary_loss_upper': up(discount_upper * boundary_loss),
        'discounted_boundary_gain_upper': up(discount_upper * boundary_gain),
        'greedy_return_lower_in_price_units': down(lower),
        'global_value_upper_in_price_units': up(upper)
    }
    return lower, upper, details


def evaluate(poly, t):
    while len(poly) > 1:
        poly = [(1-t)*u + t*v for u, v in zip(poly, poly[1:])]
    return poly[0]


def feedback_price(inventory_now, s, inventory_initial, start, shape, r, fit):
    # None encodes the prescribed infinite price. s is the normalized current active rate.
    if inventory_now == 0:
        return None
    if fit is None or inventory_now > inventory_initial or s < start or s >= start + SPAN:
        return r
    n = inventory_initial - inventory_now
    per_unit = fit['cells_per_unit_s']
    position = (s - start) * per_unit
    k = math.floor(position)
    step = Q(1, per_unit)
    table = fit['knot_data']
    p = cubic(table[n], k, step)
    after = cubic(table[n+1], k, step) if inventory_now > 1 else [Q(0)] * 4
    d = advantage(p, after, start + k*step, step, shape + n)
    return r * max(Q(0), 1 - evaluate(d, position - k))


def solve_compatible(case_id, inventory, alpha, shape, rate, active_index, r):
    start = alpha * rate
    m = shape / start
    inv_e_upper = transcendental_box(Q(-1), 'exp')[1]
    discount_upper = transcendental_box(Q(-SPAN), 'exp')[1]
    witness = m / (3 + (1 + 1/shape)*m)
    static_upper = m * inv_e_upper
    best_lower, best_upper = witness, static_upper
    best_fit = None
    use_greedy = False
    for per_unit in (16, 32, 64, 128):
        if SPAN * per_unit * inventory > 16000:
            break
        try:
            table = propose_nodes(inventory, shape, start, per_unit)
        except (ValueError, OverflowError, ZeroDivisionError):
            continue
        gl, gu, fit = certify(table, per_unit, start, shape, inv_e_upper, discount_upper)
        lower, upper = max(witness, gl), min(static_upper, gu)
        if upper < lower:
            raise ArithmeticError('incompatible verified value bounds')
        if upper - lower < best_upper - best_lower:
            best_lower, best_upper = lower, upper
            best_fit, use_greedy = fit, gl >= witness
        if best_upper - best_lower <= best_lower / RELATIVE_DENOMINATOR:
            break
    selected_fit = best_fit if use_greedy else None
    price = feedback_price(inventory, start, inventory, start, shape, r, selected_fit)
    lo = lower_ticks(r * best_lower)
    hi = upper_ticks(r * best_upper)
    price_low = max(r, r * transcendental_box(m / best_upper, 'ln')[0])
    price_high = r * transcendental_box(m / best_lower, 'ln')[1]
    actions = {
        'type': 'greedy_cubic_feedback' if use_greedy else 'constant_positive_inventory_price',
        'at_zero_inventory': '+infinity', 'initial_price_fraction': pair(price),
        'r_fraction': pair(r), 'alpha_fraction': pair(alpha), 'initial_active_shape_fraction': pair(shape),
        'initial_inventory': inventory, 'first_active_index_zero_based': active_index,
        'default_positive_inventory_price_fraction': pair(r)
    }
    if use_greedy:
        actions['rule'] = 'For 1 <= x <= initial_inventory and s_start <= s < s_end, put n=initial_inventory-x and use the certificate value_polynomials. Charge r*max(0,1-P_(n+1)(s)+P_n(s)-s*P_n\'(s)/(initial_active_shape+n)). Use the default positive-inventory price elsewhere.'
    certificates = {
        'objective_lower_bound': display(lo), 'objective_upper_bound': display(hi),
        'policy_absolute_optimality_gap_upper': display(hi - lo),
        'optimal_initial_price_interval': [down(price_low), up(price_high)],
        'relative_gap_target': '0.00001',
        'reported_relative_gap_target_met': lo > 0 and RELATIVE_DENOMINATOR * (hi - lo) <= lo,
        'constant_r_policy_lower_bound': down(r*witness), 'static_global_upper_bound': up(r*static_upper),
        'number_encoding': 'Bound strings are outward-rounded decimals. Fractions are [numerator, denominator]. Polynomial values and residuals use revenue units of r and time units of 1/alpha.'
    }
    if best_fit is not None:
        certificates['value_polynomials'] = best_fit
    return {'instance_id': case_id, 'status': 'certified_global_value_and_policy_gap', 'actions': actions, 'certificates': certificates}


def stock_quote_menu(ticks,scale):
    """Two permissible quotes per stock level, ordered from lower to higher price."""
    import numpy as np
    levels=np.arange(1,len(ticks)+1,dtype=np.int64)
    # Compare the continuous Bellman proposal with a 20% markdown or a 25% markup.
    # Alternating comparison directions lets both sides of that proposal be tried.
    comparison=np.where(levels%2==0,np.maximum(scale,(4*ticks+2)//5),(5*ticks+2)//4)
    comparison=np.where(comparison==ticks,comparison+scale//4,comparison)
    return np.column_stack((np.minimum(ticks,comparison),np.maximum(ticks,comparison)))


def optimize_stock_occupancy(ticks,normalized_rate,price_scale,remaining_seconds):
    """Optimize a restricted price menu under a known rate, a feasible-policy construction stage."""
    import gurobipy as gp
    import numpy as np
    import time
    n=len(ticks)
    menu=stock_quote_menu(ticks,price_scale)
    quotes=menu/price_scale
    hazard=normalized_rate*np.exp(-quotes)
    discounted=hazard/(1+hazard)
    rewards=discounted*quotes
    # One inbound row at the lowest stock and one in/out pair at every later stock.
    rows=np.empty(4*n-2,dtype=np.int32)
    data=np.empty(4*n-2,dtype=np.float64)
    pointers=2*np.arange(2*n+1,dtype=np.int32)-2
    pointers[:2]=(0,1)
    rows[:2]=0;data[:2]=1.
    if n>1:
        lower=np.repeat(np.arange(n-1,dtype=np.int32),2)
        rows[2::2]=lower;rows[3::2]=lower+1
        data[2::2]=-discounted.ravel()[2:];data[3::2]=1.
    # A feasible stationary basis can start with the Newton proposal. Deliberately
    # use the comparison quote at a spaced subset, so the LP must improve its policy.
    warm=(menu[:,1]==ticks).astype(np.int32)
    warm[np.arange(0,n,max(1,n//13),dtype=np.int32)]^=1
    basis=np.full((n,2),-1,dtype=np.int32)
    basis[np.arange(n),warm]=0
    started=time.monotonic()
    with gp.Env(params={'OutputFlag':0}) as env,gp.loadModel(
            env=env,name='discounted_stock_price_choice',numvars=2*n,numconstrs=n,
            modelsense=gp.GRB.MAXIMIZE,obj=rewards.ravel(),sense=np.full(n,b'='),rhs=np.ones(n),
            constr_csc=(data,rows,pointers)) as model:
        model.Params.Threads=1;model.Params.Presolve=0;model.Params.Method=0
        model.Params.TimeLimit=max(.01,remaining_seconds-(time.monotonic()-started))
        model.Params.OptimalityTol=1e-8;model.Params.FeasibilityTol=1e-8
        model.setAttr('VBasis',basis.ravel());model.setAttr('CBasis',np.full(n,-1,dtype=np.int32))
        model.optimize()
        if model.Status!=gp.GRB.OPTIMAL:raise ValueError('Discounted price-menu LP status '+str(model.Status))
        occupancy=np.asarray(model.getAttr('X')).reshape(n,2)
        chosen=np.argmax(occupancy,axis=1);indices=np.arange(n)
        if np.min(occupancy[indices,chosen])<.99 or np.max(np.abs(occupancy[indices,1-chosen]))>1e-6:
            raise ValueError('A deterministic positive-occupancy policy could not be extracted')
        residual=occupancy.sum(axis=1)-1.
        residual[:-1]-=np.sum(occupancy[1:]*discounted[1:],axis=1)
        # Reachability and an independently evaluated Bellman maximum at every inventory.
        previous=0.;total_value=0.;bellman_residual=0.;minimum_margin=float('inf')
        for reward,flow,k in zip(rewards,discounted,chosen):
            value=reward[k]+flow[k]*previous
            alternative=reward[1-k]+flow[1-k]*previous
            bellman_residual=max(bellman_residual,alternative-value)
            minimum_margin=min(minimum_margin,value-alternative)
            previous=value;total_value+=value
        discrepancy=abs(total_value-model.ObjVal)/max(1.,abs(total_value))
        if bellman_residual>1e-6 or np.max(np.abs(residual))>2e-6 or discrepancy>1e-8:
            raise ValueError('Occupancy primal/dual pricing verification failed')
        native=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,
                    status='OPTIMAL',raw_status=model.Status,objective=model.ObjVal,runtime_seconds=model.Runtime,
                    simplex_iterations=model.IterCount,optimizer_peak_allocated_gb=model.MaxMemUsed,
                    model_scope='known lower arrival rate; optimize one of two genuine quotes at every stock level along one discounted inventory chain',
                    physical_policy_controls=n,low_quote_choices=int(np.sum(chosen==0)),high_quote_choices=int(np.sum(chosen==1)),
                    warm_basis_quotes_changed=int(np.count_nonzero(warm!=chosen)),maximum_flow_residual=float(np.max(np.abs(residual))),
                    bellman_improvement_residual=bellman_residual,smallest_rejected_quote_margin=minimum_margin,
                    weighted_value_relative_error=discrepancy,initial_inventory_menu_value=previous)
    return menu[indices,chosen],native


def stock_solution(case_id, inventory, alpha, shape, rate, r, *, occupancy=False, limit=3600):
    from publication_check import PRICE_SCALE, POLICY_NAME, BAND, stock_bounds
    import numpy as np
    import zlib, base64
    normalized = float(shape*(1-BAND)/(alpha*rate))
    log_rate = math.log(normalized)-1
    ticks = np.empty(inventory, dtype=np.int64)
    value, increment = 0.0, max(1.0,log_rate)
    for k in range(inventory):
        # Known-rate Bellman equation y+log(y)=previous+log(lambda/(alpha*e)).
        # Only the proposed prices use floats. Every submitted integer is
        # subsequently evaluated against the unreduced Bayesian objective.
        for _ in range(10):
            level = value+increment
            correction = (increment+math.log(level)-log_rate)/(1+1/level)
            increment -= correction
            if abs(correction)<1e-13:
                break
        ticks[k] = round(PRICE_SCALE*(1+increment))
        value += increment
    native=None
    if occupancy:
        ticks,native=optimize_stock_occupancy(ticks,normalized,PRICE_SCALE,limit)
    deltas = ticks.copy()
    deltas[1:] -= ticks[:-1]
    data = base64.b64encode(zlib.compress(deltas.astype('<i8').tobytes(),9)).decode('ascii')
    lower,upper = stock_bounds(ticks, alpha,r,shape,rate)
    lo,hi = lower_ticks(lower),upper_ticks(upper)
    m = shape/(alpha*rate)
    result = dict(instance_id=case_id, status='certified_global_value_and_policy_gap',
                actions=dict(type=POLICY_NAME, encoding='base64_zlib_little_endian_int64_first_differences',
                            price_ticks=data,price_scale=PRICE_SCALE,initial_inventory=inventory,
                            initial_price_fraction=pair(r*int(ticks[-1])/PRICE_SCALE),
                            at_zero_inventory='+infinity',above_initial_inventory='r'),
                certificates=dict(objective_lower_bound=display(lo),objective_upper_bound=display(hi),
                    policy_absolute_optimality_gap_upper=display(hi-lo),relative_gap_target='0.00001',
                    reported_relative_gap_target_met=lo>0 and (hi-lo)*100000<=lo,
                    optimal_initial_price_interval=[down(r*max(1,transcendental_box(r*m/upper,'ln')[0])),
                                                  up(r*transcendental_box(r*m/lower,'ln')[1])]))


    if native is not None:result['solver_metadata']={'optimizer_model':native}
    return result


def solve(doc, case_id, limit=3600):
    inventory, order = doc['x_0'], doc['K']
    if type(inventory) is not int or inventory < 0 or type(order) is not int or order < 1:
        raise ValueError('invalid inventory or mixture order')
    a, b, w = (vector(doc, key, order) for key in ('a_0', 'b_0', 'w_0'))
    alpha = number(doc['alpha'])
    if min(a) <= 0 or min(b) <= 0 or alpha <= 0 or min(w) < 0 or sum(w) != 1:
        raise ValueError('invalid Gamma prior, weight normalization, or discount')
    if inventory == 0:
        return {'instance_id': case_id, 'status': 'exact_stockout', 'actions': {'at_zero_inventory': '+infinity'}, 'certificates': {'objective_lower_bound': '0', 'objective_upper_bound': '0', 'reason': 'The initial stockout time is zero.'}}
    if doc['F']['family'] != 'exponential':
        return {'instance_id': case_id, 'status': 'unsupported_reservation_distribution_encoding', 'actions': None, 'certificates': {}}
    r = number(doc['F']['r'])
    if r <= 0:
        raise ValueError('reservation mean must be positive')
    check_derived(doc, a, b, w, r)
    active = [i for i in range(order) if w[i] > 0]
    first = active[0]
    for j in active[1:]:
        if (a[first], b[first]) != (a[j], b[j]):
            exposure = 0 if a[first]/b[first] != a[j]/b[j] else 1
            means = [a[i] / (b[i] + exposure) for i in (first, j)]
            return {
                'instance_id': case_id, 'status': 'conflicting_printed_no_sale_dynamics', 'actions': None,
                'certificates': {'price': 0, 'sales': 0, 'exposure': exposure,
                    'positive_weight_indices_zero_based': [first, j], 'conditional_component_means': [pair(v) for v in means],
                    'reason': 'At zero price the two printed drifts have opposite signs. Both components have positive posterior weight over this finite no-sale interval and their means differ, so at least one drift is nonzero.'}
            }
    if doc.get('metadata',{}).get('policy_coordinates')=='independent quote for each remaining physical stock':
        return stock_solution(case_id,inventory,alpha,a[first],b[first],r,
                              occupancy=doc['metadata'].get('pricing_subproblem')=='two_price_discounted_occupancy_v1',limit=limit)
    return solve_compatible(case_id, inventory, alpha, a[first], b[first], first, r)


def reject_constant(token):
    raise ValueError('nonfinite numeric token ' + token)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--time-limit',type=int,default=3600)
    args = parser.parse_args()
    if not 0<args.time_limit<=3600:parser.error('time limit must be in (0,3600]')
    case_id = None
    try:
        with args.instance.open(encoding='utf-8') as stream:
            doc = json.load(stream, parse_float=Q, parse_constant=reject_constant)
        if not isinstance(doc, dict):
            raise ValueError('expected an instance object')
        case_id = doc.get('instance_id') or doc.get('metadata', {}).get('instance_id')
        if not isinstance(case_id, str) or not case_id:
            case_id = None
            raise ValueError('missing string instance_id')
        result = solve(doc, case_id, args.time_limit)
    except (KeyError, TypeError, ValueError, AttributeError) as error:
        result = {'instance_id': case_id, 'status': 'invalid_input', 'actions': None, 'certificates': {'reason': str(error)}}
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(result, stream, ensure_ascii=False, allow_nan=False, separators=(',', ':'))
        stream.write('\n')


if __name__ == '__main__':
    main()
