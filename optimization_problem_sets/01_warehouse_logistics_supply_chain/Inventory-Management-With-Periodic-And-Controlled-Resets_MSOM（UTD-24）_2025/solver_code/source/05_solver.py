import argparse
import json
from fractions import Fraction as F
from itertools import product
from math import gcd


ZERO = F(0)
ONE = F(1)


def number(x):
    if type(x) not in (int, str, F):
        raise ValueError('Expected an exact rational number')
    a = F(x)
    if a < 0:
        raise ValueError('Expected a nonnegative quantity')
    return a


def integer(x):
    if type(x) is not int or x < 0:
        raise ValueError('Expected a nonnegative integer')
    return x


def finite_constant(s):
    raise ValueError('Nonfinite JSON constant ' + s)


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


class Model:
    def __init__(self, data):
        self.k = integer(data['k'])
        self.t0 = integer(data['t0'])
        self.x0 = number(data['x0'])
        self.C = number(data['capacity'])
        self.gamma = number(data['gamma'])
        self.cu = number(data['c_u'])
        self.cr = number(data['c_r'])
        self.p = number(data['p'])
        if self.k < 1 or self.t0 > self.k or self.gamma >= 1:
            raise ValueError('Require k >= 1, t0 <= k and gamma < 1')
        if not isinstance(data['q'], list) or len(data['q']) != self.k:
            raise ValueError('Supply exactly q(0) through q(k-1)')
        self.q = [number(a) for a in data['q']]
        if self.q != sorted(self.q):
            raise ValueError('Health costs must be nondecreasing')
        if not isinstance(data['demand'], list) or not data['demand']:
            raise ValueError('Supply a nonempty finite demand law')
        self.d = [number(row['d']) for row in data['demand']]
        self.prob = [number(row['prob']) for row in data['demand']]
        if self.d != sorted(set(self.d)):
            raise ValueError('Demand atoms must be strictly increasing')
        if min(self.prob) <= 0 or sum(self.prob) != 1:
            raise ValueError('Masses must be positive and sum to one')
        self.mean = sum(d * w for d, w in zip(self.d, self.prob))
        self.benchmark = (self.C == 1 and self.k == 2 and self.gamma == F(1, 2)
                          and self.cu == 1 and self.cr == F(1, 2) and self.p == 6
                          and self.q == [1, 2] and self.d == [0, 2]
                          and self.prob == [F(1, 2), F(1, 2)])
        self.build_mesh()

    def build_mesh(self):
        if self.C == 0:
            self.step = ZERO
            grid = [ZERO]
        else:
            lengths = [self.C] + [d for d in self.d if 0 < d < self.C]
            den = 1
            for length in lengths:
                den = den // gcd(den, length.denominator) * length.denominator
            divisor = 0
            for length in lengths:
                divisor = gcd(divisor, int(den * length))
            self.step = F(divisor, den)
            grid = [i * self.step for i in range(int(self.C / self.step) + 1)]
        points = set(grid)
        starts = [self.x0]
        if self.benchmark:
            starts.extend([F(3, 4), F(7, 15)])
        for x in starts:
            if x <= self.C:
                while x > 0 and x not in points:
                    points.add(x)
                    x -= self.step
        self.x = sorted(points)
        self.index = {x: i for i, x in enumerate(self.x)}
        self.base = {self.index[x] for x in grid}
        self.children = [[self.index[max(z - d, ZERO)] for d in self.d]
                         for z in self.x]
        self.immediate = []
        for q in self.q:
            charges = []
            for z in self.x:
                charge = sum(w * (self.p * max(d - z, ZERO) + q * min(z, d))
                             for d, w in zip(self.d, self.prob))
                charges.append(self.cu * z + charge)
            self.immediate.append(charges)


def sweep(m, trial):
    # A row holds value at trial, stop decision, and best target index if operating.
    n = len(m.x)
    layers = [None] * (m.k + 1)
    layers[m.k] = [(m.cr * x + trial, 1, None) for x in m.x]
    slopes = [ONE] * n
    fresh = None
    for t in range(m.k - 1, -1, -1):
        h = []
        h_slope = []
        for i, children in enumerate(m.children):
            future = sum(w * layers[t + 1][j][0] for w, j in zip(m.prob, children))
            beta = sum(w * slopes[j] for w, j in zip(m.prob, children))
            h.append(m.immediate[t][i] + m.gamma * future)
            h_slope.append(m.gamma * beta)
        current = [None] * n
        new_slopes = [None] * n
        best_endpoint = None
        for i in range(n - 1, -1, -1):
            if i in m.base and (best_endpoint is None or h[i] <= h[best_endpoint]):
                best_endpoint = i
            j = i if h[i] <= h[best_endpoint] else best_endpoint
            keep = h[j] - m.cu * m.x[i]
            if t == 0 and i == 0:
                fresh = (keep, h_slope[j], j)
            stop = m.cr * m.x[i] + trial
            if stop < keep:
                current[i] = (stop, 1, j)
                new_slopes[i] = ONE
            else:
                current[i] = (keep, 0, j)
                new_slopes[i] = h_slope[j]
        layers[t] = current
        slopes = new_slopes
    return fresh, layers


def close_cycle(m):
    trial = m.p * m.mean / (1 - m.gamma)
    lower = ZERO
    trace = []
    while True:
        (value, beta, target), layers = sweep(m, trial)
        residual = trial - value
        check(0 <= beta <= m.gamma and residual >= 0, 'Invalid cycle slope or upper bound')
        intercept = value - beta * trial
        upper = intercept / (1 - beta)
        lower = max(lower, trial - residual / (1 - m.gamma))
        check(lower <= upper <= trial, 'Invalid fixed point enclosure')
        trace.append({'iteration': len(trace) + 1, 'trial': trial,
                      'F_at_trial': value, 'trial_minus_F': residual,
                      'cycle_cost_before_continuation': intercept,
                      'expected_discount_to_first_reset': beta,
                      'fresh_purchase': m.x[target], 'lower_bound': lower,
                      'repeated_cycle_upper_bound': upper})
        if residual == 0:
            return trial, target, layers, trace
        check(upper < trial, 'Cycle improvement failed to decrease the upper bound')
        trial = upper


def audit(m, v, root_target, layers):
    # Compute order costs again using the printed positive and negative parts.
    direct = []
    for t in range(m.k):
        layer = []
        for z in m.x:
            cost = m.cu * z
            for d, w in zip(m.d, m.prob):
                diff = z - d
                y = max(diff, ZERO)
                following = layers[t + 1][m.index[y]][0]
                cost += w * (-m.p * min(diff, ZERO) + m.q[t] * (z - y)
                             + m.gamma * following)
            layer.append(cost)
        direct.append(layer)
    fresh_min = min(direct[0][i] for i in m.base)
    optimal_error = abs(v - fresh_min)
    action_error = abs(v - direct[0][root_target])
    comparisons = len(m.base)
    table = []
    for t, layer in enumerate(layers):
        rows = []
        for i, (value, reset, j) in enumerate(layer):
            x = m.x[i]
            reset_cost = m.cr * x + fresh_min
            keep = None
            optimum = reset_cost
            if t < m.k:
                candidates = [s for s in m.base if s >= i]
                if i not in m.base:
                    candidates.append(i)
                comparisons += len(candidates)
                keep = min(direct[t][s] for s in candidates) - m.cu * x
                optimum = min(keep, reset_cost)
                check(j in candidates and direct[t][j] - m.cu * x == keep,
                      'Stored operating target failed exact minimization')
            else:
                check(reset == 1, 'Compulsory reset missing')
            if reset:
                z = m.x[root_target]
                u = z
                selected = m.cr * x + direct[0][root_target]
            else:
                z = m.x[j]
                u = z - x
                selected = direct[t][j] - m.cu * x
            check(0 <= u and z <= m.C, 'Purchase violates capacity')
            optimal_error = max(optimal_error, abs(value - optimum))
            action_error = max(action_error, abs(value - selected))
            rows.append([value, reset, u, z, keep, reset_cost])
        table.append(rows)
    check(optimal_error == 0 and action_error == 0, 'Bellman certificate failed')
    return {'inventory_levels_in_row_order': m.x,
            'columns': ['J', 'r', 'u', 'z', 'minimum_keep_cost', 'minimum_reset_cost'],
            'rows_by_age_starting_at_zero': table,
            'fresh_and_keep_targets_compared': comparisons,
            'max_absolute_Bellman_residual': optimal_error,
            'max_absolute_selected_action_residual': action_error,
            'arithmetic': 'Exact fractions. A null keep cost means age k forces a reset.'}


def decision(m, v, root_target, layers, x, t, fresh=False):
    if fresh:
        value, r, j = v, 0, root_target
    elif x > m.C:
        value, r, j = m.cr * x + v, 1, root_target
    else:
        value, r, j = layers[t][m.index[x]]
        if r:
            j = root_target
    tau = t * (1 - r)
    xi = x * (1 - r)
    z = m.x[j]
    u = z - xi
    purchase_cost = m.cu * u
    purge_cost = m.cr * x * r
    check(0 <= u <= m.C - xi and tau + 1 <= m.k, 'Infeasible physical action')
    stage_mean = ZERO
    future_mean = ZERO
    outcomes = []
    for d, w in zip(m.d, m.prob):
        y = max(z - d, ZERO)
        shortage = max(d - z, ZERO)
        consumption = z - y
        stage = purchase_cost + purge_cost + m.p * shortage + m.q[tau] * consumption
        next_value = layers[tau + 1][m.index[y]][0]
        stage_mean += w * stage
        future_mean += w * next_value
        outcomes.append({'demand': d, 'prob': w, 'next_x': y, 'next_t': tau + 1,
                         'shortage': shortage, 'consumption': consumption,
                         'shortage_cost': m.p * shortage, 'health_cost': m.q[tau] * consumption,
                         'stage_cost': stage, 'next_value': next_value})
    check(stage_mean + m.gamma * future_mean == value, 'Physical action value mismatch')
    return {'x': x, 't': t, 'value': value, 'r': r, 'xi': xi, 'tau': tau,
            'u': u, 'z': z, 'purchase_cost': purchase_cost, 'purge_cost': purge_cost,
            'expected_stage_cost': stage_mean, 'discounted_expected_next_value': m.gamma * future_mean,
            'outcomes': outcomes}


def benchmark_check(m, v, root_target, layers, certificate, initial_value):
    # Enumerate all cycle trees on the sufficient endpoint targets of the benchmark.
    # Each yielded pair is the expected discounted cost and continuation coefficient.
    def plans(x, t, must_operate):
        if not must_operate:
            yield m.cr * x, ONE
        if t == m.k or x > m.C:
            return
        for z in sorted({x, m.C}):
            cost = m.cu * (z - x)
            branches = []
            for d, w in zip(m.d, m.prob):
                cost += w * (m.p * max(d - z, ZERO) + m.q[t] * min(z, d))
                branches.append(list(plans(max(z - d, ZERO), t + 1, False)))
            for choices in product(*branches):
                later = sum(w * pair[0] for w, pair in zip(m.prob, choices))
                beta = sum(w * pair[1] for w, pair in zip(m.prob, choices))
                yield cost + m.gamma * later, m.gamma * beta

    roots = list(plans(ZERO, 0, True))
    first = list(plans(m.x0, m.t0, False))
    enum_v = min(a / (1 - b) for a, b in roots)
    enum_initial = min(a + b * enum_v for a, b in first)
    check(enum_v == v == F(177, 20) and enum_initial == initial_value,
          'Benchmark enumeration or analytic fresh value disagrees')
    fresh = decision(m, v, root_target, layers, ZERO, 0, True)
    empty = decision(m, v, root_target, layers, ZERO, 1)
    full = decision(m, v, root_target, layers, ONE, 1)
    partial = decision(m, v, root_target, layers, F(3, 4), 1)
    terminal = decision(m, v, root_target, layers, ONE, 2)
    check(fresh['u'] == 1 and empty['r'] == 1 and full['r'] == 0 and full['u'] == 0,
          'Benchmark fresh or age-one action disagrees')
    check(partial['r'] == 0 and partial['u'] == F(1, 4) and partial['value'] == F(44, 5),
          'Benchmark partial-inventory decision disagrees')
    crossing = F(7, 15)
    tie = certificate['rows_by_age_starting_at_zero'][1][m.index[crossing]]
    check(tie[4] == tie[5] == v + crossing / 2, 'Benchmark tie disagrees')
    first_zero = fresh['outcomes'][0]
    second_zero = full['outcomes'][0]
    path_mass = first_zero['prob'] * second_zero['prob']
    check((first_zero['next_x'], first_zero['next_t']) == (1, 1)
          and (second_zero['next_x'], second_zero['next_t']) == (1, 2)
          and path_mass == F(1, 4) and terminal['r'] == 1 and terminal['purge_cost'] == F(1, 2),
          'Benchmark forced-purge path disagrees')
    return {'analytic_fresh_value': F(177, 20), 'enumerated_fresh_value': enum_v,
            'fresh_trees_enumerated': len(roots), 'enumerated_initial_value': enum_initial,
            'initial_trees_enumerated': len(first), 'age_one_empty': empty,
            'age_one_full': full, 'age_one_partial': partial,
            'age_one_crossing': {'x': crossing, 'keep_cost': tie[4], 'reset_cost': tie[5]},
            'two_zero_demands_probability': path_mass, 'action_after_two_zeros': terminal}


def solve(name, m):
    v, root_target, layers, trace = close_cycle(m)
    certificate = audit(m, v, root_target, layers)
    fresh = decision(m, v, root_target, layers, ZERO, 0, True)
    initial = decision(m, v, root_target, layers, m.x0, m.t0)
    n = len(m.x)
    atoms = len(m.d)
    upper_initial = m.cr * m.x0 + m.p * m.mean / (1 - m.gamma)
    check(initial['value'] <= upper_initial, 'Initial value exceeds the daily-flush bound')
    result = {
        'instance_id': name, 'status': 'optimal',
        'objective': initial['value'], 'fresh_value': v,
        'initial_bounds': [initial['value'], initial['value']], 'fresh_bounds': [v, v],
        'daily_flush_zero_purchase_initial_bound': upper_initial,
        'initial_decision': initial, 'fresh_decision': fresh,
        'dimensions': {'capacity': m.C, 'k': m.k, 'demand_atoms': atoms,
                       'q_entries': len(m.q), 'mesh_spacing': m.step,
                       'regular_mesh_endpoints': len(m.base), 'inventory_levels': n,
                       'off_mesh_levels_within_capacity': n - len(m.base),
                       'age_layers': m.k + 1, 'states_in_table': (m.k + 1) * n,
                       'initial_state_above_capacity': m.x0 > m.C,
                       'compulsory_reset_rows': n, 'target_costs_per_sweep': m.k * n,
                       'target_demand_branches_per_sweep': m.k * n * atoms,
                       'cycle_iterations': len(trace)},
        'cycle_iteration_trace': trace, 'certificate': certificate,
        'policy_interpretation': 'At the current age and inventory, take r and then purchase u. Each outcome of that common action goes to (max(z-d,0),tau+1). Every reset row includes the fresh purchase. Following the table covers every reachable state after the initial decision.',
        'scope': 'Finite rational i.i.d. demand, continuous purchases, full discounted horizon. Grid endpoints and the exact current inventory suffice by cellwise concavity. The starting state is an instance argument of J.'}
    if m.benchmark:
        result['benchmark_validation'] = benchmark_check(m, v, root_target, layers, certificate, initial['value'])
    return result


def exact_json(value):
    if isinstance(value, F):
        return str(value)
    raise TypeError('Unexpected output type')


def mesh_inventory(data):
    """The exact lot mesh plus the starting inventory's half-lot coset."""
    import numpy as np
    from math import lcm, gcd
    from functools import reduce
    F = __import__("fractions").Fraction
    cap, initial = F(data["capacity"]), F(data["x0"])
    demand = [F(a["d"]) for a in data["demand"]]
    mass = [F(a["prob"]) for a in data["demand"]]
    k = data["k"]
    age = data["t0"]
    q = list(map(F,data["q"]))
    gamma, cu, cr, penalty = map(F,(data["gamma"],data["c_u"],data["c_r"],data["p"]))
    if not (type(k) is int and k>=1 and type(age) is int and 0<=age<=k and
            len(q)==k and q==sorted(q) and min(q)>=0 and 0<=gamma<1 and
            min(cu,cr,penalty)>=0 and 0<=initial<=cap and cap>0 and
            demand==sorted(set(demand)) and min(demand)>=0 and min(mass)>0 and sum(mass)==1):
        raise ValueError("Invalid finite reset-inventory input")
    basis=[cap]+[d for d in demand if 0<d<cap]
    den=lcm(*(x.denominator for x in basis))
    step=F(reduce(gcd,(int(x*den) for x in basis)),den)
    half=step/2
    if any((x/half).denominator!=1 for x in demand+[initial]):
        raise ValueError("This packed backend requires the initial state and atoms on the half-lot mesh")
    n=int(cap/half)+1
    indices=np.arange(n,dtype=np.int64)
    current=int(initial/half)
    mask=((indices%2)==0) | (((current%2)==1) & (indices<=current))
    endpoints=np.flatnonzero(mask)
    slots=indices.astype(object)
    atoms=[int(x/half) for x in demand]
    weights_den=lcm(*(w.denominator for w in mass))
    weights=[int(w*weights_den) for w in mass]
    children=[np.maximum(0,indices-d) for d in atoms]
    if any(not np.all(mask[child[endpoints]]) for child in children):
        raise ValueError("The marked inventory mesh must contain every positive-mass successor")
    mean=sum(w*d for w,d in zip(mass,demand))
    return dict(np=np,F=F,half=half,q=q,gamma=gamma,cu=cu,cr=cr,penalty=penalty,
                atoms=atoms,weights=weights,wd=weights_den,children=children,x=slots,
                indices=indices,endpoints=endpoints,current=current,age=age,k=k,n=n,mean=mean)


def inventory_layer(g,t,next_values,next_den):
    """Integer numerators of order, keep, and purge costs with a single denominator."""
    from math import lcm
    x=g["x"];half=g["half"];gamma=g["gamma"];wp=g["wd"];q=g["q"][t]
    coeffs=[half*g["cu"],half*g["cr"],half*g["penalty"]/wp,half*q/wp,gamma/(next_den*wp)]
    den=lcm(*(v.denominator for v in coeffs))
    buy,discard,short,hold,discount=(int(v*den) for v in coeffs)
    base=x*buy
    h=base.copy()
    for d,w,child in zip(g["atoms"],g["weights"],g["children"]):
        lost=g["np"].maximum(d-g["indices"],0).astype(object)
        consumed=g["np"].minimum(g["indices"],d).astype(object)
        h+=w*(short*lost+hold*consumed+discount*next_values[child])
    return den,h,base,x*discard


def inventory_terminal(g,trial):
    from math import lcm
    unit=g["cr"]*g["half"]
    den=lcm(unit.denominator,trial.denominator)
    return g["x"]*int(unit*den)+int(trial*den),den


def inventory_sweep(g,trial,save=False):
    from math import lcm
    np=g["np"];F=g["F"];ix=g["indices"];gamma=g["gamma"]
    values,den=inventory_terminal(g,trial)
    initial=F(int(values[g["current"]]),den) if g["age"]==g["k"] else None
    slopes=np.ones(g["n"],dtype=object);sd=1
    choices={}
    for t in reversed(range(g["k"])):
        dh,h,buy,discard=inventory_layer(g,t,values,den)
        den=lcm(dh,trial.denominator)
        mult=den//dh
        h*=mult;buy*=mult;reset=discard*mult+int(trial*den)
        evens=h[::2];mins=np.minimum.accumulate(evens[::-1])[::-1]
        best_even=2*np.minimum.accumulate(np.where(evens==mins,ix[::2]//2,len(evens))[::-1])[::-1]
        best=best_even[(ix+1)//2]
        target=np.where(h<=h[best],ix,best)
        keep=h[target]-buy
        stop=reset<keep
        values=np.where(stop,reset,keep)
        slope_multiplier=gamma.numerator
        next_sd=sd*g["wd"]*gamma.denominator
        cont=np.zeros(g["n"],dtype=object)
        for w,child in zip(g["weights"],g["children"]):
            cont+=w*slopes[child]
        cont*=slope_multiplier
        slopes=np.where(stop,next_sd,cont[target])
        sd=next_sd
        if save:choices[t]=np.where(stop,-1,target)[g["endpoints"]].astype("<i4")
        if t==0:
            root=int(best_even[0])
            return F(int(h[root]),den),F(int(cont[root]),sd),root,F(int(values[g["current"]]),den) if g["age"]==0 else initial,choices
        if t==g["age"]:initial=F(int(values[g["current"]]),den)


def solve_inventory_mesh(data):
    import base64
    import zlib
    g=mesh_inventory(data)
    trial=g["penalty"]*g["mean"]/(1-g["gamma"])
    passes=0
    while True:
        value,slope,root,initial,choices=inventory_sweep(g,trial,True)
        passes+=1
        if value==trial:break
        if not (value<trial and 0<=slope<=g["gamma"]):raise ArithmeticError("Invalid renewal bound")
        trial=(value-slope*trial)/(1-slope)
    encoded=[]
    for t in range(g["k"]):
        encoded.append(base64.b64encode(zlib.compress(choices[t].tobytes(),6)).decode("ascii"))
    count=(g["k"]+1)*len(g["endpoints"])
    return dict(instance_id=data["instance_id"],status="optimal",objective=str(initial),fresh_value=str(trial),
                fresh_target_half_lots=root,policy_encoding="zlib-base64 little-endian signed int32, increasing inventory at each age; -1 means purge",
                actions_by_age=encoded,dimensions=dict(value_coordinates=count,bellman_rows=count,inventory_levels=len(g["endpoints"]),age_layers=g["k"]+1,cycle_iterations=passes))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    name = None
    try:
        with open(args.instance, encoding='utf-8') as source:
            data = json.load(source, parse_float=F, parse_constant=finite_constant)
        if not isinstance(data, dict) or not isinstance(data.get('instance_id'), str) or not data['instance_id']:
            raise ValueError('Expected an object with a nonempty instance_id')
        name = data['instance_id']
        packed = data.get('mesh_encoding') == 'integer_half_lots_v1'
        model = None if packed else Model(data)
    except (OSError, KeyError, ValueError, TypeError, ZeroDivisionError) as exc:
        result = {'instance_id': name, 'status': 'invalid_input', 'reason': str(exc)}
    else:
        try:
            result = solve_inventory_mesh(data) if packed else solve(name, model)
        except ArithmeticError as exc:
            result = {'instance_id': name, 'status': 'certificate_failure', 'reason': str(exc)}
    with open(args.output, 'w', encoding='utf-8') as out:
        json.dump(result, out, default=exact_json, allow_nan=False, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
