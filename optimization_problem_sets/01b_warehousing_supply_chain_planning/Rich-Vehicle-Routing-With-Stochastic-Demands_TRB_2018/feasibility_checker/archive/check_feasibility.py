import hashlib
import itertools
import json
import math
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from pathlib import Path


# Hashes refer to the complete original files, including their serialization.
ORIGINAL = {
    'small_01': '2c4bcff491fa4bd55b8c8620737ed262cd7c094cbc86eae4b0f2144c8f9c1822',
    'small_02': '1419ef6ea9491194a7367c811c74e219e9815d19e24f476227cf323135f79896',
    'small_03': '8ee15d8aa19fc26f132afd0b5e850eb0be80503311fac356cb168daf83f2eafd',
    'medium_01': 'b680e0573b962ce261c9ead478de6286c642fe600cacc909a118bf06b6e8a0fb',
    'medium_02': '4c9e5c560dc6ed20a927cd7d4559e0c30562b294a4a76045332489b74f55b879',
    'medium_03': '51c46ea2b0db425e86ab7160117799d1f244ed563f363079310b094588fb358f',
    'medium_04': '0870e989013bfce9c2b2a439903a7cc8d62fe4576f38cd8af6f11b65b6fc29b3',
    'large_01': 'a3f822387ed2143497c8327e96acff1dda8f141a38d40a4f126cde481a65f5c1',
    'large_02': '63573bbb2e09a343bb89c8a237db60dddf48fcfd98f083854daf277aa4141a18',
    'large_03': 'd8bb3ee8b77ec12c0358a7c3b9dddfd46640a9d91e3068842e65a5a250fd5f38',
}
LIMITS = [
    'One designated original file per invocation. Coverage of all ten requires ten reports.',
    'Exact for the two-period here-and-now objective with the recorded terminal extension, coordinate conventions, detour prices, and finite error law.',
    'The source leaves the unrestricted terminal graph unspecified. Realized operating costs and rolling-horizon reaction policies are outside this objective.'
]
F = Fraction


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON member ' + key)
        result[key] = value
    return result


def nonfinite(token):
    raise ValueError('nonfinite JSON number ' + token)


def equal(got, expected, label):
    # Type-sensitive comparison for the discrete fields and exact certificate tables.
    require(type(got) is type(expected), label + ' has the wrong JSON type')
    if isinstance(expected, dict):
        require(got.keys() == expected.keys(), label + ' has missing or extra keys')
        for key, value in expected.items():
            equal(got[key], value, f'{label}.{key}')
    elif isinstance(expected, list):
        require(len(got) == len(expected), label + ' has the wrong length')
        for j, value in enumerate(expected):
            equal(got[j], value, f'{label}[{j}]')
    else:
        require(got == expected, f'{label} differs from {expected!r}')


def real(value, label):
    require(type(value) in (int, Decimal), label + ' must be a JSON number')
    if isinstance(value, Decimal):
        require(value.is_finite(), label + ' is nonfinite')
        if value.is_zero():
            return F(0)
        require(math.isfinite(float(value)) and float(value) != 0, label + ' is outside the fixed solver numeric range')
    return F(value)


def numeric_map(values, keys, label):
    require(isinstance(values, dict) and set(values) == set(keys), label + ' has incorrect node coverage')
    return {i: real(values[i], f'{label}.{i}') for i in keys}


def instance_scope(d, case, checks):
    tier, serial = case.split('_')
    n = {'small': 3, 'medium': 4, 'large': 5}[tier]
    p, ds, nodes = d['points'], d['disposals'], d['nodes']
    equal(p, [f'C{i}' for i in range(n)], 'points')
    equal(ds, [f'D{i}' for i in range(n)], 'disposals')
    equal(nodes, ['A', 'B'] + p + ds, 'nodes')
    equal(d['metadata'], {'size': tier, 'scale': len(nodes), 'seed': 45900 + 100*n + int(serial), 'instance_id': case}, 'metadata')
    equal(d['periods'], [0, 1], 'periods')
    equal(d['origins'], ['A', 'B'], 'origins')
    equal(d['destinations'], ['B', 'A'], 'destinations')
    equal(d['terminal'], {'outside_horizon_accepts_last_depot_arrival': True, 'next_load_lower_bound': 0, 'regular_visit_after_horizon': 0}, 'terminal')
    equal(d['undefined_coordinate_extension'], {'self_arc': 0, 'depot_delivered_quantity': 0}, 'coordinate extension')
    equal(d['error_law'], {'values': [-2, 2], 'probabilities': ['1/2', '1/2'], 'all_points_and_periods_independent': True}, 'error law')
    require(len(d['fixed_cost']) == 1 and 8 <= d['fixed_cost'][0] <= 12, 'deployment charge')
    require(d['distance_rate'] in (1, 2, 3) and d['time_rate'] == 1 and F(d['psi']) == F(1, 2), 'routing and risk rates')
    require(len(d['travel']) == len(d['tour_limit']) == len(d['supplied_detour_cost']) == 2, 'period data dimensions')
    for i in nodes:
        low, high = d['windows'][i]
        require(low == 0 and high >= 0, f'window at {i}')
        service = d['service'][i]
        if i in p or i in ds:
            equal(d['accessibility'][i], [1, 1], 'accessibility at ' + i)
            require(service == 36*n if i in ds else 1 <= service <= 3, 'service at ' + i)
        else:
            require(service == 0, 'depot service at ' + i)
    for matrix in [d['distance'], *d['travel']]:
        require(set(matrix) == set(nodes), 'arc matrix rows')
        for i in nodes:
            require(set(matrix[i]) == set(nodes) - {i}, 'off-diagonal columns at ' + i)
            for j, value in matrix[i].items():
                a = ds[0] if i in ds else i
                b = ds[0] if j in ds else j
                physical = 0 if a == b else matrix[a][b]
                require(value >= 0 and value == physical, f'physical-copy arc {i},{j}')
    for i in p:
        equal(d['visit_combinations'][i], [[0, 1]], 'visit combinations at ' + i)
        lo, hi = d['levels'][i]
        m0, m1 = d['mean_demand'][i]
        require(7 <= lo <= 10 and hi-lo in (3, 4) and lo == m0 and m1 in (3, 4), 'levels and means at ' + i)
        require(d['initial'][i] in (1, 2) and d['omega'][i] == hi+2, 'inventory data at ' + i)
        require(lo > m1+2 and lo > hi-m0 and lo > d['initial'][i], 'terminal support or positive pickup at ' + i)
        require(3 <= d['overflow_cost'][i] <= 10 and 5 <= d['emergency_cost'][i] <= 11, 'charges at ' + i)
    detours = []
    for t in range(2):
        require(0 < d['tour_limit'][t] < 2*min(d['service'][s] for s in ds), f'two-disposal exclusion on day {t}')
        charges = {}
        for i in p:
            for s in ds:
                length = d['distance'][i][s] + d['distance'][s][i]
                time = d['travel'][t][i][s] + d['service'][s] + d['travel'][t][s][i]
                charge = d['distance_rate']*length + d['time_rate']*time
                require(s == ds[0] or charges[i] == charge, f'detour varies by copy at {i}')
                charges[i] = charge
        equal(d['supplied_detour_cost'][t], charges, f'detour charges day {t}')
        detours.append(F(sum(charges.values()), n))
    checks.append({'check': 'original tier and model data', 'tier': tier, 'seed': d['metadata']['seed'], 'periods': 2, 'vehicles': 1, 'containers': n, 'disposal_copies': len(ds), 'nodes': len(nodes), 'directed_arcs_per_period': sum(map(len, d['distance'].values())), 'levels': d['levels'], 'initial_inventory': d['initial'], 'mean_demands': d['mean_demand'], 'capacity': d['vehicle_capacity'], 'tour_limits': d['tour_limit'], 'disposal_service': d['service'][ds[0]], 'trip_detour_means': list(map(str, detours))})
    return detours


def route_tables(d, checks):
    # Work backwards from the destination deadline. The latest feasible start
    # at the origin is nonnegative exactly when this order can start at zero.
    p, ds = d['points'], d['disposals']
    tables, witness_times = [], []
    for t in range(2):
        src, dst = d['origins'][t], d['destinations'][t]
        groups = {i: {'tested': 0, 'feasible': 0, 'minimum_rc': None} for i in p}
        fastest = None
        for s in ds:
            for order in itertools.permutations(p):
                path = (src, *order, s, dst)
                latest = min(d['windows'][dst][1], d['tour_limit'][t])
                duration, length = 0, 0
                for i, j in zip(path[-2::-1], path[:0:-1]):
                    lag = d['service'][i] + d['travel'][t][i][j]
                    latest = min(d['windows'][i][1], latest-lag)
                    duration += lag
                    length += d['distance'][i][j]
                if s == ds[0] and (fastest is None or (duration, order) < fastest):
                    fastest = (duration, order)
                group = groups[order[-1]]
                group['tested'] += 1
                if latest < 0:
                    continue
                rc = d['fixed_cost'][0] + d['distance_rate']*length + d['time_rate']*duration
                group['feasible'] += 1
                if group['minimum_rc'] is None or rc < group['minimum_rc']:
                    group['minimum_rc'] = rc
        minima = [g['minimum_rc'] for g in groups.values() if g['feasible']]
        require(bool(minima), f'no feasible route on day {t}')
        table = {'period': t, 'by_last_container': groups, 'tested': sum(g['tested'] for g in groups.values()), 'feasible': sum(g['feasible'] for g in groups.values()), 'minimum_rc': min(minima)}
        require(table['tested'] == math.factorial(len(p))*len(ds), 'route enumeration count')
        tables.append(table)
        duration, order = fastest
        require(d['tour_limit'][t] == duration + max(1, (duration-36*len(p))//8), 'generation tour limit')
        path = (src, *order, ds[0], dst)
        starts = {src: 0}
        for i, j in zip(path, path[1:]):
            starts[j] = starts[i] + d['service'][i] + d['travel'][t][i][j]
            require(starts[j] <= d['windows'][j][1], 'generation route misses window at ' + j)
        witness_times.append(starts)
        checks.append({'check': 'exhaustive named routes', 'period': t, 'tested': table['tested'], 'feasible': table['feasible'], 'minimum_RC': min(minima), 'fastest_generation_duration': duration, 'two_disposal_service_excess': 2*min(d['service'][j] for j in ds)-d['tour_limit'][t]})
    for i in d['nodes']:
        upper = d['windows'][i][1]
        if i in p:
            require(4 <= upper-max(s[i] for s in witness_times) <= 10, 'generation window slack at ' + i)
        else:
            require(upper == max(d['tour_limit'])+10, 'generation depot/disposal window at ' + i)
    low_load = sum(d['levels'][i][0] for i in p)
    slack = d['vehicle_capacity']-low_load
    require(slack in (1, 2, 3), 'generation capacity slack')
    checks.append({'check': 'all-low generation witness', 'expected_loads': [low_load-sum(d['initial'][i] for i in p), low_load], 'capacity_slack_at_peak': slack, 'peak_utilization_exact': str(F(low_load, d['vehicle_capacity']))})
    return tables


def evaluate_levels(d, first, last, atoms, detours):
    p = d['points']
    q = [dict.fromkeys(d['nodes'], 0) for t in range(2)]
    inventory, stock_probs = {}, {}
    stock_cost = F(0)
    for i, a, b in zip(p, first, last):
        require(a in d['levels'][i] and b in d['levels'][i], 'illegal target at ' + i)
        state = [d['initial'][i]]
        probs = [F(int(state[0] <= 0))]
        for t, target in enumerate((a, b)):
            q[t][i] = target-state[t]
            require(0 < q[t][i] <= (2-t)*d['omega'][i], f'pickup or big-M at {i}, day {t}')
            mean = d['mean_demand'][i][t]
            state.append(state[t]+q[t][i]-mean)
            require(state[-1] >= 0, f'negative expected inventory at {i}, date {t+1}')
            probs.append(F(sum(target-mean-e <= 0 for e in d['error_law']['values']), 2))
        inventory[i] = state
        stock_probs[i] = list(map(str, probs))
        visits = (1, 1, d['terminal']['regular_visit_after_horizon'])
        stock_cost += sum((d['overflow_cost'][i] + (1-visit)*d['emergency_cost'][i])*prob for visit, prob in zip(visits, probs))
        require(probs[2] == 0, 'terminal stock-out at ' + i)
    mean_load = [sum(qt.values()) for qt in q]
    # Eq. (8) uses period-0 realized demand on the second trip. Decisions
    # are outside this loop and the period-1 error cannot enter this load.
    if atoms is None:
        n=len(p);cap=d['vehicle_capacity'];terms=[math.comb(n,k) for k in range(n+1)]
        hits=sum(z for k,z in enumerate(terms) if mean_load[1]+4*k-2*n>cap)
        ties=sum(z for k,z in enumerate(terms) if mean_load[1]+4*k-2*n==cap)
        rf=[F(int(mean_load[0]>cap)),F(hits,2**n)]
    else:
        realized = [sum(b-a+d['mean_demand'][i][0]+e for i, a, b, e in zip(p, first, last, atom)) for atom in atoms]
        cap = d['vehicle_capacity']
        hits = sum(load > cap for load in realized)
        require(sum(realized) == len(atoms)*mean_load[1], 'scenario expectation differs from expected pickup')
        n = len(p)
        binomial_hits = sum(math.comb(n, k) for k in range(n+1) if mean_load[1]-2*n+4*k > cap)
        require(hits == binomial_hits, 'strict tail differs between atom enumeration and binomial count')
        rf = [F(int(mean_load[0] > cap)), F(hits, len(atoms))]
        ties=realized.count(cap)
    risk = F(d['psi'])*sum(c*f for c, f in zip(detours, rf))
    return {'inventory': inventory, 'pickup': q, 'mean': mean_load, 'stock_probs': stock_probs, 'rf': rf, 'stock': stock_cost, 'risk': risk, 'hits': hits, 'ties': ties}


def inventory_table(d, detours, atoms, checks):
    p = d['points']
    cap = d['vehicle_capacity']
    choices = list(itertools.product(*(d['levels'][i] for i in p)))
    low = [d['levels'][i][0] for i in p]
    def weight(targets):
        return sum(targets)-sum(low)
    counts = Counter(weight(v) for v in choices)
    # Recover each claimed prefix value by listing its subsets from scratch.
    stages = []
    for end in range(len(p)+1):
        gains = {}
        for prefix in itertools.product(*(d['levels'][i] for i in p[:end])):
            w = str(sum(prefix)-sum(low[:end]))
            gain = sum(d['overflow_cost'][i] for i, level in zip(p, prefix) if level > d['levels'][i][0])
            gains[w] = max(gains.get(w, 0), gain)
        stages.append(gains)
    loads0, stocks, options, best_at = {}, {}, {}, {}
    feasible = 0
    optimum = None
    ties = 0
    for first in choices:
        x = weight(first)
        for last in choices:
            y = weight(last)
            v = evaluate_levels(d, first, last, atoms, detours)
            load0, load1 = v['mean']
            loads0[x] = load0
            if load0 > cap:
                continue
            stocks[x] = min(stocks.get(x, v['stock']), v['stock'])
            if load1 > cap:
                continue
            feasible += 1
            option = (load1, v['rf'][1], v['risk'])
            by_y = options.setdefault(x, {})
            require(by_y.setdefault(y, option) == option, 'different successors for the same increment pair')
            total = v['stock'] + v['risk']
            best_at[x] = min(best_at.get(x, total), total)
            if optimum is None or total < optimum:
                optimum, ties = total, 1
            elif total == optimum:
                ties += 1
    require(optimum is not None, 'no feasible level profile')
    rows = []
    for x in sorted(counts):
        row = {'X': x, 'day0_load': loads0[x], 'day0_capacity_feasible': loads0[x] <= cap, 'final_options': []}
        if x in stocks:
            row['minimum_stock_charge'] = str(stocks[x])
        if x in options:
            for y, (load, prob, cost) in sorted(options[x].items()):
                row['final_options'].append({'Y': y, 'day1_load': load, 'rf_probability': str(prob), 'erfc': str(cost)})
            least_risk = min(v[2] for v in options[x].values())
            require(stocks[x]+least_risk == best_at[x], 'nonattainable component minima at first-day increment ' + str(x))
            row.update(minimum_final_erfc=str(least_risk), minimum_inventory_and_risk=str(best_at[x]))
        rows.append(row)
    count = len(choices)**2
    require(count == 4**len(p) and len(atoms) == 2**len(p), 'profile or atom coverage')
    checks.append({'check': 'complete here-and-now inventory search', 'level_profiles': count, 'capacity_feasible': feasible, 'capacity_rejected': count-feasible, 'prior_error_vectors_per_profile': len(atoms), 'optimal_profiles': ties, 'minimum_ESOEDC_plus_ERFC': str(optimum), 'terminal_stockout_probability_all_profiles': '0'})
    table = {'point_order': p, 'max_saved_charge_before_halving_by_prefix': stages, 'subsets_at_each_increment': {str(w): k for w, k in counts.items()}, 'successor_values': rows, 'all_level_profiles': count, 'feasible_level_profiles': feasible, 'minimum_inventory_and_risk': str(optimum)}
    return optimum, table


def verify_day(d, day, t, profile, detour, checks):
    p, ds, nodes = d['points'], d['disposals'], d['nodes']
    src, dst = d['origins'][t], d['destinations'][t]
    label = f'day {t}'
    equal(day['period'], t, label + ' period')
    path = day['route']
    require(isinstance(path, list) and len(path) == len(p)+3, label + ' path length')
    require(path[0] == src and path[-1] == dst and path[-2] in ds and set(path[1:-2]) == set(p), label + ' path endpoints, trip, or visits')
    edges = set(zip(path, path[1:]))
    listed = day['x_one']
    require(isinstance(listed, list) and all(isinstance(e, list) and len(e) == 2 for e in listed), label + ' sparse arc format')
    require(len(listed) == len(edges) and set(map(tuple, listed)) == edges, label + ' sparse arcs differ from complete path')
    y = {i: int(i in path) for i in nodes}
    equal(day['y'], y, label + ' visit bits')
    equal(day['z'], 1, label + ' deployment bit')
    for i in nodes:
        incoming = sum(v == i for u, v in edges)
        outgoing = sum(u == i for u, v in edges)
        require(incoming == (0 if i == src else y[i]) and outgoing == (0 if i == dst else y[i]), label + ' flow at ' + i)
    start = numeric_map(day['start_time'], nodes, label + ' start time')
    load = numeric_map(day['load'], nodes, label + ' load')
    pickup = numeric_map(day['pickup'], nodes, label + ' pickup')
    require(pickup == profile['pickup'][t], label + ' pickup differs from target minus opening inventory')
    cap = d['vehicle_capacity']
    running = 0
    cumulative = dict.fromkeys(nodes, 0)
    for i in path:
        running = 0 if i in ds else running+pickup[i]
        cumulative[i] = running
    require(load == cumulative, label + ' reported cumulative pickups or reset')
    require(load[dst] == 0 and all(load[i] == 0 for i in ds), label + ' disposal or destination load')
    for i in nodes:
        lower, upper = d['windows'][i]
        require(lower*y[i] <= start[i] <= upper*y[i], label + ' window at ' + i)
        require(load[i] >= 0 and pickup[i] >= 0, label + ' load domain at ' + i)
        if i in p:
            require(pickup[i] <= load[i] <= cap, label + ' capacity at ' + i)
        for j in nodes:
            inactive = int((i, j) not in edges)
            if j not in ds:
                require(load[i]+pickup[j] <= load[j]+cap*inactive, f'{label} row 38 on {i},{j}')
            # With x_ii=0 the travel coefficient cancels on the diagonal.
            lag = d['service'][i] + (0 if i == j else d['travel'][t][i][j])
            require(start[i]+lag <= start[j]+(upper+lag)*inactive, f'{label} row 40 on {i},{j}')
    duration = start[dst]-start[src]
    work_lo = real(day['work_lower'], label + ' lower workload')
    work_hi = real(day['work_upper'], label + ' upper workload')
    require(0 <= work_lo <= duration <= work_hi <= d['tour_limit'][t]*day['z'], label + ' rows 42-43')
    distance = sum(d['distance'][i][j] for i, j in edges)
    rc = d['fixed_cost'][0]*day['z'] + distance*d['distance_rate'] + duration*d['time_rate']
    for key, expected in [('distance', distance), ('duration', duration), ('routing_cost', rc), ('mean_trip_load', profile['mean'][t])]:
        require(real(day[key], label + ' ' + key) == expected, label + ' ' + key + ' disagrees with witness')
    equal(day['trip_detour_cost'], str(detour), label + ' detour cost')
    equal(day['route_failure_probability'], str(profile['rf'][t]), label + ' RF probability')
    checks.append({'check': 'feasible submitted tour and closed trip', 'period': t, 'path': path, 'selected_arcs': len(edges), 'duration': str(duration), 'distance': distance, 'peak_load': str(max(load.values())), 'RC': str(rc), 'RF_probability': str(profile['rf'][t]), 'time_rows_checked': len(nodes)**2, 'load_propagation_rows_checked': len(nodes)*(len(nodes)-len(ds))})
    return {'rc': rc, 'edges': edges, 'load': load, 'work_lo': work_lo, 'work_hi': work_hi}


def corridor_groups(d,t):
    groups=[d['points'][j:j+2] for j in range(0,len(d['points']),2)]
    return groups[::-1] if t else groups

def expand_corridor(d):
    class ArcRow(dict):
        def __init__(self,default):self.default=default
        def __missing__(self,key):return self.default
    def matrix(src):
        default=src['default'];nodes=d['nodes']
        if type(default) is not int or default<0:raise ValueError('Invalid default arc cost')
        table={i:ArcRow(default) for i in nodes}
        for i,j,value in src['arcs']:
            if i not in table or j not in table or i==j or j in table[i] or type(value) is not int or value<0:raise ValueError('Malformed directed arc')
            table[i][j]=value
        return table
    for t,sparse in enumerate(d['travel']):
        if sparse['default']<=d['tour_limit'][t]:raise ValueError('Non-corridor link could finish before the deadline')
        needed=set();prev=[d['origins'][t]]
        for a,b in corridor_groups(d,t):
            needed.update((i,j) for i in prev for j in (a,b));needed.update(((a,b),(b,a)));prev=(a,b)
        needed.update((i,'D0') for i in prev);needed.add(('D0',d['destinations'][t]))
        if sorted(sparse['arcs'])!=sorted([i,j,1] for i,j in needed):raise ValueError('Inconsistent time-dependent road network')
    if d['disposals']!=['D0'] or any(d['windows'][i]!=[0,d['tour_limit'][0]] for i in d['nodes']):raise ValueError('Invalid facility or service windows')
    if any(sum(d['service'].values())+len(d['points'])+2!=t for t in d['tour_limit']):raise ValueError('Incorrect trip duration')
    return {**d,'distance':matrix(d['distance']),'travel':[matrix(t) for t in d['travel']]}

def corridor_tails(n):
    from math import comb
    hits=[0]*(n+2)
    for j in range(n,-1,-1):hits[j]=hits[j+1]+comb(n,j)
    return hits

def failure_weight(mean,cap,n,tails):
    return tails[max(0,min(n+1,(cap-mean+2*n)//4+1))]


def corridor_bounds(d,checks):
    p,n=d['points'],len(d['points']);cap=d['vehicle_capacity'];nodes=d['nodes']
    require(n%2==0 and set(nodes)==set(['A','B','D0',*p]) and len(nodes)==len(set(nodes))==n+3,'Node partition')
    require(d['origins']==['A','B'] and d['destinations']==['B','A'] and d['periods']==[0,1] and len(d['fixed_cost'])==1,'Fleet, depots, periods')
    require(d['error_law']=={'values':[-2,2],'probabilities':['1/2','1/2'],'all_points_and_periods_independent':True},'Demand shocks')
    require(d['terminal']=={'outside_horizon_accepts_last_depot_arrival':True,'next_load_lower_bound':0,'regular_visit_after_horizon':0},'Terminal convention')
    require(0<=F(d['psi'])<=1 and min(d['time_rate'],d['distance_rate'],d['fixed_cost'][0])>=0,'Objective parameters')
    for i in p:
        lo,hi=d['levels'][i];m0,m1=d['mean_demand'][i]
        require(lo==m0 and 0<d['initial'][i]<lo and 2<hi-lo<lo and hi-lo in (3,4) and hi<=d['omega'][i] and 2<m1<lo-2,'Inventory data')
        require(d['service'][i]>0 and d['visit_combinations'][i]==[[0,1]] and d['accessibility'][i]==[1,1],'Mandatory visits and service')
    require(d['service']['A']==d['service']['B']==0 and 0<max(d['tour_limit'])<2*d['service']['D0'],'Single disposal visit bound')
    detours=[];routes=[]
    for t in (0,1):
        start=d['origins'][t];end=d['destinations'][t];length=d['distance'];need_charge={}
        for i in p:
            need_charge[i]=d['distance_rate']*(length[i]['D0']+length['D0'][i])+d['time_rate']*(d['travel'][t][i]['D0']+d['service']['D0']+d['travel'][t]['D0'][i])
        equal(need_charge,d['supplied_detour_cost'][t],'Detour costs')
        detours.append(F(sum(need_charge.values()),n))
        # Independently work backwards from the disposal, minimizing the remaining distance.
        next_={'D0':length['D0'][end]}
        for a,b in reversed(corridor_groups(d,t)):
            next_={i:length[i][j]+min(length[j][k]+c for k,c in next_.items()) for i,j in ((a,b),(b,a))}
        shortest=min(length[start][k]+c for k,c in next_.items())
        cost=d['fixed_cost'][0]+d['distance_rate']*shortest+d['time_rate']*d['tour_limit'][t]
        routes.append({'period':t,'admissible_orders':str(2**(n//2)),'minimum_rc':cost})
    base=sum(d['levels'][i][0] for i in p);opening=sum(d['initial'].values());limit=cap-base+opening
    prefix={}
    for step in (3,4):
        sums=[0]
        for cost in sorted((d['overflow_cost'][i] for i in p if d['levels'][i][1]-d['levels'][i][0]==step),reverse=True):
            require(cost>=0,'Negative loss');sums.append(sums[-1]+cost)
        prefix[step]=sums
    # At fixed counts in each lot class, selecting the largest penalty avoids the most cost.
    from math import comb
    masses=[comb(n,j) for j in range(n+1)]
    layer=[sum(masses[k] for k in range(n+1) if base-x+4*k-2*n>cap) for x in range(limit+1)]
    chosen=-1;total=sum(d['overflow_cost'].values());c=F(d['psi'])*detours[1]
    unit=2**n*c.denominator
    for a,sa in enumerate(prefix[3]):
        for b,sb in enumerate(prefix[4]):
            x=3*a+4*b
            if x>limit:break
            if base-x>cap:continue
            scaled=(total-sa-sb)*unit+2*c.numerator*layer[x]
            if chosen<0 or scaled<chosen:chosen=scaled
    require(chosen>=0,'No feasible pickup plan')
    value=F(chosen,2*unit)
    checks.append({'check':'opposite-direction route DP, two inventory lot groups and exact binomial tail','minimum_overlap_free_routes':routes,'inventory_minimum':str(value)})
    return detours,routes,value,{'minimum_inventory_and_risk':str(value),'proven_second_day_increment':0}


def expand_routes(d, actions, detours, checks, atoms, starts=None):
    """Recover the mandatory visits and fixed, zero-slack corridor schedules."""
    paths, targets = actions['routes'], actions['targets']
    require(type(paths) is list and type(targets) is list and len(paths)==len(targets)==2,
            'Expected two complete paths and target maps')
    p, nodes = d['points'], d['nodes']
    for m in targets:
        require(type(m) is dict and set(m)==set(p) and all(type(t) is int for t in m.values()),
                'Incomplete or noninteger target map')
    profile = evaluate_levels(d, *(tuple(m[i] for i in p) for m in targets), atoms, detours)
    periods = []
    for t,path in enumerate(paths):
        require(type(path) is list and len(path)==len(p)+3 and set(path[1:-2])==set(p)
                and path[0]==d['origins'][t] and path[-1]==d['destinations'][t]
                and path[-2] in d['disposals'], 'Invalid route')
        edges = list(zip(path,path[1:]))
        start, load = dict.fromkeys(nodes,0), dict.fromkeys(nodes,0)
        if starts is not None:
            require(len(starts)==2 and len(starts[t])==len(path), 'Wrong service time count')
            start.update(zip(path,starts[t]))
        pickup = profile['pickup'][t]
        for i,j in edges:
            if starts is None:
                start[j] = start[i] + d['service'][i] + d['travel'][t][i][j]
            load[j] = 0 if j in d['disposals'] else load[i]+pickup[j]
        duration = start[path[-1]]-start[path[0]]
        if starts is None:
            require(duration==d['tour_limit'][t], 'Corridor travel times violate the full-length tour')
        length = sum(d['distance'][i][j] for i,j in edges)
        price = d['fixed_cost'][0]+length*d['distance_rate']+duration*d['time_rate']
        periods.append(dict(period=t, route=path, x_one=list(map(list,edges)), y={i:int(i in path) for i in nodes},
                            z=1, selected_level=targets[t], start_time=start, load=load, pickup=pickup,
                            work_lower=duration, work_upper=duration, distance=length, duration=duration,
                            routing_cost=price, mean_trip_load=profile['mean'][t],
                            trip_detour_cost=str(detours[t]), route_failure_probability=str(profile['rf'][t])))
    work = sum(day['duration'] for day in periods)
    checks.append({'check':'mandatory visits, fixed corridor schedule or explicit service starts',
                   'derived_work_envelope':'attained durations'})
    return dict(periods=periods, inventory=profile['inventory'], chosen_visit_combination={i:[0,1] for i in p},
                horizon_work_lower=work, horizon_work_upper=work)


def verify(d, s, case, checks):
    corridor=d.get('source_family')=='two_period_waste_collection_corridor'
    if corridor:
        d=expand_corridor(d);p=d['points'];atoms=None
        detours,routes,inv_min,inv_table=corridor_bounds(d,checks)
    else:
        detours = instance_scope(d, case, checks)
        routes = route_tables(d, checks)
        p = d['points']
        atoms = list(itertools.product(d['error_law']['values'], repeat=len(p)))
        inv_min, inv_table = inventory_table(d, detours, atoms, checks)
    lower = sum(r['minimum_rc'] for r in routes) + inv_min
    equal(s['instance_id'], case, 'solution instance_id')
    require(s['status'] in ('OPTIMAL','FEASIBLE'), 'Unknown submission status')
    actions = s['actions']
    compact = corridor and isinstance(actions,dict) and set(actions)=={'routes','targets'}
    if compact:
        actions = expand_routes(d, actions, detours, checks, atoms)
    elif not corridor and isinstance(actions,list):
        require(len(actions)==2 and all(set(v)=={'period','route','targets'} and v['period']==i
                for i,v in enumerate(actions)), 'Incomplete periods')
        rows = {'routes':[v['route'] for v in actions], 'targets':[v['targets'] for v in actions]}
        actions = expand_routes(d, rows, detours, checks, atoms, s['certificate']['service_starts'])
        compact = True
    equal(actions['chosen_visit_combination'], {i: [0, 1] for i in p}, 'chosen visit combination')
    days = actions['periods']
    require(isinstance(days, list) and len(days) == 2, 'two here-and-now decision records required')
    levels = []
    for t, day in enumerate(days):
        selected = day['selected_level']
        require(isinstance(selected, dict) and set(selected) == set(p), 'selected target coverage')
        require(all(type(selected[i]) is int and selected[i] in d['levels'][i] for i in p), 'discrete targets on day ' + str(t))
        levels.append(tuple(selected[i] for i in p))
    profile = evaluate_levels(d, *levels, atoms, detours)
    equal(actions['inventory'], profile['inventory'], 'opening inventories at dates 0, 1, 2')
    tours = [verify_day(d, day, t, profile, detours[t], checks) for t, day in enumerate(days)]
    work_lo = real(actions['horizon_work_lower'], 'horizon lower workload')
    work_hi = real(actions['horizon_work_upper'], 'horizon upper workload')
    require(0 <= work_lo <= sum(v['work_lo'] for v in tours) and work_hi >= sum(v['work_hi'] for v in tours), 'horizon workload rows 44-45')
    links = []
    for t, tour in enumerate(tours):
        src, dst = d['origins'][t], d['destinations'][t]
        dep = sum(i == src for i, j in tour['edges'])
        arr = sum(j == dst for i, j in tour['edges'])
        if t == 0:
            rhs21 = sum(i == dst for i, j in tours[1]['edges'])
            next_load = tours[1]['load'][src]
            successor = 1
            role = 'departure of next actual tour'
        else:
            require(d['terminal']['outside_horizon_accepts_last_depot_arrival'] is True, 'terminal arrival acceptance')
            rhs21 = arr
            next_load = d['terminal']['next_load_lower_bound']
            successor = None
            role = 'accepted final arrival under input boundary record'
        old_load = tour['load'][dst]
        require(dep == arr == rhs21 == 1 and next_load >= old_load == 0, f'depot continuity on day {t}')
        links.append({'period': t, 'origin': src, 'origin_departures': dep, 'destination': dst, 'destination_arrivals': arr, 'next_actual_period': successor, 'eq21_rhs': rhs21, 'eq21_rhs_role': role, 'eq39_next_load_node': src, 'eq39_lhs': int(next_load), 'eq39_rhs': int(old_load)})
    rc = sum(v['rc'] for v in tours)
    upper = rc + profile['stock'] + profile['risk']
    components = {'RC': str(rc), 'ESOEDC': str(profile['stock']), 'ERFC': str(profile['risk'])}
    checks.append({'check': 'primal cost against exhaustive lower bound', 'components': components, 'feasible_upper': str(upper), 'exhaustive_lower': str(lower), 'gap': str(upper-lower), 'period_1_strict_exceedances': profile['hits'], 'period_1_equal_to_capacity': profile['ties'], 'prior_error_vectors': 2**len(p) if corridor else len(atoms), 'stockout_probabilities': profile['stock_probs'], 'depot_rows': links})
    require(upper >= lower, 'Cost contradicts the exhaustive lower bound')
    if compact:
        exact = {'routing':rc, 'overflow':profile['stock'], 'failure':profile['risk']}
        if not corridor:
            exact['route_failure']=exact.pop('failure')
        if 'components_exact' in s:
            equal(s['components_exact'],{k:str(v) for k,v in exact.items()},'reported cost components')
        if 'certificate' in s:
            expected = dict(method='corridor_dp_and_exact_knapsack',
                            distances=[day['distance'] for day in days],
                            durations=[day['duration'] for day in days], loads=profile['mean'])
            for t,key in enumerate(('first_period_extra','second_period_extra')):
                expected[key]=sum(daylevel-d['levels'][i][0] for i,daylevel in zip(p,levels[t]))
            if not corridor:
                expected = dict(feasible_route_counts=[r['feasible'] for r in routes],
                                daily_route_costs=[int(v['rc']) for v in tours],
                                service_starts=[[day['start_time'][i] for i in day['route']] for day in days],
                                feasible_target_pairs_evaluated=inv_table['feasible_level_profiles'],
                                expected_loads=profile['mean'], failure_probabilities=list(map(str,profile['rf'])))
            equal(s['certificate'],expected,'route and target certificate')
    if compact or 'certificate' not in s:
        if s.get('objective_value') is not None:
            require(type(s['objective_value']) in (int,Decimal) and float(s['objective_value'])==float(upper),'Incorrect reported objective')
        if 'objective_exact' in s:
            require(F(s['objective_exact']) == upper,'Incorrect exact policy objective')
        if s['status']=='OPTIMAL':
            require(upper==lower,'Claimed optimum differs from independent lower bound')
        for key in ('lower_bound','lower_bound_exact','upper_bound','upper_bound_exact'):
            if key in s:
                x = F(s[key]) if key.endswith('_exact') else F.from_float(float(real(s[key],key)))
                require(x<=lower if key.startswith('lower') else x>=upper, key+' excludes certified value')
        return upper,lower
    require(upper == lower, 'The claimed exact optimum certificate does not close the gap')
    equal(s['components_exact'], components, 'exact objective components')
    for key in ('objective_exact', 'lower_bound_exact', 'upper_bound_exact'):
        equal(s[key], str(lower), key)
    cert = {'route_enumeration': routes, 'inventory_dp': inv_table, 'depot_rows': links, 'regular_visit_after_horizon': d['terminal']['regular_visit_after_horizon'], 'stockout_probabilities': profile['stock_probs'], 'exact_bounds': {'lower': str(lower), 'upper': str(upper)}}
    equal(s['certificate'], cert, 'certificate')
    rounded = float(lower)
    binary = F.from_float(rounded)
    lo = math.nextafter(rounded, -math.inf) if binary > lower else rounded
    hi = math.nextafter(rounded, math.inf) if binary < upper else rounded
    for key, expected in [('objective_value', rounded), ('lower_bound', lo), ('upper_bound', hi)]:
        require(type(s[key]) in (int, Decimal) and float(s[key]) == expected, key + ' has incorrect binary64 rounding')
    require(F.from_float(lo) <= lower <= F.from_float(hi), 'floating bounds fail to enclose exact value')
    if corridor:return
    checks.append({'check': 'reported bounds and certificate tables', 'verified_exact_optimum': str(lower), 'binary64_lower': lo, 'binary64_upper': hi, 'prefix_tables_checked': len(inv_table['max_saved_charge_before_halving_by_prefix']), 'successor_rows_checked': len(inv_table['successor_values']), 'route_groups_checked': 2*len(p)})


def verify_documents(instance, solution_doc):
    checks = []
    report = {'instance_id': None, 'passed': False, 'checks': checks, 'limitations': LIMITS}
    try:
        with open(instance, 'rb') as stream:
            raw = stream.read()
        d = json.loads(raw, object_pairs_hook=unique_object, parse_constant=nonfinite)
        case = d['metadata']['instance_id']
        require(isinstance(case, str), 'instance_id must be a string')
        report['instance_id'] = case
        require(case in ORIGINAL, 'instance_id absent from original manifest')
        digest = hashlib.sha256(raw).hexdigest()
        checks.append({'check': 'published input identity', 'sha256': digest, 'bytes': len(raw)})
        with solution_doc.open('rb') as stream:
            solution = json.load(stream, object_pairs_hook=unique_object, parse_constant=nonfinite, parse_float=Decimal)
        result=verify(d, solution, case, checks)
        if result is not None:
            upper,lower=result
            report.update(feasibility_passed=True,optimality_passed=upper==lower,objective=float(upper),objective_exact=str(upper))
        else:
            proof=next(c for c in checks if 'feasible_upper' in c)
            report.update(feasibility_passed=True,optimality_passed=True,
                          objective=float(F(proof['feasible_upper'])),objective_exact=proof['feasible_upper'])
        report['passed'] = True
    except Exception as error:
        proof=next((c for c in checks if 'feasible_upper' in c),None)
        if proof is not None and F(proof['feasible_upper']) >= F(proof['exhaustive_lower']):
            report.update(feasibility_passed=True, claim_verified=False,
                          optimality_passed=proof['feasible_upper']==proof['exhaustive_lower'],
                          objective_exact=proof['feasible_upper'], objective=float(F(proof['feasible_upper'])))
        report['reason']=str(error)
        checks.append({'check': 'verification failure', 'type': type(error).__name__, 'error': str(error)})
    return report
