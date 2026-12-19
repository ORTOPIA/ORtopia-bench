import argparse
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_domain(d):
    p, ds, nodes = d['points'], d['disposals'], d['nodes']
    require(d['periods'] == [0, 1] and d['origins'] == ['A', 'B'] and d['destinations'] == ['B', 'A'], 'periods and depots')
    require(len(d['fixed_cost']) == 1 and len(p) > 0 and len(ds) > 0, 'fleet and visits')
    require(len(set(nodes)) == len(nodes) == len(p)+len(ds)+2 and set(nodes) == set(['A', 'B']+p+ds), 'network partition')
    require(d['terminal'] == {'outside_horizon_accepts_last_depot_arrival': True, 'next_load_lower_bound': 0, 'regular_visit_after_horizon': 0}, 'boundary record')
    require(d['undefined_coordinate_extension'] == {'self_arc': 0, 'depot_delivered_quantity': 0}, 'coordinate extensions')
    require(d['error_law'] == {'values': [-2, 2], 'probabilities': ['1/2', '1/2'], 'all_points_and_periods_independent': True}, 'error law')
    require(d['vehicle_capacity'] > 0 and 0 <= F(d['psi']) <= 1, 'capacity and risk multiplier')
    require(min(d['time_rate'], d['distance_rate'], d['fixed_cost'][0]) >= 0, 'routing rates')
    for i in nodes:
        lower, upper = d['windows'][i]
        require(lower == 0 and upper >= 0, 'time windows')
        if i in p or i in ds:
            require(d['service'][i] > 0 and d['accessibility'][i] == [1, 1], 'service and access')
        else:
            require(d['service'][i] == 0, 'depot service')
        for j in nodes:
            if i != j:
                require(min(d['distance'][i][j], *(d['travel'][t][i][j] for t in d['periods'])) >= 0, 'arc data')
    for t in d['periods']:
        require(0 < d['tour_limit'][t] < 2*min(d['service'][i] for i in ds), 'two-disposal duration bound')
        require(all(d['supplied_detour_cost'][t][i] >= 0 for i in p), 'detour costs')
    for i in p:
        lo, hi = d['levels'][i]
        m0, m1 = d['mean_demand'][i]
        require(d['visit_combinations'][i] == [[0, 1]], 'regular visit combinations')
        require(lo == m0 and 0 < d['initial'][i] < lo and 2 < hi-lo < lo and hi <= d['omega'][i], 'level and pickup bounds')
        require(m1 > 2 and lo > m1+2, 'terminal inventory support')


def best_route(d, t):
    points, nodes = d['points'], d['nodes']
    src, dst = d['origins'][t], d['destinations'][t]
    groups = {i: {'tested': 0, 'feasible': 0, 'minimum_rc': None} for i in points}
    best = None
    for order in itertools.permutations(points):
        group = groups[order[-1]]
        for disposal in d['disposals']:
            group['tested'] += 1
            path = [src, *order, disposal, dst]
            starts = dict.fromkeys(nodes, 0)
            length = 0
            for i, j in zip(path, path[1:]):
                starts[j] = starts[i]+d['service'][i]+d['travel'][t][i][j]
                length += d['distance'][i][j]
                if starts[j] > d['windows'][j][1]:
                    break
            else:
                duration = starts[dst]-starts[src]
                if duration > d['tour_limit'][t]:
                    continue
                cost = d['fixed_cost'][0]+d['distance_rate']*length+d['time_rate']*duration
                group['feasible'] += 1
                if group['minimum_rc'] is None or cost < group['minimum_rc']:
                    group['minimum_rc'] = cost
                if best is None or cost < best['routing_cost']:
                    best = {'period': t, 'route': path, 'x_one': [list(e) for e in zip(path, path[1:])],
                            'y': {i: int(i in path) for i in nodes}, 'z': 1, 'start_time': starts,
                            'distance': length, 'duration': duration, 'work_lower': duration, 'work_upper': duration, 'routing_cost': cost}
    cert = {'period': t, 'by_last_container': groups, 'tested': sum(g['tested'] for g in groups.values()),
            'feasible': sum(g['feasible'] for g in groups.values()), 'minimum_rc': None if best is None else best['routing_cost']}
    return best, cert


def best_inventory(d):
    points = d['points']
    n = len(points)
    cap = d['vehicle_capacity']
    base = sum(d['levels'][i][0] for i in points)
    initial = sum(d['initial'][i] for i in points)
    total_penalty = sum(d['overflow_cost'][i] for i in points)
    trip_cost = F(sum(d['supplied_detour_cost'][1][i] for i in points), n)
    # At each exact increment, retain the largest avoided penalty and an attaining subset.
    saved = {0: (0, ())}
    counts = {0: 1}
    stages = [{0: 0}]
    for i in points:
        lo, hi = d['levels'][i]
        next_saved = saved.copy()
        next_counts = counts.copy()
        for x, (gain, subset) in saved.items():
            weight = x+hi-lo
            next_counts[weight] = next_counts.get(weight, 0)+counts[x]
            value = gain+d['overflow_cost'][i]
            if weight not in next_saved or value > next_saved[weight][0]:
                next_saved[weight] = (value, subset+(i,))
        saved, counts = next_saved, next_counts
        stages.append({x: item[0] for x, item in saved.items()})
    best = None
    selected = None
    rows = []
    feasible_profiles = 0
    for x in sorted(saved):
        load0 = base-initial+x
        row = {'X': x, 'day0_load': load0, 'day0_capacity_feasible': load0 <= cap, 'final_options': []}
        rows.append(row)
        if load0 > cap:
            continue
        stock = F(total_penalty-saved[x][0], 2)
        row['minimum_stock_charge'] = str(stock)
        successor = None
        for y in sorted(counts):
            load1 = base-x+y
            if load1 > cap:
                continue
            feasible_profiles += counts[x]*counts[y]
            failures = sum(math.comb(n, k) for k in range(n+1) if load1+4*k-2*n > cap)
            probability = F(failures, 2**n)
            risk = F(d['psi'])*trip_cost*probability
            row['final_options'].append({'Y': y, 'day1_load': load1, 'rf_probability': str(probability), 'erfc': str(risk)})
            option = (risk, y)
            if successor is None or option < successor:
                successor = option
        if successor is None:
            continue
        risk, y = successor
        value = stock+risk
        row.update(minimum_final_erfc=str(risk), minimum_inventory_and_risk=str(value))
        if best is None or value < best:
            best = value
            selected = (set(saved[x][1]), set(saved[y][1]))
    cert = {'point_order': points, 'max_saved_charge_before_halving_by_prefix': stages,
            'subsets_at_each_increment': counts, 'successor_values': rows, 'all_level_profiles': 4**n,
            'feasible_level_profiles': feasible_profiles, 'minimum_inventory_and_risk': None if best is None else str(best)}
    return best, selected, cert


def lift(d, days, high):
    points, nodes, ds = d['points'], d['nodes'], d['disposals']
    cap = d['vehicle_capacity']
    inventory = {i: [d['initial'][i]] for i in points}
    stock_prob = {i: [F(0)] for i in points}
    failure_cost = F(0)
    links = []
    for t, day in enumerate(days):
        q = dict.fromkeys(nodes, 0)
        target = {}
        for i in points:
            target[i] = d['levels'][i][int(i in high[t])]
            q[i] = target[i]-inventory[i][t]
            mean = d['mean_demand'][i][t]
            inventory[i].append(target[i]-mean)
            stock_prob[i].append(F(sum(target[i] <= mean+e for e in d['error_law']['values']), 2))
            if not (0 < q[i] <= (2 if t == 0 else 1)*d['omega'][i] and inventory[i][-1] >= 0):
                raise ArithmeticError('inventory witness')
        loads = dict.fromkeys(nodes, 0)
        cumulative = 0
        for i in day['route']:
            cumulative = 0 if i in ds else cumulative+q[i]
            loads[i] = cumulative
        arcs = {tuple(e) for e in day['x_one']}
        if any(not q[i] <= loads[i] <= cap for i in points) or loads[d['destinations'][t]] != 0:
            raise ArithmeticError('capacity witness')
        for i in nodes:
            for j in nodes:
                unused = int((i, j) not in arcs)
                if j not in ds and loads[i]+q[j] > loads[j]+cap*unused:
                    raise ArithmeticError('row 38')
                if i != j:
                    lag = d['service'][i]+d['travel'][t][i][j]
                    if day['start_time'][i]+lag > day['start_time'][j]+(d['windows'][i][1]+lag)*unused:
                        raise ArithmeticError('row 40')
        mean_load = sum(q[i] for i in points)
        if t == 0:
            failure = F(int(mean_load > cap))
        else:
            if d.get('source_family')=='two_period_waste_collection_corridor':
                n=len(points);failure=F(failure_weight(mean_load,cap,n,corridor_tails(n)),2**n)
            else:
                atoms = itertools.product(d['error_law']['values'], repeat=len(points))
                failure = F(sum(mean_load+sum(errors) > cap for errors in atoms), 2**len(points))
        detour = F(sum(d['supplied_detour_cost'][t][i] for i in points), len(points))
        failure_cost += F(d['psi'])*detour*failure
        day.update(selected_level=target, pickup=q, load=loads, mean_trip_load=mean_load,
                   trip_detour_cost=str(detour), route_failure_probability=str(failure))
    for t, day in enumerate(days):
        src, dst = d['origins'][t], d['destinations'][t]
        departures = sum(i == src for i, j in day['x_one'])
        arrivals = sum(j == dst for i, j in day['x_one'])
        if t+1 < len(days):
            next_period = t+1
            rhs21 = sum(i == dst for i, j in days[t+1]['x_one'])
            lhs39 = days[t+1]['load'][src]
            kind = 'departure of next actual tour'
        else:
            next_period = None
            rhs21 = arrivals
            lhs39 = d['terminal']['next_load_lower_bound']
            kind = 'accepted final arrival under input boundary record'
        rhs39 = day['load'][dst]
        if departures != arrivals or arrivals != rhs21 or lhs39 < rhs39:
            raise ArithmeticError('depot continuity witness')
        links.append({'period': t, 'origin': src, 'origin_departures': departures, 'destination': dst,
                      'destination_arrivals': arrivals, 'next_actual_period': next_period, 'eq21_rhs': rhs21,
                      'eq21_rhs_role': kind, 'eq39_next_load_node': src, 'eq39_lhs': lhs39, 'eq39_rhs': rhs39})
    stock_cost = F(0)
    for i in points:
        for t, probability in enumerate(stock_prob[i]):
            visited = days[t]['y'][i] if t < len(days) else d['terminal']['regular_visit_after_horizon']
            stock_cost += (d['overflow_cost'][i]+(1-visited)*d['emergency_cost'][i])*probability
    duration = sum(day['duration'] for day in days)
    actions = {'periods': days, 'chosen_visit_combination': {i: d['visit_combinations'][i][0] for i in points},
               'inventory': inventory, 'horizon_work_lower': duration, 'horizon_work_upper': duration}
    cert = {'depot_rows': links, 'regular_visit_after_horizon': d['terminal']['regular_visit_after_horizon'],
            'stockout_probabilities': {i: list(map(str, values)) for i, values in stock_prob.items()}}
    return actions, cert, stock_cost, failure_cost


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


def corridor_route(d,t):
    # Enumerate both orders at each consecutive pair, retaining the best route per exit.
    origin=d['origins'][t];dest=d['destinations'][t];stop='D0';distance=d['distance']
    frontier={origin:(0,())}
    for a,b in corridor_groups(d,t):
        following={}
        for first,last in ((a,b),(b,a)):
            cost,seq=min((length+distance[exit][first]+distance[first][last],route+(first,last)) for exit,(length,route) in frontier.items())
            following[last]=(cost,seq)
        frontier=following
    length,order=min((cost+distance[exit][stop]+distance[stop][dest],route) for exit,(cost,route) in frontier.items())
    path=[origin,*order,stop,dest];start=dict.fromkeys(d['nodes'],0)
    for i,j in zip(path,path[1:]):start[j]=start[i]+d['service'][i]+d['travel'][t][i][j]
    duration=start[dest];cost=d['fixed_cost'][0]+d['distance_rate']*length+d['time_rate']*duration
    return {'period':t,'route':path,'x_one':[list(edge) for edge in zip(path,path[1:])],'y':{i:int(i in path) for i in d['nodes']},'z':1,'start_time':start,'distance':length,'duration':duration,'work_lower':duration,'work_upper':duration,'routing_cost':cost}, {'period':t,'admissible_orders':str(2**(len(order)//2)),'minimum_rc':cost}

def corridor_inventory(d):
    points=d['points'];n=len(points);base=sum(d['levels'][i][0] for i in points);cap=d['vehicle_capacity']
    limit=cap-base+sum(d['initial'].values());saved=[-1]*(limit+1);saved[0]=0;flags=[]
    total=sum(d['overflow_cost'].values())
    for i in points:
        low,high=d['levels'][i];weight=high-low;gain=d['overflow_cost'][i];flag=bytearray(limit+1)
        for x in range(limit,weight-1,-1):
            previous=saved[x-weight]
            if previous>=0 and previous+gain>saved[x]:saved[x]=previous+gain;flag[x]=1
        flags.append(flag)
    tails=corridor_tails(n)
    premium=F(d['psi'])*F(sum(d['supplied_detour_cost'][1].values()),n)
    # A higher final order cannot reduce the charge and no terminal stockout is possible.
    # With no final increment, risk is nondecreasing in the total pickup.
    val,x=min((F(total-gain,2)+premium*F(failure_weight(base-x,cap,n,tails),2**n),x) for x,gain in enumerate(saved) if gain>=0 and base-x<=cap)
    best_x=x;chosen=set()
    for i,flag in zip(reversed(points),reversed(flags)):
        if flag[x]:chosen.add(i);x-=d['levels'][i][1]-d['levels'][i][0]
    assert x==0
    return val,(chosen,set()),{'minimum_inventory_and_risk':str(val),'proven_second_day_increment':0}


def solve(d, instance_id):
    corridor=d.get('source_family')=='two_period_waste_collection_corridor'
    if corridor:d=expand_corridor(d)
    try:
        check_domain(d)
    except (ValueError, TypeError, KeyError, IndexError) as error:
        return {'instance_id': instance_id, 'status': 'UNSUPPORTED_INPUT', 'reason': str(error), 'actions': [], 'lower_bound': None, 'upper_bound': None}
    days = []
    route_tables = []
    for t in d['periods']:
        day, table = corridor_route(d,t) if corridor else best_route(d, t)
        days.append(day)
        route_tables.append(table)
    inv_bound, selected, inventory_table = corridor_inventory(d) if corridor else best_inventory(d)
    cert = {'route_enumeration': route_tables, 'inventory_dp': inventory_table}
    if any(day is None for day in days) or selected is None:
        return {'instance_id': instance_id, 'status': 'INFEASIBLE', 'actions': [], 'lower_bound': '+infinity', 'upper_bound': None, 'certificate': cert}
    lower = sum(r['minimum_rc'] for r in route_tables)+inv_bound
    actions, witness, stock_cost, failure_cost = lift(d, days, selected)
    routing = sum(day['routing_cost'] for day in days)
    upper = routing+stock_cost+failure_cost
    if lower != upper:
        raise ArithmeticError('exact lower and witness values differ')
    cert.update(witness)
    cert['exact_bounds'] = {'lower': str(lower), 'upper': str(upper)}
    approx = float(upper)
    numeric_lower = math.nextafter(approx, -math.inf) if F.from_float(approx) > lower else approx
    numeric_upper = math.nextafter(approx, math.inf) if F.from_float(approx) < upper else approx
    return {'instance_id': instance_id, 'status': 'OPTIMAL', 'objective_value': approx, 'objective_exact': str(upper),
            'lower_bound': numeric_lower, 'upper_bound': numeric_upper, 'lower_bound_exact': str(lower), 'upper_bound_exact': str(upper),
            'components_exact': {'RC': str(routing), 'ESOEDC': str(stock_cost), 'ERFC': str(failure_cost)},
            'actions': actions, 'certificate': cert}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    d = json.loads(args.instance.read_bytes())
    instance_id = d.get('instance_id', d.get('metadata', {}).get('instance_id', args.instance.stem))
    result = solve(d, instance_id)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes((json.dumps(result, indent=2, allow_nan=False)+'\n').encode('utf-8'))


if __name__ == '__main__':
    main()
