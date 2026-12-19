import argparse
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


FAMILY = 'paper20_line_binary_plan_pricing_v1'
SOURCE = 'ebb68840213dfd9710b55e2b9a912242df9fa828fc8fc7dbedaf4c4a78d6a678'
PRINTED_SOURCE = '3675e561ec91c109dda610ec6d1f1e5a272637448bc93be0c08289524e4e8337'


def need(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    return type(value) is int


def ratio(value):
    value = Fraction(value)
    return [value.numerator, value.denominator]


def rectangle(ring):
    need(len(ring) == 5, 'expected a closed rectangular ring')
    left, bottom = ring[0]
    right, top = ring[2]
    need(all(type(v) in (int, Fraction) for point in ring for v in point), 'coordinate type')
    expected = [[left, bottom], [right, bottom], [right, top], [left, top], [left, bottom]]
    need(left < right and bottom < top and ring == expected, 'rectangle geometry')
    return left, bottom, right, top


def contains(bounds, x, y):
    return bounds[0] <= x <= bounds[2] and bounds[1] <= y <= bounds[3]


def registry(values, mapping):
    need(all(isinstance(s, str) for s in values) and len(set(values)) == len(values), 'registry identifiers')
    need(set(values) == set(mapping), 'registry coverage')


def serve(onboard, stop):
    if stop > 0:
        need(onboard == 0, 'pickup violates unit capacity')
        return stop
    need(onboard == -stop, 'delivery identity or precedence violation')
    return 0


def decode(route, passenger, pickup, delivery):
    a, b = pickup - 1, delivery - 2
    need(0 <= a <= b <= len(route), 'final insertion ranks')
    return route[:a] + (passenger,) + route[a:b] + (-passenger,) + route[b:]


def solve(case, input_bytes):
    need(case['paper'] == 20 and case['mathematical_model_sha256'] == SOURCE, 'paper or source hash')
    need(case['family'] == FAMILY, 'unsupported routing or pricing family')
    f, horizon, k = case['F'], case['N'], case['k']
    need(all(integer(v) for v in (f, horizon, k)), 'integral dimensions and event index required')
    need((f, horizon) in ((2, 2), (3, 3), (4, 4)), 'unsupported tier dimensions')
    need(case['derived']['N_u'] == horizon, 'control horizon')
    need(case['constants'] == {'B_L_1': [1, -1, 0, 0], 'B_T_1': [[0], [0], [1], [0]]}, 'printed selectors')
    vehicles = [str(i) for i in range(1, f + 1)]
    initial = case['initial']
    for field in ('S', 'T', 'L', 'position', 'onboard'):
        need(set(initial[field]) == set(vehicles), 'initial vehicle keys for ' + field)
    need(case['vehicle_capacity'] == {v: 1 for v in vehicles}, 'unit capacities required')
    source_inputs = case['unresolved']
    area, travel, requests = (source_inputs[key] for key in ('A', 'Gamma_evaluator', 'requests'))
    coordinates, zones = area['locations'], area['zones']
    registry(requests['location_ids'], coordinates)
    registry(requests['zone_ids'], zones)
    need(area['coordinate_unit'] == 'km' and area['coordinate_system'] == 'local_planar', 'geographic units')
    bounds = rectangle(area['boundary'])
    zone_bounds = {s: rectangle(z['boundary']) for s, z in zones.items()}
    for left, bottom, right, top in zone_bounds.values():
        need(contains(bounds, left, bottom) and contains(bounds, right, top), 'zone outside area')
    x3 = {}
    for loc, (x, y) in coordinates.items():
        need(integer(x) and y == 0 and contains(bounds, x, y), 'expected registered points on the service line')
        x3[loc] = 3 * x
    need(travel['family'] == 'constant_speed_euclidean' and travel['time_unit'] == 'minutes', 'travel evaluator')
    motion = travel['constant_speed']
    need(motion['speed_km_per_hour'] == 20 and motion['transfer_delay_by_location'] == {s: 0 for s in x3}, 'motion parameters')
    labels = requests['passenger_ids']
    pricing = case['pricing']
    need(pricing['state_rule'] == 'physical_after_stop_at_issue', 'pricing convention')
    coefficients = pricing['z_by_passenger_and_kind']
    registry(labels, coefficients)
    code = {s: i for i, s in enumerate(labels, 1)}
    z = {}
    for label, pair in coefficients.items():
        need(set(pair) == {'pickup', 'delivery'} and all(integer(v) for v in pair.values()), 'numeric coefficient table')
        z[code[label]] = 1
        z[-code[label]] = 0

    last = 2 ** horizon - 1
    history = {row['node']: row for row in case['history']}
    need(len(case['history']) == last and set(history) == set(range(1, last + 1)), 'complete binary prefix tree')
    passenger, clocks, frequency, mass = {}, {}, {}, {}
    destination = {}
    for n in range(1, last + 1):
        row = history[n]
        parent = n // 2
        need(integer(row['node']) and row['parent'] == parent, 'history parent')
        clocks[n], frequency[n] = row['clock'], row['frequency']
        need(integer(clocks[n]) and integer(frequency[n]) and frequency[n] > 0, 'history inputs')
        if parent:
            need(clocks[n] > clocks[parent], 'increasing call clocks')
            mass[n] = mass[parent] * frequency[n] / 4
        else:
            need(frequency[n] == 1, 'known root frequency')
            mass[n] = Fraction(1)
        request = row['request']
        p = code[request['passenger_id']]
        need(p not in destination, 'arrival identity reused')
        passenger[n] = p
        for stop, location_key, zone_key in ((p, 'pickup_location_id', 'origin_zone_id'), (-p, 'delivery_location_id', 'destination_zone_id')):
            loc = request[location_key]
            need(contains(zone_bounds[request[zone_key]], *coordinates[loc]), 'request point outside its zone')
            destination[stop] = loc
    for n in range(1, 2 ** (horizon - 1)):
        need(frequency[2 * n] + frequency[2 * n + 1] == 4, 'sibling frequency total')
    need(requests['current'] == history[1]['request'], 'known request record')
    need(all(len(a) == horizon for a in (case['H'], case['p'], case['stage_map'], requests['patterns'])), 'stage count')
    for t in range(1, horizon + 1):
        depth = min(t, horizon - 1)
        width = 2 ** depth
        patterns = requests['patterns'][t - 1]
        probs, slots = case['p'][t - 1], case['stage_map'][t - 1]
        need(case['H'][t - 1] == len(patterns) == len(probs) == len(slots) == width, 'stage row width')
        need(len({(r['origin_zone_id'], r['destination_zone_id']) for r in patterns}) == width, 'ambiguous OD at this depth')
        for i, n in enumerate(range(width, 2 * width)):
            issued = n // 2 if t < horizon else n
            need(slots[i] == {'history': n, 'price_slot': issued, 'previous_slot': issued // 2}, 'stage cost lookup')
            need(patterns[i] == history[n]['request'] and Fraction(probs[i]) == mass[n], 'stage predictor correspondence')

    start = []
    for vehicle in vehicles:
        stops = initial['S'][vehicle]
        need(len(stops) == 2 and initial['onboard'][vehicle] == [], 'expected a pending pair in an empty vehicle')
        a, b = stops
        p = code[a['passenger_id']]
        need(a['kind'] == 'pickup' and b['kind'] == 'delivery' and b['passenger_id'] == a['passenger_id'], 'initial service pair')
        need(p not in destination, 'initial assignment is not unique')
        destination[p], destination[-p] = a['location_id'], b['location_id']
        anchor = x3[initial['position'][vehicle]]
        origin, dest = x3[destination[p]], x3[destination[-p]]
        first = clocks[1] + abs(origin - anchor)
        need(initial['L'][vehicle] == [0, 1, 0] and initial['T'][vehicle] == [clocks[1], first, first + abs(dest - origin)], 'historical state alignment')
        start.append((anchor, 0, (p, -p)))
    start = tuple(start)
    need(set(destination) == set(z), 'passenger and service coverage')
    target = {s: x3[loc] for s, loc in destination.items()}

    def evaluate(car, clock, details):
        x, onboard, route = car
        elapsed = total = 0
        rows = []
        # If row 0 of (9) exists, let its signed contribution be the free symbol d0.
        # At rank 0 the printed load is L0 + 0*d0.
        printed_base, printed_factor, previous_leg = int(bool(onboard)), 0, 0
        constant = factor = 0
        for rank, stop in enumerate(route, 1):
            leg = abs(target[stop] - x)
            elapsed += leg
            load_before = int(bool(onboard))
            ride, wait = load_before * leg, z[stop] * elapsed
            total += ride + wait
            onboard = serve(onboard, stop)
            if details:
                delta = leg - previous_leg
                constant += printed_base * delta + z[stop] * leg
                factor += printed_factor * delta
                # Strictly lower triangular B_L^2 now includes row 0 and stops before this one.
                printed_base, printed_factor, previous_leg = load_before, 1, leg
                rows.append({'rank': rank, 'signed_stop': stop, 'location_id': destination[stop],
                             'descriptor': [int(stop > 0), int(stop < 0), leg, abs(stop)],
                             'load_before': load_before, 'load_after': int(bool(onboard)),
                             'departure_clock': clock + elapsed, 'z': z[stop],
                             'travel_term': ride, 'waiting_term': wait,
                             'appendix_conditional_clock': clock + leg,
                             'appendix_conditional_load_affine': [printed_base, printed_factor]})
            x = target[stop]
        need(onboard == 0, 'route must discharge its last onboard passenger')
        return total, rows, (constant, factor)

    @lru_cache(maxsize=None)
    def price(car):
        return evaluate(car, 0, False)[0]

    def advance(state, minutes):
        result = []
        for x, onboard, route in state:
            remaining, completed = minutes, 0
            for stop in route:
                dest = target[stop]
                duration = abs(dest - x)
                if duration > remaining:
                    x += remaining if dest > x else -remaining
                    break
                x = dest
                remaining -= duration
                onboard = serve(onboard, stop)
                completed += 1
            result.append((x, onboard, route[completed:]))
        return tuple(result)

    def choices(n, state):
        for j, (x, onboard, route) in enumerate(state):
            loads = [int(bool(onboard))]
            for stop in route:
                loads.append(loads[-1] + (1 if stop > 0 else -1))
            for a in range(len(loads)):
                for b in range(a, len(loads)):
                    if max(loads[a:b + 1]) + 1 > 1:
                        continue
                    pu, de = a + 1, b + 2
                    new_route = decode(route, passenger[n], pu, de)
                    updated = state[:j] + ((x, onboard, new_route),) + state[j + 1:]
                    yield (j + 1, pu, de), updated

    trace, memo = [], {}
    cache_hits = 0

    def visit(n, state):
        nonlocal cache_hits
        key = (n, state)
        if key in memo:
            cache_hits += 1
            return memo[key]
        depth = n.bit_length() - 1
        denominator = 4 ** (horizon - 1 - depth)
        alternatives = []
        minimum, chosen = None, None
        for action, after in choices(n, state):
            children = []
            if 2 * n > last:
                numerator = sum(price(car) for car in after)
            else:
                numerator = 0
                for child in (2 * n, 2 * n + 1):
                    incoming = advance(after, clocks[child] - clocks[n])
                    ref = visit(child, incoming)
                    children.append(ref)
                    numerator += frequency[child] * trace[ref - 1]['minimum_numerator']
            alternatives.append([*action, numerator, children])
            if minimum is None or numerator < minimum:
                minimum, chosen = numerator, action
        need(minimum is not None, 'no feasible insertion')
        pair_count = sum((len(route) + 2) * (len(route) + 1) // 2 for _, _, route in state)
        ref = len(trace) + 1
        trace.append({'ref': ref, 'node': n, 'incoming_state': state, 'rank_pairs_tested': pair_count,
                      'capacity_rejections': pair_count - len(alternatives), 'denominator': denominator,
                      'alternatives': alternatives, 'minimum_numerator': minimum, 'minimizer': chosen})
        memo[key] = ref
        return ref

    root_ref = visit(1, start)
    policy, transitions, prices, affines = {}, [], {}, {}

    def describe(slot, state, clock):
        records, values, forms = [], [], []
        for j, car in enumerate(state, 1):
            value, rows, form = evaluate(car, clock, True)
            need(value == price(car), 'route pricing replay')
            values.append(value)
            forms.append(form)
            records.append({'vehicle': j, 'anchor_x_thirds_km': car[0], 'initial_onboard': car[1],
                            'reference_clock': clock, 'ordinary_stop_count': len(rows), 'rows': rows,
                            'physical_plan_cost': value, 'appendix_conditional_cost_affine': form})
        prices[slot], affines[slot] = values, forms
        return records

    baseline = describe(0, start, clocks[1])

    def replay(n, state):
        ref = memo[(n, state)]
        j, pu, de = trace[ref - 1]['minimizer']
        x, onboard, old = state[j - 1]
        p = passenger[n]
        route = decode(old, p, pu, de)
        need(tuple(s for s in route if abs(s) != p) == old and route[pu - 1] == p and route[de - 1] == -p, 'deletion and final ranks')
        after = state[:j - 1] + ((x, onboard, route),) + state[j:]
        policy[n] = {'node': n, 'parent': n // 2, 'event_index': k + n.bit_length() - 1,
                     'call_clock': clocks[n], 'mass': ratio(mass[n]), 'bellman_ref': ref,
                     'incoming_state': state, 'arrival_label': labels[p - 1], 'action': [j, pu, de],
                     'issued_state': after, 'routes': describe(n, after, clocks[n])}
        if 2 * n <= last:
            for child in (2 * n, 2 * n + 1):
                dt = clocks[child] - clocks[n]
                incoming = advance(after, dt)
                completed = []
                for before, now in zip(after, incoming):
                    count = len(before[2]) - len(now[2])
                    need(now[2] == before[2][count:], 'surviving order')
                    completed.append(before[2][:count])
                transitions.append({'parent': n, 'child': child, 'elapsed_minutes': dt,
                                    'completed_prefix_by_vehicle': completed, 'arrival_state': incoming})
                replay(child, incoming)

    replay(1, start)
    direct = Fraction(0)
    formal_constant = Fraction(0)
    formal_factors = {}
    stage_trace = []
    for t, row in enumerate(case['stage_map'], 1):
        terms, subtotal = [], Fraction(0)
        for h, record in enumerate(row, 1):
            n, current, prev = (record[s] for s in ('history', 'price_slot', 'previous_slot'))
            weight = mass[n]
            deltas = [v - u for v, u in zip(prices[current], prices[prev])]
            weighted = weight * sum(deltas)
            subtotal += weighted
            terms.append({'h': h, **record, 'probability': ratio(weight), 'C_previous': prices[prev],
                          'C_current': prices[current], 'vehicle_increments': deltas,
                          'weighted_fleet_increment': ratio(weighted)})
            for slot, sign in ((current, 1), (prev, -1)):
                for vehicle, (constant, factor) in enumerate(affines[slot], 1):
                    formal_constant += sign * weight * constant
                    key = (slot, vehicle)
                    formal_factors[key] = formal_factors.get(key, 0) + sign * weight * factor
        stage_trace.append({'t': t, 'objective_event_index': k + t, 'terms': terms, 'subtotal': ratio(subtotal)})
        direct += subtotal
    root = trace[root_ref - 1]
    optimal_terminal = Fraction(root['minimum_numerator'], root['denominator'])
    leaf_mean = sum(mass[n] * sum(prices[n]) for n in range(2 ** (horizon - 1), last + 1))
    need(leaf_mean == optimal_terminal and direct == optimal_terminal - sum(prices[0]), 'policy objective and Bellman value disagree')
    depth_counts = [0] * horizon
    tested = feasible = 0
    for entry in trace:
        depth_counts[entry['node'].bit_length() - 1] += 1
        tested += entry['rank_pairs_tested']
        feasible += len(entry['alternatives'])
    ordered = [policy[n] for n in range(1, last + 1)]
    stops_by_node = [sum(len(car[2]) for car in rec['issued_state']) for rec in ordered]
    w0 = sum(len(car[2]) for car in start)
    dimensions = {'input_utf8_bytes': input_bytes, 'F': f, 'N': horizon, 'N_u': horizon,
                  'history_nodes_by_depth': [2 ** d for d in range(horizon)], 'decision_nodes': last,
                  'H': case['H'], 'probability_entries': sum(case['H']), 'stage_pattern_records': sum(case['H']),
                  'distinct_passengers': len(labels), 'location_points': len(x3), 'zone_rings': len(zones),
                  'polygon_coordinate_pairs': len(area['boundary']) + sum(len(z['boundary']) for z in zones.values()),
                  'delay_entries': len(motion['transfer_delay_by_location']), 'numeric_z_entries': len(z),
                  'initial_ordinary_stops': w0, 'initial_load_and_clock_entries': 2 * (w0 + f),
                  'selected_vehicle_route_blocks': f * last, 'issued_stops_by_node': stops_by_node,
                  'selected_ordinary_descriptor_entries': 4 * sum(stops_by_node),
                  'selected_physical_load_and_clock_entries_including_anchors': 2 * (sum(stops_by_node) + f * last),
                  'distinct_Bellman_states_by_depth': depth_counts, 'memo_hits': cache_hits,
                  'enumerated_rank_pairs': tested, 'feasible_alternatives': feasible, 'capacity_rejections': tested - feasible}
    return {'instance_id': case['instance_id'], 'status': 'OPTIMAL', 'family': FAMILY,
            'scope': 'Full general-horizon expected-increment problem on the supplied tree, using the source-selected issue-time route, pickup indicator, cumulative departure clock and after-stop occupancy. The conflicting literal Appendix A matrix product is reported separately.',
            'pricing': 'Each issued route uses cumulative leg times and after-stop loads. z is one at a pickup and zero at a delivery. The legacy passenger prices remain in the input. Slot 0 is the preceding plan. Only node 1 is applied now.',
            'encoding': {'state_per_vehicle': ['x in thirds of a kilometre', 'onboard passenger code or zero', 'signed pending stop codes'],
                         'positive_codes_in_order': labels, 'signs': 'positive pickup, negative delivery',
                         'action': ['one-based vehicle', 'final pickup rank', 'final delivery rank'],
                         'exact_ratios': '[numerator, positive denominator]',
                         'Bellman_alternative': ['vehicle', 'pu', 'de', 'conditional terminal value numerator', 'child refs in binary order']},
            'dimensions': dimensions, 'applied_action': policy[1]['action'], 'baseline_routes': baseline,
            'policy': ordered, 'physical_transitions': transitions, 'stage_trace': stage_trace,
            'objective_certificate': {'baseline_fleet_cost': sum(prices[0]), 'expected_terminal_fleet_cost': ratio(leaf_mean),
                                      'direct_equation_7_under_pricing_convention': ratio(direct),
                                      'Bellman_minimum_minus_baseline': ratio(optimal_terminal - sum(prices[0])), 'root_ref': root_ref},
            'printed_operator_diagnostic': {'interpretation': 'Conditionally use rows 0 through w of (9), the displayed column selector, and this family\'s price slots, clocks and the pickup indicator. Each affine pair is [constant, coefficient of d0] where d0 is the unspecified signed anchor contribution for that vehicle and slot. The diagonal time operator selects the individual leg. This diagnostic uses the physically optimized policy.',
                                            'objective_constant': ratio(formal_constant),
                                            'nonzero_d0_terms': [{'price_slot': s, 'vehicle': j, 'coefficient': ratio(v)} for (s, j), v in sorted(formal_factors.items()) if v]},
            'Bellman_postorder_trace': trace}


def reject_constant(s):
    raise ValueError('nonfinite JSON number ' + s)


def tree_arrays(case):
    import numpy as np
    if case['F']!=2 or case['N'] not in range(2,21) or case['fleet']!={'initial_hubs':[0,1],'pending_pickup_hub':[0,1],'pending_delivery_hub':[1,0],'capacity':[1,1]}:raise ValueError('unsupported fleet or depth')
    if case['service_line']!={'hub_positions_km':[0,1],'speed_km_per_hour':20,'transfer_delay_minutes':0} or case['clock']['interarrival_minutes']<15:raise ValueError('incoming routes have not necessarily cleared')
    tree=case['call_tree'];N=case['N'];end=1<<N;G=end;nodes=np.arange(end,dtype=np.int64)
    if tree['encoding']!='dyadic_stage_origins_two_transfer_hubs' or tree['origin_permutation_odd']%2!=1 or tree['root_dropoff_hub'] not in (0,1) or tree['total_frequency']!=4 or tree['left_or_right_frequency']!=[1,3]:raise ValueError('incorrect finite predictor')
    # Siblings have complementary transfer destinations and positive masses.
    odd=tree['origin_permutation_odd'];offset=tree['origin_offset'];seed=tree['branch_seed'];bits=((nodes*1103515245+seed)^(nodes*214013+(seed>>5)))
    left=(1+2*((bits>>15)&1)).astype(np.int8);hub=(((bits[nodes//2]>>9)&1)^(nodes&1)).astype(np.int8);hub[1]=tree['root_dropoff_hub']
    origin=np.zeros(end,dtype=np.int64)
    for level in range(N):
        w=1<<level
        origin[w:2*w]=((2*((nodes[:w]*odd+offset)%w)+1)*(G//(2*w)))
    return N,end,G,hub,origin,left


def taxi_values(case):
    import numpy as np
    N,end,G,hub,x,left=tree_arrays(case);V=np.zeros((end,2),dtype=np.int64);policy=np.zeros((end,2),dtype=np.uint8)
    # Incoming fleets are either split or both at the parent's transfer hub.
    # Both patterns are reachable at each node. Vehicle identities are recovered
    # when issuing each plan and are immaterial only to this Bellman value.
    for level in range(N-1,0,-1):
        w=1<<level;n=np.arange(w,2*w);dest=hub[n];prior=hub[n//2]
        if level==N-1:
            ride=np.abs(dest.astype(np.int64)*G-x[n]);cost=np.stack([3*(ride+x[n]),3*(ride+G-x[n])],axis=1)
            V[n,0]=cost.min(axis=1);policy[n,0]=cost.argmin(axis=1);V[n,1]=cost[np.arange(w),prior];policy[n,1]=prior
        else:
            avg=left[n,None]*V[2*n]+(4-left[n,None])*V[2*n+1]
            v0=avg[np.arange(w),dest];v1=avg[np.arange(w),1-dest]
            policy[n,0]=v1<v0;V[n,0]=np.minimum(v0,v1)
            V[n,1]=avg[np.arange(w),(prior==dest).astype(int)];policy[n,1]=prior
    first=left[1]*V[2]+(4-int(left[1]))*V[3];rd=int(hub[1]);modes=[0,int(rd!=1),0,int(rd!=0)];root_values=[int(first[m]) for m in modes]
    act=min(range(4),key=lambda j:root_values[j]);return (N,end,G,hub,x,left),V,policy,act,root_values



def solve_shared_taxi(case,limit):
    import base64,time,zlib
    from fractions import Fraction
    import numpy as np
    import gurobipy as gp
    from scipy.sparse import coo_array
    started=time.monotonic();(N,end,G,hub,x,left),V,policy,act,rootvals=taxi_values(case);last=end-1
    nv=1+2*(end-2);nr=4+3*(end-2);rhs=np.zeros(nr);chosen=np.zeros(nr,dtype=bool);rr=[];cc=[];vv=[]
    def emit(r,c,v):
        r,c=np.broadcast_arrays(r,c);rr.append(r.ravel());cc.append(c.ravel());vv.append(np.broadcast_to(v,r.shape).ravel())
    def col(node,mode):return 1+2*(node-2)+mode
    root_modes=np.array([0,int(hub[1]!=1),0,int(hub[1]!=0)]);rows=np.arange(4)
    emit(rows,0,1.);emit(rows,col(2,root_modes),-left[1]/4.);emit(rows,col(3,root_modes),-(4-left[1])/4.);chosen[act]=True
    for level in range(1,N):
        w=1<<level;n=np.arange(w,2*w,dtype=np.int32);dest=hub[n];prev=hub[n//2]
        for a in (0,1,2):
            # a=0/1 selects the matching starting hub of a split fleet.
            # The final row dispatches the only available type of a pooled fleet.
            mode=int(a==2);r=4+3*(n-2)+a;available=prev if mode else a
            emit(r,col(n,mode),1.);chosen[r]=(policy[n,0]==a) if mode==0 else True
            if level==N-1:
                rhs[r]=3*(np.abs(available*float(G)-x[n])+np.abs(dest.astype(float)*G-x[n]))/G
            else:
                out=(prev==dest).astype(np.int32) if mode else (available!=dest).astype(np.int32)
                emit(r,col(2*n,out),-left[n]/4.);emit(r,col(2*n+1,out),-(4-left[n])/4.)
    A=coo_array((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(nr,nv)).tocsc();del rr,cc,vv
    obj=np.zeros(nv);obj[0]=1
    with gp.Env(empty=True) as env:
        env.setParam('OutputFlag',0);env.setParam('Threads',1);env.start()
        with gp.loadModel(env=env,numvars=nv,numconstrs=nr,modelsense=gp.GRB.MAXIMIZE,obj=obj,lb=np.full(nv,-gp.GRB.INFINITY),rhs=rhs,sense=np.full(nr,b'<',dtype='S1'),constr_csc=(A.data,A.indices,A.indptr)) as model:
            del A,obj,rhs
            model.setAttr('VBasis',np.zeros(nv,dtype=np.int8));model.setAttr('CBasis',np.where(chosen,-1,0).astype(np.int8));model.Params.Method=0;model.Params.Presolve=0
            model.Params.TimeLimit=max(.001,float(limit)-(time.monotonic()-started));model.optimize()
            if model.Status!=gp.GRB.OPTIMAL:raise ArithmeticError('full finite history Bellman LP failed '+str(model.Status))
            terminal=Fraction(min(rootvals),G*4**(N-1));native=np.asarray(model.getAttr('X'));worst=abs(native[0]-float(terminal))
            for lv in range(1,N):
                w=1<<lv;ix=col(w,0);expected=V[w:2*w].astype(float)/(G*4**(N-1-lv));worst=max(worst,float(np.max(np.abs(native[ix:ix+2*w].reshape(-1,2)-expected))))
            if worst>1e-8:raise ValueError('native Bellman state differs from exact rational value')
            stats=dict(variables=model.NumVars,constraints=model.NumConstrs,nonzeros=model.NumNZs,raw_status=model.Status,native_runtime=model.Runtime,history_nodes=last,source_three_action_coordinates=3*last,max_value_error=worst,source_terminal_native_objective=model.ObjVal)
    # Recover vehicle identities for the single nonanticipating physical policy.
    chosen_vehicle=np.zeros(end,dtype=np.uint8);chosen_vehicle[1]=act//2+1
    pre=np.zeros((end,2),dtype=np.uint8);post=[1,0]
    if act%2:post[act//2]=int(hub[1])
    pre[2:4]=post
    for level in range(1,N):
        w=1<<level;n=np.arange(w,w*2);mode=(pre[n,0]==pre[n,1]).astype(int);wanted=policy[n,mode];car=(pre[n,0]!=wanted).astype(int);chosen_vehicle[n]=car+1
        if level<N-1:
            nxt=pre[n].copy();nxt[np.arange(w),car]=hub[n];pre[2*w:4*w]=np.repeat(nxt,2,axis=0)
    value=terminal-6
    return dict(status='OPTIMAL',instance_id=case['instance_id'],objective_value=float(value),objective_exact=str(value),solver_metadata=stats,
       variables={'encoding':'breadth_first_vehicle_ids','vehicle':base64.b64encode(zlib.compress(chosen_vehicle[1:].tobytes())).decode(),'root_pickup_rank':3 if act%2 else 1,'root_delivery_rank':4 if act%2 else 2,'later_pickup_delivery_ranks':[1,2]})



def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--time-limit',type=float,default=3600)
    args = parser.parse_args()
    instance_id = None
    try:
        raw = args.instance.read_bytes()
        case = json.loads(raw.decode('utf-8'), parse_float=Fraction, parse_constant=reject_constant)
        need(isinstance(case, dict) and isinstance(case.get('instance_id'), str), 'expected an identified instance')
        instance_id = case['instance_id']
        result = solve_shared_taxi(case,args.time_limit) if case.get('family')=='source_binary_pickup_line' else solve(case,len(raw))
    except (ValueError, KeyError, IndexError, TypeError, AttributeError, ArithmeticError) as err:
        result = {'instance_id': instance_id, 'status': 'unsupported_or_inconsistent_input', 'reason': str(err)}
    args.output.write_bytes((json.dumps(result, separators=(',', ':'), allow_nan=False) + '\n').encode('utf-8'))


if __name__ == '__main__':
    main()
