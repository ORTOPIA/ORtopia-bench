import argparse
import json
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path


FAMILY = 'paper20_line_binary_plan_pricing_v1'
SOURCE = 'ebb68840213dfd9710b55e2b9a912242df9fa828fc8fc7dbedaf4c4a78d6a678'
PRINTED_SOURCE = '3675e561ec91c109dda610ec6d1f1e5a272637448bc93be0c08289524e4e8337'
LIMITS = [
    'The optimum covers every feasible allocation and insertion on the supplied scenario tree under the identified source formulation.',
    'The literal appendix operator is a distinct conflicting printed alternative. Its symbolic diagnostic does not enter the selected objective.',
    'One invocation verifies one supplied instance. Seed provenance, empirical demand calibration and collection-wide generation are outside this check.'
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def equal(actual, expected, label):
    if actual != expected:
        if type(expected) is int and type(actual) is int:
            raise ValueError(f'{label}: expected {expected}, received {actual}')
        raise ValueError(f'{label} differs from the required or recomputed value')


def fields(record, expected, label):
    equal(set(record), set(expected), label + ' fields')
    for key, value in expected.items():
        equal(record[key], value, label + '.' + key)


def reject_number(token):
    raise ValueError('unexpected numeric literal ' + token[:80])


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON key ' + key[:80])
        result[key] = value
    return result


def read_document(path, integer_output=False):
    with path.open('rb') as stream:
        raw = stream.read()
    obj = json.loads(raw.decode('utf-8'), object_pairs_hook=unique_object,
                     parse_float=reject_number if integer_output else Fraction,
                     parse_constant=reject_number)
    def validate_types(value):
        if isinstance(value, dict):
            for child in value.values():
                validate_types(child)
        elif isinstance(value, list):
            for child in value:
                validate_types(child)
        else:
            require(type(value) in (str, int, Fraction), 'unexpected boolean or null in fixed-format data')
    validate_types(obj)
    require(isinstance(obj, dict), 'expected a JSON object')
    return obj, len(raw)


def ratio(value):
    value = Fraction(value)
    return [value.numerator, value.denominator]


def bounded_int(x, low, high, label):
    require(type(x) is int and low <= x <= high, label + ' outside fixed generator domain')
    return x


def registry(names, mapping, label):
    require(isinstance(names, list) and isinstance(mapping, dict), label + ' registry type')
    require(all(type(name) is str and name for name in names), label + ' identifier')
    equal(len(set(names)), len(names), label + ' distinct identifiers')
    equal(set(names), set(mapping), label + ' registry coverage')


def rectangle(ring, label):
    require(isinstance(ring, list) and len(ring) == 5, label + ' rectangle length')
    require(all(isinstance(pt, list) and len(pt) == 2 and
                all(type(v) in (int, Fraction) for v in pt) for pt in ring), label + ' coordinates')
    x0, y0 = ring[0]
    x1, y1 = ring[2]
    require(x0 < x1 and y0 < y1, label + ' degenerate rectangle')
    equal(ring, [[x0, y0], [x1, y0], [x1, y1], [x0, y1], [x0, y0]], label + ' boundary')
    return x0, y0, x1, y1


def contains(box, point):
    x, y = point
    return box[0] <= x <= box[2] and box[1] <= y <= box[3]


def wire_state(state):
    return [[x, onboard, list(route)] for x, onboard, route in state]


def state_key(data, fleet):
    require(isinstance(data, list) and len(data) == fleet, 'Bellman incoming fleet size')
    cars = []
    for car in data:
        require(isinstance(car, list) and len(car) == 3, 'malformed incoming car')
        x, onboard, route = car
        require(type(x) is int and type(onboard) is int and isinstance(route, list)
                and all(type(s) is int and s != 0 for s in route), 'malformed incoming state')
        cars.append((x, onboard, tuple(route)))
    return tuple(cars)


def passengers(onboard, route):
    identities = [onboard]
    for stop in route:
        if stop > 0 and onboard == 0:
            onboard = stop
        elif stop < 0 and onboard == -stop:
            onboard = 0
        else:
            return None
        identities.append(onboard)
    return tuple(identities) if onboard == 0 else None


def verify(case, sol, byte_count, checks):
    named = sol.get('scope')=='full_history_tree' and sol.get('encoding',{}).get('position')=='km'
    compact=named or 'Bellman_postorder_trace' not in sol
    equal(case['paper'], 20, 'paper')
    equal(case['mathematical_model_sha256'], SOURCE, 'declared model identifier')
    equal(case['family'], FAMILY, 'instance family')
    f, horizon, k = case['F'], case['N'], case['k']
    require(type(f) is int and type(horizon) is int and (f, horizon) in ((2, 2), (3, 3), (4, 4)), 'unsupported dimensions')
    bounded_int(k, 1, 29, 'event index')
    require(type(case['seed']) is int, 'noninteger generator seed')
    equal(case['derived']['N_u'], horizon, 'control horizon')
    equal(case['constants'], {'B_L_1': [1, -1, 0, 0], 'B_T_1': [[0], [0], [1], [0]]}, 'printed selectors')
    equal(sol['instance_id'], case['instance_id'], 'solution instance identifier')
    if named:
        require(sol['family']==FAMILY and sol['pricing']=='physical_after_stop_at_issue'
                and sol['status'] in ('optimal','feasible'), 'Named policy scope')
    else:
        require(sol['status']=='OPTIMAL' or compact and sol['status']=='FEASIBLE', 'solution status')
    if not compact: equal(sol['family'], FAMILY, 'solution family')
    if not compact: equal(sol['scope'], 'Full general-horizon expected-increment problem on the supplied tree, using the source-selected issue-time route, pickup indicator, cumulative departure clock and after-stop occupancy. The conflicting literal Appendix A matrix product is reported separately.', 'scope declaration')
    if not compact: equal(sol['pricing'], 'Each issued route uses cumulative leg times and after-stop loads. z is one at a pickup and zero at a delivery. The legacy passenger prices remain in the input. Slot 0 is the preceding plan. Only node 1 is applied now.', 'pricing declaration')
    vehicles = [str(j) for j in range(1, f + 1)]
    equal(case['vehicle_capacity'], {v: 1 for v in vehicles}, 'capacities')
    source = case['unresolved']
    area, travel, requests = source['A'], source['Gamma_evaluator'], source['requests']
    coords, zones = area['locations'], area['zones']
    registry(requests['location_ids'], coords, 'location')
    registry(requests['zone_ids'], zones, 'zone')
    equal([area['coordinate_system'], area['coordinate_unit']], ['local_planar', 'km'], 'coordinate system and units')
    region = rectangle(area['boundary'], 'service area')
    boxes = {key: rectangle(value['boundary'], 'zone ' + key) for key, value in zones.items()}
    for box in boxes.values():
        require(contains(region, box[:2]) and contains(region, box[2:]), 'zone outside service area')
    axis = {}
    for loc, pt in coords.items():
        require(isinstance(pt, list) and len(pt) == 2 and type(pt[0]) is int and pt[1] == 0
                and contains(region, pt), 'location outside registered service line')
        axis[loc] = 3 * pt[0]
    equal([travel['family'], travel['time_unit']], ['constant_speed_euclidean', 'minutes'], 'travel model')
    motion = travel['constant_speed']
    equal(motion['speed_km_per_hour'], 20, 'speed in km/hour')
    equal(motion['transfer_delay_by_location'], {loc: 0 for loc in axis}, 'complete zero delays')
    labels = requests['passenger_ids']
    pricing = case['pricing']
    equal(pricing['state_rule'], 'physical_after_stop_at_issue', 'state pricing rule')
    coefficients = pricing['z_by_passenger_and_kind']
    registry(labels, coefficients, 'passenger')
    codes = {label: i for i, label in enumerate(labels, 1)}
    z = {}
    for label, pair in coefficients.items():
        equal(set(pair), {'pickup', 'delivery'}, 'coefficient kinds')
        bounded_int(pair['pickup'], 1, 4, 'legacy pickup coefficient')
        z[codes[label]] = 1
        bounded_int(pair['delivery'], 1, 3, 'legacy delivery coefficient')
        z[-codes[label]] = 0
    if named:
        fields(sol['encoding'],dict(action=['vehicle','pickup_position','delivery_position'],
               index_base=1, trace_id_base=0, position='km', time='minutes', z='pickup indicator',
               value='conditional expected leaf fleet cost'),'named action encoding')
    else:
        fields(sol['encoding'], {
            'state_per_vehicle': ['x in thirds of a kilometre', 'onboard passenger code or zero', 'signed pending stop codes'],
            'positive_codes_in_order': labels, 'signs': 'positive pickup, negative delivery',
            'action': ['one-based vehicle', 'final pickup rank', 'final delivery rank'],
            'exact_ratios': '[numerator, positive denominator]',
            'Bellman_alternative': ['vehicle', 'pu', 'de', 'conditional terminal value numerator', 'child refs in binary order']
        }, 'certificate encoding')
    first_leaf = 2 ** (horizon - 1)
    last = 2 * first_leaf - 1
    nodes = range(1, last + 1)
    equal(len(labels), f + last, 'passenger count')
    history = {}
    for row in case['history']:
        n = bounded_int(row['node'], 1, last, 'history node')
        require(n not in history, 'duplicate history node')
        history[n] = row
    equal(set(history), set(nodes), 'complete prefix tree')
    clocks, freq, mass, arrival = {}, {}, {}, {}
    location = {}
    pickup_points = set()
    gaps = []
    for n in nodes:
        row = history[n]
        parent = n // 2
        equal(row['parent'], parent, f'parent of {n}')
        clocks[n], freq[n] = row['clock'], row['frequency']
        require(type(clocks[n]) is int and type(freq[n]) is int, 'noninteger clock or frequency')
        if parent:
            gaps.append(bounded_int(clocks[n] - clocks[parent], 4, 8, 'inter-call minutes'))
            require(freq[n] in (1, 3), 'unexpected branch frequency')
            mass[n] = mass[parent] * Fraction(freq[n], 4)
        else:
            bounded_int(clocks[n], 30, 99, 'initial clock')
            equal(freq[n], 1, 'known call frequency')
            mass[n] = Fraction(1)
        req = row['request']
        p = codes[req['passenger_id']]
        require(p not in location, 'reused arrival passenger')
        arrival[n] = p
        origin, dest = req['pickup_location_id'], req['delivery_location_id']
        for s, loc, zone in ((p, origin, req['origin_zone_id']), (-p, dest, req['destination_zone_id'])):
            require(contains(boxes[zone], coords[loc]), 'request outside declared zone')
            bounded_int(coords[loc][0], 1, 45, 'request abscissa')
            location[s] = loc
        require(axis[origin] != axis[dest] and axis[origin] not in pickup_points, 'arrival origins or destinations inconsistent with generator')
        pickup_points.add(axis[origin])
    for n in range(1, first_leaf):
        equal(mass[2*n] + mass[2*n + 1], mass[n], f'child mass at {n}')
    equal(requests['current'], history[1]['request'], 'known root request')
    for table in (case['H'], case['stage_map'], case['p'], requests['patterns']):
        require(isinstance(table, list) and len(table) == horizon, 'stage table height')
    stage_slots = []
    for t in range(1, horizon + 1):
        width = 2 ** min(t, horizon - 1)
        stage_nodes = range(width, 2 * width)
        patterns = [history[n]['request'] for n in stage_nodes]
        equal(len({(r['origin_zone_id'], r['destination_zone_id']) for r in patterns}), width, f'observable patterns at stage {t}')
        equal(case['H'][t-1], width, f'H at stage {t}')
        equal(requests['patterns'][t-1], patterns, f'pattern records at stage {t}')
        equal(case['p'][t-1], [mass[n] for n in stage_nodes], f'probability row {t}')
        slots = []
        for n in stage_nodes:
            slot = n if t == horizon else n // 2
            slots.append({'history': n, 'price_slot': slot, 'previous_slot': slot // 2})
        equal(case['stage_map'][t-1], slots, f'price lookup at stage {t}')
        stage_slots.append(slots)

    initial = case['initial']
    for key in ('S', 'L', 'T', 'position', 'onboard'):
        equal(set(initial[key]), set(vehicles), 'initial vehicle keys in ' + key)
    start = []
    for j, vehicle in enumerate(vehicles):
        pickup, delivery = initial['S'][vehicle]
        equal([pickup['kind'], delivery['kind']], ['pickup', 'delivery'], 'initial stop types')
        equal(pickup['passenger_id'], delivery['passenger_id'], 'initial passenger identity')
        p = codes[pickup['passenger_id']]
        require(p not in location, 'multiple assignments for an initial passenger')
        location[p], location[-p] = pickup['location_id'], delivery['location_id']
        x = coords[initial['position'][vehicle]][0]
        bounded_int(x, 4 + 8*j, 6 + 8*j, 'initial vehicle abscissa')
        a, b = coords[location[p]][0], coords[location[-p]][0]
        equal(a - x, 1, 'initial pickup distance')
        bounded_int(b - a, 4, 9, 'initial occupied leg length')
        equal(initial['onboard'][vehicle], [], 'initial onboard identities')
        equal(initial['L'][vehicle], [0, 1, 0], 'initial loads')
        equal(initial['T'][vehicle], [clocks[1], clocks[1] + 3*abs(a-x), clocks[1] + 3*(abs(a-x) + abs(b-a))], 'initial departures')
        start.append((3*x, 0, (p, -p)))
    start = tuple(start)
    equal(set(location), set(z), 'all passenger stops assigned coordinates and coefficients')
    target = {s: axis[loc] for s, loc in location.items()}
    checks.append({'check': 'instance geometry, initial state and observable joint request law',
                   'fleet': f, 'horizon': horizon, 'call_clock_range': [min(clocks.values()), max(clocks.values())],
                   'inter_call_minutes_range': [min(gaps), max(gaps)], 'stage_widths': case['H'],
                   'history_masses_in_node_order': [ratio(mass[n]) for n in nodes],
                   'observed_pickup_z_range': [min(z[s] for s in z if s > 0), max(z[s] for s in z if s > 0)],
                   'observed_delivery_z_range': [min(z[s] for s in z if s < 0), max(z[s] for s in z if s < 0)]})

    @lru_cache(maxsize=16384)
    def trajectory(car):
        x, onboard, route = car
        ids = passengers(onboard, route)
        require(ids is not None, 'infeasible itinerary in physical trajectory')
        points = (x,) + tuple(target[s] for s in route)
        times = [0]
        for a, b in zip(points, points[1:]):
            times.append(times[-1] + abs(b-a))
        # A leg contributes to the waiting time of every remaining stop.
        suffix_z = price = 0
        for i in reversed(range(len(route))):
            suffix_z += z[route[i]]
            price += (times[i+1] - times[i]) * (int(ids[i] != 0) + suffix_z)
        return points, tuple(times), ids, price

    def move(state, elapsed):
        result, completed = [], []
        for car in state:
            points, times, ids, _ = trajectory(car)
            count = bisect_right(times, elapsed) - 1
            x = points[count]
            if count + 1 < len(points):
                direction = 1 if points[count + 1] > x else -1
                x += direction * (elapsed - times[count])
            route = car[2]
            result.append((x, ids[count], route[count:]))
            completed.append(list(route[:count]))
        return tuple(result), completed

    def candidates(n, state):
        p = arrival[n]
        for j, (x, onboard, old) in enumerate(state):
            prior_ids = passengers(onboard, old)
            require(prior_ids is not None, 'invalid predecessor route')
            for pu, de in combinations(range(1, len(old) + 3), 2):
                route = list(old)
                route.insert(pu-1, p)
                route.insert(de-1, -p)
                feasible = passengers(onboard, route) is not None
                equal(feasible, de == pu + 1 and prior_ids[pu-1] == 0, 'unit-capacity empty-gap characterization')
                action = (j+1, pu, de)
                if feasible:
                    car = (x, onboard, tuple(route))
                    yield action, state[:j] + (car,) + state[j+1:]
                else:
                    yield action, None

    trace = [] if named else sol.get('Bellman_postorder_trace',[])
    if not compact: require(isinstance(trace, list) and trace, 'missing Bellman table')
    ledger = {}
    for ref, entry in enumerate(trace, 1):
        equal(set(entry), {'ref', 'node', 'incoming_state', 'rank_pairs_tested', 'capacity_rejections', 'denominator', 'alternatives', 'minimum_numerator', 'minimizer'}, 'Bellman record fields')
        equal(entry['ref'], ref, 'postorder reference')
        n = bounded_int(entry['node'], 1, last, 'Bellman node')
        key = (n, state_key(entry['incoming_state'], f))
        require(key not in ledger, 'duplicate Bellman state at node ' + str(n))
        ledger[key] = entry
    state_counts = [0] * horizon
    totals = {'pairs': 0, 'feasible': 0, 'child_calls': 0}

    @lru_cache(maxsize=None)
    def optimum(n, state):
        # The state and all recursive calls are derived from the instance.
        # The certificate supplies comparisons and references but no DP inputs.
        entry = ledger.get((n, state))
        if not compact:
            require(entry is not None, f'missing reachable Bellman state at node {n}')
            ref = entry['ref']
            label = f'Bellman ref {ref}'
        else:label='Bellman recurrence'


        depth = n.bit_length() - 1
        state_counts[depth] += 1
        denominator = 4 ** (horizon - 1 - depth)
        reported={}
        if not compact:
            equal(entry['denominator'], denominator, label + ' denominator')
            reported = {}
            require(isinstance(entry['alternatives'], list), label + ' alternatives array')
            for item in entry['alternatives']:
                require(isinstance(item, list) and len(item) == 5, label + ' malformed alternative')
                action = tuple(item[:3])
                require(action not in reported, label + ' repeated action')
                reported[action] = item[3:]


        best, best_actions = None, set()
        tested = feasible = 0
        for action, after in candidates(n, state):
            tested += 1
            if after is None:
                continue
            feasible += 1
            child_refs = []
            if n >= first_leaf:
                value = Fraction(sum(trajectory(car)[3] for car in after))
            else:
                value = Fraction(0)
                for child in (2*n, 2*n + 1):
                    incoming, _ = move(after, clocks[child] - clocks[n])
                    child_value = optimum(child, incoming)
                    if not compact:
                        child_ref = ledger[child, incoming]['ref']
                        require(child_ref < ref, label + ' violates postorder')
                        child_refs.append(child_ref)


                    value += mass[child] / mass[n] * child_value
            scaled = value * denominator
            equal(scaled.denominator, 1, label + ' value scaling')
            if not compact: equal(reported.pop(action, None), [scaled.numerator, child_refs], label + ' alternative ' + str(action))
            if best is None or value < best:
                best, best_actions = value, {action}
            elif value == best:
                best_actions.add(action)
        require(not reported and best is not None, label + ' extra action or no admissible action')
        equal(tested, sum((len(r)+2)*(len(r)+1)//2 for _, _, r in state), label + ' all rank pairs')
        if compact:
            ledger[n,state]={'minimizers':best_actions}
        else:
            equal(entry['rank_pairs_tested'], tested, label + ' tested pairs')
            equal(entry['capacity_rejections'], tested - feasible, label + ' rejected pairs')
            equal(entry['minimum_numerator'], (best * denominator).numerator, label + ' minimum numerator')
            require(tuple(entry['minimizer']) in best_actions, label + ' minimizer is suboptimal')


        totals['pairs'] += tested
        totals['feasible'] += feasible
        if n < first_leaf:
            totals['child_calls'] += 2 * feasible
        return best

    lower_terminal = optimum(1, start)
    equal(sum(state_counts), len(ledger), 'all reported states reachable')
    memo_hits = 1 + totals['child_calls'] - len(ledger)
    equal(optimum.cache_info().hits, memo_hits, 'reused reachable state visits')
    checks.append({'check': 'exhaustive Bellman lower bound over shared-prefix actions',
                   'conditional_terminal_minimum_at_root': ratio(lower_terminal), 'states_by_depth': state_counts,
                   'tested_rank_pairs': totals['pairs'], 'feasible_alternatives': totals['feasible'],
                   'rejected_rank_pairs': totals['pairs'] - totals['feasible'], 'checked_child_references': totals['child_calls']})

    if named:
        # Explicit named-passenger traces use kilometres and zero-based
        # references. All physical calculations stay on the integer grid.
        def vehicle_state(j, car):
            x, onboard, stops = car
            position = [Fraction(str(x/3)),0]
            on = [labels[onboard-1]] if onboard else []
            sequence = [dict(kind='pickup' if stop>0 else 'delivery',
                             location_id=location[stop], passenger_id=labels[abs(stop)-1]) for stop in stops]
            return dict(vehicle=j, position=position, onboard=on), sequence

        def routes(state, clock):
            result=[]
            for j,car in enumerate(state,1):
                info, sequence = vehicle_state(j,car)
                _,times,ids,price = trajectory(car)
                result.append(dict(info, S=sequence, L=[int(i!=0) for i in ids],
                                   T=[clock+t for t in times], Gamma=[b-a for a,b in zip(times,times[1:])],
                                   r=[int(stop>0) for stop in car[2]], K=price, w=len(sequence)))
            return result

        equal(sol['baseline_routes'],routes(start,clocks[1]),'initial routes')
        costs={0:sum(trajectory(car)[3] for car in start)}
        rows={row['node']:row for row in sol['policy']}
        require(len(rows)==len(sol['policy'])==last and set(rows)==set(nodes),'policy node coverage')
        expected_edges=[]
        states={1:start}
        diagnostics={}
        for n in nodes:
            row=rows[n]
            choice=tuple(row['action'])
            require(len(choice)==3 and all(type(i) is int for i in choice),'Invalid action ranks')
            after=next((out for action,out in candidates(n,states[n]) if action==choice),None)
            require(after is not None,f'Infeasible insertion at node {n}')
            plans=routes(after,clocks[n])
            costs[n]=sum(p['K'] for p in plans)
            fields(row,dict(node=n,clock=clocks[n],action=list(choice),passenger_id=labels[arrival[n]-1],
                            routes=plans,D=costs[n],probability=mass[n],trace_id=row['trace_id']),
                   f'physical decision at node {n}')
            for p in plans:
                diagnostics[n,p['vehicle']]=dict(node=n,vehicle=p['vehicle'],
                    L_constant=[p['L'][0]]+p['L'][:-1],L_d0=[0]+[1]*p['w'],
                    T=[clocks[n]]+[clocks[n]+v for v in p['Gamma']])
            if n<first_leaf:
                for child in (2*n,2*n+1):
                    elapsed=clocks[child]-clocks[n]
                    following,served=move(after,elapsed)
                    states[child]=following
                    cars=[]
                    for j,car in enumerate(following,1):
                        info,sequence=vehicle_state(j,car)
                        cars.append(dict(info, completed=len(served[j-1]),R=sequence))
                    expected_edges.append(dict(parent=n, child=child, delta=elapsed, vehicles=cars))
        equal(sol['applied_action'],rows[1]['action'],'root action')
        equal(sorted(sol['physical_transitions'],key=lambda e:e['child']),expected_edges,'physical transitions')
        direct=sum(mass[n]*costs[n] for n in range(first_leaf,last+1))-costs[0]
        lower=lower_terminal-costs[0]
        require(direct>=lower,'policy below exhaustive minimum')
        checks.append(dict(check='all named-stop policies and transitions',actions_checked=last,
                           physical_edges=last-1,policy_value=ratio(direct),lower=ratio(lower)))
        # Check the submitted diagnostics separately, never using them to
        # choose an action or reconstruct an unreported physical transition.
        report=dict(feasibility_passed=True,optimality_passed=direct==lower,objective=float(direct),
                    objective_exact=str(direct),checks=checks)
        try:
            fields(sol['dimensions'],{q:case[q] for q in ('F','N','H','k')},'dimensions')
            diag=sol['printed_operator_diagnostic']
            equal(diag['L'],'L_constant + d0 * L_d0','diagnostic encoding')
            observed={(p['node'],p['vehicle']):p for p in diag['routes']}
            equal(len(observed),len(diag['routes']),'duplicate diagnostics')
            equal(observed,diagnostics,'operator diagnostics')
            stages=[]
            for t,slots in enumerate(stage_slots,1):
                terms=[]
                for record in slots:
                    prob=mass[record['history']]
                    difference=costs[record['price_slot']]-costs[record['previous_slot']]
                    terms.append(dict(record,probability=prob,difference=difference,contribution=prob*difference))
                stages.append(dict(t=t,terms=terms,total=sum(term['contribution'] for term in terms)))
            equal(stages,sol['stage_trace'],'expected incremental stage costs')
            equal(sum(r['total'] for r in stages),direct,'stage and terminal costs')
            table=sol['Bellman_postorder_trace']
            seen=set()
            def replay(ref,n,state,chosen):
                require(type(ref) is int and 0<=ref<len(table) and ref not in seen,'Repeated or invalid trace reference')
                seen.add(ref)
                record=table[ref]
                require(record['id']==ref and record['node']==n,'Trace reference or history differs')
                alternatives={tuple(item['action']):item for item in record['candidates']}
                require(len(alternatives)==len(record['candidates']),'Duplicate candidate')
                action=tuple(record['action'])
                require(action in alternatives,'Selected action not in trace')
                if chosen:
                    require(ref==rows[n]['trace_id'] and action==tuple(rows[n]['action']),'Policy differs from Bellman selection')
                best=optimum(n,state)
                require(record['value']==best and action in ledger[n,state]['minimizers'],'Incorrect Bellman minimum')
                for a,issued in candidates(n,state):
                    if issued is None:continue
                    entry=alternatives.pop(a)
                    refs=entry['children']
                    if a==action:equal(refs,record['children'],'chosen successor references')
                    if n>=first_leaf:
                        require(refs==[],'Terminal policy has children')
                        expected=sum(trajectory(car)[3] for car in issued)
                    else:
                        require(len(refs)==2 and all(r<ref for r in refs),'Incorrect postorder')
                        expected=Fraction(0)
                        for child,sub in zip((2*n,2*n+1),refs):
                            incoming,_=move(issued,clocks[child]-clocks[n])
                            expected+=mass[child]/mass[n]*replay(sub,child,incoming,chosen and a==action)
                    equal(entry['value'],expected,'conditional cost')
                require(not alternatives,'Infeasible action in trace')
                return best
            replay(rows[1]['trace_id'],1,start,True)
            require(len(seen)==len(table),'Extra trace row')
            fields(sol['objective_certificate'],dict(D0=costs[0],J=direct,expected_leaf_cost=direct+costs[0],
                    lower_bound=lower,upper_bound=direct,root_trace_id=rows[1]['trace_id']),'objective certificate')
            require(sol['status']!='optimal' or direct==lower,'Incorrect optimality declaration')
            for field in ('objective','objective_value'):
                if field in sol:equal(sol[field],direct,field)
        except (ValueError,KeyError,IndexError,ArithmeticError,TypeError) as exc:
            return dict(report,passed=False,claim_verified=False,reason=str(exc))
        return dict(report,passed=True)

    prices, forms = {}, {}
    diagnostic_counts = {'ordinary_rows': 0, 'different_departure_clocks': 0, 'largest_clock_difference_minutes': 0}
    def describe(slot, state, clock):
        records = []
        prices[slot], forms[slot] = [], []
        for j, car in enumerate(state, 1):
            x, onboard, route = car
            _, times, ids, price = trajectory(car)
            # Strict lower triangle on rows 0..w, with the anchor sign symbolic.
            level = int(onboard != 0)
            loads = [(level, 0)]
            for stop in route:
                loads.append((level, 1))
                level += 1 if stop > 0 else -1
            legs = [0] + [b-a for a, b in zip(times, times[1:])]
            records_by_rank = []
            physical = constant = factor = 0
            for i, stop in enumerate(route, 1):
                before, after = int(ids[i-1] != 0), int(ids[i] != 0)
                leg = legs[i]
                ride = before * leg
                wait = z[stop] * times[i]
                physical += ride + wait
                delta = leg - legs[i-1]
                constant += loads[i-1][0] * delta + z[stop] * leg
                factor += loads[i-1][1] * delta
                gap = times[i] - leg
                diagnostic_counts['ordinary_rows'] += 1
                diagnostic_counts['different_departure_clocks'] += int(gap != 0)
                diagnostic_counts['largest_clock_difference_minutes'] = max(diagnostic_counts['largest_clock_difference_minutes'], gap)
                equal(loads[i][0], before, 'conditional load constant at ordinary stop')
                records_by_rank.append({'rank': i, 'signed_stop': stop, 'location_id': location[stop],
                    'descriptor': [int(stop > 0), int(stop < 0), leg, abs(stop)], 'load_before': before,
                    'load_after': after, 'departure_clock': clock + times[i], 'z': z[stop], 'travel_term': ride,
                    'waiting_term': wait, 'appendix_conditional_clock': clock + leg,
                    'appendix_conditional_load_affine': list(loads[i])})
            equal(physical, price, 'stop-term and suffix-weight physical costs')
            equal(factor, legs[-1] - legs[1] if route else 0, 'conditional d0 coefficient')
            forms[slot].append((constant, factor))
            prices[slot].append(price)
            records.append({'vehicle': j, 'anchor_x_thirds_km': x, 'initial_onboard': onboard,
                'reference_clock': clock, 'ordinary_stop_count': len(route), 'rows': records_by_rank,
                'physical_plan_cost': price, 'appendix_conditional_cost_affine': [constant, factor]})
        return records

    baseline = describe(0, start, clocks[1])
    equal(sol['baseline_routes'], baseline, 'baseline routes and price diagnostics')
    policy = sol['policy']
    equal([v['node'] for v in policy], list(nodes), 'one policy action per observed prefix')
    arrivals = {1: start}
    transitions = {}
    issued_stops = []
    completed_stops = midleg_anchors = idle_minutes = 0
    for n, row in zip(nodes, policy):
        state = arrivals[n]
        entry = ledger[n, state]
        if compact:
            chosen=tuple(row['action'])
            require(len(chosen)==3 and all(type(i) is int for i in chosen),'Invalid action coordinates')
            entry['ref']=row['bellman_ref']
        else:
            chosen = tuple(entry['minimizer'])
        after = next((candidate for action, candidate in candidates(n, state) if action == chosen), None)
        require(after is not None, f'infeasible policy at node {n}')
        records = describe(n, after, clocks[n])
        fields(row, {'node': n, 'parent': n // 2, 'event_index': k + n.bit_length() - 1,
              'call_clock': clocks[n], 'mass': ratio(mass[n]), 'bellman_ref': entry['ref'],
              'incoming_state': wire_state(state), 'arrival_label': labels[arrival[n]-1], 'action': list(chosen),
              'issued_state': wire_state(after), 'routes': records}, f'policy node {n}')
        issued_stops.append(sum(len(car[2]) for car in after))
        if n < first_leaf:
            for child in (2*n, 2*n + 1):
                dt = clocks[child] - clocks[n]
                incoming, served = move(after, dt)
                arrivals[child] = incoming
                completed_stops += sum(map(len, served))
                for car, prefix in zip(after, served):
                    times = trajectory(car)[1]
                    count = len(prefix)
                    midleg_anchors += int(count < len(car[2]) and times[count] < dt)
                    idle_minutes += max(0, dt - times[-1])
                transitions[n, child] = {'parent': n, 'child': child, 'elapsed_minutes': dt,
                    'completed_prefix_by_vehicle': served, 'arrival_state': wire_state(incoming)}
    equal(sol['applied_action'], policy[0]['action'], 'applied root action')
    for edge in sol.get('physical_transitions',list(transitions.values()) if compact else []):
        key = (edge['parent'], edge['child'])
        require(key in transitions, 'unknown or duplicated policy edge')
        fields(edge, transitions.pop(key), f'physical transition {key}')
    require(not transitions, 'omitted physical transitions')
    checks.append({'check': 'physical policy replay at all call clocks', 'actions_checked': last,
                   'branch_transitions': last - 1, 'completed_stops_summed_over_edges': completed_stops,
                   'mid_leg_vehicle_arrivals': midleg_anchors, 'idle_vehicle_minutes_summed_over_edges': idle_minutes,
                   'applied_action': policy[0]['action']})

    direct = Fraction(0)
    balance = [Fraction(0) for _ in range(last + 1)]
    if not compact: equal(len(sol['stage_trace']), horizon, 'number of objective stages')
    for t, slots in enumerate(stage_slots, 1):
        subtotal = Fraction(0)
        terms = []
        for h, slot_record in enumerate(slots, 1):
            n, cur, prev = (slot_record[key] for key in ('history', 'price_slot', 'previous_slot'))
            prob = mass[n]
            increments = [b-a for a, b in zip(prices[prev], prices[cur])]
            contribution = prob * sum(increments)
            subtotal += contribution
            balance[cur] += prob
            balance[prev] -= prob
            terms.append({'h': h, **slot_record, 'probability': ratio(prob), 'C_previous': prices[prev],
                'C_current': prices[cur], 'vehicle_increments': increments, 'weighted_fleet_increment': ratio(contribution)})
        if not compact: fields(sol['stage_trace'][t-1], {'t': t, 'objective_event_index': k+t, 'terms': terms,
              'subtotal': ratio(subtotal)}, f'objective stage {t}')
        direct += subtotal
    equal(balance, [Fraction(-1)] + [Fraction(0)] * (first_leaf-1) + [mass[n] for n in range(first_leaf, last+1)], 'net price-slot masses')
    base = sum(prices[0])
    terminal = sum(mass[n] * sum(prices[n]) for n in range(first_leaf, last+1))
    equal(direct, terminal - base, 'direct signed increments versus feasible terminal cost minus baseline')
    require(direct >= lower_terminal - base, 'Policy beats its lower bound')
    if compact:
        require(Fraction(sol['objective_value'])==direct,'Objective differs from direct increments')
        checks.append({'check':'recomputed Bellman minimum and all physical transitions'})
        return direct,lower_terminal-base
    equal(direct, lower_terminal - base, 'attained objective versus exhaustive lower bound')
    fields(sol['objective_certificate'], {'baseline_fleet_cost': base, 'expected_terminal_fleet_cost': ratio(terminal),
        'direct_equation_7_under_pricing_convention': ratio(direct), 'Bellman_minimum_minus_baseline': ratio(lower_terminal-base),
        'root_ref': ledger[1, start]['ref']}, 'objective certificate')
    checks.append({'check': 'matching exact lower and upper bounds for the declared objective',
                   'lower_bound': ratio(lower_terminal-base), 'feasible_policy_value': ratio(direct),
                   'baseline_fleet_cost': base, 'expected_terminal_fleet_cost': ratio(terminal),
                   'net_slot_weights': [ratio(b) for b in balance]})

    formal_constant = Fraction(0)
    nonzero = []
    for slot, weight in enumerate(balance):
        for j, (constant, slope) in enumerate(forms[slot], 1):
            formal_constant += weight * constant
            if weight * slope:
                nonzero.append({'price_slot': slot, 'vehicle': j, 'coefficient': ratio(weight * slope)})
    interpretation = ("Conditionally use rows 0 through w of (9), the displayed column selector, and this family's price slots, clocks and the pickup indicator. "
                      'Each affine pair is [constant, coefficient of d0] where d0 is the unspecified signed anchor contribution for that vehicle and slot. '
                      'The diagonal time operator selects the individual leg. This diagnostic uses the physically optimized policy.')
    fields(sol['printed_operator_diagnostic'], {'interpretation': interpretation, 'objective_constant': ratio(formal_constant),
           'nonzero_d0_terms': nonzero}, 'conditional printed-operator diagnostic')
    checks.append({'check': 'conditional printed clocks, loads and symbolic price on the selected policy',
                   **diagnostic_counts, 'objective_constant': ratio(formal_constant), 'nonzero_d0_terms': nonzero})

    historical_stops = sum(len(car[2]) for car in start)
    blocks = f * last
    total_stops = sum(issued_stops)
    dimensions = {'input_utf8_bytes': byte_count, 'F': f, 'N': horizon, 'N_u': horizon,
        'history_nodes_by_depth': [sum(n.bit_length() == d+1 for n in history) for d in range(horizon)],
        'decision_nodes': len(history), 'H': case['H'], 'probability_entries': sum(map(len, case['p'])),
        'stage_pattern_records': sum(map(len, requests['patterns'])), 'distinct_passengers': len(codes),
        'location_points': len(coords), 'zone_rings': len(zones),
        'polygon_coordinate_pairs': len(area['boundary']) + sum(len(zone['boundary']) for zone in zones.values()),
        'delay_entries': len(motion['transfer_delay_by_location']), 'numeric_z_entries': len(z),
        'initial_ordinary_stops': historical_stops,
        'initial_load_and_clock_entries': sum(len(initial[key][v]) for key in ('L', 'T') for v in vehicles),
        'selected_vehicle_route_blocks': blocks, 'issued_stops_by_node': issued_stops,
        'selected_ordinary_descriptor_entries': 4 * total_stops,
        'selected_physical_load_and_clock_entries_including_anchors': 2 * (total_stops + blocks),
        'distinct_Bellman_states_by_depth': state_counts, 'memo_hits': memo_hits,
        'enumerated_rank_pairs': totals['pairs'], 'feasible_alternatives': totals['feasible'],
        'capacity_rejections': totals['pairs'] - totals['feasible']}
    fields(sol['dimensions'], dimensions, 'measured instance and search dimensions')
    equal(set(sol), {'instance_id', 'status', 'family', 'scope', 'pricing', 'encoding', 'dimensions', 'applied_action',
        'baseline_routes', 'policy', 'physical_transitions', 'stage_trace', 'objective_certificate',
        'printed_operator_diagnostic', 'Bellman_postorder_trace'}, 'fixed solution record')
    checks.append({'check': 'per-instance structural and search measurements', 'measurements': dimensions})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', type=Path, required=True)
    parser.add_argument('--solution', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    report = {'instance_id': None, 'passed': False, 'checks': [], 'limitations': LIMITS}
    try:
        case, size = read_document(args.instance)
        require(type(case.get('instance_id')) is str and case['instance_id'], 'missing instance identifier')
        report['instance_id'] = case['instance_id']
        solution, _ = read_document(args.solution, integer_output=True)
        verify(case, solution, size, report['checks'])
        report['passed'] = True
    except Exception as err:
        report['checks'].append({'check': 'verification failed', 'error_type': type(err).__name__, 'error': str(err)})
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(report, stream, ensure_ascii=True, allow_nan=False, separators=(',', ':'))
        stream.write('\n')
    return 0 if report['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
