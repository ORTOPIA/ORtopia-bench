import argparse
import hashlib
import json
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from pathlib import Path


Q = Fraction



class CertificateError(Exception):
    pass


class ArchiveError(Exception):
    pass


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify(ok, reason):
    if not ok:
        raise CertificateError(reason)


def reject_constant(token):
    raise ValueError('Nonfinite JSON number ' + token)


def encode(value):
    if isinstance(value, Q):
        return value.numerator if value.denominator == 1 else str(value)
    raise TypeError('Unexpected output type ' + type(value).__name__)


def matvec(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector) if a) for row in matrix]


def action_count(routes):
    return sum(comb(len(route) + 2, 2) for route in routes.values())


def insertions(routes, request):
    for j, old in routes.items():
        for pu, de in combinations(range(1, len(old) + 3), 2):
            route = old.copy()
            route.insert(pu - 1, request['pickup_stop_id'])
            route.insert(de - 1, request['delivery_stop_id'])
            yield (int(j), pu, de), route


def gap_route(old, request, before_pickup, before_delivery):
    return (old[:before_pickup] + [request['pickup_stop_id']] + old[before_pickup:before_delivery]
            + [request['delivery_stop_id']] + old[before_delivery:])


class Family:
    def __init__(self, data):
        self.data = data
        need(data['paper'] == 19 and data['prediction_horizon'] == 2, 'Expected paper 19 with horizon 2')
        self.fleet = data['fleet_size']
        need(type(self.fleet) is int and self.fleet >= 1, 'Invalid fleet size')
        self.js = [str(i) for i in range(1, self.fleet + 1)]
        self.op = data['execution']
        self.lib = data['derived']
        self.load_selector = data['load_column_selector']
        self.time_selector = data['time_column_selector']
        need(self.load_selector == [1, -1, 0, 0] and self.time_selector == [0, 0, 1, 0], 'Incorrect column selectors')
        need(self.op['input_family'] == 'constant_speed_zero_transfer', 'External evaluations require a physical advancement contract')
        units = self.op['units']
        need(units['time'] == 'minute' and units['length'] in ('km', '1/3 km'), 'Unsupported units')
        clock = self.op['arrival_clock']
        self.e0, self.e1 = Q(clock['current']), Q(clock['predicted'])
        self.alpha, self.tau = Q(data['alpha']), Q(data['tau'])
        self.forecast = self.e0 + self.tau
        need(self.e1 > self.e0 and self.forecast > self.e0, 'Expected a later observation and a positive forecast gap')
        if 'forecast_insertion_clock' in self.op:
            need(Q(self.op['forecast_insertion_clock']) == self.forecast, 'Stored forecast clock disagrees with e0 + tau')
        intervals = {key: (Q(lo), Q(hi)) for key, (lo, hi) in self.op['historical_intervals'].items()}
        ordered = sorted(intervals.values())
        need(all(lo < hi for lo, hi in ordered) and all(x[1] <= y[0] for x, y in zip(ordered, ordered[1:])), 'Invalid historical bins')
        self.bins = {}
        for step, event_time in [('1', self.e0), ('2', self.forecast)]:
            matches = [key for key, (lo, hi) in intervals.items() if lo <= event_time < hi]
            need(len(matches) == 1, 'Expected one historical bin at the insertion clock')
            self.bins[step] = matches[0]
        need(self.bins == data['historical_interval_ids'], 'Counts or OD records refer to a different bin')

        ids, coords = data['location_ids'], self.op['location_coordinates']
        need(ids and len(ids) == len(set(ids)) and set(ids) == set(coords), 'Invalid location registry')
        need(all(len(pt) == 2 for pt in coords.values()), 'Expected two coordinates per location')
        self.level = Q(coords[ids[0]][1])
        need(all(Q(pt[1]) == self.level for pt in coords.values()), 'This exact travel evaluator requires a horizontal line')
        self.coords = {loc: Q(pt[0]) for loc, pt in coords.items()}
        registry = data['stop_registry']
        durations = self.op['service_durations']
        need(set(durations) == set(registry) and all(Q(t) == 0 for t in durations.values()), 'Positive service requires a service-phase contract')
        self.tasks, self.pairs = {}, {}
        for sid, rec in registry.items():
            label, kind = rec['passenger_label'], rec['kind']
            need(type(label) is int and kind in ('pickup', 'delivery'), 'Invalid task')
            pair = self.pairs.setdefault(label, {})
            need(kind not in pair, 'Repeated task kind for one passenger')
            pair[kind] = sid
            self.tasks[sid] = (label, int(kind == 'pickup'), self.coords[rec['location_id']])
        need(all(len(pair) == 2 for pair in self.pairs.values()), 'Missing passenger task')

        self.h = data['request_type_counts']['2']
        need(type(self.h) is int and self.h >= 1 and data['request_type_counts']['1'] == 1, 'Invalid branching dimensions')
        counts = data['historical_counts']
        need(len(counts) == self.h and all(type(v) is int and v >= 0 for v in counts), 'Invalid historical counts')
        total = sum(counts)
        need(total > 0, 'Zero denominator in (12)')
        self.weights = [Q(v, total) for v in counts]
        stored = self.lib['probabilities']
        need(stored['1'] == [1] and list(map(Q, stored['2'])) == self.weights, 'Stored probabilities disagree with (12)')
        new_labels = self.check_requests()
        self.current = data['incoming_requests']['1'][0]
        self.future = data['incoming_requests']['2']
        fields = ('previous_stop_ids', 'previous_sequences', 'initial_loads', 'initial_departure_times', 'initial_position_ids', 'baseline_costs')
        maps = [data[field] for field in fields] + [self.op[field] for field in ('vehicle_speeds', 'vehicle_seats', 'initial_last_completed_departure')]
        need(all(set(mapping) == set(self.js) for mapping in maps), 'Vehicle keys disagree')
        self.routes = {j: data['previous_stop_ids'][j] for j in self.js}
        self.seats = self.op['vehicle_seats']
        self.speed = {j: Q(self.op['vehicle_speeds'][j]) for j in self.js}
        need(all(self.speed[j] > 0 and type(self.seats[j]) is int and self.seats[j] >= 0 for j in self.js), 'Invalid speed or capacity')
        self.start = {j: self.coords[data['initial_position_ids'][j]] for j in self.js}
        self.last = self.op['initial_last_completed_departure']
        need(all(v is None or Q(v) <= self.e0 for v in self.last.values()), 'Last departure exceeds snapshot clock')
        self.baseline = {j: Q(data['baseline_costs'][j]) for j in self.js}
        self.history = {j: {} for j in self.js}
        onboard = self.check_history(new_labels)
        self.matrix_entries = self.check_libraries()
        self.matrix_evaluations = 0
        self.initial = {}
        loads, times = data['initial_loads'], data['initial_departure_times']
        need(self.lib['initial_load_collection'] == loads and self.lib['initial_time_collection'] == times, 'Initial collection mismatch')
        need(self.lib['initial_state'] == {'L': loads, 'T': times} and self.lib['initial_output'] == times, 'Initial state or output mismatch')
        for j in self.js:
            route = self.routes[j]
            state = self.state(j, 'before_current_insertion', self.e0, self.start[j], onboard[j], route)
            need(state['L'] == loads[j] and state['T'] == times[j], 'Historical L or T differs from labeled traversal')
            need(self.rows(j, self.start[j], route) == data['previous_sequences'][j], 'Historical sequence has an incorrect row')
            state['L'], state['T'] = loads[j], times[j]
            self.initial[j] = state

    def check_requests(self):
        owner, reps = {}, {}
        for zone, cluster in self.data['clusters'].items():
            members = cluster['member_location_ids']
            for loc in members:
                need(loc not in owner, 'Cluster memberships overlap')
                owner[loc] = zone
            for rep in cluster['representatives']:
                key = (zone, rep['interval_id'])
                need(key not in reps and rep['location_id'] in members, 'Invalid cluster representative')
                reps[key] = rep['location_id']
        need(set(owner) == set(self.coords), 'Incomplete cluster partition')
        labels = set()
        for step, count in [('1', 1), ('2', self.h)]:
            reqs, types = self.data['incoming_requests'][step], self.data['request_types'][step]
            need(len(reqs) == len(types) == count, 'Request dimension mismatch')
            ods = set()
            for req, od in zip(reqs, types):
                label = req['passenger_label']
                need(label in self.pairs and label not in labels, 'New request labels must be distinct')
                labels.add(label)
                zones = (od['origin_cluster'], od['destination_cluster'])
                need(zones not in ods, 'Repeated OD type')
                ods.add(zones)
                for kind, zone in zip(('pickup', 'delivery'), zones):
                    sid = req[kind + '_stop_id']
                    need(sid == self.pairs[label][kind], 'Request disagrees with the stop registry')
                    loc = self.data['stop_registry'][sid]['location_id']
                    need(owner[loc] == zone, 'Task outside its OD cluster')
                    if step == '2':
                        need(reps[(zone, self.bins[step])] == loc, 'Incorrect representative at the forecast clock')
        return labels

    def check_history(self, new_labels):
        old = set()
        expected = {j: [] for j in self.js}
        onboard = {j: [] for j in self.js}
        for rec in self.data['service_history']:
            label, j = rec['passenger_label'], str(rec['vehicle'])
            picked, delivered = rec['pickup_completed'], rec['delivery_completed']
            need(type(picked) is bool and type(delivered) is bool and (picked or not delivered), 'Invalid service history')
            need(j in expected and label in self.pairs and label not in old and label not in new_labels, 'Invalid old assignment')
            old.add(label)
            self.history[j][label] = rec
            if not picked:
                expected[j].append(self.pairs[label]['pickup'])
            if not delivered:
                expected[j].append(self.pairs[label]['delivery'])
            if picked and not delivered:
                onboard[j].append(label)
        need(old == set(self.pairs) - new_labels, 'Incomplete service history')
        for j in self.js:
            onboard[j].sort()
            need(sorted(expected[j]) == sorted(self.routes[j]), 'Old route violates task identity or assignment')
        need(onboard == self.lib['initial_onboard_labels'], 'Stored onboard observations disagree with history')
        return onboard

    def check_libraries(self):
        lengths = {j: len(route) for j, route in self.routes.items()}
        need(lengths == self.lib['previous_sequence_lengths'], 'Wrong old lengths')
        entries = 0
        for j, n_old in lengths.items():
            upper = n_old + 4
            for m in range(upper + 1):
                prefix = [[int(q <= i) for q in range(1, m + 1)] for i in range(m + 1)]
                for name in ('load_prefix_matrices', 'time_prefix_matrices'):
                    need(self.lib[name][j][str(m)] == prefix, 'Incorrect B2 matrix')
                    entries += m * (m + 1)
                for n in range(upper + 1):
                    state = [[1] + [0] * n for _ in range(m + 1)]
                    for name in ('load_state_matrices', 'time_state_matrices'):
                        need(self.lib[name][j][f'{n},{m}'] == state, 'Incorrect A matrix')
                        entries += (n + 1) * (m + 1)
        return entries

    def rows(self, j, x, route):
        rows = []
        for sid in route:
            label, r, target = self.tasks[sid]
            rows.append([r, 1 - r, abs(x - target) / self.speed[j], label])
            x = target
        return rows

    def walk(self, j, x, s, onboard, route):
        # Onboard passengers contribute their remaining ride time from s.
        board_time = dict.fromkeys(onboard, s)
        seen = set(onboard)
        loads, clocks = [len(board_time)], [s]
        distance, rides, waiting = Q(0), Q(0), Q(0)
        need(len(onboard) == len(board_time) <= self.seats[j], 'Invalid observed load or active capacity penalty')
        for sid in route:
            label, r, target = self.tasks[sid]
            distance += abs(target - x)
            departure = s + distance / self.speed[j]
            if r:
                need(label not in seen, 'Repeated pickup')
                seen.add(label)
                board_time[label] = departure
                waiting += departure - s
            else:
                need(label in board_time, 'Delivery without prior pickup on this vehicle')
                rides += departure - board_time.pop(label)
            need(len(board_time) <= self.seats[j], 'An insertion exceeds capacity. The numerical fitness penalty is unspecified.')
            loads.append(len(board_time))
            clocks.append(departure)
            x = target
        need(not board_time, 'Undelivered passenger at route end')
        return loads, clocks, clocks[-1] - s + rides, waiting

    def state(self, j, stage, clock, x, onboard, route):
        loads, clocks, _, _ = self.walk(j, x, clock, onboard, route)
        return {'vehicle': int(j), 'stage': stage, 'clock': clock, 'position': [x, self.level],
                'onboard_labels': sorted(onboard), 'stop_ids': route, 'L': loads, 'T': clocks}

    def predict(self, j, state, route, stage):
        n, m = len(state['stop_ids']), len(route)
        key = f'{n},{m}'
        x, s = state['position'][0], state['clock']
        rows = self.rows(j, x, route)
        delta = matvec(rows, self.load_selector)
        gamma = matvec(rows, self.time_selector)
        base_l = matvec(self.lib['load_state_matrices'][j][key], state['L'])
        base_t = matvec(self.lib['time_state_matrices'][j][key], state['T'])
        inc_l = matvec(self.lib['load_prefix_matrices'][j][str(m)], delta)
        inc_t = matvec(self.lib['time_prefix_matrices'][j][str(m)], gamma)
        loads = [a + b for a, b in zip(base_l, inc_l)]
        times = [a + b for a, b in zip(base_t, inc_t)]
        travel = sum((1 + loads[i]) * (times[i + 1] - times[i]) for i in range(m))
        waiting = sum(rows[i][0] * (times[i + 1] - s) for i in range(m))
        l_check, t_check, travel_check, wait_check = self.walk(j, x, s, state['onboard_labels'], route)
        verify(loads == l_check and times == t_check and times[0] == s, 'Matrix state disagrees with labeled traversal')
        verify(gamma == [b - a for a, b in zip(times, times[1:])], 'Segment durations disagree with (9)')
        verify(travel == travel_check and waiting == wait_check, 'Route cost disagrees with individual passenger times')
        self.matrix_evaluations += 1
        return {'vehicle': int(j), 'stage': stage, 'origin_clock': s, 'waiting_reference_clock': s,
                'origin_position': state['position'], 'origin_onboard_labels': state['onboard_labels'],
                'input_stop_ids': state['stop_ids'], 'stop_ids': route, 'sequence_rows': rows,
                'A_shape': [m + 1, n + 1], 'B2_shape': [m + 1, m], 'S_shape': [m, 4],
                'L': loads, 'T': times, 'travel': travel, 'pickup_elapsed_sum': waiting,
                'weighted_waiting': self.alpha * waiting, 'cost': travel + self.alpha * waiting}

    def observe(self, j, plan, receiver, traversal_clock):
        records = {label: dict(rec) for label, rec in self.history[j].items()}
        if j == receiver:
            label = self.current['passenger_label']
            records[label] = {'passenger_label': label, 'vehicle': int(j), 'pickup_completed': False, 'delivery_completed': False}
        route = plan['stop_ids']
        x, depart, last = self.start[j], self.e0, self.last[j]
        need(traversal_clock >= depart, 'Cannot traverse backwards in time')
        completed_times = []
        for sid in route:
            label, r, target = self.tasks[sid]
            gamma = abs(target - x) / self.speed[j]
            finish = depart + gamma
            need(finish != traversal_clock, 'Completion at the forecast insertion under a current choice requires an event-order rule for the whole case')
            if finish > traversal_clock:
                x += (target - x) * (traversal_clock - depart) / gamma
                break
            records[label]['pickup_completed' if r else 'delivery_completed'] = True
            completed_times.append(finish)
            x, depart, last = target, finish, finish
        cut = len(completed_times)
        residual = route[cut:]
        onboard = sorted(label for label, rec in records.items() if rec['pickup_completed'] and not rec['delivery_completed'])
        verify(completed_times == [t for t in plan['T'][1:] if t < traversal_clock], 'Completed prefix clocks disagree')
        state = self.state(j, 'before_future_insertion', traversal_clock, x, onboard, residual)
        verify(state['L'] == plan['L'][cut:], 'Observed onboard load or residual load trajectory disagrees')
        verify(state['T'][1:] == plan['T'][cut + 1:], 'Remaining first leg or later stop clocks disagree')
        state.update({'completed_stop_ids': route[:cut], 'completed_departure_times': completed_times,
                      'last_completed_departure': last, 'service_history': list(records.values()),
                      'phase': 'in_transit' if residual else 'idle'})
        return state


def branch(f, h, request, weight, observed, residuals, unchanged):
    base = sum(plan['cost'] for plan in unchanged.values())
    scores, by_action = [], {}
    best = best_action = best_plan = None
    for action, route in insertions(residuals, request):
        j = str(action[0])
        plan = f.predict(j, observed[j], route, 'future')
        fleet_cost = base - unchanged[j]['cost'] + plan['cost']
        scores.append([*action, len(residuals[j]), len(route), plan['travel'], plan['pickup_elapsed_sum'], max(plan['L']), fleet_cost])
        by_action[action] = fleet_cost
        if best is None or fleet_cost < best:
            best, best_action, best_plan = fleet_cost, action, plan
    verify(len(by_action) == len(scores) == action_count(residuals), 'Incomplete future insertion domain')

    lower = None
    checked = 0
    for j, old in residuals.items():
        others = sum(plan['cost'] for k, plan in unchanged.items() if k != j)
        state = observed[j]
        for i in range(len(old) + 1):
            for k in range(i, len(old) + 1):
                route = gap_route(old, request, i, k)
                action = (int(j), i + 1, k + 2)
                _, _, travel, waiting = f.walk(j, state['position'][0], state['clock'], state['onboard_labels'], route)
                value = others + travel + f.alpha * waiting
                verify(action in by_action and by_action[action] == value, 'Gap enumeration disagrees with future score')
                lower = value if lower is None else min(lower, value)
                checked += 1
    verify(checked == len(scores) and lower == best, 'Future minimum fails exhaustive comparison')
    ties = [action for action, value in by_action.items() if value == lower]
    return {'h': h, 'request': request, 'weight': weight, 'evaluations': len(scores), 'independent_gap_evaluations': checked,
            'scores_in_iteration_order': scores, 'min_fleet_cost': lower, 'minimizing_action': best_action,
            'minimizing_actions': ties, 'minimizer_count': len(ties), 'selected_changed_prediction': best_plan}


def assemble_policy(f, record):
    vehicle, pu, de = record['current_action']
    states = {}
    for j in f.js:
        route = f.routes[j]
        if int(j) == vehicle:
            route = gap_route(route, f.current, pu - 1, de - 2)
        plan = record['stage_one_predictions'][j]
        verify(route == plan['stop_ids'], 'The common current action reconstructs a different route')
        states[j] = f.observe(j, plan, str(vehicle), f.forecast)
        verify(states[j] == record['forecast_pre_insertion_states'][j], 'Current-action replay disagrees with forecast observation')
    actions, expected = [], Q(0)
    for b in record['future']:
        vehicle, pu, de = b['minimizing_action']
        routes, costs = {}, {}
        for j in f.js:
            state = states[j]
            route = state['stop_ids']
            if int(j) == vehicle:
                route = gap_route(route, b['request'], pu - 1, de - 2)
                plan = b['selected_changed_prediction']
            else:
                plan = record['unchanged_second_predictions'][j]
            verify(route == plan['stop_ids'], 'Contingent policy reconstructs a different route')
            _, _, travel, waiting = f.walk(j, state['position'][0], f.forecast, state['onboard_labels'], route)
            routes[j], costs[j] = route, travel + f.alpha * waiting
            verify(costs[j] == plan['cost'], 'Attaining vehicle cost differs on replay')
        total = sum(costs.values())
        verify(total == b['min_fleet_cost'], 'Contingent policy fails to attain the branch minimum')
        expected += b['weight'] * total
        actions.append({'h': b['h'], 'weight': b['weight'], 'action': b['minimizing_action'],
                        'routes': routes, 'vehicle_costs': costs, 'fleet_cost': total})
    return actions, expected


def solve_line(data):
    """Enumerate both current assignments, forecast vehicle positions, then
    evaluate both admissible ordered insertions for every future OD branch."""
    unit=data['length_ticks_per_km'];alpha=data['alpha'];initial=data['initial_positions_ticks']
    pickup,delivery=data['current_request_ticks'];clock=(data['current_clock']+data['tau'])*unit
    origins=data['future_origin_ticks'];destinations=data['future_destination_ticks'];freq=data['historical_counts']
    assert data['previous_stop_ids']==[[],[]] and data['initial_loads']==data['baseline_costs']==[0,0]
    assert data['vehicle_speed_km_per_minute']==[1,1] and data['service_duration']==0 and min(data['seats'])>=1
    assert data['forecast_clock']*unit==clock and min(unit,alpha)>0
    candidates=[]
    for current in range(2):
        first=abs(initial[current]-pickup)
        second=first+abs(pickup-delivery)
        assert second<clock
        next_pos=initial[:];next_pos[current]=delivery
        costs=0;weight_total=0;policy=[];pick_times=[];delivery_times=[]
        for i,p in enumerate(origins):
            gaps=[abs(p-a) for a in next_pos]
            chosen=min(range(2),key=lambda v:gaps[v])
            policy.append(chosen+1)
            pick_times.append(clock+gaps[chosen])
            row=[]
            for j,d in enumerate(destinations):
                loaded=abs(p-d)
                # (11): unloaded travel to the origin, then travel with one
                # passenger. Eq. (16) adds waiting elapsed since the forecast.
                possible=[(1+alpha)*gap+2*loaded for gap in gaps]
                assert possible[chosen]==min(possible)
                weight=freq['base']+(freq['origin_factor']*i+freq['destination_factor']*j+freq['shift'])%freq['modulus']
                assert weight>0
                weight_total+=weight;costs+=weight*possible[chosen];row.append(clock+gaps[chosen]+loaded)
            delivery_times.append(row)
        candidates.append((Q(costs,weight_total*unit),current,first,second,policy,pick_times,delivery_times))
    best=min(candidates,key=lambda q:(q[0],q[1]))
    objective,current,first,second,policy,picks,deliveries=best
    return {'instance_id':data['instance_id'],'tier':'large','status':'optimal','objective_value':str(objective),
        'current_assignment':current+1,'current_load_after_stops':[1,0],'current_departure_ticks':[first,second],
        'future_vehicle_by_od':[[v]*len(destinations) for v in policy],'future_vehicle_by_origin':policy,'future_pickup_departure_ticks_by_origin':picks,'future_delivery_departure_ticks_by_od':deliveries,
        'future_load_after_pickup_and_delivery':[1,0],'current_assignment_expected_values':[str(v[0]) for v in candidates],
        'positive_probability_branches':len(origins)*len(destinations)}


def solve(data):
    if data.get('source_family')=='two_stage_line_origin_destination':return solve_line(data)
    f = Family(data)
    baseline = sum(f.baseline.values())
    histories = []
    future_iterations = route_rows = policy_count = 0
    peak_load, absolute_bound = 0, Q(0)
    no_completion_bound = action_count(f.routes)
    for c, extended in insertions(f.routes, f.current):
        receiver, pu, de = str(c[0]), c[1], c[2]
        verify(extended == gap_route(f.routes[receiver], f.current, pu - 1, de - 2), 'Current insertion loses old order')
        first, observed, residuals, unchanged = {}, {}, {}, {}
        for j in f.js:
            route = extended if j == receiver else f.routes[j]
            first[j] = f.predict(j, f.initial[j], route, 'current')
            observed[j] = f.observe(j, first[j], receiver, f.forecast)
            residuals[j] = observed[j]['stop_ids']
            unchanged[j] = f.predict(j, observed[j], residuals[j], 'future_before_adding_request')
            peak_load = max(peak_load, max(first[j]['L']), max(unchanged[j]['L']))
        first_cost = sum(plan['cost'] for plan in first.values())
        route_rows += sum(len(plan['stop_ids']) for plan in first.values())
        no_completion_bound += f.h * sum(comb(len(plan['stop_ids']) + 2, 2) for plan in first.values())
        residual_rows = sum(map(len, residuals.values()))
        branches = []
        for h, (request, weight) in enumerate(zip(f.future, f.weights), 1):
            b = branch(f, h, request, weight, observed, residuals, unchanged)
            branches.append(b)
            future_iterations += b['evaluations']
            route_rows += b['evaluations'] * (residual_rows + 2)
            for score in b['scores_in_iteration_order']:
                peak_load = max(peak_load, score[-2])
                absolute_bound = max(absolute_bound, abs(score[-1] - baseline))
        expected = sum(b['weight'] * b['min_fleet_cost'] for b in branches)
        value = expected - baseline
        incremental = first_cost - baseline + sum(b['weight'] * (b['min_fleet_cost'] - first_cost) for b in branches)
        verify(value == incremental, 'Two increments disagree with the final line of (15)')
        policies_here = prod(b['evaluations'] for b in branches)
        policy_count += policies_here
        histories.append({'iteration': len(histories) + 1, 'current_action': c, 'stage_one_predictions': first,
                          'stage_one_fleet_cost': first_cost, 'forecast_pre_insertion_states': observed,
                          'residual_lengths': {j: len(r) for j, r in residuals.items()},
                          'unchanged_second_predictions': unchanged, 'future': branches,
                          'contingent_policy_count': policies_here, 'expected_terminal_cost': expected,
                          'conditional_min_J': value, 'two_increment_J': incremental})

    a0 = len(histories)
    verify(len({rec['current_action'] for rec in histories}) == a0 == action_count(f.routes), 'Incomplete current insertion domain')
    k_total = a0 + future_iterations
    verify(k_total <= no_completion_bound, 'Insertion count exceeds its no-completion bound')
    lower = min(rec['conditional_min_J'] for rec in histories)
    winners = [rec for rec in histories if rec['conditional_min_J'] == lower]
    winner = winners[0]
    contingent, replayed_expected = assemble_policy(f, winner)
    upper = replayed_expected - baseline
    verify(upper == lower, 'The assembled policy does not close the global bound')
    optimal_policy_count = sum(prod(b['minimizer_count'] if b['weight'] else b['evaluations'] for b in rec['future']) for rec in winners)
    previous_lengths = {j: len(route) for j, route in f.routes.items()}
    return {
        'instance_id': data['instance_id'], 'tier': data['tier'], 'status': 'optimal',
        'objective': 'Final line of (15), expected terminal fleet cost less the known baseline.', 'objective_value': upper,
        'clock_contract': {'current_decision_clock': f.e0, 'recorded_next_event_clock': f.e1,
                           'legacy_recorded_next_event_field': 'execution.arrival_clock.predicted',
                           'tau': f.tau, 'forecast_insertion_clock': f.forecast, 'historical_interval_ids': f.bins,
                           'units': f.op['units'], 'rule': 'Each prediction and its pickup waiting reference start at its own physical route origin.'},
        'alpha': f.alpha, 'probabilities': {'1': [1], '2': f.weights}, 'historical_counts': data['historical_counts'],
        'baseline_costs': f.baseline, 'subtracted_baseline_sum': baseline,
        'initial_pre_insertion_states': f.initial, 'apply_current_action': winner['current_action'],
        'apply_current_routes': {j: plan['stop_ids'] for j, plan in winner['stage_one_predictions'].items()},
        'contingent_future_policy': contingent,
        'certificate': {'global_lower_bound': lower, 'attained_policy_value': upper, 'gap': upper - lower,
                        'expected_terminal_fleet_cost_of_policy': replayed_expected,
                        'current_minimizers': [rec['current_action'] for rec in winners],
                        'number_of_optimal_current_actions': len(winners), 'number_of_optimal_contingent_policies': optimal_policy_count,
                        'absolute_J_bound_all_policies': absolute_bound,
                        'lower_bound_rule': 'For each current action, the weighted exhaustive branch minima less the baseline bound every policy with that action. The minimum of these bounds applies to every policy.',
                        'upper_bound_rule': 'The replayed policy uses one common current insertion and an attaining future insertion for each type.'},
        'dimensions': {'N': 2, 'F': f.fleet, 'H': f.h, 'positive_future_types': sum(w > 0 for w in f.weights),
                       'tree_nodes_per_level': [1, 1, f.h], 'prediction_vehicle_blocks': f.fleet * (1 + f.h),
                       'M': f.fleet * (2 + f.h), 'previous_lengths': previous_lengths, 'previous_rows': sum(previous_lengths.values()),
                       'current_iterations': a0, 'future_iterations': future_iterations, 'K': k_total,
                       'no_completion_upper_bound_K': no_completion_bound, 'conditional_selection_equalities': 1 + a0 * f.h,
                       'policies_represented': policy_count, 'enumerated_fleet_route_rows': route_rows,
                       'load_and_time_scalar_slots_over_full_candidates': 2 * (route_rows + f.fleet * k_total),
                       'matrix_route_evaluations_checked_by_traversal': f.matrix_evaluations,
                       'independent_future_gap_evaluations': sum(b['independent_gap_evaluations'] for rec in histories for b in rec['future']),
                       'validated_matrix_library_scalar_entries': f.matrix_entries},
        'capacity': {'seats_by_vehicle': f.seats, 'largest_load_over_candidates': peak_load, 'overloaded_candidates': 0},
        'score_columns': ['vehicle', 'pu', 'de', 'receiver_residual_rows', 'receiver_inserted_rows', 'receiver_travel', 'receiver_pickup_elapsed_sum', 'receiver_peak_load', 'terminal_fleet_cost'],
        'trace_reader': 'Actions and row positions are one-based. Each future score inserts the branch request in its receiving residual route. Other vehicle costs are in unchanged_second_predictions. Enumeration order breaks ties.',
        'enumeration_trace': histories, 'formula_sources': data['formula_sources'], 'scale_provenance': data['scale_provenance'],
        'construction_crosswalk': {'pp4_6': '(3)-(9), assignment, deletion, Figure 2 route origin and load/time matrices.',
                                   'pp7_8': '(11), (12), final line of (15), (16), elapsed pickup time and tuned prediction instant.',
                                   'pp9_11_and_13': 'Ordered insertions, capacity treatment, straight legs, calibration and retained stop order.'},
        'scope': 'Fixed synthetic horizontal-line cases, constant positive speed, zero transfer, tie-free forecast and inactive overload penalties. Each case uses its declared length unit. The published fleet, area, speed, capacity and PSO settings describe experiments.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--instance', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    name = None
    digest = None
    try:
        raw = args.instance.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw, parse_float=Q, parse_constant=reject_constant)
        name = data['instance_id']
        tier = data['tier']
        if not isinstance(name,str) or tier not in ('small','medium','large'):
            raise ArchiveError('Invalid internal case identifier or tier')
        result = solve(data)
    except ArchiveError as exc:
        result = {'instance_id': name, 'status': 'archive_mismatch', 'explanation': str(exc)}
    except OSError as exc:
        result = {'instance_id': name, 'status': 'input_error', 'explanation': str(exc)}
    except CertificateError as exc:
        result = {'instance_id': name, 'status': 'certificate_failed', 'explanation': str(exc)}
    except (ValueError, KeyError, TypeError, IndexError, ZeroDivisionError) as exc:
        result = {'instance_id': name, 'status': 'unsupported_input', 'explanation': str(exc)}
    result['input_sha256'] = digest
    args.output.parent.mkdir(exist_ok=True,parents=True)
    with args.output.open('w', encoding='utf-8') as stream:
        json.dump(result, stream, default=encode, allow_nan=False, separators=(',', ':'))
        stream.write('\n')
    return 0 if result['status'] == 'optimal' else 1


if __name__ == '__main__':
    raise SystemExit(main())
