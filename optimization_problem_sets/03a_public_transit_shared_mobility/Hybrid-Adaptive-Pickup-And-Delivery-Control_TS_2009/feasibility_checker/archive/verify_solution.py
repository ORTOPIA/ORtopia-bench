import hashlib
import json
from bisect import bisect_left
from decimal import Decimal
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, prod


COLUMNS = ['vehicle', 'pu', 'de', 'receiver_residual_rows', 'receiver_inserted_rows', 'receiver_travel', 'receiver_pickup_elapsed_sum', 'receiver_peak_load', 'terminal_fleet_cost']
LIMITS = ['One scheduled synthetic case under the route-origin reading of (11) and (16).', 'The host binds the physical paths and solver-output pairing. Counts check the mathematical domains represented in the result. They do not measure runtime or instrument the author process.']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key ' + key[:80])
        result[key] = value
    return result


def nonfinite(token):
    raise ValueError('Nonfinite JSON number ' + token)


def decode(raw, decimal_reader):
    return json.loads(raw, object_pairs_hook=unique_object, parse_float=decimal_reader, parse_constant=nonfinite)


def same(actual, expected, field):
    if isinstance(expected, dict):
        require(type(actual) is dict and actual.keys() == expected.keys(), field + ' has incorrect keys')
        for key, value in expected.items():
            same(actual[key], value, field + '.' + key)
    elif isinstance(expected, (list, tuple)):
        require(isinstance(actual, (list, tuple)) and len(actual) == len(expected), field + ' has incorrect length or type')
        for index, value in enumerate(expected):
            same(actual[index], value, f'{field}[{index}]')
    elif isinstance(expected, Q):
        numeric = type(actual) in (int, Q, Decimal) and actual == expected
        encoded = type(actual) is str and actual == str(expected)
        require(numeric or encoded, f'{field} differs from the exact value {expected}')
    else:
        require(type(actual) is type(expected) and actual == expected, f'{field} differs from {expected!r}')


def fields(record, expected, where):
    require(type(record) is dict, where + ' must be an object')
    for key, value in expected.items():
        require(key in record, where + ' is missing ' + key)
        same(record[key], value, where + '.' + key)


def action_count(routes):
    return sum(comb(len(stops) + 2, 2) for stops in routes.values())


def moves(routes, request):
    # All stable merges of the old task list and the ordered new pair.
    pair = [request['pickup_stop_id'], request['delivery_stop_id']]
    for vehicle, old in routes.items():
        def merge(i, k, prefix):
            if k == 2:
                yield prefix + old[i:]
                return
            yield from merge(i, k + 1, prefix + [pair[k]])
            if i < len(old):
                yield from merge(i + 1, k, prefix + [old[i]])
        for route in merge(0, 0, []):
            yield (int(vehicle), route.index(pair[0]) + 1, route.index(pair[1]) + 1), route


class Case:
    def __init__(self, data):
        self.data = data
        self.name = data['instance_id']
        fleet, h = data["fleet_size"], data["request_type_counts"]["2"]
        self.fleet, self.h = fleet, h
        self.vehicles = [str(i) for i in range(1, fleet + 1)]
        self.op = data['execution']
        self.lib = data['derived']
        fields(data, {'paper': 19, 'fleet_size': fleet, 'prediction_horizon': 2, 'request_type_counts': {'1': 1, '2': h}, 'load_column_selector': [1, -1, 0, 0], 'time_column_selector': [0, 0, 1, 0], 'formula_sources': []}, 'instance')
        unit = self.op['units']['length']; require(unit in ('km','1/3 km'),'unsupported length unit')
        fields(self.op, {'input_family': 'constant_speed_zero_transfer', 'units': {'length': unit, 'time': 'minute', 'clock_origin': 'initial snapshot'}}, 'execution')
        self.now = Q(self.op['arrival_clock']['current'])
        self.recorded = Q(self.op['arrival_clock']['predicted'])
        self.alpha = Q(data['alpha'])
        self.tau = Q(data['tau'])
        self.forecast = self.now + self.tau
        require(self.now == 0 and self.recorded > self.now and self.forecast > self.now, 'Invalid initial, next observation or forecast clock')
        if 'forecast_insertion_clock' in self.op:
            same(self.op['forecast_insertion_clock'], self.forecast, 'stored forecast')
        intervals = self.op['historical_intervals']
        ordered = sorted((Q(lo), Q(hi)) for lo, hi in intervals.values())
        require(all(a < b for a, b in ordered) and all(a[1] <= b[0] for a, b in zip(ordered, ordered[1:])), 'Historical bins overlap or are empty')
        self.bins = {}
        for step, time in [('1', self.now), ('2', self.forecast)]:
            matches = [key for key, (lo, hi) in intervals.items() if lo <= time < hi]
            require(len(matches) == 1, 'Insertion time outside the historical bins')
            self.bins[step] = matches[0]
        same(data['historical_interval_ids'], self.bins, 'historical interval selection')
        self.coords = self.op['location_coordinates']
        locs = data['location_ids']
        require(locs and len(locs) == len(set(locs)) and set(locs) == set(self.coords), 'Location registry mismatch')
        self.level = Q(self.coords[locs[0]][1])
        require(all(len(pt) == 2 and pt[1] == self.level for pt in self.coords.values()), 'Geometry outside the horizontal-line family')
        self.tasks, pairs = {}, {}
        registry = data['stop_registry']
        same(self.op['service_durations'], {sid: Q(0) for sid in registry}, 'transfer durations')
        for sid, item in registry.items():
            label, kind = item['passenger_label'], item['kind']
            require(type(label) is int and kind in ('pickup', 'delivery'), 'Invalid task label or kind')
            pair = pairs.setdefault(label, {})
            require(kind not in pair, 'Duplicate task kind for one label')
            pair[kind] = sid
            self.tasks[sid] = (label, int(kind == 'pickup'), Q(self.coords[item['location_id']][0]))
        require(all(len(p) == 2 for p in pairs.values()), 'Incomplete task pair')
        owners, representatives = {}, {}
        for zone, cluster in data['clusters'].items():
            members = cluster['member_location_ids']
            for loc in members:
                require(loc not in owners, 'Cluster partition repeats a location')
                owners[loc] = zone
            for rep in cluster['representatives']:
                key = (zone, rep['interval_id'])
                require(key not in representatives and key[1] in intervals and rep['location_id'] in members, 'Invalid cluster representative')
                representatives[key] = rep['location_id']
        require(set(owners) == set(locs), 'Incomplete cluster partition')
        counts = data['historical_counts']
        require(len(counts) == h and all(type(n) is int and n >= 0 for n in counts) and sum(counts) > 0, 'Invalid OD count population')
        self.weights = [Q(n, sum(counts)) for n in counts]
        require(sum(self.weights) == 1, 'OD probabilities do not sum to one')
        same(self.lib['probabilities'], {'1': [1], '2': self.weights}, 'stored probabilities')
        new = set()
        for step, size in [('1', 1), ('2', h)]:
            requests, types = data['incoming_requests'][step], data['request_types'][step]
            require(len(requests) == len(types) == size, 'Wrong OD population size')
            ods = set()
            for req, od in zip(requests, types):
                label = req['passenger_label']
                require(type(label) is int and label in pairs and label not in new, 'Invalid incoming passenger identity')
                new.add(label)
                zones = (od['origin_cluster'], od['destination_cluster'])
                require(zones not in ods, 'Duplicate OD type')
                ods.add(zones)
                for kind, zone in zip(('pickup', 'delivery'), zones):
                    sid = req[kind + '_stop_id']
                    loc = registry[sid]['location_id']
                    require(pairs[label][kind] == sid and owners[loc] == zone, 'Request disagrees with its registered stops or OD')
                    if step == '2':
                        require(representatives[zone, self.bins[step]] == loc, 'Future stop differs from forecast-bin representative')
        self.current = data['incoming_requests']['1'][0]
        self.future = data['incoming_requests']['2']
        vehicle_keys = set(self.vehicles)
        for obj, names in [(data, ['initial_position_ids', 'initial_loads', 'initial_departure_times', 'previous_stop_ids', 'previous_sequences', 'baseline_costs']), (self.op, ['vehicle_speeds', 'vehicle_seats', 'initial_last_completed_departure'])]:
            require(all(set(obj[key]) == vehicle_keys for key in names), 'Vehicle-indexed input keys disagree')
        self.speed = {j: Q(self.op['vehicle_speeds'][j]) for j in self.vehicles}
        self.seats = self.op['vehicle_seats']
        require(all(self.speed[j] > 0 and type(self.seats[j]) is int and self.seats[j] >= 0 for j in self.vehicles), 'Invalid speed or seats')
        self.last = self.op['initial_last_completed_departure']
        require(all(t is None or Q(t) <= self.now for t in self.last.values()), 'Last completed departure after current clock')
        self.old = {j: data['previous_stop_ids'][j] for j in self.vehicles}
        self.lengths = {j: len(route) for j, route in self.old.items()}
        self.history = {j: [] for j in self.vehicles}
        onboard = {j: [] for j in self.vehicles}
        remaining = {j: [] for j in self.vehicles}
        old_labels = set()
        for item in data['service_history']:
            label, vehicle = item['passenger_label'], item['vehicle']
            j = str(vehicle)
            picked, delivered = item['pickup_completed'], item['delivery_completed']
            require(type(vehicle) is int and j in vehicle_keys and type(label) is int and label in pairs and label not in old_labels | new, 'Invalid old assignment')
            require(type(picked) is bool and type(delivered) is bool and (picked or not delivered), 'Invalid old completion flags')
            old_labels.add(label)
            self.history[j].append(item)
            if not picked:
                remaining[j].append(pairs[label]['pickup'])
            if not delivered:
                remaining[j].append(pairs[label]['delivery'])
            if picked and not delivered:
                onboard[j].append(label)
        require(old_labels | new == set(pairs), 'Missing old service record')
        self.initial, self.baseline = {}, {}
        for j, route in self.old.items():
            onboard[j].sort()
            require(sorted(route) == sorted(remaining[j]), 'Remaining old tasks disagree with service history')
            pos = self.coords[data['initial_position_ids'][j]]
            state = {'vehicle': int(j), 'stage': 'before_current_insertion', 'clock': self.now, 'position': list(map(Q, pos)), 'onboard_labels': onboard[j], 'stop_ids': route}
            plan = self.predict(state, route, 'old')
            same(data['previous_sequences'][j], plan['sequence_rows'], 'old sequence ' + j)
            same(data['initial_loads'][j], plan['L'], 'old loads ' + j)
            same(data['initial_departure_times'][j], plan['T'], 'old times ' + j)
            state.update(L=plan['L'], T=plan['T'])
            self.initial[j] = state
            self.baseline[j] = plan['cost']
        same(data['baseline_costs'], self.baseline, 'reconstructed old-route cost')
        loads = {j: s['L'] for j, s in self.initial.items()}
        clocks = {j: s['T'] for j, s in self.initial.items()}
        fields(self.lib, {'initial_onboard_labels': onboard, 'previous_sequence_lengths': self.lengths, 'initial_load_collection': loads, 'initial_time_collection': clocks, 'initial_state': {'L': loads, 'T': clocks}, 'initial_output': clocks}, 'derived initial data')
        self.matrix_entries = self.check_libraries()

    def check_libraries(self):
        entries = 0
        for prefix in ('load', 'time'):
            states, sums = {}, {}
            for j, n_old in self.lengths.items():
                sizes = range(n_old + 5)
                states[j], sums[j] = {}, {}
                for m in sizes:
                    sums[j][str(m)] = [[int(q < row) for q in range(m)] for row in range(m + 1)]
                    entries += m * (m + 1)
                    for n in sizes:
                        states[j][f'{n},{m}'] = [[int(q == 0) for q in range(n + 1)] for _ in range(m + 1)]
                        entries += (m + 1) * (n + 1)
            same(self.lib[prefix + '_state_matrices'], states, prefix + ' propagation library')
            same(self.lib[prefix + '_prefix_matrices'], sums, prefix + ' prefix library')
        return entries

    def predict(self, state, route, stage):
        vehicle = state['vehicle']
        j = str(vehicle)
        start = state['clock']
        x = state['position'][0]
        onboard = set(state['onboard_labels'])
        seen = onboard.copy()
        loads, times, rows = [len(onboard)], [start], []
        travel = pickup_elapsed = delivery_elapsed = Q(0)
        for sid in route:
            label, pickup, target = self.tasks[sid]
            leg = abs(target - x) / self.speed[j]
            rows.append([pickup, 1 - pickup, leg, label])
            times.append(times[-1] + leg)
            travel += (1 + len(onboard)) * leg
            elapsed = times[-1] - start
            if pickup:
                require(label not in seen, 'Repeated pickup on vehicle ' + j)
                onboard.add(label)
                seen.add(label)
                pickup_elapsed += elapsed
            else:
                require(label in onboard, 'Delivery without its passenger on vehicle ' + j)
                onboard.remove(label)
                delivery_elapsed += elapsed
            loads.append(len(onboard))
            x = target
        require(not onboard and max(loads) <= self.seats[j], 'Unfinished passenger or active overload on vehicle ' + j)
        # Each initially onboard passenger has zero residual boarding time at this origin.
        require(travel == times[-1] - start + delivery_elapsed - pickup_elapsed, 'Driver and passenger duration identity failed')
        n, m = len(state['stop_ids']), len(route)
        return {'vehicle': vehicle, 'stage': stage, 'origin_clock': start, 'waiting_reference_clock': start, 'origin_position': state['position'], 'origin_onboard_labels': state['onboard_labels'], 'input_stop_ids': state['stop_ids'], 'stop_ids': route, 'sequence_rows': rows, 'A_shape': [m + 1, n + 1], 'B2_shape': [m + 1, m], 'S_shape': [m, 4], 'L': loads, 'T': times, 'travel': travel, 'pickup_elapsed_sum': pickup_elapsed, 'weighted_waiting': self.alpha * pickup_elapsed, 'cost': travel + self.alpha * pickup_elapsed}

    def advance(self, first, receiver):
        vehicle = first['vehicle']
        j = str(vehicle)
        route, times = first['stop_ids'], first['T'][1:]
        cut = bisect_left(times, self.forecast)
        require(cut == len(route) or times[cut] != self.forecast, 'Completion at forecast time needs an event-order rule')
        records = [dict(r) for r in self.history[j]]
        if vehicle == receiver:
            records.append({'vehicle': vehicle, 'passenger_label': self.current['passenger_label'], 'pickup_completed': False, 'delivery_completed': False})
        by_label = {r['passenger_label']: r for r in records}
        x = self.initial[j]['position'][0]
        for sid in route[:cut]:
            label, pickup, x = self.tasks[sid]
            by_label[label]['pickup_completed' if pickup else 'delivery_completed'] = True
        residual = route[cut:]
        if residual:
            destination = self.tasks[residual[0]][2]
            direction = 1 if destination > x else -1
            progress = (self.forecast - first['T'][cut]) * self.speed[j]
            require(0 <= progress < abs(destination - x), 'Forecast interpolation outside the unfinished leg')
            x += direction * progress
        active = sorted(r['passenger_label'] for r in records if r['pickup_completed'] and not r['delivery_completed'])
        state = {'vehicle': vehicle, 'stage': 'before_future_insertion', 'clock': self.forecast, 'position': [x, self.level], 'onboard_labels': active, 'stop_ids': residual, 'completed_stop_ids': route[:cut], 'completed_departure_times': times[:cut], 'last_completed_departure': times[cut - 1] if cut else self.last[j], 'service_history': records, 'phase': 'in_transit' if residual else 'idle'}
        unchanged = self.predict(state, residual, 'future_before_adding_request')
        state.update(L=unchanged['L'], T=unchanged['T'])
        require(state['L'] == first['L'][cut:] and state['T'][1:] == times[cut:], 'Residual traversal disagrees with completed-prefix deletion')
        return state, unchanged

    def minimum_merge_cost(self, state, request):
        # A DP over consumed prefixes. Crossing one leg also incurs waiting for
        # every pickup still ahead, including a pickup at the end of that leg.
        old = state['stop_ids']
        pair = [request['pickup_stop_id'], request['delivery_stop_id']]
        j = str(state['vehicle'])
        load_delta = [0]
        for sid in old:
            load_delta.append(load_delta[-1] + 2 * self.tasks[sid][1] - 1)
        pending = [0] * (len(old) + 1)
        for i in reversed(range(len(old))):
            pending[i] = pending[i + 1] + self.tasks[old[i]][1]

        @lru_cache(maxsize=None)
        def cost(i, k, last):
            if i == len(old) and k == 2:
                return Q(0)
            x = state['position'][0] if last is None else self.tasks[last][2]
            load = len(state['onboard_labels']) + load_delta[i] + int(k == 1)
            multiplier = 1 + load + self.alpha * (pending[i] + int(k == 0))
            successors = []
            if i < len(old):
                successors.append((old[i], i + 1, k))
            if k < 2:
                successors.append((pair[k], i, k + 1))
            return min(multiplier * abs(self.tasks[sid][2] - x) / self.speed[j] + cost(ni, nk, sid) for sid, ni, nk in successors)

        answer = cost(0, 0, None)
        cost.cache_clear()
        return answer


def check_branch(case, request, h, states, unchanged, report, baseline, where):
    residual = {j: states[j]['stop_ids'] for j in case.vehicles}
    untouched = {j: sum(unchanged[v]['cost'] for v in case.vehicles if v != j) for j in case.vehicles}
    lower = min(untouched[j] + case.minimum_merge_cost(states[j], request) for j in case.vehicles)
    scores, ties = [], []
    selected = None
    peak, absolute = 0, Q(0)
    for action, route in moves(residual, request):
        j = str(action[0])
        plan = case.predict(states[j], route, 'future')
        total = plan['cost'] + untouched[j]
        require(total >= lower, 'A feasible branch route beats its exact DP bound')
        load = max(plan['L'])
        scores.append([*action, len(residual[j]), len(route), plan['travel'], plan['pickup_elapsed_sum'], load, total])
        if total == lower:
            ties.append(action)
            if selected is None:
                selected = plan
        peak = max(peak, load)
        absolute = max(absolute, abs(total - baseline))
    count = action_count(residual)
    require(ties and len(scores) == count and len({tuple(s[:3]) for s in scores}) == count, 'Incomplete branch or unattained DP minimum')
    same(report, {'h': h, 'request': request, 'weight': case.weights[h - 1], 'evaluations': count, 'independent_gap_evaluations': count, 'scores_in_iteration_order': scores, 'min_fleet_cost': lower, 'minimizing_action': ties[0], 'minimizing_actions': ties, 'minimizer_count': len(ties), 'selected_changed_prediction': selected}, where)
    return lower, ties[0], len(ties), count, peak, absolute


def dispatch(case, states, routes, action, request, stage):
    # Read the actual policy routes as a primal witness. Deleting the two
    # claimed positions must restore all original vehicle assignments and orders.
    require(type(action) is list and len(action) == 3 and all(type(a) is int for a in action), 'Invalid policy action')
    receiver, pickup, delivery = action
    require(str(receiver) in states and type(routes) is dict and routes.keys() == states.keys(), 'Invalid policy fleet')
    plans = {}
    for j, state in states.items():
        route = routes[j]
        require(type(route) is list, 'Policy route must be a list')
        if int(j) == receiver:
            require(1 <= pickup < delivery <= len(route), 'Policy positions outside route')
            require((route[pickup - 1], route[delivery - 1]) == (request['pickup_stop_id'], request['delivery_stop_id']), 'Policy inserted different stops')
            old = [sid for i, sid in enumerate(route, 1) if i not in (pickup, delivery)]
        else:
            old = route
        same(old, state['stop_ids'], 'policy preservation of assigned stops')
        plans[j] = case.predict(state, route, stage)
    return plans


def replay_policy(case, solution, winning, baseline):
    value, action, branches, _ = winning
    actual = solution['apply_current_action']
    same(actual, action, 'applied current minimizer')
    first = dispatch(case, case.initial, solution['apply_current_routes'], actual, case.current, 'current')
    states = {j: case.advance(p, actual[0])[0] for j, p in first.items()}
    policy = solution['contingent_future_policy']
    require(type(policy) is list and len(policy) == case.h, 'Policy omits or adds a scenario')
    expected = Q(0)
    branch_costs = []
    for i, (req, weight, record) in enumerate(zip(case.future, case.weights, policy)):
        lower, _ = branches[i]
        plans = dispatch(case, states, record['routes'], record['action'], req, 'future')
        costs = {j: p['cost'] for j, p in plans.items()}
        total = sum(costs.values())
        fields(record, {'h': i + 1, 'weight': weight, 'vehicle_costs': costs, 'fleet_cost': total}, f'policy type {i + 1}')
        require(not weight or total >= lower, 'Submitted branch beats its independent minimum')
        expected += weight * total
        branch_costs.append(total)
    require(expected - baseline >= value, 'Submitted policy beats its independent lower bound')
    return expected, branch_costs


def verify_case(case, solution, checks):
    data, weights = case.data, case.weights
    baseline = sum(case.baseline.values())
    require(solution['status'] in ('optimal','feasible'), 'Unknown submission status')
    fields(solution, {'objective': 'Final line of (15), expected terminal fleet cost less the known baseline.', 'probabilities': {'1': [1], '2': weights}, 'historical_counts': data['historical_counts'], 'alpha': case.alpha, 'baseline_costs': case.baseline, 'subtracted_baseline_sum': baseline, 'initial_pre_insertion_states': case.initial, 'score_columns': COLUMNS, 'formula_sources': data['formula_sources'], 'scale_provenance': data['scale_provenance']}, 'solution')
    fields(solution['clock_contract'], {'current_decision_clock': case.now, 'recorded_next_event_clock': case.recorded, 'legacy_recorded_next_event_field': 'execution.arrival_clock.predicted', 'tau': case.tau, 'forecast_insertion_clock': case.forecast, 'historical_interval_ids': case.bins, 'units': case.op['units'], 'rule': 'Each prediction and its pickup waiting reference start at its own physical route origin.'}, 'clock contract')
    checks.append(f'Current clock {case.now}, recorded observation {case.recorded}, tau {case.tau}, forecast {case.forecast}, forecast bin {case.bins["2"]}. OD counts {data["historical_counts"]} give weights {[str(w) for w in weights]}.')
    checks.append(f'F={case.fleet}, H={case.h}, old lengths={list(case.lengths.values())}, alpha={case.alpha}, baseline={baseline}, speeds={[str(case.speed[j]) for j in case.vehicles]} in {case.op["units"]["length"]}/minute. Checked {case.matrix_entries} matrix scalars, initial labeled routes, load and time aliases.')
    a0 = action_count(case.old)
    trace = solution['enumeration_trace']
    require(type(trace) is list and len(trace) == a0, 'Current trace length mismatch')
    summaries, current_keys = [], set()
    future_total = policy_total = route_rows = peak = 0
    absolute = Q(0)
    count_bound = a0
    min_separation = None
    for iteration, (action, extended) in enumerate(moves(case.old, case.current), 1):
        require(action not in current_keys, 'Duplicate current insertion')
        current_keys.add(action)
        record = trace[iteration - 1]
        where = f'current iteration {iteration}'
        first, observed, unchanged = {}, {}, {}
        for j in case.vehicles:
            route = extended if int(j) == action[0] else case.old[j]
            first[j] = case.predict(case.initial[j], route, 'current')
            observed[j], unchanged[j] = case.advance(first[j], action[0])
            peak = max(peak, max(first[j]['L']), max(unchanged[j]['L']))
            for time in first[j]['T'][1:]:
                difference = abs(time - case.forecast)
                min_separation = difference if min_separation is None else min(difference, min_separation)
        full = {j: p['stop_ids'] for j, p in first.items()}
        lengths = {j: len(s['stop_ids']) for j, s in observed.items()}
        first_cost = sum(p['cost'] for p in first.values())
        fields(record, {'iteration': iteration, 'current_action': action, 'stage_one_predictions': first, 'stage_one_fleet_cost': first_cost, 'forecast_pre_insertion_states': observed, 'residual_lengths': lengths, 'unchanged_second_predictions': unchanged}, where)
        count_bound += case.h * action_count(full)
        route_rows += sum(map(len, full.values()))
        branches = record['future']
        require(type(branches) is list and len(branches) == case.h, where + ' has the wrong number of future types')
        minima, choices, tie_counts, counts = [], [], [], []
        for h, request in enumerate(case.future, 1):
            lower, chosen, tie_count, count, branch_peak, bound = check_branch(case, request, h, observed, unchanged, branches[h - 1], baseline, f'{where}, type {h}')
            minima.append(lower)
            choices.append(chosen)
            tie_counts.append(tie_count if weights[h - 1] else count)
            counts.append(count)
            future_total += count
            route_rows += count * (sum(lengths.values()) + 2)
            peak = max(peak, branch_peak)
            absolute = max(absolute, bound)
        expected = sum(w * cost for w, cost in zip(weights, minima))
        value = expected - baseline
        incremental = first_cost - baseline + sum(w * (cost - first_cost) for w, cost in zip(weights, minima))
        require(incremental == value, 'First-stage cancellation failed')
        policies = prod(counts)
        policy_total += policies
        fields(record, {'contingent_policy_count': policies, 'expected_terminal_cost': expected, 'conditional_min_J': value, 'two_increment_J': incremental}, where)
        summaries.append((value, action, list(zip(minima, choices)), prod(tie_counts)))
    k = a0 + future_total
    require(len(current_keys) == a0 and k <= count_bound and min_separation is not None and min_separation > 0, 'Current coverage, record bound or forecast separation failed')
    best = min(item[0] for item in summaries)
    winners = [item for item in summaries if item[0] == best]
    selected = next((w for w in summaries if tuple(solution['apply_current_action']) == w[1]), None)
    require(selected is not None, 'Applied dispatch is not among the admissible actions')
    expected, branch_costs = replay_policy(case, solution, selected, baseline)
    attained = expected - baseline
    fields(solution, {'objective_value': attained, 'capacity': {'seats_by_vehicle': case.seats, 'largest_load_over_candidates': peak, 'overloaded_candidates': 0}}, 'optimum')
    fields(solution['certificate'], {'global_lower_bound': best, 'attained_policy_value': attained, 'gap': attained - best, 'expected_terminal_fleet_cost_of_policy': expected, 'current_minimizers': [item[1] for item in winners], 'number_of_optimal_current_actions': len(winners), 'number_of_optimal_contingent_policies': sum(item[3] for item in winners), 'absolute_J_bound_all_policies': absolute}, 'certificate')
    f, h = case.fleet, case.h
    dimensions = {'N': 2, 'F': f, 'H': h, 'positive_future_types': sum(w > 0 for w in weights), 'tree_nodes_per_level': [1, 1, h], 'prediction_vehicle_blocks': f * (1 + h), 'M': f * (2 + h), 'previous_lengths': case.lengths, 'previous_rows': sum(case.lengths.values()), 'current_iterations': a0, 'future_iterations': future_total, 'K': k, 'no_completion_upper_bound_K': count_bound, 'conditional_selection_equalities': 1 + a0 * h, 'policies_represented': policy_total, 'enumerated_fleet_route_rows': route_rows, 'load_and_time_scalar_slots_over_full_candidates': 2 * (route_rows + f * k), 'matrix_route_evaluations_checked_by_traversal': 2 * f * a0 + future_total, 'independent_future_gap_evaluations': future_total, 'validated_matrix_library_scalar_entries': case.matrix_entries}
    same(solution['dimensions'], dimensions, 'dimensions')
    draft_k = {'small': 768, 'medium': 4776, 'large': 32880}[data['tier']]
    checks.append(f'M={f * (2 + h)}, current insertions={a0}, future insertions={future_total}, K={k}, no-completion bound={count_bound}, policies={policy_total}, fleet route rows={route_rows}. Historical draft K ceiling={draft_k}, measured excess={max(0, k - draft_k)}. No accepted PSO iteration schedule was supplied.')
    checks.append(f'Checked all {a0 * h} conditional branch minima by prefix DP and all ordered scores by labeled traversal. Peak load={peak}, seats={list(case.seats.values())}, minimum forecast-to-completion separation={min_separation} minute.')
    checks.append(f'Common dispatch={selected[1]}, terminal costs={[str(v) for v in branch_costs]}, expected terminal cost={expected}, global lower bound={best}, replayed upper bound={attained}, gap={attained - best}, optimal current actions={len(winners)}, optimal policies={sum(item[3] for item in winners)}.')

    return attained,best


def verify_line(data,sol):
    unit=data['length_ticks_per_km'];starts=data['initial_positions_ticks'];p0,d0=data['current_request_ticks']
    origins=data['future_origin_ticks'];destinations=data['future_destination_ticks'];a=data['alpha'];freq=data['historical_counts']
    explicit='current_assignment' not in sol and 'apply_current_action' in sol
    if explicit:
        act=sol['apply_current_action']
        require(act in ([1,1,2],[2,1,2]) and type(act[0]) is int,'Initial insertion')
        require(set(sol['apply_current_routes'])=={'1','2'},'Current route count')
        for j,start in enumerate(starts,1):
            route=sol['apply_current_routes'][str(j)]
            require(route['start_position_ticks']==start and route['start_load']==route['start_clock']==0,'Starting point')
            stops=[dict(location_ticks=p0,kind='pickup',passenger='current'),
                   dict(location_ticks=d0,kind='dropoff',passenger='current')] if j==act[0] else []
            require(route['stops']==stops,'Physical stops')
            travel=[abs(start-p0),abs(p0-d0)] if j==act[0] else []
            require([Q(g)*unit for g in route['gammas_minutes']]==travel,'Current route times')
        rows={}
        for branch in sol['contingent_future_policy']:
            key=(branch['origin_ticks'],branch['destination_ticks'])
            require(key not in rows and branch['action'] in ([1,1,2],[2,1,2]),'OD branch')
            rows[key]=branch
        require(len(rows)==len(origins)*len(destinations),'OD coverage')
        sol=dict(sol,current_assignment=act[0])
    n=len(origins);m=len(destinations);clock=data['forecast_clock']*unit;winner=sol['current_assignment']-1
    require(data['current_clock']==0 and data['tau']==data['forecast_clock'] and n*m==data['request_type_counts']['2'],'Observation times and OD counts')
    require(len(set(origins))==n and len(set(destinations))==m and set(origins).isdisjoint(destinations),'Distinct physical OD pairs')
    require(data['length_ticks_per_km']>0 and len(starts)==2 and data['vehicle_speed_km_per_minute']==[1,1] and data['baseline_costs']==data['initial_loads']==[0,0] and data['previous_stop_ids']==[[],[]],'Initial fleet')
    require(data['load_column_selector']==[1,-1,0,0] and data['time_column_selector']==[0,0,1,0] and data['service_duration']==0 and min(data['seats'])>=1,'Source recurrences and capacity')
    if explicit:
        # Ordered pickup/dropoff, zero service time, empty initial vehicles.
        # Recompute the probability weights exclusively from registered data.
        vehicles=starts.copy();vehicles[winner]=d0
        require(all(abs(x-p0)+abs(p0-d0)<clock for x in starts),'Route exceeds observation time')
        weighted=total=0;wrong=0
        for i,p in enumerate(origins):
            for j,dest in enumerate(destinations):
                row=rows[p,dest]
                w=freq['base']+(freq['shift']+i*freq['origin_factor']+j*freq['destination_factor'])%freq['modulus']
                require(w>0,'Positive support')
                v=row['action'][0]
                require(type(v) is int,'Vehicle identifier')
                pick=abs(vehicles[v-1]-p);deliver=abs(p-dest)
                weighted+=w*((1+a)*pick+2*deliver);total+=w
                wrong+=int(w!=row['historical_count'])
        value=Q(weighted,unit*total)
        ok=not wrong and abs(Q(sol['objective_value'])-value)<=Q(1,10**9)
        return dict(passed=ok,feasibility_passed=True,objective=float(value),objective_exact=str(value),
                    observed_od_branches=len(rows),objective_verified=True,optimality_passed=None,
                    reason=f'Recomputed passenger cost using registered counts; {wrong} historical counts differ')
    require(winner in (0,1) and sol['current_load_after_stops']==sol['future_load_after_pickup_and_delivery']==[1,0],'Two committed stops per selected vehicle')
    require(sol['positive_probability_branches']==n*m and len(sol['future_vehicle_by_origin'])==len(sol['future_pickup_departure_ticks_by_origin'])==len(sol['future_delivery_departure_ticks_by_od'])==n,'Decision dimensions')
    positions=[starts.copy(),starts.copy()]
    for vehicle in range(2):
        t1=abs(starts[vehicle]-p0);t2=t1+abs(p0-d0)
        require(t2<clock,'Both current assignments must complete before forecast')
        if vehicle==winner:require(sol['current_departure_ticks']==[t1,t2],'Current pickup and delivery transitions')
        positions[vehicle][vehicle]=d0
    totals=[0,0];weight_total=0;submitted=0
    choices=sol.get('future_vehicle_by_od')
    if choices is not None:require(len(choices)==n and all(isinstance(row,list) and len(row)==m for row in choices),'Conditional OD policy dimensions')
    for i,p in enumerate(origins):
        vid=sol['future_vehicle_by_origin'][i]-1
        require(vid in (0,1),'Conditional vehicle assignment')
        row=sol['future_delivery_departure_ticks_by_od'][i];require(len(row)==m,'Destination dimension')
        for j,d in enumerate(destinations):
            if choices is not None:
                token=choices[i][j]
                require(type(token) is int and token in (1,2),'Conditional OD vehicle choice')
                vid=token-1
            w=freq['base']+(freq['shift']+i*freq['origin_factor']+j*freq['destination_factor'])%freq['modulus'];require(w>0,'Positive historical support')
            weight_total+=w
            for current,vehicles in enumerate(positions):
                values=[]
                for v,x in enumerate(vehicles):
                    # Truncate the old route at the observation, insert pickup
                    # before delivery, and evaluate the two actual stop clocks.
                    t1=clock+abs(x-p);t2=t1+abs(p-d)
                    value=(t2-clock)+(t2-t1)+a*(t1-clock)
                    values.append(value)
                    if current==winner and v==vid:
                        require(t1==(sol['future_pickup_departure_ticks_by_od'][i][j] if 'future_pickup_departure_ticks_by_od' in sol else sol['future_pickup_departure_ticks_by_origin'][i]) and t2==row[j],'Stop time transition')
                        submitted+=w*value
                totals[current]+=w*min(values)
    objectives=[Q(s,weight_total*unit) for s in totals]
    require([Q(v) for v in sol['current_assignment_expected_values']]==objectives,'Each possible first choice')
    actual=Q(submitted,weight_total*unit)
    require(Q(sol['objective_value'])==actual>=min(objectives),'Incorrect expected passenger cost')
    return dict(passed=True,feasibility_passed=True,optimality_passed=actual==min(objectives),
                objective=float(actual),objective_exact=str(actual),physical_stop_transitions=4*(n*m+1),
                observed_od_branches=n*m,both_initial_assignments_checked=True)


def check_pair(instance,solution_file):
    checks=[]
    raw=instance.read_bytes()
    data=decode(raw,Q)
    solution=decode(solution_file.read_bytes(),Decimal)
    digest=hashlib.sha256(raw).hexdigest()
    fields(solution,{'instance_id':data['instance_id'],'tier':data['tier'],'input_sha256':digest},'solution identity')
    if data.get('source_family')=='two_stage_line_origin_destination':return verify_line(data,solution)
    if type(solution.get('objective')) in (int, Decimal) and 'apply_current_routes' in solution:
        return check_routes(Case(data),solution)
    actual,lower=verify_case(Case(data),solution,checks)
    return dict(passed=True,feasibility_passed=True,optimality_passed=actual==lower,
                objective=float(actual),objective_exact=str(actual),instance_id=data['instance_id'],checks=checks)


def check_routes(case, solution):
    # The objective may be a numeric report instead of a formula label.
    # Read each actual pickup/delivery ordering and rebuild all capacities,
    # clocks, conditional fleet costs and scenario weights from the input.
    def plans(states, routes, action, request, stage):
        ids = {j:record['stop_ids'] for j,record in routes.items()}
        result = dispatch(case,states,ids,action,request,stage)
        for j,plan in result.items():
            fields(routes[j], {'S':plan['sequence_rows'], 'L':plan['L'],
                               'T':plan['T'], 'cost':plan['cost']}, 'route '+j)
        return result
    action = solution['apply_current_action']
    first = plans(case.initial,solution['apply_current_routes'],action,case.current,'current')
    states = {j:case.advance(plan,action[0])[0] for j,plan in first.items()}
    policy = solution['contingent_future_policy']
    require(type(policy) is list and len(policy)==case.h, 'Missing or extra future branch')
    expected = Q(0)
    for h,(request,weight,row) in enumerate(zip(case.future,case.weights,policy),1):
        require(type(row['h']) is int and row['h']==h, 'Wrong scenario index')
        stage = plans(states,row['routes'],row['action'],request,'future')
        total = sum(plan['cost'] for plan in stage.values())
        require(type(row['probability']) in (int,Decimal) and float(row['probability']) == float(weight),
                'Wrong empirical branch probability')
        same(row['Q'],total,'terminal cost')
        expected += weight*total
    baseline = sum(case.baseline.values())
    actual = expected-baseline
    # Independent lower bound across all first actions and all ordered
    # insertions in every continuation. The DP preserves the old route.
    values = {}
    for key,extension in moves(case.old,case.current):
        observed,untouched = {},{}
        for j in case.vehicles:
            route = extension if int(j)==key[0] else case.old[j]
            prediction = case.predict(case.initial[j],route,'current')
            observed[j],later = case.advance(prediction,key[0])
            untouched[j] = later['cost']
        minima = [min(case.minimum_merge_cost(observed[j],request)
                      +sum(c for k,c in untouched.items() if k!=j) for j in case.vehicles)
                  for request in case.future]
        values[key] = sum(w*x for w,x in zip(case.weights,minima))-baseline
    lower = min(values.values())
    require(actual >= values[tuple(action)], 'Route score below branch minimum')
    matches = all(type(solution[field]) in (int,Decimal) and float(solution[field])==float(actual)
                  for field in ('objective','objective_value') if field in solution)
    certificate = solution.get('certificate',{})
    if 'objective_exact' in certificate:
        matches = matches and Q(certificate['objective_exact'])==actual
    optimal = actual==lower
    status = solution.get('status')
    accepted = matches and (status=='feasible' or (status=='optimal' and optimal))
    return dict(passed=accepted, feasibility_passed=True, objective_verified=matches,
                objective_exact=str(actual), objective=float(actual), optimality_passed=optimal,
                minimum_cost=str(lower), branches_checked=case.h, initial_actions_checked=len(values),
                verification_scope='Submitted routes and independently minimized dispatch objective',
                reason='' if accepted else 'Incorrect dispatch cost or unsupported optimality claim')
