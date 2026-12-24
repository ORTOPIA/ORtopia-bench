import math
import numpy as np


class MetroSearch:
    def __init__(self, data):
        self.data = data
        self.plan = np.asarray(data['departure_plan'], dtype=float)
        self.stops, self.trains = self.plan.shape
        self.initial = np.asarray(data['initial_arrivals'], dtype=float)
        self.previous = np.asarray(data['previous_departures'], dtype=float)
        self.run_base = np.asarray(data['run_plan'], dtype=float) + data['run_disturbance']
        self.dwell_base = np.asarray(data['dwell_plan'], dtype=float) + data['dwell_disturbance']
        self.rate = np.asarray(data['arrival_rates'], dtype=float)
        self.alight_rate = np.asarray(data['alighting_rates'], dtype=float)
        self.capacity = data['capacity']
        self.weights = np.asarray(data['weights'], dtype=float)
        self.min_head = data['min_headway']
        self.head_target = data['planned_headway']
        self.tier_fields = {
            field: np.asarray([table[field] for table in data['running_levels']], dtype=float)
            for field in ('lower_time', 'traction_kwh_per_tonne', 'braking_kwh_per_tonne',
                          'acceleration_seconds', 'deceleration_seconds')
        }
        threshold = self.tier_fields['lower_time']
        self.gears = threshold.shape[1]
        run_min = self.run_base - 30
        run_max = self.run_base + 30
        run_min[4] = np.maximum(run_min[4], 300)
        run_max[4] = np.minimum(run_max[4], 600)
        self.run_lo = np.maximum(run_min[:, :, None], threshold[:, None, :])
        tier_ends = np.column_stack((threshold[:, 1:] - 1e-7, np.full(self.stops - 1, np.inf)))
        self.run_hi = np.minimum(run_max[:, :, None], tier_ends[:, None, :])
        self.eta_c = data['charge_efficiency']
        self.eta_d = data['discharge_efficiency']
        self.rho = data['rho1']
        self.store_max = data['storage_capacity_kwh']
        self.store_initial = data['initial_storage_kwh']
        self.traction_coef = self.tier_fields['traction_kwh_per_tonne']
        self.brake_coef = self.tier_fields['braking_kwh_per_tonne']
        self.normal_brake_value = np.full(self.stops - 1, self.eta_c * self.eta_d)
        self.normal_brake_value[-1] = 0.0
        self.head_lo = np.full_like(self.plan, self.min_head)
        self.head_lo[:, 0] = 0.0
        self.dwell_hi = self.dwell_base + 15
        self.plan_head = self.headways(self.plan)
        for head_upper in (420.0, 380.0, 350.0, 330.0, 310.0):
            self.head_hi = np.maximum(self.plan_head, head_upper)
            input_bound = np.zeros(self.trains)
            dwell_bound = np.empty_like(self.plan)
            feasible = True
            for stop in range(self.stops):
                boards = self.rate[stop] * self.head_hi[stop]
                alights = self.alight_rate[stop] * input_bound
                input_bound = input_bound - alights + boards
                dwell_bound[stop] = data['door_seconds'] + data['boarding_seconds_per_passenger'] * (boards + alights)
                feasible &= float(input_bound.max()) < self.capacity
            self.dwell_lo = np.maximum.reduce([dwell_bound, self.dwell_base - 15,
                                               np.full_like(self.plan, data['min_dwell'])])
            if feasible and np.all(self.dwell_lo <= self.dwell_hi):
                first_dwell = self.plan[0] - self.initial
                plan_arc = np.diff(self.plan, axis=0)
                if (np.all(first_dwell >= self.dwell_lo[0]) and np.all(first_dwell <= self.dwell_hi[0])
                        and np.all(plan_arc >= run_min + self.dwell_lo[1:])
                        and np.all(plan_arc <= run_max + self.dwell_hi[1:])):
                    break
        else:
            raise ValueError('Could not certify the planned departures as a starting point')
        self.arc_plan = np.diff(self.plan, axis=0)
        self.root_dwell = self.plan[0] - self.initial
        self.parities = [np.arange(parity, self.trains, 2) for parity in range(2)]
        self.indices = np.arange(self.trains)

    def headways(self, departures):
        return np.column_stack((departures[:, 0] - self.previous, np.diff(departures, axis=1)))

    def passengers(self, head):
        before = np.zeros_like(head)
        alight = np.zeros_like(head)
        wait = self.rate * head
        board = wait.copy()
        onboard = np.zeros_like(head)
        left = np.zeros_like(head)
        for stop in range(self.stops):
            if stop:
                before[stop] = onboard[stop - 1]
            alight[stop] = self.alight_rate[stop] * before[stop]
            onboard[stop] = before[stop] - alight[stop] + board[stop]
        if np.max(onboard) > self.capacity + 1e-8:
            raise ValueError('No-queue bound broken')
        return before, alight, wait, board, onboard, left

    def set_prices(self, offsets, run=None, dwell=None, brake_value=None, energy_shift=None):
        head = self.headways(self.plan + offsets)
        before, _, _, _, onboard, _ = self.passengers(head)
        weight_grid = self.normal_brake_value[:, None, None] if brake_value is None else np.asarray(brake_value)
        net = self.traction_coef[:, None, :] - weight_grid * self.brake_coef[:, None, :]
        masses = self.data['empty_mass_tonnes'] + self.data['passenger_mass_tonnes'] * onboard[:-1]
        self.gear_cost = self.weights[4] * masses[:, :, None] * net
        if energy_shift is not None:
            self.gear_cost = self.gear_cost + energy_shift
        power = np.zeros_like(head)
        power[1:] = (self.data['auxiliary_kw'] + self.data['passenger_auxiliary_kw'] * before[1:]) * self.weights[4] / 3600.0
        self.dwell_price = np.vstack((power[1:], np.zeros(self.trains))) - power
        self.dep_price = -self.dwell_price.copy()
        if run is not None:
            actual_gears = self.levels_for(run)
            net_current = net[np.arange(self.stops - 1)[:, None], self.indices[None, :], actual_gears] if net.shape[1] > 1 else net[np.arange(self.stops - 1)[:, None], 0, actual_gears]
            d_onboard = np.zeros_like(onboard)
            d_onboard[:-1] = net_current * self.weights[4] * self.data['passenger_mass_tonnes']
            elapsed = np.diff(self.plan + offsets - dwell, axis=0)
            d_onboard[:-1] += self.weights[4] * self.data['passenger_auxiliary_kw'] * elapsed / 3600
            for stop in range(self.stops - 2, -1, -1):
                d_onboard[stop] += (1 - self.alight_rate[stop + 1]) * d_onboard[stop + 1]
            d_head = d_onboard * self.rate
            self.dep_price += d_head
            self.dep_price[:, :-1] -= d_head[:, 1:]

    def levels_for(self, runs):
        thresholds = self.tier_fields['lower_time']
        return (runs[:, :, None] >= thresholds[:, None, 1:]).sum(axis=2)

    def arc_cost(self, total, run_low, run_high, dwell_low, dwell_high, run_ref, dwell_ref, price):
        run_low_eff = np.maximum(run_low, total - dwell_high)
        run_high_eff = np.minimum(run_high, total - dwell_low)
        free_run = 0.5 * (run_ref + total - dwell_ref) + price / (4.0 * self.weights[5])
        run = np.clip(free_run, run_low_eff, run_high_eff)
        dwell = total - run
        cost = self.weights[5] * ((run - run_ref)**2 + (dwell - dwell_ref)**2) + price * dwell
        return run, cost

    def timetable(self, offsets):
        total = self.arc_plan + np.diff(offsets, axis=0)
        runs, adjust_cost = self.arc_cost(total[:, :, None], self.run_lo, self.run_hi,
                                         self.dwell_lo[1:, :, None], self.dwell_hi[1:, :, None],
                                         self.run_base[:, :, None], self.dwell_base[1:, :, None],
                                         self.dwell_price[1:, :, None])
        feasible = ((total[:, :, None] >= self.run_lo + self.dwell_lo[1:, :, None] - 3e-10)
                    & (total[:, :, None] <= self.run_hi + self.dwell_hi[1:, :, None] + 3e-10)
                    & (self.run_lo <= self.run_hi))
        gear = np.argmin(np.where(feasible, adjust_cost + self.gear_cost, np.inf), axis=2)
        if not np.all(np.any(feasible, axis=2)):
            raise ValueError('No feasible run-dwell split')
        chosen_run = np.take_along_axis(runs, gear[:, :, None], axis=2)[:, :, 0]
        chosen_lo = np.take_along_axis(self.run_lo, gear[:, :, None], axis=2)[:, :, 0]
        chosen_hi = np.take_along_axis(self.run_hi, gear[:, :, None], axis=2)[:, :, 0]
        chosen_run = np.clip(chosen_run, chosen_lo, chosen_hi)
        dwell = np.vstack((self.root_dwell + offsets[0], total - chosen_run))
        return chosen_run, dwell

    def move_group(self, offsets, head, first, last, ids):
        """Minimize one contiguous station shift for each nonadjacent train."""
        inc = ids + 1
        has_next = inc < self.trains
        next_id = np.minimum(inc, self.trains - 1)
        active_stops = slice(first, last + 1)
        this = np.ix_(np.arange(first, last + 1), ids)
        nxt = np.ix_(np.arange(first, last + 1), next_id)
        old_head = head[this]
        next_head = head[nxt]
        old_offset = offsets[this]
        lower = np.max(self.head_lo[this] - old_head, axis=0)
        upper = np.min(self.head_hi[this] - old_head, axis=0)
        lower = np.maximum(lower, np.where(has_next, np.max(next_head - self.head_hi[nxt], axis=0), -np.inf))
        upper = np.minimum(upper, np.where(has_next, np.min(next_head - self.head_lo[nxt], axis=0), np.inf))
        linear = (2 * self.weights[0] * old_offset + self.dep_price[this]
                  + self.weights[2] * (self.rate[this] * old_head - has_next * self.rate[nxt] * next_head)).sum(axis=0)
        linear += 2 * self.weights[1] * (((ids > 0) * (old_head - self.head_target))
                                        - has_next * (next_head - self.head_target)).sum(axis=0)
        quad = ((last - first + 1) * (self.weights[0] + self.weights[1] * ((ids > 0).astype(float) + has_next))
                + 0.5 * self.weights[2] * (self.rate[this] + has_next * self.rate[nxt]).sum(axis=0))
        if first == 0:
            base_dwell = self.root_dwell[ids] + offsets[0, ids]
            lower = np.maximum(lower, self.dwell_lo[0, ids] - base_dwell)
            upper = np.minimum(upper, self.dwell_hi[0, ids] - base_dwell)
            quad += self.weights[5]
            linear += 2 * self.weights[5] * (base_dwell - self.dwell_base[0, ids]) + self.dwell_price[0, ids]
        arc_indices = []
        if first:
            arc_indices.append((first - 1, 1))
        if last < self.stops - 1:
            arc_indices.append((last, -1))
        if not arc_indices:
            delta = np.clip(-linear / (2 * quad), np.minimum(lower, 0.0), np.maximum(upper, 0.0))
        else:
            comb = (np.tile(np.arange(self.gears), 2),) if len(arc_indices) == 1 else (
                np.repeat(np.arange(self.gears), self.gears), np.tile(np.arange(self.gears), self.gears))
            comb = tuple(c if len(arc_indices) == 2 else c[:self.gears] for c in comb)
            lo = np.broadcast_to(lower, (len(comb[0]), ids.size)).copy()
            hi = np.broadcast_to(upper, lo.shape).copy()
            arcs = []
            used = np.ones(lo.shape, dtype=bool)
            for (arc, sign), levels in zip(arc_indices, comb):
                run_low = self.run_lo[arc, ids[None, :], levels[:, None]]
                run_high = self.run_hi[arc, ids[None, :], levels[:, None]]
                dwell_low = self.dwell_lo[arc + 1, ids]
                dwell_high = self.dwell_hi[arc + 1, ids]
                total = self.arc_plan[arc, ids] + offsets[arc + 1, ids] - offsets[arc, ids]
                ref_run = self.run_base[arc, ids]
                ref_dwell = self.dwell_base[arc + 1, ids]
                price = self.dwell_price[arc + 1, ids]
                gear_cost = self.gear_cost[arc, ids[None, :], levels[:, None]]
                if sign == 1:
                    lo = np.maximum(lo, run_low + dwell_low - total)
                    hi = np.minimum(hi, run_high + dwell_high - total)
                else:
                    lo = np.maximum(lo, total - run_high - dwell_high)
                    hi = np.minimum(hi, total - run_low - dwell_low)
                used &= run_low <= run_high
                arcs.append((sign, total, run_low, run_high, dwell_low, dwell_high, ref_run, ref_dwell, price, gear_cost))
            used &= lo <= hi + 3e-10
            left = lo.copy()
            right = np.maximum(hi, lo)
            for _ in range(21):
                mid = (left + right) * 0.5
                derivative = linear + 2 * quad * mid
                for sign, base, run_low, run_high, dwell_low, dwell_high, ref_run, ref_dwell, price, _ in arcs:
                    total = base + sign * mid
                    free_run = 0.5 * (ref_run + total - ref_dwell) + price / (4.0 * self.weights[5])
                    dwell_if_free = total - np.clip(free_run, run_low, run_high)
                    at_dwell_bound = (dwell_if_free < dwell_low) | (dwell_if_free > dwell_high)
                    dwell = np.clip(dwell_if_free, dwell_low, dwell_high)
                    gradient_run = 2 * self.weights[5] * (total - dwell - ref_run)
                    gradient_dwell = 2 * self.weights[5] * (dwell - ref_dwell) + price
                    derivative += sign * np.where(at_dwell_bound, gradient_run, gradient_dwell)
                move_right = derivative < 0
                left = np.where(move_right, mid, left)
                right = np.where(move_right, right, mid)
            proposals = (left + right) * 0.5
            cost = (linear + quad * proposals) * proposals
            keep_cost = np.zeros_like(proposals)
            keep_valid = np.ones_like(used)
            for sign, base, run_low, run_high, dwell_low, dwell_high, ref_run, ref_dwell, price, gear_cost in arcs:
                _, after_cost = self.arc_cost(base + sign * proposals, run_low, run_high, dwell_low, dwell_high, ref_run, ref_dwell, price)
                cost += after_cost + gear_cost
                _, now_cost = self.arc_cost(base, run_low, run_high, dwell_low, dwell_high, ref_run, ref_dwell, price)
                keep_cost += now_cost + gear_cost
                keep_valid &= ((run_low <= run_high) & (base >= run_low + dwell_low - 3e-10)
                               & (base <= run_high + dwell_high + 3e-10))
            cost = np.where(used, cost, np.inf)
            chosen = np.argmin(cost, axis=0)
            keep = np.min(np.where(keep_valid, keep_cost, np.inf), axis=0)
            delta = np.where(cost[chosen, np.arange(ids.size)] < keep - 1e-9,
                             proposals[chosen, np.arange(ids.size)], 0.0)
        offsets[this] += delta
        head[this] += delta
        if np.any(has_next):
            head[active_stops, next_id[has_next]] -= delta[has_next]
        return float(np.max(np.abs(delta)))

    def train_profiles(self, offsets, ids, increments):
        """Optimize grid departure profiles for nonadjacent trains by layered DP."""
        head = self.headways(self.plan + offsets)
        next_ids = np.minimum(ids + 1, self.trains - 1)
        has_next = ids + 1 < self.trains
        old_head, next_head = head[:, ids], head[:, next_ids]
        baseline = offsets[:, ids]
        lower = np.maximum(self.head_lo[:, ids] - old_head,
                           np.where(has_next, next_head - self.head_hi[:, next_ids], -np.inf))
        upper = np.minimum(self.head_hi[:, ids] - old_head,
                           np.where(has_next, next_head - self.head_lo[:, next_ids], np.inf))
        root = self.root_dwell[ids] + baseline[0]
        lower[0] = np.maximum(lower[0], self.dwell_lo[0, ids] - root)
        upper[0] = np.minimum(upper[0], self.dwell_hi[0, ids] - root)
        delta = np.clip(increments, np.minimum(lower, 0.0)[:, :, None], np.maximum(upper, 0.0)[:, :, None])
        linear = 2 * self.weights[0] * baseline + self.dep_price[:, ids]
        linear += self.weights[2] * (self.rate[:, ids] * old_head - has_next * self.rate[:, next_ids] * next_head)
        linear += 2 * self.weights[1] * ((ids > 0) * (old_head - self.head_target)
                                         - has_next * (next_head - self.head_target))
        quad = self.weights[0] + self.weights[1] * ((ids > 0).astype(float) + has_next)
        quad = quad + 0.5 * self.weights[2] * (self.rate[:, ids] + has_next * self.rate[:, next_ids])
        linear[0] += 2 * self.weights[5] * (root - self.dwell_base[0, ids]) + self.dwell_price[0, ids]
        quad[0] += self.weights[5]
        nodes = (linear[:, :, None] + quad[:, :, None] * delta) * delta
        best = nodes[0].copy()
        zero = int(np.flatnonzero(increments == 0)[0])
        stationary_cost = np.zeros(ids.size)
        parents = []
        for arc in range(self.stops - 1):
            baseline_total = self.arc_plan[arc, ids] + baseline[arc + 1] - baseline[arc]
            total = baseline_total[:, None, None] + delta[arc + 1, :, None, :] - delta[arc, :, :, None]
            best_arc = np.full_like(total, np.inf)
            dwell_low = self.dwell_lo[arc + 1, ids, None, None]
            dwell_high = self.dwell_hi[arc + 1, ids, None, None]
            for tier in range(self.gears):
                run_low = self.run_lo[arc, ids, tier, None, None]
                run_high = self.run_hi[arc, ids, tier, None, None]
                _, adjustment = self.arc_cost(total, run_low, run_high, dwell_low, dwell_high,
                                               self.run_base[arc, ids, None, None],
                                               self.dwell_base[arc + 1, ids, None, None],
                                               self.dwell_price[arc + 1, ids, None, None])
                valid = ((run_low <= run_high) & (total >= run_low + dwell_low - 3e-10)
                         & (total <= run_high + dwell_high + 3e-10))
                np.minimum(best_arc, np.where(valid, adjustment + self.gear_cost[arc, ids, tier, None, None],
                                              np.inf), out=best_arc)
            stationary_cost += best_arc[:, zero, zero]
            transition = best[:, :, None] + best_arc
            parents.append(np.argmin(transition, axis=1))
            best = np.min(transition, axis=1) + nodes[arc + 1]
        row = np.arange(ids.size)
        candidate = np.argmin(best, axis=1)
        improve = best[row, candidate] < stationary_cost - 1e-8
        for stop in range(self.stops - 1, -1, -1):
            offsets[stop, ids] += np.where(improve, delta[stop, row, candidate], 0.0)
            if stop:
                candidate = parents[stop - 1][row, candidate]

    def overlap_pairs(self, arrival, departure, accel, decel):
        """Return all strictly positive overlaps, with implicit zeros elsewhere."""
        edges = []
        for stop in range(1, self.stops):
            opposite = self.stops - 1 - stop
            idx = np.searchsorted(departure[opposite], arrival[stop], side='left') - 1
            safe = np.maximum(0, idx)
            seconds = (np.minimum(arrival[stop], departure[opposite, safe] + accel[opposite, safe])
                       - np.maximum(arrival[stop] - decel[stop], departure[opposite, safe]))
            for source in np.flatnonzero((idx >= 0) & (seconds > 0)):
                edges.append((stop, int(source), opposite, int(idx[source]), float(seconds[source])))
        return edges

    def storage(self, brake, traction, exported, imported):
        before, saved, charged, taken, after = [np.empty_like(brake) for _ in range(5)]
        usable = self.eta_c * np.maximum(0.0, brake - exported / self.rho)
        need = np.maximum(0.0, traction - imported)
        current = np.full(self.stops, self.store_initial, dtype=float)
        for train in range(self.trains):
            before[:, train] = current
            saved[:, train] = np.minimum(usable[:, train], self.store_max - current)
            charged[:, train] = current + saved[:, train]
            taken[:, train] = np.minimum(self.eta_d * charged[:, train], need[:, train])
            current = np.maximum(0.0, charged[:, train] - taken[:, train] / self.eta_d)
            after[:, train] = current
        return before, saved, charged, taken, after

    def allocate(self, edges, brake, traction, refine=1, remaining=None):
        exported = np.zeros_like(brake)
        imported = np.zeros_like(traction)
        cap = self.data['rho2_kwh_per_second']
        amounts = np.zeros(len(edges))
        limits = np.empty(len(edges))
        for e, (stop, source, opposite, target, seconds) in enumerate(edges):
            limits[e] = max(0.0, min(seconds * cap, self.rho * brake[stop, source], traction[opposite, target]))
            if stop == self.stops - 1 and refine:
                exported[stop, source] = imported[opposite, target] = amounts[e] = limits[e]
        if refine <= 1 or not edges:
            return exported, imported, amounts
        maximum = self.store_max * self.eta_d
        charge = self.eta_c * self.eta_d * np.maximum(0, brake - exported / self.rho)
        demand = np.maximum(0, traction - imported)
        initial = self.store_initial * self.eta_d
        effect = self.eta_c * self.eta_d / self.rho
        old_charge = charge.copy()
        old_demand = demand.copy()
        state = np.zeros((self.stops, self.trains + 1))
        delivered = np.zeros_like(demand)
        state[:, 0] = initial

        def replay(stop, first, change_charge=0.0, change_demand=0.0, apply=False):
            current = state[stop, first]
            result = 0.0
            charge_row, demand_row = charge[stop], demand[stop]
            delivered_row, state_row = delivered[stop], state[stop]
            for train in range(first, self.trains):
                available = min(maximum, current + charge_row[train] + (change_charge if train == first else 0.0))
                used = min(available, demand_row[train] + (change_demand if train == first else 0.0))
                current = max(0.0, available - used)
                result += used - delivered_row[train]
                difference = abs(state_row[train + 1] - current)
                if apply:
                    delivered_row[train] = used
                    state_row[train + 1] = current
                if difference < 1e-11 and (train > first or first > 0 or not apply):
                    break
            return result

        for stop in range(self.stops):
            current = initial
            for train in range(self.trains):
                available = min(maximum, current + charge[stop, train])
                delivered[stop, train] = min(available, demand[stop, train])
                current = max(0.0, available - delivered[stop, train])
                state[stop, train + 1] = current
        ranked = list(range(len(edges)))
        for cycle in range(refine - 1):
            improvement = 0.0
            if remaining is not None and remaining() < 0.5:
                break
            for e in (ranked if cycle % 2 == 0 else reversed(ranked)):
                stop, source, opposite, target, _ = edges[e]
                if stop == self.stops - 1 or limits[e] < 1e-10:
                    continue
                current = amounts[e]
                def gain(value):
                    delta = value - current
                    return delta + replay(stop, source, change_charge=-effect * delta) + replay(opposite, target, change_demand=-delta)
                highest = limits[e]
                values = [(0.0, current), (gain(0.0), 0.0), (gain(highest), highest)]
                if max(values)[0] < 1e-10:
                    first_test = gain(highest * 0.02)
                    last_test = gain(highest * 0.98)
                    if first_test <= 1e-10 and last_test <= 1e-10:
                        continue
                low, high = 0.0, highest
                for _ in range(13):
                    left = (2 * low + high) / 3
                    right = (low + 2 * high) / 3
                    left_gain, right_gain = gain(left), gain(right)
                    if left_gain < right_gain:
                        low = left
                    else:
                        high = right
                value = 0.5 * (low + high)
                benefit, value = max(values + [(gain(value), value)])
                if benefit > 2e-9:
                    amounts[e] = value
                    exported[stop, source] = value
                    imported[opposite, target] = value
                    charge[stop, source] = max(0.0, old_charge[stop, source] - effect * value)
                    demand[opposite, target] = max(0.0, old_demand[opposite, target] - value)
                    replay(stop, source, apply=True)
                    replay(opposite, target, apply=True)
                    improvement += benefit
            if improvement < 1e-6:
                break
        return exported, imported, amounts

    def evaluate(self, offsets, runs, dwells, refine=1, remaining=None, make_answer=False):
        departure = self.plan + offsets
        arrival = np.vstack((self.initial, departure[:-1] + runs))
        dwells = departure - arrival
        head = self.headways(departure)
        before, alight, wait, board, onboard, left = self.passengers(head)
        gear = self.levels_for(runs)
        mass = self.data['empty_mass_tonnes'] + self.data['passenger_mass_tonnes'] * onboard[:-1]
        row = np.arange(self.stops - 1)[:, None]
        traction = np.vstack((mass * self.traction_coef[row, gear], np.zeros(self.trains)))
        brake = np.vstack((np.zeros(self.trains), mass * self.brake_coef[row, gear]))
        accel = np.vstack((self.tier_fields['acceleration_seconds'][row, gear], np.zeros(self.trains)))
        decel = np.vstack((np.zeros(self.trains), self.tier_fields['deceleration_seconds'][row, gear]))
        aux = np.vstack((np.zeros(self.trains),
                            (self.data['auxiliary_kw'] + self.data['passenger_auxiliary_kw'] * before[1:])
                            * np.diff(arrival, axis=0) / 3600))
        edges = self.overlap_pairs(arrival, departure, accel, decel)
        exported, imported, amounts = self.allocate(edges, brake, traction, refine=refine, remaining=remaining)
        stored_before, saved, charged, taken, after = self.storage(brake, traction, exported, imported)
        run_adjust = runs - self.run_base
        dwell_adjust = dwells - self.dwell_base
        components = {
            'schedule': float(self.weights[0] * np.sum((departure - self.plan)**2)
                              + self.weights[1] * np.sum((head[:, 1:] - self.head_target)**2)),
            'waiting': float(0.5 * self.weights[2] * np.sum(self.rate * head**2)
                             + self.weights[3] * np.sum(left[:, :-1] * head[:, 1:])),
            'energy': float(self.weights[4] * np.sum(traction + aux - imported - taken)),
            'adjustment': float(self.weights[5] * (np.sum(run_adjust**2) + np.sum(dwell_adjust**2))),
        }
        objective = math.fsum(components.values())
        if not make_answer:
            return objective
        tolerance = 3e-8
        if (np.any(np.abs(run_adjust) > 30 + tolerance) or np.any(np.abs(dwell_adjust) > 15 + tolerance)
                or np.any(runs[4] < 300 - tolerance) or np.any(runs[4] > 600 + tolerance)
                or np.any(dwells < self.data['min_dwell'] - tolerance)
                or np.any(dwells < self.data['door_seconds'] + self.data['boarding_seconds_per_passenger'] * (alight + board) - tolerance)
                or np.any(head < self.head_lo - tolerance)):
            raise ValueError('Timetable did not replay as feasible')
        rows = dict(alighting=alight, arrival=arrival, auxiliary=aux, boarding=board, braking=brake,
                    departure=departure, dwell=dwells, dwell_adjustment=dwell_adjust, headway=head,
                    immediate_in=imported, immediate_out=exported, left_behind=left, levels=gear,
                    onboard=onboard, run=runs, run_adjustment=run_adjust, storage_after_charge=charged,
                    storage_after_discharge=after, storage_before=stored_before, storage_saved=saved,
                    storage_taken=taken, traction=traction, waiting_before=wait)
        decisions = {key: arr.tolist() for key, arr in rows.items()}
        decisions['brake_traction_overlaps'] = [
            {'brake_station': stop, 'brake_train': source, 'traction_station': opposite,
             'traction_train': target, 'overlap_seconds': seconds, 'immediate_kwh': float(amount)}
            for (stop, source, opposite, target, seconds), amount in zip(edges, amounts)
        ]
        decisions['objective_components'] = components
        decisions['objective_value'] = objective
        return {
            'schema_version': 'benchmark.template.v1',
            'problem_id': 'P0360',
            'instance_sha256': 'cce76d827b5d2e446fd149f4d228563e5043fa421dd0f3cbd4b86935ef8bf59d',
            'decisions': decisions,
        }


def solve_algorithm(data, remaining):
    search = MetroSearch(data)
    offsets = np.zeros_like(search.plan)
    search.set_prices(offsets)
    runs, dwells = search.timetable(offsets)
    best = search.evaluate(offsets, runs, dwells)
    incumbent = (offsets.copy(), runs, dwells)
    random = np.random.default_rng(360)
    single = [(stop, stop) for stop in range(search.stops)]
    blocks = {length: [(stop, stop + length - 1) for stop in range(search.stops - length + 1)]
              for length in range(1, search.stops + 1)}
    rounds = 0
    stale = 0
    while remaining() > 1.0 and rounds < 68:
        starting_score = best
        head = search.headways(search.plan + offsets)
        if rounds < 10:
            groups = single if rounds % 2 == 0 else single[::-1]
        elif rounds in (10, 12, 14):
            groups = single + blocks[2 + (rounds - 10) // 2]
        elif rounds % 4 == 0:
            groups = [pair for length in range(2, search.stops + 1) for pair in blocks[length]]
            random.shuffle(groups)
        else:
            groups = single.copy()
            random.shuffle(groups)
            if rounds % 4 in (1, 2):
                groups += blocks[2 + (rounds % 3)]
        for first, last in groups:
            if remaining() <= 1.0:
                break
            for parity in (rounds % 2, (rounds + 1) % 2):
                search.move_group(offsets, head, first, last, search.parities[parity])
        runs, dwells = search.timetable(offsets)
        score = search.evaluate(offsets, runs, dwells)
        if score < best:
            best = score
            incumbent = (offsets.copy(), runs, dwells)
        rounds += 1
        if rounds % 3 == 0:
            search.set_prices(offsets, runs, dwells)
        stale = stale + 1 if best >= starting_score - 1e-4 else 0
        if stale > 15:
            break
    offsets, runs, dwells = incumbent
    offsets = offsets.copy()
    for cycle in range(20):
        if remaining() < 1.2:
            break
        search.set_prices(offsets, runs, dwells)
        step = (1.0, 0.5, 0.25, 0.11, 0.05, 0.02, 0.009)[min(cycle // 3, 6)]
        for parity in (cycle % 2, (cycle + 1) % 2):
            search.train_profiles(offsets, search.parities[parity], step * np.arange(-8, 9))
        head = search.headways(search.plan + offsets)
        for first, last in (single if cycle % 2 == 0 else single[::-1]):
            for parity in (cycle % 2, (cycle + 1) % 2):
                search.move_group(offsets, head, first, last, search.parities[parity])
        runs, dwells = search.timetable(offsets)
        score = search.evaluate(offsets, runs, dwells)
        if score < best:
            best = score
            incumbent = (offsets.copy(), runs, dwells)
    return search.evaluate(*incumbent, refine=6, remaining=remaining, make_answer=True)
