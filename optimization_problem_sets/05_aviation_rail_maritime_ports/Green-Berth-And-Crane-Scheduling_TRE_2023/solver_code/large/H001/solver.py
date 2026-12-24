import base64
import io
import json
import os
import sys
import time

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np


def crane_pattern(available, upper, lower, work, start, stop, max_count, mode):
    """Find a shortest profile with positive work in its first hour."""
    reached = 1
    history = [1]
    options = []
    bit = 1 << work
    clipped = bit | (bit - 1)
    range_mask = (2 << upper) - (1 << lower)
    for hour in range(start, stop):
        capacity, used = available[hour]
        mask = range_mask & ~used & ((2 << capacity) - 1)
        opts = []
        next_reached = reached if hour != start else 0
        while mask:
            index = mask.bit_length() - 1
            mask ^= 1 << index
            opts.append(index)
            next_reached |= reached << index
        if not next_reached:
            return None
        reached = next_reached & clipped
        history.append(reached)
        options.append(opts)
        if reached & bit:
            break
    else:
        return None
    pattern = []
    remaining = work
    end = start + len(options)
    for hour in range(end - 1, start - 1, -1):
        capacity, used = available[hour]
        earlier = history[hour-start]
        best_cost = 10**9
        best = -1
        opts = options[hour-start]
        if start < hour < end-1:
            opts = opts + [0]
        for count in opts:
            if count > remaining or not ((earlier >> (remaining-count)) & 1):
                continue
            residual = capacity - count
            taken = used | (1 << count)
            if mode:
                lost = residual
                if not residual or (residual <= max_count and not ((taken >> residual) & 1)):
                    lost = 0
                elif residual >= 7:
                    lost = 0
                cost = 32 * lost + count
                if hour == start and mode == 2:
                    cost = 32 * lost - count
            else:
                cost = count
            if cost < best_cost:
                best, best_cost = count, cost
        if best < 0:
            raise AssertionError('profile reconstruction')
        if best:
            pattern.append((hour, best))
        remaining -= best
    return pattern, end


class Problem:
    def __init__(self, path):
        with open(path) as file:
            self.spec = json.load(file)
        with np.load(os.path.join(os.path.dirname(path), self.spec['data_file']), allow_pickle=False) as archive:
            self.data = {name: archive[name] for name in archive.files}
        self.size = int(self.spec['ships'])
        self.horizon = int(self.spec['hours'])
        self.capacity = int(self.spec['cranes'])
        self.berths = int(self.spec['berths'])
        data = self.data
        self.weight = data['weight'] * (1 + 2 * data['shore'] + data['scrubber'])
        self.due = data['due']
        self.work = data['work']
        self.min_time = data['distance'] / data['vmax']
        self.max_time = data['distance'] / data['vmin']
        self.arrival_base = data['ETA'] - (data['distance'] / data['v0']).sum(axis=1)
        self.release = np.maximum(0, np.ceil(self.arrival_base + self.min_time.sum(axis=1))).astype(int)
        self.minimum = data['qmin'].tolist()
        self.maximum = data['qmax'].tolist()
        self.max_count = max(self.maximum)
        self.work_list = self.work.tolist()
        self.release_list = self.release.tolist()
        berth_order = np.argsort(data['berth_length'])
        self.compatible = [tuple(int(berth) for berth in berth_order if data['berth_length'][berth] >= length)
                           for length in data['length']]
        self.first = min(self.release_list)

    def objective(self, end):
        return int(self.weight @ np.maximum(0, end-self.due))

    def schedule(self, order, span=4, mode=1, key=None):
        crane = np.zeros((self.size, self.horizon), dtype=np.int16)
        start = np.zeros(self.size, dtype=int)
        end = np.zeros(self.size, dtype=int)
        berth = np.full(self.size, -1, dtype=int)
        free = [0] * self.berths
        available = [(self.capacity, 0)] * self.horizon
        remaining = list(map(int, order))
        horizon = self.horizon
        for hour in range(self.first, horizon):
            if key is not None:
                remaining.sort(key=lambda ship: key[hour, ship])
            pos = 0
            while pos < len(remaining) and available[hour][0] > 0:
                ship = remaining[pos]
                if self.release_list[ship] > hour or self.minimum[ship] > available[hour][0]:
                    pos += 1
                    continue
                berth_id = next((index for index in self.compatible[ship] if free[index] <= hour), -1)
                if berth_id < 0:
                    pos += 1
                    continue
                result = crane_pattern(available, self.maximum[ship], self.minimum[ship],
                                       self.work_list[ship], hour, min(hour+span, horizon), self.max_count, mode)
                if result is None:
                    pos += 1
                    continue
                pattern, finish = result
                for hidx, count in pattern:
                    cap, used = available[hidx]
                    available[hidx] = (cap-count, used | (1 << count))
                    crane[ship, hidx] = count
                free[berth_id] = finish
                start[ship], end[ship], berth[ship] = hour, finish, berth_id
                remaining.pop(pos)
            if not remaining:
                return (crane, berth, start, end)
        return None

    def response(self, berth, start, end):
        data = self.data
        cube = data['fuel_price'] * data['main'] * (data['distance'] / data['design'])**3
        linear = data['fuel_price'] * data['aux'] - data['port'][:, None]
        available = start - self.arrival_base

        def leg_hours(shadow):
            denominator = np.maximum(linear + shadow[:, None], 1e-100)
            return np.clip(np.cbrt(2*cube/denominator), self.min_time, self.max_time)

        free = leg_hours(np.zeros(self.size))
        active = free.sum(axis=1) > available
        low = np.zeros(self.size)
        high = np.where(active, np.maximum(1., (2*cube/self.min_time**3 - linear).max(axis=1)+1.), 0.)
        for step in range(55):
            mid = (low+high)*0.5
            excessive = leg_hours(mid).sum(axis=1) > available
            low = np.where(active & excessive, mid, low)
            high = np.where(active & excessive, high, mid)
        voyage = leg_hours(high)
        shore_hours = np.zeros((self.size, self.horizon), dtype=bool)
        threshold = int(self.spec['threshold'])
        rebate = float(self.spec['rebate'])
        for ship in np.flatnonzero(data['shore'] & data['shore_berth'][berth]):
            hours = np.arange(int(np.ceil(start[ship])), int(np.ceil(end[ship])))
            hours = hours[np.argsort(data['tariff'][hours], kind='stable')]
            hours = hours[:int(np.floor(end[ship]-start[ship]))]
            delta = data['tariff'][hours] * data['power'][ship] - data['port'][ship]
            options = np.r_[0., np.cumsum(delta)]
            options[threshold:] -= (1-rebate) * data['fee'][ship]
            shore_hours[ship, hours[:np.argmin(options)]] = True
        return voyage, high, shore_hours

    def export(self, output, schedule):
        crane, berth, start, end = schedule
        if len(crane) != self.size or np.any(crane.sum(axis=1) != self.work):
            raise AssertionError('workload')
        if np.any(crane.sum(axis=0) > self.capacity) or np.any(crane < 0):
            raise AssertionError('crane capacity')
        for count in range(1, self.max_count+1):
            if np.any((crane == count).sum(axis=0) > 1):
                raise AssertionError('crane uniqueness')
        ship, hour = np.nonzero(crane)
        if (np.any(crane[ship, hour] < self.data['qmin'][ship]) or
                np.any(crane[ship, hour] > self.data['qmax'][ship]) or
                np.any(hour < start[ship]) or np.any(hour >= end[ship]) or
                np.any((crane > 0).sum(axis=1) > end-start) or
                np.any(end > self.horizon)):
            raise AssertionError('handling windows')
        for berth_id in range(self.berths):
            assigned = np.flatnonzero(berth == berth_id)
            assigned = assigned[np.argsort(start[assigned])]
            if np.any(end[assigned[:-1]] > start[assigned[1:]]):
                raise AssertionError('berth overlap')
        if np.any(berth < 0) or np.any(self.data['length'] > self.data['berth_length'][berth]):
            raise AssertionError('berth compatibility')
        voyage, multiplier, shore = self.response(berth, start, end)
        arrival = self.arrival_base + voyage.sum(axis=1)
        if np.any(arrival < -1e-9) or np.any(arrival > start+1e-9):
            raise AssertionError('arrival')
        archive = io.BytesIO()
        np.savez_compressed(archive, cranes=crane, berth=berth.astype(np.int64), start=start.astype(float),
                            end=end.astype(float), voyage_hours=voyage, multiplier=multiplier, shore_hours=shore)
        score = self.objective(end)
        with open(output+'.tmp', 'w') as file:
            json.dump({'npz_base64': base64.b64encode(archive.getvalue()).decode('ascii'), 'objective': score}, file)
        os.replace(output+'.tmp', output)
        return score


def transport_seeds(problem, deadline):
    """Relax vessel completions to independent units of crane-hour flow."""
    from scipy import sparse
    from scipy.optimize import linprog
    import warnings

    maxhour = min(problem.horizon, max(problem.release_list) +
                  int(np.ceil(problem.work.sum()/problem.capacity)) + 4)
    vessel, hour = np.nonzero(np.arange(maxhour)[None, :] >= problem.release[:, None])
    arcs = np.arange(len(vessel))
    equal = sparse.csc_matrix((np.ones(len(arcs)), (vessel, arcs)), shape=(problem.size, len(arcs)))
    cap = sparse.csc_matrix((np.ones(len(arcs)), (hour, arcs)), shape=(maxhour, len(arcs)))
    relative = hour+1-problem.due[vessel]
    density = problem.weight[vessel] / problem.work[vessel]
    sizes = np.arange(1, 6)[None, :] * problem.data['qmax'][:, None]
    offset = np.maximum(0, problem.work[:, None]-sizes).sum(axis=1)/problem.work
    for variant, limit in enumerate([20, 25, 25, 25, 25]):
        remaining = deadline-time.monotonic()
        if remaining < 2:
            break
        if variant == 0:
            costs = density * np.maximum(0, relative)
        elif variant == 1:
            costs = density * (np.maximum(0, relative+offset[vessel]) + .002*(hour+1))
        elif variant == 2:
            costs = density * (np.maximum(0, relative+2*offset[vessel]) + .015*(hour+1))
        elif variant == 3:
            costs = density * (np.maximum(0, relative+offset[vessel]) - .013*np.minimum(0, relative))
        else:
            costs = density * (np.maximum(0, relative+offset[vessel]) + .05*(hour+1))
        bounds = (0, None) if variant == 0 else np.c_[np.zeros(len(vessel)), problem.data['qmax'][vessel]]
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            result = linprog(costs, A_ub=cap, b_ub=np.full(maxhour, problem.capacity),
                             A_eq=equal, b_eq=problem.work, bounds=bounds, method='highs-ipm',
                             options={'threads': 2, 'time_limit': min(limit, remaining-0.2)})
        if not result.success:
            continue
        avg = np.bincount(vessel, hour*result.x, minlength=problem.size)/problem.work
        last_pos = np.ones(problem.size)
        np.maximum.at(last_pos, vessel[result.x > 1e-5], hour[result.x > 1e-5])
        yield variant, (avg, (avg+last_pos)/2, last_pos)


def assign_berths(problem, start, end):
    chosen = np.empty(problem.size, dtype=int)
    free = [0]*problem.berths
    ordering = np.lexsort((-problem.data['length'], -end, start))
    for ship in ordering.tolist():
        berth_id = next((index for index in problem.compatible[ship] if free[index] <= start[ship]), -1)
        if berth_id < 0:
            return None
        chosen[ship] = berth_id
        free[berth_id] = end[ship]
    return chosen


def swap_profiles(problem, schedule):
    from scipy.optimize import linear_sum_assignment

    crane, berth, start, end = schedule
    min_q = np.where(crane > 0, crane, 1000).min(axis=1)
    max_q = crane.max(axis=1)
    result = []
    for preserve_berths in [False, True]:
        pairing = np.empty(problem.size, dtype=int)
        for workload in np.unique(problem.work):
            group = np.flatnonzero(problem.work == workload)
            row = group[:, None]
            col = group[None, :]
            okay = ((problem.release[row] <= start[col]) & (problem.data['qmin'][row] <= min_q[col]) &
                    (problem.data['qmax'][row] >= max_q[col]))
            if preserve_berths:
                okay &= problem.data['length'][row] <= problem.data['berth_length'][berth[col]]
            costs = problem.weight[row] * np.maximum(0, end[col] - problem.due[row])
            indices, targets = linear_sum_assignment(np.where(okay, costs, 10**8))
            pairing[group[indices]] = group[targets]
        if preserve_berths:
            reassign = berth[pairing]
        else:
            reassign = assign_berths(problem, start[pairing], end[pairing])
            if reassign is None:
                continue
        result.append((crane[pairing], reassign, start[pairing], end[pairing]))
        break
    return result[0]


class WindowOptimizer:
    """Solve restricted set partitioning models of complete handling profiles."""
    def __init__(self, problem, rng):
        import gurobipy as gp
        self.gp = gp
        self.problem = problem
        self.rng = rng
        self.env = gp.Env(empty=True)
        self.env.setParam('OutputFlag', 0)
        self.env.setParam('Threads', 2)
        self.env.start()
        self.templates = {}

    def generate_templates(self, lower, upper, work, hours):
        from itertools import product
        key = (lower, upper, work, hours)
        if key not in self.templates:
            choices = []
            for prefix in product(range(lower, upper+1), repeat=hours-1):
                last = work-sum(prefix)
                if lower <= last <= upper:
                    choices.append((*prefix, last))
            self.templates[key] = choices
        return self.templates[key]

    def improve(self, schedule, trial, timelimit):
        from itertools import combinations
        from scipy import sparse

        problem, rng, gp = self.problem, self.rng, self.gp
        crane, berth, start, end = schedule
        all_start, all_end = int(start.min()), int(end.max())
        idx = int(rng.integers(all_start, all_end))
        width = int(rng.choice([5, 6, 7, 8, 9, 10, 12]))
        blocks = [(idx, min(all_end+int(rng.random() < .12), idx+width))]
        distant = (trial % 4 == 2)
        if distant:
            width = int(rng.integers(3, 7))
            idx2 = int(np.clip(idx + rng.choice([-1, 1])*rng.integers(14, 105), all_start, all_end-1))
            blocks.append((idx2, min(all_end, idx2+width)))
        core = np.zeros(problem.size, dtype=bool)
        for begin, finish in blocks:
            core |= (start >= begin) & (end <= finish)
        vessels = np.flatnonzero(core).tolist()
        if len(vessels) < 2:
            return None
        if len(vessels) > 20:
            vessels = sorted(rng.choice(vessels, size=20, replace=False).tolist())
        selected = np.zeros(problem.size, dtype=bool)
        selected[vessels] = True
        window_hours = sorted({hour for begin, finish in blocks for hour in range(begin, finish)})
        if not window_hours:
            return None
        fixed = crane[~selected][:, window_hours]
        capacity = dict(zip(window_hours, (problem.capacity-fixed.sum(axis=0)).tolist()))
        used = {hour: set(map(int, fixed[fixed[:, index] != 0, index]))
                for index, hour in enumerate(window_hours)}
        count_rows = problem.max_count+1
        row_by_hour = {hour: len(vessels) + index*count_rows for index, hour in enumerate(window_hours)}
        ub = np.ones(len(vessels)+len(window_hours)*count_rows)
        for hour in window_hours:
            ub[row_by_hour[hour]] = capacity[hour]
        objective = []
        choices = []
        rowdata, coldata, valdata = [], [], []
        warmstart = []
        budget = min(220, (1900-len(vessels))//len(vessels))
        ratio = float(rng.choice([.65, 1, 1, 1, 1.4]))

        for index, ship in enumerate(vessels):
            costs = problem.weight[ship]
            due = problem.due[ship]
            old = tuple((int(hour), int(crane[ship, hour])) for hour in np.flatnonzero(crane[ship]))
            vlo, vhi, work = problem.minimum[ship], problem.maximum[ship], problem.work_list[ship]
            allowed = {hour: set(range(vlo, min(vhi, capacity[hour])+1)) - used[hour] for hour in window_hours}
            batches = []
            for begin, finish in blocks:
                begin = max(begin, problem.release_list[ship])
                for last in range(begin, finish):
                    if not allowed[last]:
                        continue
                    for nhours in (1, 2, 3):
                        if not nhours*vlo <= work <= nhours*vhi:
                            continue
                        shapes = self.generate_templates(vlo, vhi, work, nhours)
                        reach = nhours-1+int(trial % 5 == 0)
                        for prefix in combinations(range(max(begin, last-reach), last), nhours-1):
                            hours = (*prefix, last)
                            possibles = [allowed[hour] for hour in hours]
                            if any(not opts for opts in possibles):
                                continue
                            capsum = sum(map(max, possibles))
                            if capsum < work or sum(map(min, possibles)) > work:
                                continue
                            pattern_list = [tuple(zip(hours, counts)) for counts in shapes
                                            if all(count in opts for count, opts in zip(counts, possibles))]
                            if pattern_list:
                                batches.append(pattern_list)
            patterns = {old: True}
            if batches:
                batch_cap = max(3, int(budget/len(batches)*ratio))
                for options in batches:
                    if len(options) > batch_cap:
                        inds = rng.choice(len(options), size=batch_cap, replace=False)
                        options = [options[opt] for opt in inds]
                    for opt in options:
                        patterns.setdefault(opt, False)
            new = [pattern for pattern in patterns if pattern != old]
            if len(new) > budget-1:
                keep = rng.choice(len(new), size=budget-1, replace=False)
                new = [new[opt] for opt in keep]
            for pattern in [old, *new]:
                col = len(choices)
                choices.append((ship, pattern))
                warmstart.append(float(pattern == old))
                finish = pattern[-1][0]+1
                objective.append(float(costs*max(0, finish-due)) +
                                 costs*1e-5*(finish-start[ship]) + rng.random()*1e-4)
                rowdata.append(index)
                coldata.append(col)
                valdata.append(1)
                for hour, quantity in pattern:
                    base = row_by_hour[hour]
                    rowdata.extend((base, base+quantity))
                    coldata.extend((col, col))
                    valdata.extend((quantity, 1))
        if len(choices) == len(vessels):
            return None
        matrix = sparse.csr_matrix((valdata, (rowdata, coldata)), shape=(len(ub), len(choices)))
        sense = np.array(['=']*len(vessels) + ['<']*(len(ub)-len(vessels)))
        with gp.Model(env=self.env) as model:
            model.Params.TimeLimit = timelimit
            model.Params.Threads = 2
            model.Params.MIPGap = 0.0
            model.Params.MIPGapAbs = .004
            model.Params.Seed = int(rng.integers(1<<20))
            model.Params.MIPFocus = 1
            var = model.addMVar(len(choices), vtype=gp.GRB.BINARY, obj=np.array(objective))
            model.addMConstr(matrix, var, sense, ub)
            var.Start = np.array(warmstart)
            model.optimize()
            if not model.SolCount:
                return None
            answer = np.flatnonzero(var.X > .5)
        if all(warmstart[index] for index in answer):
            return None
        finish = end.copy()
        begin = start.copy()
        result = crane.copy()
        result[selected] = 0
        for index in answer:
            ship, pattern = choices[index]
            begin[ship] = pattern[0][0]
            finish[ship] = pattern[-1][0]+1
            for hour, quantity in pattern:
                result[ship, hour] = quantity
        reassign = assign_berths(problem, begin, finish)
        if reassign is None:
            return None
        return result, reassign, begin, finish


def main():
    seconds = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3600'))
    started = time.monotonic()
    deadline = started + max(0.5, seconds - max(4, min(25, int(seconds*0.02))))
    problem = Problem(sys.argv[1])
    output = sys.argv[2]
    best = None
    cost = float('inf')

    def consider(schedule, source):
        nonlocal best, cost
        if schedule is None:
            return False
        candidate = problem.objective(schedule[3])
        if candidate < cost:
            best, cost = schedule, candidate
            problem.export(output, best)
            print('incumbent', cost, 'finish', best[3].max(), source, 'time',
                  round(time.monotonic()-started, 2), flush=True)
            return True
        return False

    density = problem.weight / problem.work
    order = np.argsort(-density, kind='stable')
    consider(problem.schedule(order), 'density')
    clock = np.arange(problem.horizon)
    slack = np.maximum(0, problem.due[None,:] - clock[:,None] - problem.work[None,:]/problem.capacity)
    for scale in [15., 30., 8., 50., 70., 120., 4., 25., 35., 40., 20., 60.]:
        for span, mode in [(4, 1), (3, 0), (5, 1), (4, 2), (6, 0), (5, 2), (3, 2), (4, 0)]:
            if time.monotonic() > deadline and best is not None:
                break
            key = slack/scale - np.log(density)[None,:]
            consider(problem.schedule(order, span, mode, key), (scale, span, mode))
    if best is None:
        raise RuntimeError('No feasible schedule constructed')

    rng = np.random.default_rng(550187)
    incumbent_order = np.lexsort((best[3], best[2]))
    sequence = (incumbent_order, 4, 1, problem.objective(best[3]))
    allowance = max(0, deadline - time.monotonic())
    seed_deadline = min(deadline, time.monotonic() + min(100, max(13, allowance*.32)))
    for variant, targets in transport_seeds(problem, seed_deadline):
        for target in targets:
            for span, mode in [(3, 0), (4, 1), (5, 2), (6, 0)]:
                order = np.argsort(target, kind='stable')
                schedule = problem.schedule(order, span, mode)
                if schedule is None:
                    continue
                score = problem.objective(schedule[3])
                if score < sequence[3]:
                    sequence = (order, span, mode, score)
                consider(schedule, ('transport', variant, span, mode))
                if score < cost + 900:
                    consider(swap_profiles(problem, schedule), ('transport-swap', variant, span, mode))
    consider(swap_profiles(problem, best), 'profile reassignment')

    search_deadline = min(deadline, time.monotonic() + min(135, allowance*.20))
    elite = sequence
    trial = 0
    while time.monotonic() < search_deadline:
        trial += 1
        current, span, mode, old = sequence
        if trial % 113 == 0:
            sequence = elite
            current, span, mode, old = sequence
        order = current.copy()
        if trial % 11 == 0:
            noise = rng.normal(0, rng.choice([.35, .9, 1.8, 3.]), problem.size)
            if trial % 3:
                left = int(rng.integers(problem.size-6))
                right = min(problem.size, left+int(rng.integers(6, 60)))
                order[left:right] = order[left:right][np.argsort(noise[left:right]+np.arange(right-left))]
            else:
                order = order[np.argsort(noise+np.arange(problem.size))]
        else:
            first = int(rng.integers(problem.size))
            second = int(np.clip(first + rng.choice([-1, 1])*rng.integers(1, rng.choice([4, 7, 17, 35])),
                                 0, problem.size-1))
            if first == second:
                continue
            if trial % 3:
                low, high = min(first, second), max(first, second)+1
                order[low:high] = np.roll(order[low:high], 1 if first > second else -1)
            else:
                order[[first, second]] = order[[second, first]]
        if trial % 23 == 0:
            span, mode = int(rng.integers(3, 7)), int(rng.integers(3))
        schedule = problem.schedule(order, span, mode)
        if schedule is None:
            continue
        score = problem.objective(schedule[3])
        temp = 2. + 13. * (1-(trial % 113)/112.)
        if score <= old or rng.random() < np.exp(np.clip((old-score)/temp, -90., 0.)):
            sequence = (order, span, mode, score)
            if score < elite[3]:
                elite = sequence
        if score <= cost + 170:
            consider(schedule, ('sequence', trial))
            consider(swap_profiles(problem, schedule), ('sequence-swap', trial))

    if deadline - time.monotonic() < .5:
        return
    try:
        optimizer = WindowOptimizer(problem, rng)
    except (ImportError, RuntimeError) as err:
        print('Window optimization unavailable:', err, flush=True)
        return
    working = best
    trial = 0
    latest = 0
    while time.monotonic() < deadline-.25:
        trial += 1
        if trial-latest > 400 and trial % 100 == 1:
            working = best
        candidate = optimizer.improve(working, trial, min(deadline-time.monotonic()-.2,
                                  [.17, .24, .33, .50, .72][trial % 5]))
        if candidate is None:
            continue
        if problem.objective(candidate[3]) > problem.objective(working[3]):
            continue
        working = candidate
        if consider(working, ('window', trial)):
            latest = trial
        if trial % 17 == 0 or latest == trial:
            swapped = swap_profiles(problem, working)
            if problem.objective(swapped[3]) < problem.objective(working[3]):
                working = swapped
                if consider(working, ('window-swap', trial)):
                    latest = trial
    optimizer.env.dispose()


if __name__ == '__main__':
    main()
