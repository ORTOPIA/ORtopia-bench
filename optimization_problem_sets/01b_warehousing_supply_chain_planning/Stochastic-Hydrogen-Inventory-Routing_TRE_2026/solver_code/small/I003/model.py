from itertools import product
import math

import numpy as np


class _Instance:
    def __init__(self, data):
        columns = data['column_data']
        self.n = int(data['n'])
        self.q = int(data['fleet'])
        self.capacity = int(data['truck_capacity'])
        self.source_cap = int(data['supplier_capacity'])
        self.source_initial = int(data['initial_supplier'])
        self.source_law = tuple(zip(map(int, data['supply']),
                                    (float(weight) / 4 for weight in data['supply_quarters'])))
        self.cap = np.asarray(columns['inventory_capacity'], dtype=np.int32)
        self.lo = np.asarray(columns['low_demand'], dtype=np.int32)
        self.hi = np.asarray(columns['high_demand'], dtype=np.int32)
        self.p = np.asarray(columns['p_low_eighths'], dtype=float) / 8
        self.initial = tuple(map(int, columns['initial_stock']))
        self.trip = (float(data['fixed_cost']) + float(data['twice_cost_per_distance'])
                     * np.asarray(columns['distance_numerator'], dtype=float) / self.n)
        self.price = float(data['external_price'])
        self.penalty = float(data['loss_penalty'])
        self.hc = float(data['holding_customer'])
        self.hs = float(data['holding_supplier'])
        self.mean_supply = sum(quantity * prob for quantity, prob in self.source_law)
        self.mean_demand = float(np.sum(self.p * self.lo + (1-self.p) * self.hi))


class _Supply:
    """Autonomous supplier chain under a reserve rule; equivalent stocks share a mode."""

    def __init__(self, inst, reserve, high_budget):
        self.reserve_limit = reserve
        self.high_budget = high_budget

        def mode_of(stock):
            return min(stock, high_budget), min(reserve, max(0, stock - high_budget))

        stocks = {inst.source_initial}
        while True:
            next_stocks = {min(inst.source_cap, mode_of(stock)[1] + quantity)
                           for stock in stocks for quantity, _ in inst.source_law}
            if next_stocks <= stocks:
                break
            stocks.update(next_stocks)
        self.stocks = sorted(stocks)
        modes = sorted({mode_of(stock) for stock in stocks})
        self.budgets = tuple(mode[0] for mode in modes)
        self.reserves = tuple(mode[1] for mode in modes)
        self.mapping = {stock: modes.index(mode_of(stock)) for stock in self.stocks}
        self.trans = np.zeros((len(modes), len(modes)))
        self.end_stock = np.zeros(len(modes))
        for mode, residual in enumerate(self.reserves):
            for quantity, prob in inst.source_law:
                end = min(inst.source_cap, residual + quantity)
                self.trans[mode, self.mapping[end]] += prob
                self.end_stock[mode] += prob * end
        matrix = np.eye(len(modes)) - self.trans.T
        matrix[-1, :] = 1.0
        rhs = np.zeros(len(modes))
        rhs[-1] = 1.0
        self.stationary = np.linalg.solve(matrix, rhs)
        self.constant = (inst.penalty * inst.mean_demand - inst.price * inst.mean_supply
                         + inst.hs * float(self.stationary @ self.end_stock))


class _Local:
    """Exact integer-action Bellman kernel for one group, conditional on the source mode."""

    def __init__(self, inst, members, trucks):
        self.members = members
        self.trucks = trucks
        self.stock_shape = tuple(int(inst.cap[i] - inst.lo[i] + 1) for i in members)
        self.post_shape = tuple(int(inst.cap[i] + 1) for i in members)
        self.states = np.indices(self.stock_shape, dtype=np.int32).reshape(len(members), -1)
        self.strides = tuple(math.prod(self.post_shape[i+1:]) for i in range(len(members)))
        self.low = [np.maximum(0, np.arange(dim)-inst.lo[site])
                    for site, dim in zip(members, self.post_shape)]
        self.high = [np.maximum(0, np.arange(dim)-inst.hi[site])
                     for site, dim in zip(members, self.post_shape)]
        self.p = [inst.p[site] for site in members]
        truck_capacity = inst.capacity
        limit = truck_capacity * trucks
        actions = []
        for action in product(*(range(1+min(limit, int(inst.cap[i]))) for i in members)):
            num_trucks = tuple((amount+truck_capacity-1)//truck_capacity for amount in action)
            if sum(num_trucks) <= trucks:
                gain = ((inst.penalty-inst.price)*sum(action)
                        - sum(inst.trip[i]*count for i, count in zip(members, num_trucks)))
                actions.append((sum(action), action, gain))
        actions.sort(key=lambda row: (row[0], row[1]))
        self.actions = np.array([row[1] for row in actions], dtype=np.int32)
        self.order = np.array([row[0] for row in actions], dtype=np.int32)
        self.post_indices = np.zeros((len(actions), self.states.shape[1]), dtype=np.int32)
        valid = np.ones(self.post_indices.shape, dtype=bool)
        self.reward = np.full(self.post_indices.shape, 0.0)
        self.reward += np.array([row[2] for row in actions])[:, None]
        for ix, stride in enumerate(self.strides):
            level = self.states[ix, None, :] + self.actions[:, ix, None]
            valid &= level < self.post_shape[ix]
            np.minimum(level, self.post_shape[ix]-1, out=level)
            self.post_indices += stride * level
            self.reward -= inst.hc * (self.p[ix]*self.low[ix][level]
                                        + (1-self.p[ix])*self.high[ix][level])
        self.reward[~valid] = -np.inf

    def _post_values(self, bias, trans, row=None):
        if row is None:
            pred = np.einsum('ab,bc->ac', trans, bias)
        else:
            pred = np.einsum('b,bc->c', trans[row], bias)[None, :]
        pred = pred.reshape((-1,) + self.stock_shape)
        for ix, (lo, hi, prob) in enumerate(zip(self.low, self.high, self.p), start=1):
            pred = prob*np.take(pred, lo, axis=ix) + (1-prob)*np.take(pred, hi, axis=ix)
        return pred.reshape(pred.shape[0], -1)

    def compute_policy(self, supply, budgets, *, tolerance=2e-7, max_iter=150):
        cuts = np.searchsorted(self.order, budgets, side='right')
        count = len(cuts)
        shape = (count, self.states.shape[1])
        bias = np.zeros(shape)
        image = np.empty(shape)
        if np.all(supply.trans == supply.trans[0]):
            for _ in range(max_iter):
                pred = self._post_values(bias, supply.trans, 0)[0]
                scores = self.reward + pred[self.post_indices]
                for mode, cut in enumerate(cuts):
                    image[mode] = np.max(scores[:cut], axis=0)
                delta = image - bias
                if np.ptp(delta) <= tolerance:
                    break
                np.subtract(image, image.flat[0], out=bias)
            tables = np.vstack([np.argmax(scores[:cut], axis=0) for cut in cuts])
        else:
            for _ in range(max_iter):
                preds = self._post_values(bias, supply.trans)
                for mode, cut in enumerate(cuts):
                    scores = self.reward[:cut] + preds[mode, self.post_indices[:cut]]
                    image[mode] = np.max(scores, axis=0)
                delta = image - bias
                if np.ptp(delta) <= tolerance:
                    break
                np.subtract(image, image.flat[0], out=bias)
            tables = np.vstack([np.argmax(self.reward[:cut] + preds[mode, self.post_indices[:cut]], axis=0)
                                for mode, cut in enumerate(cuts)])
        gain = float((np.min(delta) + np.max(delta)) / 2)
        return gain, tables, bias

    def policy_evaluation(self, supply, tables, bias, source_initial, local_initial):
        """Evaluate a fixed policy. A Bellman residual bounds its Cesaro gain."""
        state_rows = np.arange(self.states.shape[1])
        chosen_post = self.post_indices[tables, state_rows]
        chosen_reward = self.reward[tables, state_rows]
        assert np.isfinite(chosen_reward).all()
        for _ in range(350):
            pred = self._post_values(bias, supply.trans)
            image = chosen_reward + np.take_along_axis(pred, chosen_post, axis=1)
            delta = image - bias
            lower, upper = float(delta.min()), float(delta.max())
            if upper - lower <= 2e-10:
                return (lower + upper) / 2, (upper - lower) / 2
            bias = image - image.flat[0]
        return self._evaluate_reachable(supply, tables, chosen_reward, source_initial, local_initial)

    def _evaluate_reachable(self, supply, tables, reward, source_initial, local_initial):
        """Fallback: finite-chain forward Cesaro evaluation via recurrent classes."""
        from collections import deque

        state_count = self.states.shape[1]
        shape = self.stock_shape
        root = int(np.ravel_multi_index(local_initial, shape)) + state_count*source_initial
        demand_select = list(product((0, 1), repeat=len(shape)))
        outcomes = [(d, math.prod((1-prob if bit else prob) for bit, prob in zip(d, self.p)))
                    for d in demand_select]
        queue = deque([root])
        seen = {root}
        edges = {}
        rev = {root: []}
        while queue:
            src = queue.popleft()
            mode, state = divmod(src, state_count)
            post = self.states[:, state] + self.actions[tables[mode, state]]
            dests = {}
            for demand, prob in outcomes:
                nxt = tuple(int((self.high[ix] if bit else self.low[ix])[post[ix]])
                            for ix, bit in enumerate(demand))
                row = int(np.ravel_multi_index(nxt, shape))
                for next_mode, sp in enumerate(supply.trans[mode]):
                    if sp > 0:
                        dest = next_mode*state_count + row
                        dests[dest] = dests.get(dest, 0.0) + sp*prob
            edges[src] = dests
            for dst in dests:
                if dst not in seen:
                    seen.add(dst)
                    queue.append(dst)
                    rev[dst] = []
                rev[dst].append(src)
        visited = set()
        finish = []
        for seed in edges:
            if seed in visited:
                continue
            visited.add(seed)
            stack = [(seed, iter(edges[seed]))]
            while stack:
                src, children = stack[-1]
                dst = next(children, None)
                if dst is None:
                    finish.append(src)
                    stack.pop()
                elif dst not in visited:
                    visited.add(dst)
                    stack.append((dst, iter(edges[dst])))
        comp_index = {}
        components = []
        for seed in reversed(finish):
            if seed in comp_index:
                continue
            label = len(components)
            stack = [seed]
            comp_index[seed] = label
            comp = []
            while stack:
                src = stack.pop()
                comp.append(src)
                for dst in rev[src]:
                    if dst not in comp_index:
                        comp_index[dst] = label
                        stack.append(dst)
            components.append(comp)
        value = {}
        probabilities = {root: 1.0}
        for label, comp in enumerate(components):
            lookup = {src: ix for ix, src in enumerate(comp)}
            exits = [(src, dst, prob) for src in comp for dst, prob in edges[src].items()
                     if comp_index[dst] != label]
            matrix = np.eye(len(comp))
            for src in comp:
                for dst, prob in edges[src].items():
                    if dst in lookup:
                        matrix[lookup[dst], lookup[src]] -= prob
            if exits:
                incoming = np.array([probabilities.pop(src, 0.0) for src in comp])
                occupation = np.linalg.solve(matrix, incoming)
                for src, dst, prob in exits:
                    probabilities[dst] = probabilities.get(dst, 0.0) + occupation[lookup[src]]*prob
            else:
                total_mass = sum(probabilities.pop(src, 0.0) for src in comp)
                matrix[-1, :] = 1.0
                rhs = np.zeros(len(comp))
                rhs[-1] = 1.0
                stationary = np.linalg.solve(matrix, rhs)
                comp_reward = np.array([reward[divmod(src, state_count)] for src in comp])
                value[label] = total_mass*float(stationary @ comp_reward)
        return sum(value.values()), 0.0


class _Search:
    """Partition search with exact resource splits for each tested budget column."""

    def __init__(self, inst, supply, remaining):
        self.inst = inst
        self.supply = supply
        self.remaining = remaining
        self.cache = {}
        self.generator = np.random.default_rng(50179)

    def score(self, members, trucks, budgets):
        key = (members, trucks, budgets)
        if key not in self.cache:
            gain, _, _ = _Local(self.inst, members, trucks).compute_policy(self.supply, budgets)
            self.cache[key] = gain
        return self.cache[key]

    def total(self, plan):
        return sum(self.score(*group) for group in plan)

    def seed(self, groups):
        total_capacity = sum(trucks for _, trucks in groups)*self.inst.capacity
        splits = []
        for total_budget in self.supply.budgets:
            total_budget = min(total_budget, total_capacity)
            quotas = [trucks*self.inst.capacity*total_budget for _, trucks in groups]
            share = [quota//total_capacity for quota in quotas]
            deficit = total_budget - sum(share)
            indices = sorted(range(len(groups)), key=lambda ix: -(quotas[ix] % total_capacity))
            for ix in indices[:deficit]:
                share[ix] += 1
            splits.append(share)
        return [(members, trucks, tuple(split[k] for split in splits))
                for k, (members, trucks) in enumerate(groups)]

    def allocate(self, plan, passes=1):
        total_capacity = sum(trucks for _, trucks, _ in plan)*self.inst.capacity
        for _ in range(passes):
            changed = False
            for mode, available in enumerate(self.supply.budgets):
                if available >= total_capacity:
                    continue
                old_slots = tuple(budgets[mode] for _, _, budgets in plan)
                max_total = min(available, total_capacity)
                objective = np.full(max_total+1, -np.inf)
                objective[0] = 0
                track = []
                for members, trucks, budgets in plan:
                    if self.remaining() < 1.5:
                        return plan
                    upper = min(trucks*self.inst.capacity, max_total)
                    options = [self.score(members, trucks, budgets[:mode]+(units,)+budgets[mode+1:])
                               for units in range(upper+1)]
                    successor = np.full(max_total+1, -np.inf)
                    select = np.zeros(max_total+1, dtype=np.int32)
                    for units, gain in enumerate(options):
                        candidate = objective[:max_total+1-units]+gain
                        improve = candidate > successor[units:]
                        successor[units:][improve] = candidate[improve]
                        select[units:][improve] = units
                    objective = successor
                    track.append(select)
                old_value = self.total(plan)
                if float(objective[-1]) <= old_value + 1e-5:
                    continue
                slots = []
                remaining_units = max_total
                for select in reversed(track):
                    units = int(select[remaining_units])
                    slots.append(units)
                    remaining_units -= units
                slots.reverse()
                changed |= tuple(slots) != old_slots
                plan = [(members, trucks, budgets[:mode]+(units,)+budgets[mode+1:])
                        for (members, trucks, budgets), units in zip(plan, slots)]
            if not changed:
                break
        return plan

    def refine(self, plan, rounds, *, trial_limit=None):
        plan = list(plan)
        indices = [(left, right) for left in range(len(plan)) for right in range(left+1, len(plan))]
        for _ in range(rounds):
            improved = False
            self.generator.shuffle(indices)
            iterable = indices if trial_limit is None else indices[:trial_limit]
            for left, right in iterable:
                if self.remaining() < 2:
                    return plan
                members_a, trucks_a, cap_a = plan[left]
                members_b, trucks_b, cap_b = plan[right]
                if trucks_a > 1 or trucks_b > 1:
                    continue
                gain = self.score(*plan[left]) + self.score(*plan[right])
                best_score = gain + 2e-5
                candidates = []
                for site_a in members_a:
                    tail_a = tuple(site for site in members_a if site != site_a)
                    for site_b in members_b:
                        tail_b = tuple(site for site in members_b if site != site_b)
                        candidates.append((tuple(sorted(tail_a+(site_b,))), tuple(sorted(tail_b+(site_a,)))))
                    if tail_a and len(members_b) < 4:
                        candidates.append((tail_a, tuple(sorted(members_b+(site_a,)))))
                if len(members_a) < 4 and len(members_b) > 1:
                    for site in members_b:
                        candidates.append((tuple(sorted(members_a+(site,))),
                                           tuple(other for other in members_b if other != site)))
                chosen = None
                for replacement_a, replacement_b in sorted(set(candidates)):
                    group_a = (replacement_a, trucks_a, cap_a)
                    group_b = (replacement_b, trucks_b, cap_b)
                    value = self.score(*group_a) + self.score(*group_b)
                    if value > best_score:
                        chosen = group_a, group_b
                        best_score = value
                if chosen is not None:
                    improved = True
                    plan[left], plan[right] = chosen
            if not improved:
                break
            plan = self.allocate(plan)
        return plan

    def merge(self, plan, trial_limit):
        """Relax local one-truck partitions by pooling two trucks across up to four sites."""
        candidates = []
        unserved = set(range(self.inst.n)) - {site for members, _, _ in plan for site in members}
        for left, (members_a, trucks_a, cap_a) in enumerate(plan):
            if trucks_a != 1:
                continue
            for right in range(left+1, len(plan)):
                members_b, trucks_b, cap_b = plan[right]
                if trucks_b != 1:
                    continue
                union = tuple(sorted(members_a+members_b))
                if len(union) <= 4:
                    subsets = [union]
                else:
                    best_sites = sorted(union, key=lambda site: self.inst.trip[site]
                                        - 2*(1-self.inst.p[site])*(self.inst.hi[site]-self.inst.lo[site]))
                    subsets = [tuple(sorted(best_sites[:4]))]
                gain = self.score(*plan[left]) + self.score(*plan[right])
                budgets = tuple(a+b for a,b in zip(cap_a, cap_b))
                priority = 0 if len(union) <= 4 else (2 if len(union) == 5 else 4)
                candidates.append((priority + self.generator.random(), left, right, subsets, gain, budgets))
        for _, left, right, subsets, gain, budgets in sorted(candidates)[:trial_limit]:
            if self.remaining() < 3:
                break
            if plan[left] is None or plan[right] is None or plan[left][1] != 1 or plan[right][1] != 1:
                continue
            before = set(plan[left][0]+plan[right][0])
            for replacement in subsets:
                group = (replacement, 2, budgets)
                if self.score(*group) > gain + 2e-5:
                    unserved |= before - set(replacement)
                    plan[left], plan[right] = group, None
                    break
        plan = [row for row in plan if row is not None]
        return plan


def _seed_groups(inst, order, scattered):
    if scattered:
        bins = [[] for _ in range(inst.q)]
        for ix, site in enumerate(order):
            row, pos = divmod(ix, inst.q)
            bins[pos if row % 2 == 0 else inst.q-1-pos].append(site)
    else:
        bins = np.array_split(order, min(inst.q, inst.n))
    return [(tuple(sorted(int(site) for site in members)), 1) for members in bins if len(members)]


def policy_action(policy, supplier_stock, customer_stock):
    """Replay one pre-revelation action from the serialized policy and observed inventories."""
    shipments = [0]*len(customer_stock)
    trucks = [0]*len(customer_stock)
    reserve = 0
    mode = next((index for stock, index in policy['supplier_stock_mode'] if supplier_stock == stock), None)
    if mode is not None:
        reserve = policy['modes'][mode]['supplier_reserve']
        for group in policy['groups']:
            index = 0
            members = group['site_indices']
            for site, count in zip(members, group['stock_shape']):
                stock = customer_stock[site]
                if not 0 <= stock < count or int(stock) != stock:
                    break
                index = index*count + int(stock)
            else:
                row = group['action_by_mode_and_stock'][mode][index]
                action = group['actions'][row]
                for site, amount in zip(members, action):
                    shipments[site] = amount
                    trucks[site] = (amount+policy['truck_capacity']-1)//policy['truck_capacity']
    return {'a0': supplier_stock-reserve-sum(shipments), 'a': shipments, 'b': trucks}


def _compile_answer(data, inst, supply, plan):
    groups = []
    gains = []
    errors = []
    for members, trucks, budgets in plan:
        local = _Local(inst, members, trucks)
        _, tables, bias = local.compute_policy(supply, budgets, tolerance=1e-10, max_iter=300)
        gain, error = local.policy_evaluation(supply, tables, bias, supply.mapping[inst.source_initial],
                                             tuple(inst.initial[site] for site in members))
        gains.append(gain)
        errors.append(error)
        used = np.unique(tables)
        tables = np.searchsorted(used, tables)
        groups.append({
            'site_indices': list(members), 'truck_limit': trucks,
            'delivery_budgets': list(budgets), 'stock_shape': list(local.stock_shape),
            'actions': local.actions[used].tolist(), 'action_by_mode_and_stock': tables.tolist(),
        })
    policy = {
        'type': 'stationary_group_state_tables_v1',
        'site_index_base': 0, 'truck_capacity': inst.capacity,
        'supplier_stock_mode': [[stock, supply.mapping[stock]] for stock in supply.stocks],
        'modes': [{'dispatch_budget': budget, 'supplier_reserve': reserve}
                  for budget, reserve in zip(supply.budgets, supply.reserves)],
        'groups': groups,
        'lookup': ('Observe supplier and customer opening stocks before the daily draw. Select the mode '
                   'from supplier_stock_mode. For each group flatten its ordered vector of integer stock '
                   'values in row-major order with stock_shape, then read the action ID at '
                   'action_by_mode_and_stock[mode][index] and use its shipment vector in actions. '
                   'Use the ceiling of shipment / truck_capacity trucks per positive shipment. '
                   'Unlisted sites receive nothing. A group with any off-grid stock ships zero that day. '
                   'Sell opening supplier stock minus all shipments minus the mode reserve. '
                   'At unmapped supplier stock, ship nothing and sell all opening supplier stock. '
                   'After observing supply and demand apply the stated inventory and overflow rules.'),
    }
    objective = supply.constant - math.fsum(gains)
    return {
        'instance_id': data['id'],
        'objective_value': objective,
        'reference_evaluation': {
            'method': 'Finite Markov chain Cesaro expected daily cost, decomposed by group',
            'objective_value': objective,
            'baseline': supply.constant,
            'group_cost_reductions': gains,
            'bellman_residual_error_sum': math.fsum(errors),
        },
        'variables': {
            'policy': policy,
            'first_day': policy_action(policy, inst.source_initial, inst.initial),
        },
    }


def solve_algorithm(data, remaining):
    inst = _Instance(data)
    high_budget = inst.q*inst.capacity
    supply = _Supply(inst, 0, high_budget)
    if inst.q == 0 or inst.capacity == 0 or remaining() < 0.9:
        return _compile_answer(data, inst, supply, [])
    search = _Search(inst, supply, remaining)
    sites = np.arange(inst.n)
    demand = inst.p*inst.lo + (1-inst.p)*inst.hi
    ranking = np.argsort(inst.trip - (inst.penalty-inst.price)*0.4*demand, kind='stable')
    seeds = [_seed_groups(inst, ranking, True), _seed_groups(inst, ranking, False),
             _seed_groups(inst, sites, True), _seed_groups(inst, search.generator.permutation(sites), True)]
    best = search.seed(seeds[0])
    best_cost = supply.constant - search.total(best)
    for groups in seeds:
        if remaining() < 2:
            break
        candidate = search.allocate(search.seed(groups))
        cost = supply.constant - search.total(candidate)
        if cost < best_cost:
            best, best_cost = candidate, cost
    plan = search.refine(best, 4)
    if remaining() >= 6:
        plan = search.allocate(search.merge(list(plan), 130))
    cost = supply.constant - search.total(plan)
    if cost < best_cost:
        best, best_cost = plan, cost
    best_supply = supply
    for reserve, high_cap in [(3, high_budget), (6, high_budget), (8, high_budget-3)]:
        if remaining() < 12:
            break
        alternative = _Supply(inst, reserve, high_cap)
        optimizer = _Search(inst, alternative, remaining)
        old_split_by_volume = {amount: idx for idx, amount in enumerate(supply.budgets)}
        seeded = []
        for members, trucks, budgets in plan:
            caps = tuple(budgets[old_split_by_volume[max(amount for amount in supply.budgets if amount <= budget)]]
                         if any(amount <= budget for amount in supply.budgets) else 0
                         for budget in alternative.budgets)
            seeded.append((members, trucks, caps))
        optimized = optimizer.allocate(seeded, passes=2)
        if remaining() >= 12:
            optimized = optimizer.refine(optimized, 1, trial_limit=100)
        cost = alternative.constant - optimizer.total(optimized)
        if cost < best_cost:
            best_supply, best, best_cost = alternative, optimized, cost
    return _compile_answer(data, inst, best_supply, best)
