"""Exact route set partitioning for the assigned locker-delivery trial.

Positive demand at every visited service node rules out depot-free cycles in
this trial. A route is represented by its service sequence and delivers the
listed amounts from an initial load equal to their sum. For any fixed route
membership, its cheapest permutation dominates the other permutations.
"""

import hashlib
import itertools
import json
import os
import sys
import time
import warnings
from pathlib import Path


class Trial:
    dual_scale = 100_000

    def __init__(self, source, target, deadline):
        self.deadline = deadline
        self.target = Path(target)
        raw = Path(source).read_bytes()
        self.digest = hashlib.sha256(raw).hexdigest()
        self.data = json.loads(raw)
        self.demands = list(self.data['units'])
        self.distance = self.data['metres']
        self.rates = self.data['cost_per_metre']
        self.locker_base = self.data['locker_base']
        self.base_count = len(self.data['hub_and_lockers'])
        self.home_count = len(self.demands)
        self.pickup = self.data['pickup']
        self.offers = self.data['offers']
        self.trunk = self.data['trunk_capacity']
        self.carrier = self.data['carrier_capacity']
        self.locker_capacity = self.data['locker_capacity']
        self.best = float('inf')
        self.supply = self.supply_plans()

    def route_cost(self, base, nodes, rate):
        path = (base, *nodes, base)
        return rate * sum(self.distance[left][right] for left, right in zip(path, path[1:]))

    def supply_plans(self):
        lockers = list(range(1, self.base_count))

        def partitions(nodes):
            if not nodes:
                yield ()
            else:
                first, *tail = nodes
                for old in partitions(tail):
                    yield ((first,), *old)
                    for index, group in enumerate(old):
                        yield old[:index] + ((first, *group),) + old[index+1:]

        mandatory = [base for base in lockers if self.locker_base[base-1]]
        optional = [base for base in lockers if not self.locker_base[base-1]]
        plans = []
        for count in range(len(optional) + 1):
            for chosen in itertools.combinations(optional, count):
                omitted = tuple(sorted(set(optional) - set(chosen)))
                for partition in partitions(mandatory + list(chosen)):
                    if any(sum(self.locker_base[base-1] for base in group) > self.trunk for group in partition):
                        continue
                    routes = tuple(min(itertools.permutations(group), key=lambda order: self.route_cost(0, order, self.data['supply_rate'])) for group in partition)
                    cost = sum(self.route_cost(0, route, self.data['supply_rate']) for route in routes)
                    plans.append((cost, routes, omitted))
        return sorted(plans)

    def export(self, routes, offers):
        loads = self.locker_base.copy()
        served = []
        couriers = set()
        professional = []
        local = []
        travel = 0
        compensation = 0
        for base, order in routes:
            delivered = [self.demands[home] for home in order]
            load = sum(delivered)
            assert 0 < load <= self.carrier
            nodes = tuple(self.base_count + home for home in order)
            record = {'base': base, 'home_indices': list(order), 'delivery_units': delivered, 'load_units': load}
            (local if base else professional).append(record)
            if base:
                loads[base-1] += load
            served.extend(order)
            travel += self.route_cost(base, nodes, self.rates[base])
        for offer in offers:
            courier, home, cost = self.offers[offer]
            assert courier not in couriers
            couriers.add(courier)
            base = self.pickup[courier][-1]
            if base:
                loads[base-1] += self.demands[home]
            served.append(home)
            compensation += cost
        assert sorted(served) == list(range(self.home_count))
        assert all(load <= self.locker_capacity for load in loads)
        for supply_cost, supply_routes, omitted in self.supply:
            if not any(loads[base-1] for base in omitted) and all(sum(loads[base-1] for base in route) <= self.trunk for route in supply_routes):
                break
        else:
            raise ValueError('No feasible supply plan')
        total = int(supply_cost + travel + compensation)
        if total >= self.best:
            return
        document = {
            'problem_id': self.data['topic'],
            'schema_version': 'benchmark.template.v1',
            'instance_sha256': self.digest,
            'objective': total,
            'decisions': {
                'indexing': 'All indices start at 0. Bases and locker_indices index hub_and_lockers, with warehouse 0. home_indices index home in visit order. selected_offers indexes offers. Each route starts and ends at its base; its directed arcs are selected. Starting cargo is load_units, reduced by each visit’s delivery_units in order, with zero on return. Unlisted arcs and assignments are zero. locker_loads lists units for bases 1 onward.',
                'supply_routes': [{'base': 0, 'locker_indices': list(route), 'delivery_units': [loads[base-1] for base in route], 'load_units': sum(loads[base-1] for base in route)} for route in supply_routes],
                'professional_routes': professional,
                'local_routes': local,
                'selected_offers': sorted(offers),
                'locker_loads': loads,
            },
        }
        temporary = self.target.with_name(self.target.name + '.tmp')
        temporary.write_text(json.dumps(document, indent=2) + '\n')
        os.replace(temporary, self.target)
        self.best = total
        print(f'incumbent {total}', file=sys.stderr, flush=True)

    def make_columns(self):
        import numpy as np
        from scipy.sparse import csc_matrix

        customers = np.array(self.demands, dtype=np.int32)
        distance = np.array(self.distance, dtype=np.int64)
        groups = []
        for size in range(1, self.carrier + 1):
            candidate = np.array(list(itertools.combinations(range(self.home_count), size)), dtype=np.int32).reshape(-1, size)
            loads = customers[candidate].sum(axis=1)
            keep = loads <= self.carrier
            groups.append((candidate[keep], loads[keep]))
        row_count = self.home_count + len(self.pickup) + self.base_count - 1
        self.locker_row = self.home_count + len(self.pickup)
        self.costs = []
        self.visits = []
        self.bases = []
        self.singletons = []
        indices, values, lengths = [], [], []
        for base in range(self.base_count):
            for orders, loads in groups:
                count, size = orders.shape
                if not count:
                    continue
                nodes = orders + self.base_count
                best = np.full(count, np.iinfo(np.int64).max, dtype=np.int64)
                visits = np.full((count, self.carrier), -1, dtype=np.int32)
                for permutation in itertools.permutations(range(size)):
                    path = nodes[:, permutation]
                    cost = distance[base, path[:, 0]] + distance[path[:, -1], base]
                    for step in range(size - 1):
                        cost += distance[path[:, step], path[:, step + 1]]
                    wins = cost < best
                    best[wins] = cost[wins]
                    visits[wins, :size] = path[wins] - self.base_count
                if size == 1 and base == 0:
                    self.singletons.extend(range(count))
                self.costs.append(best * self.rates[base])
                self.visits.append(visits)
                self.bases.append(np.full(count, base, dtype=np.int16))
                if base:
                    indices.append(np.column_stack((orders, np.full(count, self.locker_row+base-1, dtype=np.int32))).ravel())
                    values.append(np.column_stack((np.ones((count, size), dtype=np.int64), loads)).ravel())
                else:
                    indices.append(orders.ravel())
                    values.append(np.ones(count * size, dtype=np.int64))
                lengths.append(np.full(count, size+bool(base), dtype=np.int32))
        self.offer_start = sum(len(cost) for cost in self.costs)
        for courier, home, cost in self.offers:
            base = self.pickup[courier][-1]
            offer_rows = [home, self.home_count + courier]
            offer_values = [1, 1]
            if base:
                offer_rows.append(self.locker_row+base-1)
                offer_values.append(self.demands[home])
            self.costs.append(np.array([cost]))
            indices.append(np.array(offer_rows, dtype=np.int32))
            values.append(np.array(offer_values))
            lengths.append(np.array([len(offer_rows)], dtype=np.int32))
        self.costs = np.concatenate(self.costs).astype(np.int64)
        self.visits = np.concatenate(self.visits)
        self.bases = np.concatenate(self.bases)
        self.matrix = csc_matrix((np.concatenate(values), np.concatenate(indices), np.concatenate(([0], np.cumsum(np.concatenate(lengths))))), shape=(row_count, len(self.costs)))
        self.home_matrix = self.matrix[:self.home_count]
        self.cover_sizes = np.asarray(self.home_matrix.sum(axis=0)).ravel()
        self.scaled_costs = self.costs * self.dual_scale
        self.resource_matrix = self.matrix[self.home_count:]

    def resources(self, plan):
        import numpy as np
        from scipy.sparse import csc_matrix, vstack

        _, routes, omitted = plan
        limits = [1] * len(self.pickup)
        limits.extend(0 if base in omitted else self.locker_capacity-self.locker_base[base-1] for base in range(1, self.base_count))
        extras = []
        for route in routes:
            remaining = self.trunk - sum(self.locker_base[base-1] for base in route)
            rows = [len(self.pickup) + base - 1 for base in route]
            if remaining < sum(limits[row] for row in rows):
                limits.append(remaining)
                extras.append(csc_matrix(self.resource_matrix[rows].sum(axis=0)))
        return (vstack([self.resource_matrix, *extras], format='csc') if extras else self.resource_matrix), np.array(limits)

    def price(self, plan, resources, limits, stop):
        import numpy as np
        from scipy.optimize import linprog

        ones = np.ones(self.home_count)
        active = np.zeros(len(self.costs), dtype=bool)
        active[self.singletons] = True
        active[self.offer_start:] = True
        score = self.costs[:self.offer_start] / np.count_nonzero(self.visits >= 0, axis=1)
        for position in range(self.carrier):
            order = np.lexsort((score, self.visits[:, position]))
            labels = self.visits[order, position]
            splits = np.flatnonzero(np.r_[True, labels[1:] != labels[:-1], True])
            for start, end in zip(splits, splits[1:]):
                if labels[start] >= 0:
                    active[order[start:min(start+16, end)]] = True
        while stop - time.monotonic() > 0.1:
            cols = np.flatnonzero(active)
            result = linprog(self.costs[cols], A_eq=self.home_matrix[:, cols], b_eq=ones, A_ub=resources[:, cols], b_ub=limits, bounds=(0, None), method='highs-ds', options={'time_limit': max(0.05, stop-time.monotonic()), 'threads': 2})
            if not result.success:
                return None
            home_dual = result.eqlin.marginals
            resource_dual = np.minimum(result.ineqlin.marginals, 0)
            rc = self.costs - self.home_matrix.T @ home_dual - resources.T @ resource_dual
            neg = np.flatnonzero((rc < -0.000001) & ~active)
            if rc.min() >= -0.000001 or not len(neg):
                return self.certified_prices(plan, resources, limits, home_dual, resource_dual, cols)
            if len(neg) > 1200:
                neg = neg[np.argpartition(rc[neg], 1199)[:1200]]
            active[neg] = True
        return None

    def certified_prices(self, plan, resources, limits, home_dual, resource_dual, cols):
        """Return a feasible scaled integer dual and exact reduced costs."""
        import numpy as np

        home = np.rint(self.dual_scale * home_dual).astype(np.int64)
        resource = np.minimum(0, np.rint(self.dual_scale * resource_dual).astype(np.int64))
        reduced = self.scaled_costs - self.home_matrix.T @ home - resources.T @ resource
        correction = max(0, -int(reduced.min()))
        reduced += correction * self.cover_sizes
        bound = int(home.sum() - self.home_count * correction + limits @ resource)
        return bound + self.dual_scale * plan[0], reduced, cols

    def accept(self, selected):
        routes, offers = [], []
        for index in selected:
            if index >= self.offer_start:
                offers.append(int(index-self.offer_start))
            else:
                routes.append((int(self.bases[index]), tuple(map(int, self.visits[index, self.visits[index] >= 0]))))
        self.export(routes, offers)

    def optimize(self):
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import vstack

        self.make_columns()
        work = []
        all_priced = True
        for plan in self.supply:
            remaining = self.deadline - time.monotonic()
            if remaining < 0.4:
                all_priced = False
                break
            resources, limits = self.resources(plan)
            relaxation = self.price(plan, resources, limits, time.monotonic() + min(20, max(0.2, remaining / 4)))
            if relaxation is None:
                all_priced = False
                continue
            bound, reduced_costs, priced = relaxation
            print(f'supply {plan[1]}: lower bound {bound / self.dual_scale:.3f}', file=sys.stderr, flush=True)
            work.append((bound, plan, resources, limits, reduced_costs, priced))
        work.sort(key=lambda record: record[0])

        def solve(record, gap_limit, timer):
            bound, plan, resources, limits, reduced_costs, priced = record
            gap = (self.best - 1) * self.dual_scale - bound
            if gap < 0:
                return True
            band = gap_limit * self.dual_scale
            exhaustive = band >= gap
            columns = np.flatnonzero(reduced_costs <= min(gap, band))
            if not exhaustive:
                columns = np.union1d(columns, priced[reduced_costs[priced] <= min(gap, 2 * band)])
            if not len(columns) or np.any(self.home_matrix[:, columns].getnnz(axis=1) == 0):
                return exhaustive
            matrix = vstack((self.home_matrix[:, columns], resources[:, columns]), format='csc')
            lower = np.r_[np.ones(self.home_count), np.zeros(len(limits))]
            upper = np.r_[np.ones(self.home_count), limits]
            result = milp(self.costs[columns], integrality=np.ones(len(columns), dtype=np.uint8),
                          bounds=Bounds(0, 1), constraints=LinearConstraint(matrix, lower, upper),
                          options={'time_limit': timer, 'mip_rel_gap': 0.0, 'threads': 2})
            if result.x is not None:
                self.accept(columns[result.x > 0.5])
            dual_bound = getattr(result, 'mip_dual_bound', None)
            if dual_bound is not None and np.isfinite(dual_bound):
                print(f'supply {plan[1]}: {len(columns)} columns, status {result.status}, '
                      f'bound {dual_bound + plan[0]:.3f}', file=sys.stderr, flush=True)
            else:
                print(f'supply {plan[1]}: {len(columns)} columns, status {result.status}',
                      file=sys.stderr, flush=True)
            return exhaustive and result.status in (0, 2)

        for gap_limit, stage_time in [(4500, 5), (float('inf'), 90), (float('inf'), float('inf'))]:
            pending = []
            for position, record in enumerate(work):
                remaining = self.deadline - time.monotonic()
                if remaining <= 0.5:
                    return
                timer = min(stage_time, remaining / max(1, len(work)-position))
                if not solve(record, gap_limit, timer):
                    pending.append(record)
            work = pending
            if not work:
                if all_priced:
                    print(f'global optimum certified: {self.best}', file=sys.stderr, flush=True)
                break


def main():
    budget = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '60'))
    deadline = time.monotonic() + max(0, budget - min(6, max(1, budget * 0.03)))
    for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'NUMEXPR_NUM_THREADS'):
        os.environ[key] = '2'
    warnings.filterwarnings('ignore', message='Unrecognized options detected')
    trial = Trial(sys.argv[1], sys.argv[2], deadline)
    trial.export([(0, (home,)) for home in range(trial.home_count)], [])
    if deadline - time.monotonic() > 0.5:
        trial.optimize()


if __name__ == '__main__':
    main()
