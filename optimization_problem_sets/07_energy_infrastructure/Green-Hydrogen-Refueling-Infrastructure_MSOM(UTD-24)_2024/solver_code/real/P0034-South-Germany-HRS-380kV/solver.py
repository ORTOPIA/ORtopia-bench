"""Exhaustive site enumeration with a continuous DC dispatch subproblem."""

import hashlib
import json
import math
import os
import sys
import time
import warnings
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path


@dataclass(frozen=True)
class Route:
    index: int
    path: tuple
    length: int
    stops: tuple
    fuel: tuple


@dataclass(frozen=True)
class Trip:
    index: int
    home: int
    destination: int
    count: int
    direct: int
    routes: tuple
    applicable: tuple


class Instance:
    """Reconstruct the empirical coefficients in km, kg/day, MW and euros/year."""

    def __init__(self, filename):
        raw = Path(filename).read_bytes()
        self.sha = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw)
        self.params = {key: Fraction(val) for key, val in data['P'].items()}
        self.sites = data['ags']
        self.buses = data['buses']
        self.n = len(self.sites)
        self.m = len(self.buses)
        self.workers = np.asarray(data['workers'], dtype=np.int64)
        self.population = self.workers.sum(axis=1)
        self.distance = np.asarray(data['lengths_20k'], dtype=np.int64)
        self.modes = self.param('modes')
        self.aspiration = self.param('aspiration')
        self.target = self.param('target')
        self.penalty = self.param('penalty_km')
        self.assessment_bound = self.param('M_km')
        self.fuel_per_tick = self.param('kg_km') / 20000
        self.reach = 20000 * self.params['tank_kg'] * (1 - self.params['reserve']) / self.params['kg_km']
        self.limit = self.param('dispense_unit') * np.array(data['units'], dtype=float)
        self.hours = self.param('hours')
        self.days = self.param('days')
        self.rho = self.param('power_per_kg')
        self.power_per_daily_kg = self.rho / self.hours
        self.station = self.param('recovery') * self.param('station')
        self.plant = self.param('recovery') * self.param('plant')
        self.hydro_cost = self.days * self.hours * self.param('hydro')
        self.import_cost = self.days * self.hours * self.param('import_price')
        self.ship_cost = self.days * self.param('tube') * np.asarray(data['deliver_dm'], dtype=float) / 10000
        self.hydro_limit = self.param('run_share') * np.array([float(Fraction(val)) for val in data['hydro_mw']])
        self.voltage_squared = self.param('voltage') ** 2
        self.lines = []
        for sending, receiving, circuits in data['circuits']:
            parallel = [(Fraction(count), Fraction(length)) for count, length in circuits]
            conductance = sum(count / length for count, length in parallel) / self.params['xkm']
            length = sum(count * length for count, length in parallel) / sum(count for count, _ in parallel)
            rate = self.param('wire') * self.param('recovery') * float(length)
            self.lines.append((sending, receiving, float(conductance), rate))

        self.trips = []
        self.routes = []
        self.by_home = [[] for _ in self.sites]
        applicable = data.get('applicable_trips')
        for home in range(self.n):
            for destination in range(self.n):
                if home == destination:
                    continue
                direct = int(self.distance[home, destination])
                tours = []
                if 2 * direct <= self.reach:
                    tours.append((2 * direct, (home, destination, home), (home,), (2 * direct,)))
                else:
                    for stop in range(self.n):
                        if stop == home:
                            continue
                        outward = direct + int(self.distance[destination, stop])
                        inward = int(self.distance[stop, home])
                        if outward <= self.reach and inward <= self.reach:
                            tours.append((outward + inward, (home, destination, stop, home),
                                          (home, stop), (inward, outward)))
                routes = []
                for length, path, stops, fuel_ticks in sorted(tours):
                    route = Route(len(self.routes), path, length, stops,
                                  tuple(ticks * self.fuel_per_tick for ticks in fuel_ticks))
                    self.routes.append(route)
                    routes.append(route)
                assert len({route.length for route in routes}) == len(routes), 'Equal route lengths'
                threshold = 2 * direct * (1 + self.params['gamma'])
                assert all(route.length != threshold for route in routes), 'Coverage threshold tie'
                trip_index = len(self.trips)
                members = ((home,) if applicable is None else
                           tuple(site for site, indices in enumerate(applicable) if trip_index in indices))
                assert members
                trip = Trip(trip_index, home, destination, int(self.workers[home, destination]),
                            2 * direct, tuple(routes), members)
                self.trips.append(trip)
                self.by_home[home].append(trip)
        self.any_shared = any(trip.applicable != (trip.home,) for trip in self.trips)
        assert not self.workers.diagonal().any()
        self.reference = self.modes * (self.workers * (2 * self.distance)).sum(axis=1) / 20000

    def param(self, key):
        return float(self.params[key])

    def qualifies(self, trip, route):
        return route.length <= trip.direct * (1 + self.params['gamma'])

    def service(self, covered_count, population, opened):
        mean = covered_count / np.maximum(1, population)
        variance = mean * (1 / self.modes - mean)
        alpha = np.maximum(0, mean - self.aspiration) * opened
        beta = variance + alpha ** 2
        fraction = np.divide(alpha ** 2, beta, out=np.zeros_like(beta), where=beta > 0)
        assert not np.any((beta == 0) & opened), 'Undetermined service fraction'
        return mean, alpha, beta, fraction

    def choice_table(self, trip, masks):
        available = (masks & (1 << trip.home)) != 0
        chosen = np.full(len(masks), -1, dtype=np.int32)
        for position, route in enumerate(trip.routes):
            required = sum(1 << stop for stop in route.stops)
            match = (masks & required) == required
            chosen[available & match] = position
            available &= ~match
        return chosen

    def enumerate(self):
        """Evaluate every opening vector. Both SOC bounds force q*beta = alpha**2."""
        masks = np.arange(1 << self.n, dtype=np.int32)
        fractions = np.empty((len(masks), self.n))
        covered_weight = np.zeros(len(masks), dtype=np.int32)
        demand = np.zeros((len(masks), self.n))
        served_km = np.zeros(len(masks))
        valid = np.ones(len(masks), dtype=bool)
        for home, trips in enumerate(self.by_home):
            covered_weight.fill(0)
            for trip in trips:
                if not trip.count:
                    continue
                bits = 0
                home_only = False
                for route in trip.routes:
                    if not self.qualifies(trip, route):
                        break
                    if len(route.stops) == 1:
                        home_only = True
                    else:
                        bits |= 1 << route.stops[1]
                if home_only:
                    covered_weight += trip.count
                elif bits:
                    covered_weight += trip.count * ((masks & bits) != 0)
            opened = (masks & (1 << home)) != 0
            _, _, _, fractions[:, home] = self.service(covered_weight * opened, self.population[home], opened)

        for trip in self.trips:
            if not trip.count and not self.any_shared:
                continue
            share = fractions[:, trip.applicable[0]]
            if not self.any_shared and not np.any(share):
                continue
            choices = self.choice_table(trip, masks)
            if len(trip.applicable) > 1:
                used = choices >= 0
                for site in trip.applicable[1:]:
                    valid &= ~used | (np.abs(share - fractions[:, site]) <= 1e-12)
            if not trip.count:
                continue
            amount_share = (self.modes * trip.count) * share
            for position, route in enumerate(trip.routes):
                chosen = choices == position
                if not np.any(chosen):
                    continue
                served_km[chosen] += amount_share[chosen] * (route.length / 20000)
                for stop, fuel in zip(route.stops, route.fuel):
                    demand[chosen, stop] += fuel * amount_share[chosen]

        unserved_km = (1 - fractions) @ self.reference
        valid &= (1 - self.target) * served_km >= self.target * unserved_km - 1e-8
        valid &= (demand <= self.limit + 1e-9).all(axis=1)
        return masks[valid], demand[valid]


class Dispatch:
    """Continuous subproblem with explicit DC flows and epigraph line capacities."""

    def __init__(self, instance):
        self.ins = instance
        nodes, sites, lines = instance.m, instance.n, len(instance.lines)
        cursor = 0

        def columns(count):
            nonlocal cursor
            result = np.arange(cursor, cursor + count)
            cursor += count
            return result

        self.pc = columns(nodes)
        self.ph = columns(nodes)
        self.pi = columns(nodes)
        self.theta = columns(nodes)
        self.flow = columns(lines)
        self.line_capacity = columns(lines)
        self.f = columns(nodes * sites).reshape(nodes, sites)
        self.cost = np.zeros(cursor)
        self.cost[self.pc] = instance.plant
        self.cost[self.ph] = instance.hydro_cost
        self.cost[self.pi] = instance.import_cost
        self.cost[self.line_capacity] = [line[3] for line in instance.lines]
        self.cost[self.f] = instance.ship_cost

        constraints = lil_matrix((2 * nodes + lines + sites, cursor))
        for node in range(nodes):
            constraints[node, self.pc[node]] = 1
            constraints[node, self.ph[node]] = -1
            constraints[node, self.pi[node]] = -1
            constraints[nodes + lines + node, self.pc[node]] = 1
            constraints[nodes + lines + node, self.f[node]] = -instance.power_per_daily_kg
        limits = lil_matrix((2 * lines, cursor))
        for edge, (sending, receiving, susceptance, _) in enumerate(instance.lines):
            flow, capacity = self.flow[edge], self.line_capacity[edge]
            constraints[sending, flow] += 1
            constraints[receiving, flow] -= 1
            constraints[nodes + edge, flow] = 1
            constraints[nodes + edge, self.theta[sending]] = -susceptance
            constraints[nodes + edge, self.theta[receiving]] = susceptance
            limits[2 * edge, flow] = 1
            limits[2 * edge + 1, flow] = -1
            limits[2 * edge, capacity] = -1
            limits[2 * edge + 1, capacity] = -1
        for site in range(sites):
            constraints[2 * nodes + lines + site, self.f[:, site]] = 1
        self.eq = constraints.tocsr()
        self.ineq = limits.tocsr()
        self.rhs = np.zeros(self.eq.shape[0])
        self.ineq_rhs = np.zeros(self.ineq.shape[0])
        self.bounds = [(0, None)] * cursor
        for idx in list(self.theta) + list(self.flow):
            self.bounds[idx] = (None, None)
        self.bounds[self.theta[0]] = (0, 0)
        for node, col in enumerate(self.ph):
            self.bounds[col] = (0, float(instance.hydro_limit[node]))

    def lower(self, demand):
        ins = self.ins
        power = demand.sum(axis=1) * ins.power_per_daily_kg
        cheap = np.minimum(power, ins.hydro_limit.sum()) if ins.hydro_cost < ins.import_cost else 0
        return (demand @ (ins.station + ins.ship_cost.min(axis=0)) + ins.plant * power
                + ins.hydro_cost * cheap + ins.import_cost * (power - cheap))

    def backup(self, demand):
        solution = np.zeros(len(self.cost))
        ins = self.ins
        solution[self.f[ins.ship_cost.argmin(axis=0), np.arange(ins.n)]] = demand
        solution[self.pc] = solution[self.f].sum(axis=1) * ins.power_per_daily_kg
        if ins.hydro_cost < ins.import_cost:
            solution[self.ph] = np.minimum(solution[self.pc], ins.hydro_limit)
        solution[self.pi] = solution[self.pc] - solution[self.ph]
        return solution

    def optimize(self, demand, remaining):
        self.rhs[-self.ins.n:] = demand
        settings = {'time_limit': max(0.01, remaining), 'threads': 2,
                    'primal_feasibility_tolerance': 1e-9, 'dual_feasibility_tolerance': 1e-9}
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore', message='Unrecognized options detected.*')
            return linprog(self.cost / 1000, A_eq=self.eq, b_eq=self.rhs,
                           A_ub=self.ineq, b_ub=self.ineq_rhs, bounds=self.bounds,
                           method='highs-ds', options=settings)

    def verify(self, solution, demand):
        self.rhs[-self.ins.n:] = demand
        assert np.max(abs(self.eq @ solution - self.rhs)) < 5e-7
        assert np.max(self.ineq @ solution) < 5e-7
        for value, (lower, upper) in zip(solution, self.bounds):
            assert lower is None or value >= lower - 1e-8
            assert upper is None or value <= upper + 1e-8


def export(filename, ins, grid, mask, dispatch, expected_demand):
    """Recover and check the original decision variables, including auxiliary records."""
    mask = int(mask)
    values = {}

    def put(name, indices, value):
        key = f"{name}[{','.join(map(str, indices))}]"
        values[key] = int(value) if isinstance(value, (int, bool, np.integer, np.bool_)) else float(value)

    opened = np.array([bool(mask & (1 << site)) for site in range(ins.n)])
    selected = []
    coverage = np.diag(opened)
    for trip in ins.trips:
        route = next((route for route in trip.routes if all(opened[site] for site in route.stops)), None)
        selected.append(route)
        covered = route is not None and ins.qualifies(trip, route)
        coverage[trip.home, trip.destination] = covered
        length = ins.penalty if route is None else route.length / 20000
        threshold = trip.direct * (1 + ins.param('gamma')) / 20000
        assert length + ins.penalty * (int(covered) - 1) <= threshold + 1e-9
        assert threshold <= length + ins.penalty * int(covered) + 1e-9

    mean_weight = ins.workers / np.maximum(ins.population[:, None], 1)
    covered_counts = (coverage * ins.workers).sum(axis=1)
    mean, alpha, beta, fraction = ins.service(covered_counts, ins.population, opened)
    demand = np.zeros(ins.n)
    served_mileage = 0.0
    for trip, route in zip(ins.trips, selected):
        assessment = ins.penalty if route is None else route.length / 20000
        put('lambda', (trip.index,), assessment)
        put('w0', (trip.index,), route is None)
        assert assessment <= ins.penalty
        for option in trip.routes:
            chosen = option is route
            share = float(fraction[trip.applicable[0]]) if chosen else 0.0
            for site in trip.applicable:
                assert share <= min(float(chosen), fraction[site]) + 1e-10
                assert share >= float(chosen) + fraction[site] - 1 - 1e-10
            put('w', (trip.index, option.index), chosen)
            put('kappa', (trip.index, option.index), share)
            length = option.length / 20000
            shortfall = max(0.0, assessment - length)
            blocked_at = next((site for site in option.stops if not opened[site]), None)
            assert shortfall <= ins.assessment_bound and (blocked_at is not None or shortfall == 0)
            for stop, fuel in zip(option.stops, option.fuel):
                put('pi', (option.index, stop), shortfall if blocked_at == stop else 0.0)
                put('psi', (option.index, stop), 0.0)
                demand[stop] += ins.modes * trip.count * share * fuel
            served_mileage += ins.modes * trip.count * share * length

    unserved_mileage = (1 - fraction) @ ins.reference
    assert np.max(abs(demand - expected_demand)) < 1e-7
    assert np.all(demand <= ins.limit * opened + 1e-9)
    assert (1 - ins.target) * served_mileage >= ins.target * unserved_mileage - 1e-8
    for site in range(ins.n):
        threshold_on = mean[site] >= ins.aspiration
        active = threshold_on and opened[site]
        weights = mean_weight[site]
        cov = np.diag(weights / ins.modes) - np.outer(weights, weights)
        cov_value = float(coverage[site] @ cov @ coverage[site])
        assert fraction[site] <= opened[site]
        assert ins.aspiration * threshold_on <= mean[site] + 1e-10
        assert mean[site] <= ins.aspiration + threshold_on * weights.sum() + 1e-10
        assert abs(alpha[site] - active * (mean[site] - ins.aspiration)) <= 1e-10
        assert abs(beta[site] - cov_value - alpha[site] ** 2) <= 1e-10
        assert math.hypot(fraction[site] - beta[site], 2 * alpha[site]) <= fraction[site] + beta[site] + 1e-10
        assert math.hypot(1 - fraction[site] - beta[site], 2 * math.sqrt(max(0, cov_value))) <= 1 - fraction[site] + beta[site] + 1e-10
        for name, val in [('x', opened[site]), ('q', fraction[site]), ('D', demand[site]), ('y', demand[site]),
                          ('u', threshold_on), ('v', active), ('alpha', alpha[site]), ('beta', beta[site])]:
            put(name, (site,), val)
        for dest in range(ins.n):
            covered = coverage[site, dest]
            put('phi', (site, dest), covered)
            for second in range(ins.n):
                pair = covered and coverage[site, second]
                put('delta', (site, dest, second), pair)
                put('epsilon', (site, dest, second), active and pair)

    grid.verify(dispatch, demand)
    for node in range(ins.m):
        put('theta', (node,), dispatch[grid.theta[node]] / ins.voltage_squared)
        put('z', (node,), dispatch[grid.pc[node]])
        put('p_c', (node,), dispatch[grid.pc[node]])
        put('p_h', (node,), dispatch[grid.ph[node]])
        put('p_i', (node,), dispatch[grid.pi[node]])
        for site in range(ins.n):
            put('f', (node, site), dispatch[grid.f[node, site]])
    for idx, (sending, receiving, _, _) in enumerate(ins.lines):
        put('p', (sending, receiving), dispatch[grid.flow[idx]])
        put('u', (sending, receiving), dispatch[grid.line_capacity[idx]])

    objective = math.fsum((ins.station * float(demand.sum()), float(grid.cost @ dispatch)))
    solution = {
        'schema_version': 'benchmark.template.v1',
        'problem_id': 'P0034',
        'instance_sha256': ins.sha,
        'objective': objective,
        'decisions': {
            'indexing': {
                'sites': ins.sites,
                'buses': ins.buses,
                'lines': [[send, receive] for send, receive, _, _ in ins.lines],
                'trips': [[trip.home, trip.destination] for trip in ins.trips],
                'trip_routes': [[route.index for route in trip.routes] for trip in ins.trips],
                'applicable_trip_sites': [list(trip.applicable) for trip in ins.trips],
                'route_paths': [list(route.path) for route in ins.routes],
                'route_required_sites': [list(route.stops) for route in ins.routes],
                'route_lengths_km': [route.length / 20000 for route in ins.routes],
                'route_refills_kg': [list(route.fuel) for route in ins.routes],
                'conventions': {
                    'w0[t]': 'fallback', 'w[t,r]': 'explicit route with global index r',
                    'u[i]': 'threshold binary', 'u[m,n]': 'line capacity',
                    'length_and_assessment': 'km', 'power_and_power_capacity': 'MW',
                    'shipment_and_service_capacity': 'kg/day', 'theta': 'radians',
                    'objective': 'annualized euros',
                },
            },
            'values': values,
        },
    }
    path = Path(filename)
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('w') as file:
        json.dump(solution, file, allow_nan=False, separators=(',', ':'))
        file.write('\n')
    os.replace(temporary, path)
    print(f'Incumbent {objective:.9f}; sites {np.flatnonzero(opened).tolist()}; '
          f'{demand.sum():.6f} kg/day; service {served_mileage / (served_mileage + unserved_mileage):.9%}',
          file=sys.stderr, flush=True)
    return objective


def main(seconds, started):
    deadline = started + seconds
    reserve = min(8, max(0.4, 0.04 * seconds))
    filename, output = sys.argv[1:]
    ins = Instance(filename)
    grid = Dispatch(ins)
    masks, demand = ins.enumerate()
    print(f'{len(masks)} feasible site masks of {1 << ins.n}', file=sys.stderr, flush=True)
    if not len(masks):
        raise RuntimeError('No site mask satisfies the service and capacity constraints.')
    bound = grid.lower(demand)
    first = int(np.argmin(bound))
    incumbent = export(output, ins, grid, masks[first], grid.backup(demand[first]), demand[first])
    trials = 0
    while time.monotonic() < deadline - reserve:
        index = int(np.argmin(bound))
        if bound[index] >= incumbent - 1e-6:
            print(f'Global lower bound closes after {trials} dispatch optimizations.', file=sys.stderr)
            break
        result = grid.optimize(demand[index], deadline - reserve - time.monotonic())
        if not result.success:
            print(f'Dispatch search stopped: {result.message}', file=sys.stderr)
            break
        trials += 1
        score = result.fun * 1000 + ins.station * demand[index].sum()
        if score < incumbent - 1e-7:
            incumbent = export(output, ins, grid, masks[index], result.x, demand[index])
        gradient = result.eqlin.marginals[-ins.n:] * 1000 + ins.station
        offset = score - gradient @ demand[index]
        bound = np.maximum(bound, demand @ gradient + offset - 1e-6)
        bound[index] = np.inf


if __name__ == '__main__':
    started_at = time.monotonic()
    remaining_seconds = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '60'))
    for variable in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'BLIS_NUM_THREADS'):
        os.environ[variable] = '2'
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix

    main(remaining_seconds, started_at)
