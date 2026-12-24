"""Exact route enumeration and fixed-route scheduling for the P0055 empirical fleet."""
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from dataclasses import dataclass


TOL = 1e-8


@dataclass
class Schedule:
    cost: float
    route: tuple
    times: tuple
    start: float
    finish: float
    start_zone: int | None
    finish_zone: int | None


class Trial:
    def __init__(self, raw, deadline):
        self.deadline = deadline
        self.data = data = json.loads(raw)
        self.digest = hashlib.sha256(raw).hexdigest()
        sets = data['sets']
        self.vehicles = sets['K']
        self.ids = sets['V']
        self.pickups = sets['P']
        self.pairs = {int(key): val for key, val in data['mapping']['pairing'].items()}
        self.pick_index = {node: idx for idx, node in enumerate(self.pickups)}
        self.drop_pick = {drop: pick for pick, drop in self.pairs.items()}
        self.station, = sets['Cprime']
        self.zones = sets['T']
        self.nodes = nodes = {int(key): val for key, val in data['nodes'].items()}
        conf = data['vehicle_data']
        assert len(self.vehicles) == 2
        self.origins = {k: conf['tau'][str(k)] for k in self.vehicles}
        self.ends = {k: conf['tau_prime'][str(k)] for k in self.vehicles}
        self.origin = self.origins[self.vehicles[0]]
        self.end = self.ends[self.vehicles[0]]
        self.reserve = conf['Pi']
        self.rate = conf['gamma']
        self.energy_per_km = conf['energy_consumption_kWh_per_km']
        self.capacity = conf['Q']
        self.max_load = conf['L']
        for k in self.vehicles:
            assert conf['Q_0'][str(k)] == self.reserve
            for ref, actual in [(self.origin, self.origins[k]), (self.end, self.ends[k])]:
                assert all(nodes[ref][key] == nodes[actual][key]
                           for key in ('x', 'y', 'a_i', 'b_i', 'l_i', 'xi_i'))
        self.a = {i: nodes[i]['a_i'] for i in self.ids}
        self.b = {i: nodes[i]['b_i'] for i in self.ids}
        self.duration = {i: nodes[i]['xi_i'] for i in self.ids}
        self.change = {i: nodes[i]['l_i'] for i in self.ids}
        self.dist = {i: {j: math.hypot(nodes[i]['x'] - nodes[j]['x'],
                                      nodes[i]['y'] - nodes[j]['y']) for j in self.ids}
                     for i in self.ids}
        self.travel = {i: {j: self.dist[i][j] / conf['speed_km_per_min'] for j in self.ids}
                       for i in self.ids}
        self.step = {i: {j: self.duration[i] + self.travel[i][j] for j in self.ids}
                     for i in self.ids}
        self.rides = data['ride_time_parameters']
        self.span_max = {i: self.rides['rho_i'][str(i)] + self.duration[i]
                         - self.duration[self.pairs[i]] for i in self.pickups}
        self.span_min = {i: self.duration[i] + self.rides['varrho_factor']
                         * self.travel[i][self.pairs[i]] for i in self.pickups}
        self.distance_price = data['objective_parameters']['phi']
        self.ride_price = data['objective_parameters']['varphi']
        self.tariff = data['charging_cost_TOU']
        self.alpha = {m: self.tariff['sigma'][str(m)] for m in self.zones}
        self.beta = {m: self.tariff['epsilon'][str(m)] for m in self.zones}
        self.zone_lo = {m: self.tariff['varpi'][str(m)] for m in self.zones}
        self.zone_hi = {m: self.tariff['varpi'][str(m+1)] for m in self.zones}
        self.bill_max = {m: self.tariff['Gamma_upper'][str(m)] for m in self.zones}
        assert min(self.alpha.values()) > 0
        for left, right in zip(self.zones, self.zones[1:]):
            assert abs(self.bill(left, self.zone_hi[left]) - self.bill(right, self.zone_lo[right])) < TOL

    def bill(self, zone, clock):
        return self.alpha[zone] * clock + self.beta[zone]

    def enumerate_paths(self):
        """Enumerate passenger-only paths, omitting the charging detour for pruning."""
        full = (1 << len(self.pickups)) - 1
        buckets = [[] for _ in range(full+1)]
        path = []
        offsets = [0.0] * len(self.pickups)
        drops = [self.pairs[pick] for pick in self.pickups]

        def can_finish(active, node, earliest, offset):
            while active:
                bit = active & -active
                active ^= bit
                idx = bit.bit_length()-1
                pick, drop = self.pickups[idx], drops[idx]
                extra = self.step[node][drop] if node != drop else 0.0
                if (offset - offsets[idx] + extra > self.span_max[pick] + TOL or
                        earliest + extra - self.b[pick] > self.span_max[pick] + TOL):
                    return False
            return True

        def extend(last, earliest, offset, visited, active, load):
            if not active:
                buckets[visited].append(tuple(path))
            free = full ^ visited
            while free:
                bit = free & -free
                free ^= bit
                idx = bit.bit_length()-1
                dest = self.pickups[idx]
                dest_load = load + self.change[dest]
                if dest_load > self.max_load:
                    continue
                dest_time = max(earliest + self.step[last][dest], self.a[dest])
                dest_offset = offset + self.step[last][dest]
                if (dest_time > self.b[dest] + TOL or
                        not can_finish(active, dest, dest_time, dest_offset)):
                    continue
                offsets[idx] = dest_offset
                path.append(dest)
                extend(dest, dest_time, dest_offset, visited | bit, active | bit, dest_load)
                path.pop()
            remaining = active
            while remaining:
                bit = remaining & -remaining
                remaining ^= bit
                idx = bit.bit_length()-1
                if last == self.pickups[idx]:
                    continue
                dest = drops[idx]
                dest_time = max(earliest + self.step[last][dest], self.a[dest])
                dest_offset = offset + self.step[last][dest]
                if (dest_time > self.b[dest] + TOL or
                        not can_finish(active, dest, dest_time, dest_offset)):
                    continue
                path.append(dest)
                extend(dest, dest_time, dest_offset, visited, active ^ bit, load + self.change[dest])
                path.pop()

        extend(self.origin, self.a[self.origin], 0., 0, 0, 0)
        return buckets

    def candidates(self, paths):
        for passenger_path in paths:
            load = 0
            for cut in range(len(passenger_path)+1):
                if cut:
                    load += self.change[passenger_path[cut-1]]
                if load != 0:
                    continue
                route = (self.origin, *passenger_path[:cut], self.station,
                         *passenger_path[cut:], self.end)
                lengths = [self.dist[i][j] for i,j in zip(route, route[1:])]
                first_dist = math.fsum(lengths[:cut+1])
                last_dist = math.fsum(lengths[cut+1:])
                if (first_dist*self.energy_per_km > self.reserve+TOL or
                        self.reserve + last_dist*self.energy_per_km > self.capacity+TOL):
                    continue
                miles = first_dist + last_dist
                charge_duration = miles*self.energy_per_km/self.rate
                clock = self.a[route[0]]
                offset = 0.
                timestamps = {}
                offsets = {}
                penalty_bound = 0.
                for source, dest in zip(route, route[1:]):
                    step = self.step[source][dest]
                    if source == self.station:
                        step += charge_duration
                    clock = max(self.a[dest], clock + step)
                    offset += step
                    if clock > self.b[dest]+TOL:
                        break
                    timestamps[dest] = clock
                    offsets[dest] = offset
                    if dest in self.drop_pick:
                        pick = self.drop_pick[dest]
                        span = max(offset - offsets[pick], clock - self.b[pick],
                                   self.span_min[pick])
                        if span > self.span_max[pick]+TOL:
                            break
                        penalty_bound += span - self.span_min[pick]
                else:
                    start_early = timestamps[self.station] + self.duration[self.station]
                    lb = (self.distance_price*miles + penalty_bound*self.ride_price
                          + charge_duration*min(self.alpha.values()))
                    yield lb, route, miles, charge_duration, start_early
            route = (self.origin, *passenger_path, self.end)
            miles = math.fsum(self.dist[i][j] for i,j in zip(route,route[1:]))
            if miles == 0.0:
                yield 0., route, 0., 0., 0.

    def schedule(self, candidate):
        from scipy.optimize import linprog
        import numpy as np

        lower_bound, route, miles, charge_duration, earliest = candidate
        if not miles and len(route) == 2:
            return Schedule(0., route, (self.a[self.origin],
                            max(self.a[self.end], self.a[self.origin]+self.step[self.origin][self.end])),
                            0., 0., None, None)
        n = len(route)
        pos = {node: idx for idx, node in enumerate(route)}
        pickups = [node for node in route if node in self.pairs]
        has_station = self.station in pos
        nvars = n + len(pickups) + has_station
        startvar = nvars-1
        limits = [(max(0., self.a[node]), self.b[node]) for node in route]
        limits += [(0., None)]*len(pickups)
        matrix, rhs = [], []

        def add(bound, *terms):
            row = [0.] * nvars
            for col, val in terms:
                row[col] += val
            matrix.append(row)
            rhs.append(bound)

        for idx, (i, j) in enumerate(zip(route,route[1:])):
            add(-self.step[i][j], (idx,1.), (idx+1,-1.))
            if i == self.station:
                add(-self.travel[i][j]-charge_duration, (startvar,1.), (idx+1,-1.))
                add(-self.duration[i], (idx,1.), (startvar,-1.))
        for idx, pick in enumerate(pickups):
            loc, drop = pos[pick], pos[self.pairs[pick]]
            add(-self.span_min[pick], (loc,1.), (drop,-1.))
            add(self.span_max[pick], (drop,1.), (loc,-1.))
            add(self.span_min[pick], (drop,1.), (loc,-1.), (n+idx,-1.))
        objective = np.zeros(nvars)
        objective[n:n+len(pickups)] = self.ride_price
        best = None
        combinations = [(m,f) for m in self.zones for f in self.zones] if has_station else [(None,None)]
        for m, f in combinations:
            if has_station:
                lo = max(0., earliest, self.zone_lo[m], self.zone_lo[f]-charge_duration,
                         -self.beta[m]/self.alpha[m], -self.beta[f]/self.alpha[f]-charge_duration)
                hi = min(self.zone_hi[m], self.zone_hi[f]-charge_duration,
                         (self.bill_max[m]-self.beta[m])/self.alpha[m],
                         (self.bill_max[f]-self.beta[f])/self.alpha[f]-charge_duration)
                if hi < lo-TOL:
                    continue
                local_limits = limits + [(lo, max(hi,lo))]
                objective[startvar] = self.alpha[f]-self.alpha[m]
            else:
                local_limits = limits
            res = linprog(objective, A_ub=matrix or None, b_ub=rhs or None,
                          bounds=local_limits, method='highs',
                          options={'threads': 1, 'time_limit': max(.01,self.deadline-time.monotonic()),
                                   'primal_feasibility_tolerance': 1e-9,
                                   'dual_feasibility_tolerance': 1e-9})
            if not res.success:
                continue
            start = float(res.x[startvar]) if has_station else 0.
            finish = start+charge_duration if has_station else 0.
            bill = self.bill(f,finish)-self.bill(m,start) if has_station else 0.
            cost = self.distance_price*miles + bill + self.ride_price*math.fsum(
                max(0.,res.x[pos[self.pairs[p]]]-res.x[pos[p]]-self.span_min[p]) for p in pickups)
            if best is None or cost < best.cost:
                best = Schedule(cost, route, tuple(map(float,res.x[:n])), start, finish, m, f)
        return best

    def export(self, schedules, output):
        values = {name: {} for name in ('x', 'arrival_time', 'service_time', 'load', 'battery_arrival',
                                        'charging_start', 'charging_finish', 'S', 'F', 'M', 'N', 'ride_time')}
        routes = {}
        excess = {p: 0. for p in self.pickups}
        for k, sol in zip(self.vehicles,schedules):
            subst = {self.origin: self.origins[k], self.end: self.ends[k]}
            route = tuple(subst.get(node,node) for node in sol.route)
            routes[k] = list(route)
            service = {i: max(0.,self.a[i]) for i in self.ids}
            for p in self.pickups:
                service[self.pairs[p]] = max(self.a[self.pairs[p]], service[p] + self.span_min[p])
            service.update(zip(route,sol.times))
            arrival = dict(service)
            load = dict.fromkeys(self.ids,0)
            battery = dict.fromkeys(self.ids,0.)
            battery[self.origins[k]] = battery[self.ends[k]] = self.reserve
            arcs = set(zip(route,route[1:]))
            for i,j in zip(route,route[1:]):
                depart = sol.finish if i == self.station else service[i]+self.duration[i]
                arrival[j] = depart+self.travel[i][j]
                load[j] = load[i]+self.change[i]
                energy_added = self.rate*(sol.finish-sol.start) if i == self.station else 0.
                battery[j] = battery[i] + energy_added - self.dist[i][j]*self.energy_per_km
            battery[self.ends[k]] = max(self.reserve,battery[self.ends[k]])
            start = sol.start if sol.start_zone is not None else service[self.station]+self.duration[self.station]
            finish = sol.finish if sol.finish_zone is not None else start
            values['x'][k] = {i: {j: int((i,j) in arcs) for j in self.ids} for i in self.ids}
            for name, table in [('arrival_time',arrival),('service_time',service),('load',load),
                                ('battery_arrival',battery),('charging_start',{self.station:start}),
                                ('charging_finish',{self.station:finish})]:
                values[name][k] = table
            for rec, contribution, z, clock in [('S','M',sol.start_zone,start),('F','N',sol.finish_zone,finish)]:
                values[rec][k] = {self.station: {m: int(m == z) for m in self.zones}}
                values[contribution][k] = {self.station: {m: max(0.,self.bill(m,clock)) if m == z else 0.
                                                          for m in self.zones}}
            values['ride_time'][k] = {}
            for p in self.pickups:
                span = service[self.pairs[p]] - service[p]
                values['ride_time'][k][p] = span + self.duration[self.pairs[p]] - self.duration[p]
                excess[p] = max(excess[p], span - self.span_min[p])
        values['excess_ride'] = excess
        dist = math.fsum(self.dist[i][j]*values['x'][k][i][j]
                         for k in self.vehicles for i in self.ids for j in self.ids)
        charge = math.fsum(values['N'][k][self.station][m]-values['M'][k][self.station][m]
                           for k in self.vehicles for m in self.zones)
        objective = self.distance_price*dist + self.ride_price*math.fsum(excess.values()) + charge
        self.check(values, objective)
        payload = {
            'problem_id': 'P0055', 'schema_version': 'benchmark.template.v1',
            'instance_sha256': self.digest, 'objective': objective,
            'decisions': {
                'routes': routes, 'decision_values': values,
                'index_order': {
                    'x': ['vehicle','origin','destination'],
                    'arrival_time, service_time, load, battery_arrival': ['vehicle','location'],
                    'charging_start, charging_finish': ['vehicle','station_copy'],
                    'S, F, M, N': ['vehicle','station_copy','zone'],
                    'ride_time': ['vehicle','request'], 'excess_ride': ['request'],
                },
                'units': {'time': 'min', 'load': 'passengers', 'battery_arrival': 'kWh',
                          'distance': 'km', 'objective, M, N': 'CNY-equivalent'},
            },
        }
        temporary = output.with_name(output.name+'.tmp')
        temporary.write_text(json.dumps(payload, indent=2, allow_nan=False)+'\n')
        os.replace(temporary, output)
        return objective

    def check(self, val, objective):
        """Check full arc counts and big-M residuals, including unvisited locations."""
        big = self.data['bigM']
        eps = 2e-7
        passengers = self.data['sets']['N']
        drops = set(self.drop_pick)
        starts = set(self.origins.values())
        ends = set(self.ends.values())
        vehicles, station, locs = self.vehicles, self.station, self.ids
        for p in self.pickups:
            assert sum(val['x'][k][i][p] for k in vehicles for i in locs if i not in ends) == 1
        for d in drops:
            assert sum(val['x'][k][i][d] for k in vehicles for i in passengers) == 1
        for k in vehicles:
            arc, service, load, energy = (val[key][k] for key in ('x','service_time','load','battery_arrival'))
            origin, end = self.origins[k], self.ends[k]
            a, b = val['charging_start'][k][station], val['charging_finish'][k][station]
            qa = self.rate*(b-a)
            assert energy[origin] == self.reserve and energy[end] >= self.reserve-eps
            assert b >= a-eps and a >= service[station]+self.duration[station]-eps
            assert energy[station]+qa <= self.capacity+eps
            assert all(load[i] == 0 for i in starts | ends | {station})
            for i in [*passengers,station]:
                assert sum(arc[i][j] for j in locs) == sum(arc[j][i] for j in locs)
            assert sum(arc[i][station] for i in drops | starts) <= 1
            take = sum(arc[origin][i] for i in self.pickups+[station,end])
            land = sum(arc[i][end] for i in drops | {station,origin})
            assert take == land and 0 <= take <= 1
            for p in self.pickups:
                d = self.pairs[p]
                assert sum(arc[p][j] for j in passengers) == sum(arc[i][d] for i in passengers if i not in {p,d})
                span = service[d]-service[p]
                assert self.span_min[p]-eps <= span <= self.span_max[p]+eps
                assert span-self.span_min[p] <= val['excess_ride'][p]+eps
            count_charge = sum(arc[i][station] for i in set(passengers) | starts | {station})
            for rec, contribution, clock in [('S','M',a),('F','N',b)]:
                flags, cost = (val[key][k][station] for key in (rec,contribution))
                assert sum(flags.values()) == count_charge
                for m in self.zones:
                    allowance = big*(1-flags[m])
                    assert self.zone_lo[m]-allowance-eps <= clock <= self.zone_hi[m]+allowance+eps
                    assert abs(cost[m]-self.bill(m,clock)) <= allowance+eps
                    assert -eps <= cost[m] <= min(self.bill_max[m],big*flags[m])+eps
            assert sum(val['N'][k][station].values())-sum(val['M'][k][station].values()) >= -eps
            for i in locs:
                assert self.a[i]-eps <= service[i] <= self.b[i]+eps and energy[i] >= -eps
                assert 0 <= load[i] <= self.max_load and not arc[i][i]
                for j in locs:
                    if i == j:
                        continue
                    if (i in starts | ends and i != origin) or (j in starts | ends and j != end):
                        assert not arc[i][j]
                    allow = big*(1-arc[i][j])+eps
                    assert service[j] >= service[i]+self.step[i][j]-allow
                    if i not in ends and j not in starts:
                        assert abs(load[j]-load[i]-self.change[i]) <= allow
                    if j not in starts and (i != station or j not in drops):
                        center = energy[i]-self.dist[i][j]*self.energy_per_km + (qa if i == station else 0.)
                        assert abs(energy[j]-center) <= allow
                    if i == station and j in set(self.pickups) | ends | {station}:
                        assert b <= service[j]-self.travel[i][j]+allow
        assert math.isfinite(objective)

    def solve(self, output):
        paths = self.enumerate_paths()
        full = len(paths)-1
        partitions = []
        for mask, group in enumerate(paths):
            other = full ^ mask
            if mask >= other or not group or not paths[other]:
                continue
            left = sorted(self.candidates(group))
            right = sorted(self.candidates(paths[other]))
            if left and right:
                partitions.append((left[0][0]+right[0][0],left,right))
        incumbent = math.inf
        n_subproblems = 0
        expired = False
        for lower_bound, left, right in sorted(partitions):
            if lower_bound >= incumbent-TOL:
                break
            best = [None, None]
            for side, candidates in enumerate((left,right)):
                other_bound = left[0][0] if side else right[0][0]
                if best[0] is not None:
                    other_bound = best[0].cost
                for candidate in candidates:
                    if candidate[0]+other_bound >= incumbent-TOL:
                        break
                    if best[side] is not None and candidate[0] >= best[side].cost-TOL:
                        break
                    if time.monotonic() >= self.deadline and math.isfinite(incumbent):
                        expired = True
                        break
                    sol = self.schedule(candidate)
                    n_subproblems += 1
                    if sol is not None and (best[side] is None or sol.cost < best[side].cost):
                        best[side] = sol
                        if all(best) and sum(p.cost for p in best) < incumbent-TOL:
                            incumbent = self.export(best, output)
                if best[side] is None or expired:
                    break
            if expired:
                break
        if not math.isfinite(incumbent):
            raise RuntimeError('No feasible route partition found')
        print(f'{"Incumbent" if expired else "Optimum"}: {incumbent:.12f} '
              f'({len(partitions)} candidate partitions; {n_subproblems} route schedules tested)', file=sys.stderr)


def main():
    start = time.monotonic()
    seconds_left = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3600'))
    reserve = min(12.0, max(0.15, seconds_left*0.05))
    deadline = start + max(.1, seconds_left-reserve)
    for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'BLIS_NUM_THREADS'):
        os.environ[key] = '1'
    import warnings
    from scipy.optimize import OptimizeWarning
    warnings.filterwarnings('ignore', message='Unrecognized options detected:.*threads', category=OptimizeWarning)
    instance_path, output_path = map(Path, sys.argv[1:])
    Trial(instance_path.read_bytes(), deadline).solve(output_path)


if __name__ == '__main__':
    main()
