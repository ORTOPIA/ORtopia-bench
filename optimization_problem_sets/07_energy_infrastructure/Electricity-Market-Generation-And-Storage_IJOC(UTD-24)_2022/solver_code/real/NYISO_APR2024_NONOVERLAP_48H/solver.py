import os
import time

STARTED = time.monotonic()
SECONDS_LEFT = int(os.environ.get('ORTOPIA_SECONDS_LEFT', '3600'))
for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '2'

import hashlib
import json
import math
import sys
import warnings
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def number(value):
    return float(Fraction(str(value)))


def pure_numbers(mapping):
    return {key: number(value) for key, value in mapping.items()
            if not isinstance(value, list)}


class MatrixModel:
    def __init__(self):
        self.upper = []
        self.lower = []
        self.profit = []
        self.integer = []
        self.rows = []
        self.rhs = []
        self.senses = []

    def var(self, upper=np.inf, lower=0, profit=0, integer=False):
        index = len(self.upper)
        self.upper.append(upper)
        self.lower.append(lower)
        self.profit.append(profit)
        self.integer.append(integer)
        return index

    def row(self, expression, rhs=0, equality=False):
        total = defaultdict(float)
        constant = 0
        for index, coeff in expression:
            if index is None:
                constant += coeff
            else:
                total[index] += coeff
        self.rows.append({key: value for key, value in total.items() if value})
        self.rhs.append(rhs - constant)
        self.senses.append('=' if equality else '<')

    def finalize(self):
        indices = [(row, col, value) for row, entries in enumerate(self.rows)
                   for col, value in entries.items()]
        rows, cols, values = zip(*indices)
        self.matrix = coo_matrix((values, (rows, cols)),
                                 shape=(len(self.rows), len(self.upper))).tocsr()
        self.rhs = np.array(self.rhs)
        self.senses = np.array(self.senses)
        self.upper = np.array(self.upper)
        self.lower = np.array(self.lower)
        self.integer = np.array(self.integer)
        self.profit = np.array(self.profit)


def scale(expression, factor):
    return [(index, value * factor) for index, value in expression]


class Market:
    def __init__(self, instance):
        self.thermal = th = pure_numbers(instance['thermal'])
        self.storage = store = pure_numbers(instance['storage'])
        self.dt = dt = number(instance['delta'])
        self.da = tuple(map(number, instance['da']))
        self.nodes = {node['id']: pure_numbers(node) for node in instance['nodes']}
        for node in self.nodes.values():
            node['t'] = int(node['t']) - 1
            node['parent'] = int(node['parent'])
        self.ids = sorted(self.nodes, key=lambda idx: self.nodes[idx]['t'])
        self.leaves = set(self.ids) - {node['parent'] for node in self.nodes.values()}
        self.by_time = [[] for _ in self.da]
        for idx, node in self.nodes.items():
            self.by_time[node['t']].append(idx)
        self.knots = np.array(list(map(number, instance['thermal']['knots'])))
        self.costs = np.array(list(map(number, instance['thermal']['costs'])))
        self.off_cost = float(np.interp(0, self.knots, self.costs))
        slopes = np.diff(self.costs) / np.diff(self.knots)
        active = [idx for idx in range(len(slopes))
                  if self.knots[idx + 1] > th['minimum'] and self.knots[idx] < th['maximum']]
        if not active or any(slopes[b] < slopes[a] - 1e-10 for a, b in zip(active, active[1:])):
            raise ValueError('The thermal cost must be convex on the on-state power range.')
        self.cost_lines = [(slopes[idx], self.costs[idx] - slopes[idx] * self.knots[idx])
                           for idx in active]
        self.start_cost = th.get('startup_cost', th.get('startup', 0.0))
        self.stop_cost = th.get('shutdown_cost', th.get('shutdown', 0.0))
        self.normal = th['normal_ramp'] * dt
        self.switch = th['switch_ramp'] * dt
        self.store_min = store.get('minimum', 0)
        self.charge_gain = dt * store['eta_charge']
        self.discharge_loss = dt / store['eta_discharge']
        self.up = int(th['min_up'])
        self.down = int(th['min_down'])

    def build(self):
        mdl = MatrixModel()
        th, store, dt = self.thermal, self.storage, self.dt
        cap = th['maximum']
        minimum = th['minimum']
        normal = self.normal
        switch = min(cap, self.switch)
        day = [mdl.var(profit=dt * (price - math.fsum(
            self.nodes[idx]['p'] * self.nodes[idx]['rt'] for idx in self.by_time[period])))
               for period, price in enumerate(self.da)]
        variables = {}
        for idx in self.ids:
            node = self.nodes[idx]
            weight = node['p']
            rt = node['rt']
            variables[idx] = {
                'y': mdl.var(1, integer=True),
                'u': mdl.var(1, profit=-weight * self.start_cost),
                'w': mdl.var(1, profit=-weight * self.stop_cost),
                'x': mdl.var(cap, profit=weight * dt * rt),
                'hc': mdl.var(store['charge_max'], profit=-weight * dt * (rt + store['charge_cost'])),
                'hd': mdl.var(store['discharge_max'], profit=weight * dt * (rt - store['discharge_cost'])),
                's': mdl.var(store['capacity'],
                             max(self.store_min, store.get('terminal_min', 0))
                             if idx in self.leaves else self.store_min),
                'cf': mdl.var(profit=-weight),
            }
        for idx in self.ids:
            node = self.nodes[idx]
            vals = variables[idx]
            status, up, down, power, charge, discharge, energy, cost = vals.values()
            par = node['parent']
            prev = variables.get(par)
            prev_y = [(prev['y'], 1)] if prev else [(None, th['initial_y'])]
            prev_x = [(prev['x'], 1)] if prev else [(None, th['initial_x'])]
            prev_s = [(prev['s'], 1)] if prev else [(None, store['initial'])]
            mdl.row([(status, 1), (up, -1), (down, 1)] + scale(prev_y, -1), equality=True)
            mdl.row([(up, 1), (status, -1)])
            mdl.row([(up, 1)] + prev_y, 1)
            history = [idx]
            while len(history) < max(self.up, self.down):
                ancestor = self.nodes[history[-1]]['parent']
                if not ancestor:
                    break
                history.append(ancestor)
            mdl.row([(variables[ancestor]['u'], 1) for ancestor in history[:self.up]] + [(status, -1)])
            mdl.row([(variables[ancestor]['w'], 1) for ancestor in history[:self.down]] + [(status, 1)], 1)
            mdl.row([(status, minimum), (power, -1)])
            mdl.row([(power, 1), (status, -cap), (up, cap - switch)])
            mdl.row(prev_x + scale(prev_y, -cap) + [(down, cap - switch)])
            mdl.row([(power, 1), (status, -normal), (up, normal - switch), (down, minimum)]
                    + scale(prev_x, -1))
            mdl.row([(power, -1), (up, minimum), (down, normal - switch)]
                    + prev_x + scale(prev_y, -normal))
            mdl.row([(energy, 1), (charge, -self.charge_gain), (discharge, self.discharge_loss)]
                    + scale(prev_s, -1), equality=True)
            mdl.row([(day[node['t']], 1), (power, -1), (charge, 1), (discharge, -1)], node['wind'])
            for slope, intercept in self.cost_lines:
                mdl.row([(power, slope), (status, intercept - self.off_cost), (cost, -1)], -self.off_cost)
        mdl.finalize()
        return mdl, day, variables

    def baseline(self, model, day, variables):
        if (self.thermal['initial_y'] or self.thermal['initial_x'] or
                not self.store_min <= self.storage['initial'] <= self.storage['capacity'] or
                self.storage['initial'] < self.storage.get('terminal_min', 0)):
            return None
        result = np.zeros(len(model.upper))
        for period, col in enumerate(day):
            if model.profit[col] > 0:
                result[col] = min(self.nodes[idx]['wind'] for idx in self.by_time[period])
        for fields in variables.values():
            result[fields['s']] = self.storage['initial']
            result[fields['cf']] = self.off_cost
        return result

    def decisions(self, solution, day, variables):
        if not np.all(np.isfinite(solution)):
            return None
        offers = [max(0.0, float(solution[col])) for col in day]
        outputs = {}
        net = {}
        for idx in self.ids:
            vals = {name: float(solution[col]) for name, col in variables[idx].items()}
            status = vals['y'] = int(round(vals['y']))
            if status not in (0, 1):
                return None
            prev = outputs.get(self.nodes[idx]['parent'])
            prev_status = prev['y'] if prev else self.thermal['initial_y']
            vals['u'] = max(0, int(status - prev_status))
            vals['shutdown_count'] = max(0, int(prev_status - status))
            del vals['w']
            vals['x'] = (min(self.thermal['maximum'], max(self.thermal['minimum'], vals['x']))
                         if status else 0.0)
            vals['hc'] = max(0.0, min(vals['hc'], self.storage['charge_max']))
            vals['hd'] = max(0.0, min(vals['hd'], self.storage['discharge_max']))
            vals['s'] = max(self.store_min, min(vals['s'], self.storage['capacity']))
            vals['cf'] = float(np.interp(vals['x'], self.knots, self.costs))
            net[idx] = vals['x'] + self.nodes[idx]['wind'] - vals['hc'] + vals['hd']
            outputs[idx] = vals
        offers = [max(0.0, min(amount, *(net[idx] for idx in self.by_time[period])))
                  for period, amount in enumerate(offers)]
        contributions = [self.dt * price * amount for price, amount in zip(self.da, offers)]
        for idx, vals in outputs.items():
            node = self.nodes[idx]
            vals['r'] = max(0.0, net[idx] - offers[node['t']])
            income = (self.dt * node['rt'] * vals['r'] - self.start_cost * vals['u']
                      - self.stop_cost * vals['shutdown_count'] - vals['cf'] - self.dt *
                      (self.storage['charge_cost'] * vals['hc'] + self.storage['discharge_cost'] * vals['hd']))
            contributions.append(node['p'] * income)
        if not self.valid(outputs, offers):
            return None
        return {'d': offers, 'node_values': {str(idx): vals for idx, vals in outputs.items()},
                'objective': math.fsum(contributions)}

    def valid(self, outputs, offers):
        tol = 2e-6
        uptime = {}
        downtime = {}
        for idx in self.ids:
            node = self.nodes[idx]
            vals = outputs[idx]
            par = node['parent']
            prev = outputs.get(par)
            prev_y, prev_x, prev_s = ((prev['y'], prev['x'], prev['s']) if prev else
                (self.thermal['initial_y'], self.thermal['initial_x'], self.storage['initial']))
            up_window = uptime.get(par, 0)
            down_window = downtime.get(par, 0)
            if (up_window > 0 and not vals['y']) or (down_window > 0 and vals['y']):
                return False
            uptime[idx] = self.up - 1 if vals['u'] else max(0, up_window - 1)
            downtime[idx] = self.down - 1 if vals['shutdown_count'] else max(0, down_window - 1)
            if vals['x'] - prev_x > (self.normal if prev_y else self.switch) + tol:
                return False
            if prev_x - vals['x'] > (self.normal if vals['y'] else self.switch) + tol:
                return False
            if abs(vals['s'] - (prev_s + vals['hc'] * self.charge_gain - vals['hd'] * self.discharge_loss)) > tol:
                return False
            if idx in self.leaves and vals['s'] < self.storage.get('terminal_min', 0) - tol:
                return False
            if abs(vals['r'] + offers[node['t']] - (vals['x'] + node['wind'] - vals['hc'] + vals['hd'])) > tol:
                return False
        return True


def run_highs(model, remaining, export):
    time_limit = max(0.01, remaining())
    lows = np.where(model.senses == '=', model.rhs, -np.inf)
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore', message='Unrecognized options detected.*', category=RuntimeWarning)
        result = milp(-model.profit, integrality=model.integer, bounds=Bounds(model.lower, model.upper),
                      constraints=LinearConstraint(model.matrix, lows, model.rhs),
                      options={'time_limit': time_limit, 'mip_rel_gap': 1e-10, 'threads': 2,
                               'mip_feasibility_tolerance': 1e-8})
    if result.x is not None:
        export(result.x)
        print(f'HiGHS status {result.status}; reduced objective {-result.fun:.9f}, '
              f'bound {-result.mip_dual_bound:.9f}', file=sys.stderr)


def main():
    reserve = min(25, max(0.2, SECONDS_LEFT / 10))
    deadline = STARTED + SECONDS_LEFT - reserve
    instance_path, output_path = map(Path, sys.argv[1:])
    source = instance_path.read_bytes()
    market = Market(json.loads(source))
    matrix_model, day, variables = market.build()
    best = -np.inf
    fingerprint = hashlib.sha256(source).hexdigest()

    def remaining():
        return deadline - time.monotonic()

    def export(solution):
        nonlocal best
        decisions = market.decisions(solution, day, variables)
        if decisions is not None and decisions['objective'] > best + 1e-8:
            doc = {'decisions': decisions, 'instance_sha256': fingerprint}
            temp = output_path.with_name(output_path.name + '.tmp')
            temp.write_text(json.dumps(doc, separators=(',', ':'), allow_nan=False), encoding='utf-8')
            os.replace(temp, output_path)
            best = decisions['objective']

    baseline = market.baseline(matrix_model, day, variables)
    if baseline is not None:
        export(baseline)
    if remaining() > 0:
        run_highs(matrix_model, remaining, export)
    if best == -np.inf:
        raise RuntimeError('No feasible incumbent found before the solve deadline.')
    print(f'Expected profit: {best:.9f}', file=sys.stderr)


if __name__ == '__main__':
    main()
