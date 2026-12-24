"""Solve the distorted transport instance with sparse feasible couplings."""

import base64
import io
import json
import os
import sys
import time
from pathlib import Path

os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '2'
os.environ['MKL_NUM_THREADS'] = '1'

import numpy as np


IDEAL_CUT = 1 - 1 / np.sqrt(2)
LINEAR_SLOPE = 2 * np.sqrt(2) - 2


def distortion(tail):
    centered = tail - 0.5
    return 0.5 + 2 * centered * np.abs(centered)


def score(sums, mass):
    order = np.argsort(sums)
    knots = sums[order]
    tail = np.cumsum(mass[order][::-1])[::-1][1:]
    return float(knots[0] + np.dot(np.diff(knots), distortion(tail)))


class Instance:
    def __init__(self, path):
        path = Path(path)
        self.meta = json.loads(path.read_text())
        with np.load(path.parent / self.meta['data_file'], allow_pickle=False) as data:
            left = data['left'].astype(np.int64)
            right = data['right'].astype(np.int64)
        left_total, right_total = int(left.sum()), int(right.sum())
        self.grid = int(np.lcm(left_total, right_total))
        self.mass_scale = int(self.meta['mass_scale'])
        self.left = np.r_[0, left.cumsum()] * (self.grid // left_total)
        self.right = np.r_[0, right.cumsum()] * (self.grid // right_total)
        self.marginal = np.r_[np.diff(self.left), np.diff(self.right)] / self.grid
        self.shape = (left.size, right.size)
        self.keys = np.add.outer(self.left[:-1] + self.left[1:], self.right[:-1] + self.right[1:]).ravel()
        self.sums = self.keys / (2 * self.grid)

    def pairing(self, cut):
        """Couple equal quantiles below cut, reversed quantiles above cut."""
        cut = round(cut * self.grid)
        lower = np.unique(np.r_[self.left[self.left < cut], self.right[self.right < cut], cut])
        bound = cut + self.grid
        upper = np.unique(np.r_[cut, self.left[self.left > cut], bound - self.right[self.right > cut]])
        mid_lower = (lower[:-1] + lower[1:]) * 0.5
        mid_upper = (upper[:-1] + upper[1:]) * 0.5
        rows = np.searchsorted(self.left, np.r_[mid_lower, mid_upper], side='right') - 1
        cols = np.searchsorted(self.right, np.r_[mid_lower, bound - mid_upper], side='right') - 1
        edges, inverse = np.unique(rows * self.shape[1] + cols, return_inverse=True)
        mass = np.bincount(inverse, weights=np.r_[np.diff(lower), np.diff(upper)]) / self.grid
        return edges, mass

    def validate(self, edges, mass):
        rows, cols = np.divmod(edges, self.shape[1])
        actual = np.r_[np.bincount(rows, mass, minlength=self.shape[0]),
                       np.bincount(cols, mass, minlength=self.shape[1])]
        return (np.all(np.isfinite(mass)) and np.all(mass >= 0)
                and np.max(np.abs(actual - self.marginal)) < 2e-10)

    def export(self, path, edges, mass):
        if not self.validate(edges, mass):
            raise ValueError('Invalid transport marginals or masses')
        scale = self.mass_scale
        plan = np.zeros(self.shape)
        plan.ravel()[edges] = scale * mass
        if not hasattr(self, 'level_index'):
            self.levels, self.level_index = np.unique(self.keys, return_inverse=True)
        levels, inverse = self.levels, self.level_index
        mass_by_level = np.bincount(inverse[edges], weights=scale * mass, minlength=levels.size)
        tail = np.minimum(scale, np.cumsum(mass_by_level[::-1])[::-1][1:])
        excess = np.maximum(0, tail - scale / 2)
        widths = np.diff(levels) / (2 * self.grid)
        value = levels[0] / (2 * self.grid) + np.dot(widths, distortion(tail / scale))
        archive = io.BytesIO()
        np.savez_compressed(archive, plan=plan, tail=tail, excess=excess)
        result = {'npz_base64': base64.b64encode(archive.getvalue()).decode('ascii'),
                  'objective': float(value * self.meta.get('objective_scale', 1))}
        path = Path(path)
        temporary = path.with_name(path.name + '.tmp')
        temporary.write_text(json.dumps(result, separators=(',', ':'), allow_nan=False))
        os.replace(temporary, path)
        return float(value)


def line_search(model, edges, mass, other_edges, other_mass):
    all_edges = np.union1d(edges, other_edges)
    start = np.zeros(all_edges.size)
    end = np.zeros(all_edges.size)
    start[np.searchsorted(all_edges, edges)] = mass
    end[np.searchsorted(all_edges, other_edges)] = other_mass
    order = np.argsort(model.keys[all_edges])
    all_edges, start, end = all_edges[order], start[order], end[order]
    widths = np.diff(model.sums[all_edges])
    tail = np.cumsum(start[::-1])[::-1][1:]
    direction = np.cumsum((end - start)[::-1])[::-1][1:]
    centered = tail - 0.5
    branch = np.where(centered == 0, np.sign(direction), np.sign(centered))
    with np.errstate(divide='ignore', invalid='ignore'):
        crossing = -centered / direction
    changes = np.flatnonzero((crossing > 0) & (crossing < 1) & (widths > 0))
    changes = changes[np.argsort(crossing[changes])]
    knots = np.r_[0, crossing[changes], 1]
    step = np.diff(knots)
    deriv = np.dot(widths, 4 * np.abs(centered) * direction)
    curvature = np.cumsum(np.r_[np.dot(widths, 4 * branch * direction**2),
                               8 * widths[changes] * direction[changes] * np.abs(direction[changes])])
    derivs = deriv + np.r_[0, np.cumsum(curvature * step)[:-1]]
    values = np.r_[0, np.cumsum(step * (derivs + 0.5 * curvature * step))]
    with np.errstate(divide='ignore', invalid='ignore'):
        roots = np.clip(np.nan_to_num(-derivs / curvature), 0, step)
    root_values = values[:-1] + roots * (derivs + 0.5 * curvature * roots)
    root_values[curvature <= 0] = np.inf
    best_knot, best_root = np.argmin(values), np.argmin(root_values)
    if values[best_knot] <= root_values[best_root]:
        alpha = knots[best_knot]
    else:
        alpha = knots[best_root] + roots[best_root]
    new_mass = (1 - alpha) * start + alpha * end
    mask = new_mass > 0
    return all_edges[mask], new_mass[mask], alpha


class LinearTransport:
    """Warm-started transportation LP with reduced-cost column generation."""

    def __init__(self, model, seed_edges):
        from scipy.optimize._highspy._core import _Highs

        self.model = model
        self.lp = _Highs()
        for name, value in [('output_flag', False), ('threads', 1), ('solver', 'simplex'),
                            ('presolve', 'off'), ('dual_feasibility_tolerance', 1e-8),
                            ('primal_feasibility_tolerance', 1e-9), ('simplex_strategy', 1)]:
            self.lp.setOptionValue(name, value)
        marginal = model.marginal * model.mass_scale
        self.lp.addRows(marginal.size, marginal, marginal, 0, [], [], [])
        self.registry = np.zeros(model.keys.size, dtype=bool)
        self.edges = np.empty(0, dtype=np.int64)
        self.columns(seed_edges, None)

    def columns(self, edges, costs):
        rows, cols = np.divmod(edges, self.model.shape[1])
        endpoints = np.column_stack((rows, cols + self.model.shape[0])).astype(np.int32)
        count = edges.size
        coefficients = np.zeros(count) if costs is None else costs[edges]
        self.lp.addCols(count, coefficients, np.zeros(count), np.full(count, np.inf), 2 * count,
                        2 * np.arange(count, dtype=np.int32), endpoints.ravel(), np.ones(2 * count))
        self.edges = np.r_[self.edges, edges]
        self.registry[edges] = True

    def solve(self, costs, deadline, pricing_rounds):
        coefficients = costs[self.edges] if pricing_rounds >= 0 else costs
        self.lp.changeColsCost(self.edges.size, np.arange(self.edges.size, dtype=np.int32), coefficients)
        best = None
        for pricing in range(max(0, pricing_rounds) + 1):
            remaining = deadline - time.monotonic()
            if remaining < 0.05:
                break
            self.lp.setOptionValue('time_limit', self.lp.getRunTime() + min(remaining, 8.0))
            self.lp.run()
            solution = self.lp.getSolution()
            mass = np.array(solution.col_value) / self.model.mass_scale
            positive = mass > 0
            if solution.value_valid and self.model.validate(self.edges[positive], mass[positive]):
                best = (self.edges[positive], mass[positive])
            if not solution.dual_valid or pricing >= pricing_rounds:
                break
            row_dual = np.array(solution.row_dual)
            nrows, ncols = self.model.shape
            reduced = costs.reshape(nrows, ncols) - row_dual[:nrows, None] - row_dual[nrows:]
            reduced.ravel()[self.registry] = np.inf
            choice = np.argpartition(reduced, kth=min(ncols - 1, 3), axis=1)[:, :4]
            ids = (choice + np.arange(nrows)[:, None] * ncols).ravel()
            ids = ids[reduced.ravel()[ids] < -1e-7]
            if not ids.size:
                break
            self.columns(ids, costs)
        return best


def gradient(model, edges, mass, noise=None, subset=None, warp=None):
    order = np.argsort(model.keys[edges])
    knots = model.sums[edges[order]]
    tail = np.r_[1, np.cumsum(mass[order][::-1])[::-1][1:], 0]
    if warp is not None:
        pivot, move, width_left, width_right, rank_shift = warp
        dist = knots - pivot
        changed = move + dist * np.where(dist < 0, width_left - 1, width_right - 1)
        knots = knots + changed * np.clip(1 - np.abs(dist) / 0.021, 0, 1)
        tail += 4 * rank_shift * tail * (1 - tail)
    slopes = 4 * np.abs(tail - 0.5) - LINEAR_SLOPE
    primitive = np.r_[0, np.cumsum(np.diff(knots) * slopes[1:-1])]
    values = model.sums if subset is None else model.sums[subset]
    index = np.searchsorted(knots, values, side='right')
    anchor = np.maximum(0, index - 1)
    gradient_cost = primitive[anchor] + (values - knots[anchor]) * slopes[index]
    if noise is not None:
        gradient_cost += noise
    return 100000 * gradient_cost


def lower_bound(model):
    """The convex envelope is minimized by comonotone transport."""
    edges, mass = model.pairing(1)
    order = np.argsort(model.keys[edges])
    levels = model.sums[edges[order]]
    tail = np.cumsum(mass[order][::-1])[::-1][1:]
    envelope = np.where(tail >= 1 / np.sqrt(2), distortion(tail), LINEAR_SLOPE * tail)
    return levels[0] + np.dot(np.diff(levels), envelope)


def search(model, seeds, retain, deadline):
    pool = np.unique(np.concatenate([plan[1] for plan in seeds]))
    rows, cols = np.divmod(pool, model.shape[1])
    nearby = np.clip(cols[:, None] + np.arange(-4, 5), 0, model.shape[1] - 1)
    pool = np.unique(rows[:, None] * model.shape[1] + nearby)
    oracle = LinearTransport(model, pool)
    generator = np.random.default_rng(4729)
    highest = seeds[0]
    values = model.sums
    window = np.abs(values - 1 - IDEAL_CUT) < 0.012
    for restart in range(17):
        if time.monotonic() > deadline:
            break
        if restart < len(seeds):
            current = seeds[restart]
        else:
            noise = np.zeros(values.size)
            noise[window] = generator.normal(0, (restart % 4 + 1) * 7e-7, window.sum())
            costs = gradient(model, highest[1], highest[2], noise=noise)
            alternative = oracle.solve(costs, deadline, 1)
            if alternative is None:
                continue
            edges, mass = alternative
            current = (score(values[edges], mass), edges, mass)
        for iteration in range(65 if restart == 0 else 25):
            if time.monotonic() > deadline:
                break
            value, edges, mass = current
            costs = gradient(model, edges, mass)
            alternative = oracle.solve(costs, deadline, 2 if iteration < 4 else 1)
            if alternative is None:
                break
            cand_edges, cand_mass, alpha = line_search(model, edges, mass, *alternative)
            cand_score = score(values[cand_edges], cand_mass)
            if cand_score >= value - 2e-13:
                break
            current = (cand_score, cand_edges, cand_mass)
            if cand_score < highest[0]:
                highest = current
                retain(highest)
            if alpha < 1e-8:
                break


def refine(model, incumbent, retain, deadline):
    """Fully price the incumbent and probe different upper-tail shapes."""
    if time.monotonic() + 0.5 >= deadline:
        return
    ncols = model.shape[1]
    edge_rows, edge_cols = np.divmod(incumbent[1], ncols)
    near = edge_rows[:, None] * ncols + np.clip(edge_cols[:, None] + np.arange(-5, 6), 0, ncols - 1)
    band = np.flatnonzero(np.abs(model.sums - (1 + IDEAL_CUT)) < 0.014)
    oracle = LinearTransport(model, np.union1d(near, band))
    oracle.lp.setOptionValue('dual_feasibility_tolerance', 1e-9)
    best = incumbent
    generator = np.random.default_rng(75341)
    for restart in range(38):
        if time.monotonic() + 0.1 >= deadline:
            break
        current = best
        if restart:
            costs = gradient(model, *current[1:])
            order = np.argsort(model.keys[current[1]])
            median = model.sums[current[1][order[np.searchsorted(np.cumsum(current[2][order]), 0.5)]]]
            if restart <= 5:
                cap = np.max(model.sums[current[1]]) + (restart - 3) * 0.000075
                costs += 100000 * np.maximum(model.sums - cap, 0) * 8
            elif restart <= 17:
                pivot = median + generator.uniform(-0.001, 0.001)
                band_position = np.clip(model.sums - pivot, -0.003, 0.003)
                costs += 100000 * (generator.normal(0, 0.25) * band_position
                                    + generator.uniform(0, 75) * band_position**2)
            else:
                pivot = median + generator.uniform(-0.001, 0.001)
                band_position = np.clip((model.sums - pivot) / 0.002, -6, 6)
                wave = np.sin(generator.uniform(1, 6) * band_position + generator.uniform(0, 6))
                costs += generator.uniform(0.8, 14) * wave * np.exp(-band_position**2)
            perturbation = oracle.solve(costs, deadline, 2)
            if perturbation is None:
                continue
            edges, mass = perturbation
            current = score(model.sums[edges], mass), edges, mass
        for iteration in range(26):
            if time.monotonic() + 0.1 >= deadline:
                break
            value, edges, mass = current
            alternative = oracle.solve(gradient(model, edges, mass), deadline, 10 if not restart else 2)
            if alternative is None:
                break
            new_edges, new_mass, alpha = line_search(model, edges, mass, *alternative)
            new_value = score(model.sums[new_edges], new_mass)
            if new_value >= value - 2e-15 or alpha < 1e-9:
                break
            current = new_value, new_edges, new_mass
            if new_value < best[0] - 2e-15:
                best = current
                retain(best)


def polish(model, incumbent, retain, deadline):
    """Price the final incumbent against every admissible transport edge."""
    if time.monotonic() + 0.2 >= deadline:
        return
    current = incumbent
    oracle = LinearTransport(model, incumbent[1])
    oracle.lp.setOptionValue('dual_feasibility_tolerance', 1e-10)
    for _ in range(12):
        if time.monotonic() + 0.1 >= deadline:
            break
        value, edges, mass = current
        alternative = oracle.solve(gradient(model, edges, mass), deadline, 16)
        if alternative is None:
            break
        edges, mass, _ = line_search(model, edges, mass, *alternative)
        improved = score(model.sums[edges], mass)
        if improved >= value - 2e-15:
            break
        current = improved, edges, mass
        retain(current)


def cycle_search(model, incumbent, retain, deadline):
    """Test exact-objective moves along a spanning-tree cycle neighborhood."""
    nrows, ncols = model.shape
    count = nrows + ncols
    current = incumbent
    for sweep in range(8):
        if time.monotonic() >= deadline:
            break
        value, edges, mass = current
        if edges.size < count - 1:
            break
        order = np.argsort(model.keys[edges])
        edges, mass = edges[order], mass[order]
        rows, cols = np.divmod(edges, ncols)
        adj = [[] for _ in range(count)]
        components = list(range(count))

        def root(node):
            while components[node] != node:
                components[node] = components[components[node]]
                node = components[node]
            return node

        ends = list(zip(rows.tolist(), (cols + nrows).tolist()))
        tree_size = 0
        for index in np.argsort(-mass).tolist():
            row, col = ends[index]
            first, second = root(row), root(col)
            if first == second:
                continue
            components[first] = second
            adj[row].append((col, index))
            adj[col].append((row, index))
            tree_size += 1
            if tree_size == count - 1:
                break
        costs = gradient(model, edges, mass)
        parent = [-1] * count
        link = [-1] * count
        depth = [-1] * count
        potential = np.zeros(count)
        depth[0] = 0
        queue = [0]
        for node in queue:
            for neighbor, index in adj[node]:
                if depth[neighbor] < 0:
                    depth[neighbor] = depth[node] + 1
                    parent[neighbor], link[neighbor] = node, index
                    potential[neighbor] = costs[edges[index]] - potential[node]
                    queue.append(neighbor)
        if len(queue) < count:
            break
        reduced = (costs.reshape(nrows, ncols) - potential[:nrows, None] - potential[nrows:]).ravel()
        reduced[edges] = np.inf
        limit = min(10000, reduced.size - 1)
        entering = np.argpartition(reduced, limit)[:limit]
        entering = entering[np.argsort(reduced[entering])]
        support_sums = model.sums[edges]
        support_weights = mass.tolist()
        sums = np.r_[support_sums, 0.]
        candidate_mass = np.r_[mass, 0.]
        candidate_edges = np.r_[edges, 0]
        best_move = current
        for step, entry in enumerate(entering.tolist()):
            if step % 64 == 0 and time.monotonic() >= deadline:
                break
            row, col = divmod(entry, ncols)
            col += nrows
            negative, positive = [], []
            row_sign, col_sign = -1, -1
            while row != col:
                if depth[row] >= depth[col]:
                    (negative if row_sign < 0 else positive).append(link[row])
                    row, row_sign = parent[row], -row_sign
                else:
                    (negative if col_sign < 0 else positive).append(link[col])
                    col, col_sign = parent[col], -col_sign
            delta = min(support_weights[index] for index in negative)
            if delta < 1e-13:
                continue
            candidate_mass[:-1] = mass
            candidate_mass[negative] -= delta
            candidate_mass[positive] += delta
            sums[-1] = model.sums[entry]
            candidate_mass[-1] = delta
            if score(sums, candidate_mass) < best_move[0] - 2e-15:
                candidate_edges[-1] = entry
                keep = candidate_mass > 1e-15
                new_edges, new_mass = candidate_edges[keep], candidate_mass[keep]
                if model.validate(new_edges, new_mass):
                    best_move = score(model.sums[new_edges], new_mass), new_edges, new_mass
        if best_move[0] >= value - 2e-15:
            break
        current = best_move
        retain(current)


def upper_search(model, incumbent, seeds, retain, deadline):
    """Explore altered upper-tail shapes, then descend on the true objective."""
    support = np.unique(np.concatenate([incumbent[1], *(seed[1] for seed in seeds)]))
    ncols = model.shape[1]
    rows, cols = np.divmod(support, ncols)
    nearby = rows[:, None] * ncols + np.clip(cols[:, None] + np.arange(-3, 4), 0, ncols - 1)
    upper = np.flatnonzero(np.abs(model.sums - (1 + IDEAL_CUT)) < 0.009)
    oracle = LinearTransport(model, np.union1d(nearby, upper))
    oracle.lp.setOptionValue('dual_feasibility_tolerance', 5e-10)
    rng = np.random.default_rng(804671)
    best = incumbent
    elite = [incumbent]
    profiles = [(move, 1., 1., shift)
                for move in (0., -.00022, .00022, -.00046, .00046, -.00078, .00078)
                for shift in (0., -.00022, .00022, -.00058, .00058)]
    for restart in range(360):
        if time.monotonic() + 0.1 >= deadline:
            break
        current = best if restart < len(profiles) or restart % 3 else elite[rng.integers(len(elite))]
        if restart:
            order = np.argsort(model.keys[current[1]])
            pivot = model.sums[current[1][order[np.searchsorted(np.cumsum(current[2][order]), 0.7071)]]]
            if restart < len(profiles):
                parameters = profiles[restart]
            else:
                parameters = (rng.normal(0., .00040), rng.uniform(.45, 1.55),
                              rng.uniform(.45, 1.55), rng.normal(0., .00055))
            costs = gradient(model, *current[1:], subset=oracle.edges, warp=(pivot, *parameters))
            proposal = oracle.solve(costs, deadline, -1)
            if proposal is None:
                continue
            edges, mass = proposal
            current = score(model.sums[edges], mass), edges, mass
            if current[0] > best[0] + .000015:
                continue
        for iteration in range(18 if restart else 35):
            if time.monotonic() + 0.1 >= deadline:
                break
            costs = gradient(model, *current[1:], subset=oracle.edges)
            proposal = oracle.solve(costs, deadline, -1)
            if proposal is None:
                break
            edges, mass, alpha = line_search(model, *current[1:], *proposal)
            value = score(model.sums[edges], mass)
            if value >= current[0] - 2e-15 or alpha < 1e-10:
                break
            current = value, edges, mass
            if value < best[0] - 2e-15:
                best = current
                retain(current)
        if current[0] < best[0] + 8e-8 and all(abs(current[0] - entry[0]) > 1e-11 for entry in elite):
            elite = sorted([*elite, current], key=lambda entry: entry[0])[:12]


def main(instance_path, output_path):
    seconds_left = int(os.environ['ORTOPIA_SECONDS_LEFT'])
    deadline = time.monotonic() + max(0, seconds_left - max(3, min(20, seconds_left * 0.1)))
    model = Instance(instance_path)
    seeds = []
    for cut in IDEAL_CUT + np.linspace(-0.003, 0.003, 181):
        edges, mass = model.pairing(cut)
        seeds.append((score(model.sums[edges], mass), edges, mass))
    seeds.sort(key=lambda candidate: candidate[0])
    initial, edges, mass = seeds[0]
    checkpoint = model.export(output_path, edges, mass)
    best = seeds[0]
    print(f'Initial: {checkpoint:.12f}; convex-envelope bound: {lower_bound(model):.12f}', flush=True)

    last_export = time.monotonic()

    def retain(candidate):
        nonlocal best, checkpoint, last_export
        value, edges, mass = candidate
        if value < best[0] and model.validate(edges, mass):
            best = candidate
            if value < checkpoint - 1e-6 or (value < checkpoint - 1e-9
                                            and time.monotonic() - last_export > 1.0):
                checkpoint = model.export(output_path, edges, mass)
                last_export = time.monotonic()
                print(f'Incumbent: {checkpoint:.12f}', flush=True)

    if time.monotonic() < deadline:
        spread, seed_medians = [], []
        for candidate in seeds:
            edges, mass = candidate[1:]
            order = np.argsort(model.keys[edges])
            median = model.sums[edges[order[np.searchsorted(np.cumsum(mass[order]), 0.5)]]]
            if all(abs(median - old) > 0.00024 for old in seed_medians):
                spread.append(candidate)
                seed_medians.append(median)
            if len(spread) == 8:
                break
        try:
            budget = max(0.0, deadline - time.monotonic())
            search(model, spread, retain, time.monotonic() + min(28, budget * 0.24))
            remaining = max(0.0, deadline - time.monotonic())
            cycle_search(model, best, retain, time.monotonic() + min(11., remaining * 0.14))
            polish_reserve = min(35.0, max(0.0, (deadline - time.monotonic()) * 0.22))
            upper_search(model, best, spread, retain, deadline - polish_reserve)
            polish(model, best, retain, deadline - min(9.0, polish_reserve * .45))
            cycle_search(model, best, retain, deadline)
        except (ImportError, RuntimeError) as error:
            print(f'Optimization stopped: {error}', file=sys.stderr)
    final = model.export(output_path, best[1], best[2])
    print(f'Final: {final:.12f} (improvement {initial - final:.12g})', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 3:
        raise SystemExit('usage: solver.py INSTANCE_PATH OUTPUT_PATH')
    main(sys.argv[1], sys.argv[2])
