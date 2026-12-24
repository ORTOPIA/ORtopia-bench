import os
import time

STARTED = time.monotonic()
SECONDS_LEFT = int(os.environ["ORTOPIA_SECONDS_LEFT"]) if __name__ == "__main__" else 3600
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

import ctypes
import hashlib
import itertools
import json
import mmap
import platform
import struct
import sys
import warnings
from collections import defaultdict
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from scipy import sparse
from scipy.optimize import Bounds, LinearConstraint, OptimizeWarning, linprog, milp
from scipy.special import gammainc

try:
    from scipy.optimize._highspy import _core as highs_core
except ImportError:
    highs_core = None


def log(*parts):
    print(f"[{time.monotonic() - STARTED:7.2f}s]", *parts, file=sys.stderr, flush=True)


def native_rollout():
    """Assemble the portable rollout's numeric inner loop for x86-64 Linux.

    Each record contains a cubic-table address, a target byte offset, a draw,
    and the two cost coefficients (both zero during warmup). The loop reads
    each record once for each policy and carries the inventory in xmm0.
    """
    if sys.platform != "linux" or platform.machine() not in ("x86_64", "AMD64"):
        return None, None
    code = bytearray()
    labels = {}
    fixups = []

    def emit(hexbytes):
        code.extend(bytes.fromhex(hexbytes))

    def jump(opcode, where):
        emit(opcode)
        fixups.append((len(code), where))
        emit("00 00 00 00")

    def mark(name):
        labels[name] = len(code)

    emit("53 41 54")
    emit("66 0f 57 d2")
    emit("f2 41 0f 10 19")
    emit("85 c9")
    jump("0f 84", "finish")
    mark("candidate")
    emit("66 0f 57 c0 66 0f 57 c9")
    emit("48 89 f3 41 89 d4")
    mark("period")
    emit("66 0f 28 e0 f2 0f 59 e3")
    emit("f2 0f 2c c4")
    emit("f2 0f 2a e8 f2 0f 5c e5")
    emit("48 c1 e0 05 48 03 03")
    emit("f2 0f 10 68 18 f2 0f 59 ec f2 0f 58 68 10")
    emit("f2 0f 59 ec f2 0f 58 68 08 f2 0f 59 ec f2 0f 58 28")
    emit("4c 8b 53 08 f2 42 0f 10 34 17")
    emit("f2 0f 5c f5 f2 0f 5f f2")
    emit("f2 0f 5c 43 10 66 0f 28 fa f2 0f 5c f8")
    emit("f2 0f 5f fa f2 0f 5f c2")
    emit("f2 0f 59 7b 18 f2 0f 58 cf")
    emit("66 0f 28 e8 f2 0f 59 6b 20 f2 0f 58 cd")
    emit("f2 0f 58 c6")
    emit("48 83 c3 28 41 ff cc")
    jump("0f 85", "period")
    emit("f2 41 0f 11 08 49 83 c0 08 48 83 c7 30 ff c9")
    jump("0f 85", "candidate")
    mark("finish")
    emit("41 5c 5b c3")
    for offset, where in fixups:
        struct.pack_into("<i", code, offset, labels[where] - offset - 4)
    try:
        storage = mmap.mmap(-1, len(code), prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
        storage.write(code)
        address = ctypes.addressof(ctypes.c_char.from_buffer(storage))
        pointer = ctypes.c_void_p
        routine = ctypes.CFUNCTYPE(None, pointer, pointer, ctypes.c_int, ctypes.c_int, pointer, pointer)(address)
        return routine, storage
    except (OSError, ValueError, AttributeError):
        return None, None


class Instance:
    def __init__(self, path):
        raw = path.read_bytes()
        data = json.loads(raw)
        digest = hashlib.sha256(raw).hexdigest()
        template = path.with_name("solution_template.json")
        self.metadata = {"problem_id": data["problem_id"], "instance_id": data["instance_id"], "instance_sha256": digest}
        if template.is_file():
            supplied = json.loads(template.read_text())
            assert all(supplied[key] == value for key, value in self.metadata.items())
        self.warmup = data["warmup"]
        self.cycles = data["cycles"]
        self.scored = self.cycles - self.warmup
        self.holding = data["holding_cents"]
        self.tpu = data["ticks_per_pack"]
        self.upper = data["max_tick"]
        self.span = data["season_span"]
        self.pools = np.array([data["pool_ticks"][str(index)] for index in range(1, 7)], dtype=np.int64)
        self.num_profiles = len(data["profiles"])
        self.draws = np.ascontiguousarray(np.asarray(data["draws_micropacks"], dtype=np.float64).T / 1_000_000)
        self.margin = np.array([profile[2] / 100 for profile in data["profiles"]], dtype=np.float64)
        self.season = np.array([profile[1] - 1 for profile in data["profiles"]], dtype=np.int64)
        self.rate = data["erlang_rate"]
        max_observation = max(max(profile[3]) for profile in data["profiles"])
        self.support = np.arange(max_observation + 1, dtype=np.float64)
        rows = defaultdict(list)
        histograms = []
        self.timeline = None
        for index, profile in enumerate(data["profiles"]):
            rows[tuple(profile[0])].append(index)
            histograms.append(np.bincount(profile[3], minlength=max_observation + 1))
        histograms = np.asarray(histograms, dtype=np.float64)
        histograms /= histograms.sum(axis=1, keepdims=True)
        self.histograms, self.hist_id = np.unique(histograms, axis=0, return_inverse=True)
        groups = [sorted(indices, key=lambda index: self.season[index]) for indices in rows.values()]
        groups.sort(key=len)
        self.groups = groups
        self.count = len(groups)
        self.ids = np.full((self.count, 6), -1, dtype=np.int32)
        self.sizes = np.array(list(map(len, groups)), dtype=np.int32)
        for index, indices in enumerate(groups):
            self.ids[index, :len(indices)] = indices
        self.seasons = self.season[self.ids]
        self.mask = self.ids != -1
        self.by_size = {size: np.flatnonzero(self.sizes == size) for size in np.unique(self.sizes)}
        self.stripe = np.array([self.season == season for season in range(6)], dtype=np.int64)

    def initialize(self):
        self.grid_rate = 64
        means = self.histograms @ self.support
        grid = np.arange(int((self.upper / self.tpu + max(means) + 1) * self.grid_rate) + 2) / self.grid_rate
        cdf = np.empty((len(self.support), len(grid)))
        cdf[0] = 1
        cdf[1:] = gammainc(self.rate * self.support[1:, None], self.rate * grid)
        extra = gammainc(self.rate * self.support[:, None] + 1, self.rate * grid)
        leftover = np.maximum(grid * cdf - self.support[:, None] * extra, 0.0)
        self.table = np.empty((len(self.histograms), len(grid) - 1, 4), dtype=np.float64)
        for first in range(0, len(self.histograms), 128):
            target = self.table[first:first + 128]
            weights = self.histograms[first:first + 128]
            values = weights @ leftover
            slopes = (weights @ cdf) / self.grid_rate
            delta = np.diff(values, axis=1)
            target[:, :, 0] = values[:, :-1]
            target[:, :, 1] = slopes[:, :-1]
            target[:, :, 2] = 3 * delta - 2 * slopes[:, :-1] - slopes[:, 1:]
            target[:, :, 3] = -2 * delta + slopes[:, :-1] + slopes[:, 1:]
        self.constants = np.array([self.grid_rate], dtype=np.float64)
        self.native, self.native_buffer = native_rollout()
        self.timeline = {}
        self.timeline_addresses = np.zeros(self.count, dtype=np.uint64)
        for size, group_ids in self.by_size.items():
            profiles = self.ids[group_ids, :size]
            records = np.empty((len(group_ids), self.cycles, size, 5), dtype=np.uint64)
            records[:, :, :, 0] = (np.uint64(self.table.ctypes.data) + (self.hist_id[profiles].astype(np.uint64) * self.table.strides[0]))[:, None, :]
            records[:, :, :, 1] = (np.roll(np.arange(size), -1) * 8)[None, None, :]
            records[:, :, :, 2] = np.ascontiguousarray(self.draws[:, profiles].transpose(1, 0, 2)).view(np.uint64)
            records[:, :, :, 3] = np.broadcast_to((self.margin[profiles] / self.scored)[:, None, :], records.shape[:-1]).copy().view(np.uint64)
            records[:, :, :, 4] = np.array(self.holding / self.scored).view(np.uint64)
            records[:, :self.warmup, :, 3:] = 0
            self.timeline[size] = records
            self.timeline_addresses[group_ids] = np.uint64(records.ctypes.data) + np.arange(len(group_ids), dtype=np.uint64) * records.strides[0]
        if self.native is not None:
            for size, group_ids in self.by_size.items():
                subset = group_ids[::max(1, len(group_ids) // 5)]
                generator = np.random.default_rng(int(size))
                policy = generator.integers(0, self.upper + 1, size=(len(subset), 7, size), dtype=np.int32)
                reference = self.portable(subset, policy)
                native = self.evaluate(subset, policy)
                if not np.allclose(reference, native, rtol=2e-12, atol=2e-11):
                    log("Native fallback; discrepancy:", np.max(np.abs(reference - native)))
                    self.native = None
                    break

    def portable(self, group_ids, policies):
        size = policies.shape[2]
        profiles = self.ids[group_ids, :size]
        inventories = np.zeros(policies.shape[:2])
        costs = np.zeros_like(inventories)
        units = policies / self.tpu
        for cycle in range(self.cycles):
            for season in range(size):
                index = profiles[:, season]
                scaled = inventories * self.grid_rate
                knots = scaled.astype(np.int32)
                frac = scaled - knots
                coefficients = self.table[self.hist_id[index, None], knots]
                expected = ((coefficients[:, :, 3] * frac + coefficients[:, :, 2]) * frac + coefficients[:, :, 1]) * frac + coefficients[:, :, 0]
                order = np.maximum(units[:, :, (season + 1) % size] - expected, 0.0)
                net = inventories - self.draws[cycle, index, None]
                inventory_left = np.maximum(net, 0.0)
                if cycle >= self.warmup:
                    costs += self.holding * inventory_left + self.margin[index, None] * np.maximum(-net, 0.0)
                inventories = inventory_left + order
        return costs / self.scored

    def evaluate(self, group_ids, policies):
        group_count, candidate_count, size = policies.shape
        if not group_count:
            return np.empty((0, candidate_count))
        if self.native is None:
            return self.portable(group_ids, policies)
        units = np.empty((group_count, candidate_count, 6))
        np.multiply(policies, 1 / self.tpu, out=units[:, :, :size])
        costs = np.empty((group_count, candidate_count))
        target_ptr = units.ctypes.data
        cost_ptr = costs.ctypes.data
        constants_ptr = self.constants.ctypes.data
        target_step, cost_step = units.strides[0], costs.strides[0]
        for address in self.timeline_addresses[group_ids].tolist():
            self.native(target_ptr, address, int(size) * self.cycles, candidate_count, cost_ptr, constants_ptr)
            target_ptr += target_step
            cost_ptr += cost_step
        return costs

    def rollout_flat(self, owners, policies):
        """Evaluate a variable number of policies per owner, grouped by size."""
        if not len(owners):
            return np.empty(0, dtype=np.float64)
        size = policies.shape[1]
        if self.native is None:
            return self.portable(owners, policies[:, None, :])[:, 0]
        if np.any(owners[1:] < owners[:-1]):
            permutation = np.argsort(owners, kind='stable')
            result = np.empty(len(owners))
            result[permutation] = self.rollout_flat(owners[permutation], policies[permutation])
            return result
        units = np.empty((len(policies), 6))
        np.multiply(policies, 1 / self.tpu, out=units[:, :size])
        costs = np.empty(len(owners))
        borders = np.r_[0, 1 + np.flatnonzero(owners[1:] != owners[:-1]), len(owners)]
        constants_ptr = self.constants.ctypes.data
        target_ptr, cost_ptr = units.ctypes.data, costs.ctypes.data
        for first, count, address in zip(borders[:-1].tolist(), np.diff(borders).tolist(),
                                         self.timeline_addresses[owners[borders[:-1]]].tolist()):
            self.native(target_ptr + 48 * first, address, size * self.cycles, count,
                        cost_ptr + 8 * first, constants_ptr)
        return costs

    def box_lower(self, owners, lower_ticks, upper_ticks, prices):
        """Lagrangian lower bound using state intervals and backward affine envelopes."""
        size = lower_ticks.shape[1]
        profiles = self.ids[owners, :size]
        histograms = self.hist_id[profiles].T.copy()
        lower = lower_ticks / self.tpu
        upper = upper_ticks / self.tpu
        draw = np.ascontiguousarray(self.draws[:, profiles].transpose(0, 2, 1).reshape(-1, len(owners)))
        margin = (self.margin[profiles] / self.scored).T.copy()
        holding = self.holding / self.scored
        periods = self.cycles * size
        shape = (periods, len(owners))
        bounds = np.empty((6, *shape))
        inv_lo = np.zeros(len(owners))
        inv_hi = np.zeros(len(owners))
        direct = np.sum(prices * lower, axis=1)
        rate, table = self.grid_rate, self.table

        def eval_poly(hist, inventory):
            scaled = inventory * rate
            index = scaled.astype(np.int32)
            fraction = scaled - index
            coef = table[hist, index]
            value = ((coef[:, 3] * fraction + coef[:, 2]) * fraction + coef[:, 1]) * fraction + coef[:, 0]
            return value, ((3 * coef[:, 3] * fraction + 2 * coef[:, 2]) * fraction + coef[:, 1]) * rate

        for period in range(periods):
            depth = period % size
            following = (depth + 1) % size
            demand = draw[period]
            index = histograms[depth]
            expected_lo, slope_lo = eval_poly(index, inv_lo)
            expected_hi, slope_hi = eval_poly(index, inv_hi)
            at_min = np.clip(demand, inv_lo, inv_hi)
            expected_min, _ = eval_poly(index, at_min)
            bounds[:, period] = (inv_lo, inv_hi, expected_lo, expected_hi, slope_lo, slope_hi)
            minimum = np.maximum(at_min - demand, 0) + np.maximum(lower[:, following] - expected_min, 0)
            left_end = np.maximum(inv_lo - demand, 0) + np.maximum(upper[:, following] - expected_lo, 0)
            right_end = np.maximum(inv_hi - demand, 0) + np.maximum(upper[:, following] - expected_hi, 0)
            if period >= self.warmup * size:
                direct += holding * np.maximum(inv_lo - demand, 0) + margin[depth] * np.maximum(demand - inv_hi, 0)
            inv_lo = np.maximum(0.0, minimum - 2e-10)
            inv_hi = np.maximum(left_end, right_end) + 2e-10

        adjoint = np.zeros(len(owners))
        constant = np.zeros(len(owners))
        coeff = prices.copy()

        def hinge(weight, lo, hi):
            positive = np.maximum(hi, 0)
            denom = np.maximum(hi - lo, 1e-14)
            secant = np.clip(positive / denom, 0, 1)
            fraction = np.where(lo >= 0, 1.0, np.where(hi <= 0, 0.0,
                                np.where(weight >= 0, np.where(hi + lo >= 0, 1.0, 0.0), secant)))
            intercept = np.where((weight < 0) & (lo < 0) & (hi > 0), -weight * fraction * lo, 0.0)
            return weight * fraction, intercept

        for period in range(periods - 1, -1, -1):
            depth = period % size
            following = (depth + 1) % size
            inv_lo, inv_hi, expected_lo, expected_hi, slope_lo, slope_hi = bounds[:, period]
            demand = draw[period]
            scored = period >= self.warmup * size
            lost = margin[depth] if scored else 0.0
            slope, intercept = hinge(adjoint + (holding if scored else 0.0) + lost, inv_lo - demand, inv_hi - demand)
            order, offset = hinge(adjoint, lower[:, following] - expected_hi, upper[:, following] - expected_lo)
            coeff[:, following] += order
            width = inv_hi - inv_lo
            erlang_slope = np.where(width > 1e-10,
                                    np.clip((expected_hi - expected_lo) / np.maximum(width, 1e-14), 0.0, 1.0), slope_lo)
            erlang_offset = expected_lo - erlang_slope * inv_lo
            left_gap = np.maximum(erlang_slope - slope_lo, 0.0)
            right_gap = np.maximum(slope_hi - erlang_slope, 0.0)
            error_bound = width * left_gap * right_gap / np.maximum(left_gap + right_gap, 1e-14)
            erlang_offset -= np.where(order < 0, error_bound, 0.0)
            constant += (lost - slope) * demand + intercept + offset - order * erlang_offset
            adjoint = slope - lost - order * erlang_slope

        span = self.span / self.tpu
        base_lo = np.maximum(0.0, lower.max(axis=1) - span)
        base_hi = upper.min(axis=1)
        nodes = np.concatenate((base_lo[:, None], base_hi[:, None], np.where(coeff >= 0, lower, upper - span)), axis=1)
        base = np.clip(nodes, base_lo[:, None], base_hi[:, None])
        extreme = np.where(coeff[:, None, :] >= 0, np.maximum(lower[:, None, :], base[:, :, None]),
                           np.minimum(upper[:, None, :], base[:, :, None] + span))
        affine = constant + np.einsum('nij,nj->ni', extreme, coeff).min(axis=1)
        return np.maximum(direct, affine) - 2e-6

    def eval_single(self, policies):
        costs = np.empty(self.count)
        for size, group_ids in self.by_size.items():
            costs[group_ids] = self.evaluate(group_ids, policies[group_ids, None, :size])[:, 0]
        return costs

    def exact(self, ticks):
        weights = self.histograms[self.hist_id]
        targets = ticks / self.tpu
        inventories = np.zeros(self.num_profiles)
        total = 0.0
        layers = []
        for depth in range(max(self.by_size)):
            group_ids = np.flatnonzero(self.sizes > depth)
            index = self.ids[group_ids, depth]
            following = self.ids[group_ids, (depth + 1) % self.sizes[group_ids]]
            positive_rows, positive_cols = np.nonzero(weights[index, 1:])
            counts = self.support[positive_cols + 1]
            positive_weights = weights[index[positive_rows], positive_cols + 1]
            layers.append((index, following, positive_rows, counts, self.rate * counts, positive_weights))
        for cycle in range(self.cycles):
            for index, following, rows, counts, shapes, positive_weights in layers:
                inventory = inventories[index]
                net = inventory - self.draws[cycle, index]
                inventory_left = np.maximum(net, 0.0)
                if cycle >= self.warmup:
                    total += np.sum(self.holding * inventory_left + self.margin[index] * np.maximum(-net, 0.0))
                scaled = self.rate * inventory[rows]
                contributions = positive_weights * (inventory[rows] * gammainc(shapes, scaled) - counts * gammainc(shapes + 1, scaled))
                expected = weights[index, 0] * inventory + np.bincount(rows, weights=contributions, minlength=len(index))
                order = np.maximum(targets[following] - expected, 0.0)
                inventories[following] = inventory_left + order
        return total / (self.num_profiles * self.scored)

    def flatten(self, policies):
        ticks = np.empty(self.num_profiles, dtype=np.int64)
        ticks[self.ids[self.mask]] = policies[self.mask]
        return ticks

    def load(self, policies):
        return self.stripe @ self.flatten(policies)

    def feasible(self, policies):
        if np.any(policies < 0) or np.any(policies > self.upper):
            return False
        if np.any(np.max(policies, axis=1) - np.min(np.where(self.mask, policies, self.upper), axis=1) > self.span):
            return False
        return bool(np.all(self.load(policies) <= self.pools))


class Solver:
    def __init__(self, problem, output, end):
        self.problem = problem
        self.output = output
        self.end = end
        self.reserve = min(22.0, max(3.0, (end - STARTED) * 0.055))
        self.stop = end - self.reserve
        self.columns = [{} for _ in problem.groups]
        self.best = None
        self.best_cost = np.inf
        self.prices = np.zeros(6)
        self.rng = np.random.default_rng(519361)
        self.last_lp = None
        self.lp_model = None
        self.lp_indices = [[] for _ in problem.groups]

    def left(self):
        return self.stop - time.monotonic()

    def save(self, policies, estimate, title):
        problem = self.problem
        if not problem.feasible(policies):
            raise ValueError("Infeasible incumbent")
        if estimate >= self.best_cost - 1e-9:
            return False
        self.best_cost = estimate
        self.best = policies.copy()
        result = dict(problem.metadata, decisions=problem.flatten(policies).tolist())
        temporary = self.output.with_name(self.output.name + ".tmp")
        temporary.write_text(json.dumps(result, separators=(",", ":")) + "\n")
        os.replace(temporary, self.output)
        log(title, f"cost={estimate / problem.num_profiles:.10f}", "slack", (problem.pools - problem.load(policies)).tolist())
        return True

    def add(self, group_ids, policies, costs):
        for owner, alternatives, values in zip(group_ids, policies.tolist(), costs.tolist()):
            pool = self.columns[owner]
            for alternative, value in zip(alternatives, values):
                pool[tuple(alternative)] = value

    def initialize(self):
        problem = self.problem
        fallback = np.where(problem.mask, int(np.min(problem.pools // problem.stripe.sum(axis=1))), 0).astype(np.int32)
        exact = problem.exact(problem.flatten(fallback))
        self.save(fallback, exact * problem.num_profiles, "Uniform feasible policy")
        if self.left() < 1:
            return False
        problem.initialize()
        log("Rollout initialized", "native" if problem.native is not None else "portable")
        grid = np.unique(np.r_[0:problem.upper + 1:20, problem.upper, fallback.max()]).astype(np.int32)
        for size, group_ids in problem.by_size.items():
            policies = np.broadcast_to(grid[None, :, None], (len(group_ids), len(grid), size))
            costs = problem.evaluate(group_ids, policies)
            for owner, values in zip(group_ids, costs):
                envelope = []
                for index in range(int(np.argmin(values)) + 1):
                    while len(envelope) > 1:
                        prev, last = envelope[-2:]
                        if (values[last] - values[prev]) * (grid[index] - grid[last]) < (values[index] - values[last]) * (grid[last] - grid[prev]):
                            break
                        envelope.pop()
                    envelope.append(index)
                pool = self.columns[owner]
                for index in envelope:
                    pool[(int(grid[index]),) * size] = float(values[index])
        self.add_incumbent()
        return True

    def add_incumbent(self):
        problem = self.problem
        costs = problem.eval_single(self.best)
        for size, group_ids in problem.by_size.items():
            self.add(group_ids, self.best[group_ids, None, :size], costs[group_ids, None])

    def table(self):
        problem = self.problem
        counts = np.fromiter(map(len, self.columns), dtype=np.int32, count=problem.count)
        owners = np.repeat(np.arange(problem.count, dtype=np.int32), counts)
        costs = np.fromiter(itertools.chain.from_iterable(pool.values() for pool in self.columns), dtype=np.float64, count=len(owners))
        policies = np.zeros((len(owners), 6), dtype=np.int32)
        borders = np.r_[0, np.cumsum(counts)]
        for size, group_ids in problem.by_size.items():
            first, last = borders[group_ids[0]], borders[group_ids[-1] + 1]
            packed = list(itertools.chain.from_iterable(self.columns[owner] for owner in group_ids))
            policies[first:last, :size] = packed
        return borders, owners, policies, costs

    def master(self, title):
        if self.left() < 0.25:
            return False
        problem = self.problem
        borders, owners, policies, costs = self.table()
        selectors = sparse.csc_matrix((np.ones(len(owners)), (owners, np.arange(len(owners)))), shape=(problem.count, len(owners)))
        resource = np.zeros((6, len(owners)), dtype=np.int32)
        for depth in range(6):
            resource[problem.seasons[owners, depth], np.arange(len(owners))] += policies[:, depth]
        matrix = sparse.vstack((selectors, sparse.csc_matrix(resource / problem.tpu)), format="csc")
        result = self.solve_lp(borders, matrix, costs)
        if not result.success:
            log("Master stopped:", result.message)
            return False
        self.prices = -np.asarray(result.ineqlin.marginals)
        self.last_lp = (borders, owners, policies, costs, resource, result.x, result.fun)
        active = np.flatnonzero(result.x > 1e-8)
        active_counts = np.bincount(owners[active], minlength=problem.count)
        fractional = np.flatnonzero(active_counts > 1)
        log(title, f"master={result.fun / problem.num_profiles:.10f}", "columns", len(owners), "prices", self.prices.round(5).tolist(), "mixes", len(fractional))
        chosen = np.zeros((problem.count, 6), dtype=np.int32)
        chosen[owners[active]] = policies[active]
        chosen_cost = np.zeros(problem.count)
        chosen_cost[owners[active]] = costs[active]
        chosen[fractional] = 0
        chosen_cost[fractional] = 0
        residual = problem.pools - problem.load(chosen)
        if not len(fractional):
            if problem.feasible(chosen):
                self.save(chosen, chosen_cost.sum(), "Integral master")
            return True
        options = []
        for owner in fractional:
            local = active[owners[active] == owner]
            size = problem.sizes[owner]
            matrix = policies[local, :size]
            average = np.floor(result.x[local] @ matrix + 1e-7).astype(np.int32)
            minimum = matrix.min(axis=0)
            extra = np.array([average, minimum])
            extra_cost = problem.evaluate(np.array([owner]), extra[None, :, :])[0]
            self.add(np.array([owner]), extra[None, :, :], extra_cost[None, :])
            entries = {}
            for ticks_, value in zip(np.vstack((matrix, extra)), np.r_[costs[local], extra_cost]):
                resource_ = np.zeros(6, dtype=np.int32)
                resource_[problem.seasons[owner, :size]] = ticks_
                entries[tuple(ticks_)] = (float(value), resource_)
            options.append(sorted(entries.items(), key=lambda item: item[1][0]))
        best = None
        best_value = float("inf")
        for combination in itertools.product(*options):
            value = sum(entry[1][0] for entry in combination)
            if value < best_value and np.all(sum(entry[1][1] for entry in combination) <= residual):
                best = combination
                best_value = value
        if best is not None:
            for owner, entry in zip(fractional, best):
                chosen[owner, :problem.sizes[owner]] = entry[0]
            self.save(chosen, chosen_cost.sum() + best_value, "Rounded master")
        return True

    def solve_lp(self, borders, matrix, costs):
        problem = self.problem
        limit = min(45.0, max(0.2, self.left() * 0.6))
        if highs_core is not None:
            initial = self.lp_model is None
            if initial:
                model = highs_core._Highs()
                self.lp_model = model
                model.setOptionValue("output_flag", False)
                model.setOptionValue("threads", 1)
                model.setOptionValue("primal_feasibility_tolerance", 1e-8)
                model.setOptionValue("dual_feasibility_tolerance", 1e-8)
                model.setOptionValue("small_matrix_value", 1e-10)
                upper = np.r_[np.ones(problem.count), problem.pools / problem.tpu]
                lower = np.r_[np.ones(problem.count), np.full(6, -np.inf)]
                model.addRows(len(upper), lower, upper, 0, np.zeros(len(upper) + 1, dtype=np.int32),
                              np.empty(0, dtype=np.int32), np.empty(0))
            model = self.lp_model
            old_count = model.getNumCol()
            add = []
            for owner, indices in enumerate(self.lp_indices):
                first = borders[owner] + len(indices)
                end = borders[owner + 1]
                if end > first:
                    indices.extend(range(old_count + len(add), old_count + len(add) + end - first))
                    add.extend(range(first, end))
            if add:
                additions = matrix[:, add]
                model.addCols(len(add), costs[add], np.zeros(len(add)), np.full(len(add), np.inf), additions.nnz,
                              additions.indptr, additions.indices, additions.data)
            model.setOptionValue("time_limit", model.getRunTime() + limit)
            if initial or not model.getBasis().valid:
                model.setOptionValue("solver", "ipm")
            else:
                model.setOptionValue("solver", "simplex")
                model.setOptionValue("simplex_strategy", 4)
            model.run()
            status = model.getModelStatus()
            if status == highs_core.HighsModelStatus.kOptimal:
                solution = model.getSolution()
                ordering = np.fromiter(itertools.chain.from_iterable(self.lp_indices), dtype=np.int32, count=len(costs))
                weights = np.asarray(solution.col_value)[ordering]
                return SimpleNamespace(success=True, x=weights, fun=model.getObjectiveValue(),
                                       ineqlin=SimpleNamespace(marginals=np.array(solution.row_dual[-6:])))
            return SimpleNamespace(success=False, message=str(status))
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            return linprog(costs, A_eq=matrix[:problem.count], b_eq=np.ones(problem.count),
                           A_ub=matrix[problem.count:], b_ub=problem.pools / problem.tpu,
                           method="highs-ipm", options={"threads": 1, "time_limit": limit, "dual_feasibility_tolerance": 1e-8,
                                                         "primal_feasibility_tolerance": 1e-8, "ipm_optimality_tolerance": 1e-9})

    def start_policy(self, group_ids, prices):
        size = int(self.problem.sizes[group_ids[0]])
        policy = np.empty((len(group_ids), size), dtype=np.int32)
        costs = np.empty(len(group_ids))
        for row, owner in enumerate(group_ids):
            pool = self.columns[owner]
            states = np.asarray(list(pool), dtype=np.int32)
            values = np.fromiter(pool.values(), dtype=np.float64, count=len(pool))
            best = np.argmin(values + states @ prices[row])
            policy[row] = states[best]
            costs[row] = values[best]
        return policy, costs

    def project(self, policies):
        width = self.problem.span
        upper = self.problem.upper
        np.clip(policies, 0, upper, out=policies)
        minimum = policies.min(axis=-1, keepdims=True)
        maximum = policies.max(axis=-1, keepdims=True)
        lower = (minimum + maximum - width) // 2
        np.clip(policies, lower, lower + width, out=policies)
        return policies

    def directions(self, size, mode):
        eye = np.eye(size, dtype=np.int32)
        uniform = np.ones((1, size), dtype=np.int32)
        if mode == "basic" and size >= 4:
            patterns = np.concatenate((eye, uniform - eye, uniform))
        else:
            numbers = np.arange(1, 1 << size, dtype=np.int32)
            patterns = (numbers[:, None] >> np.arange(size, dtype=np.int32)) & 1
        if mode == "mixed":
            signed = np.array(list(itertools.product((-1, 0, 1), repeat=size)), dtype=np.int32)
            return signed[np.any(signed != 0, axis=1)]
        return np.concatenate((patterns, -patterns))

    def moves(self, policy, directions, step, repair):
        problem = self.problem
        policies = np.clip(policy[:, None, :] + step * directions[None, :, :], 0, problem.upper)
        if repair == "center":
            return self.project(policies)
        if repair == "push":
            positives = np.all(directions >= 0, axis=1)
            positives = positives[None, :, None]
            low = policies.min(axis=-1, keepdims=True)
            high = policies.max(axis=-1, keepdims=True)
            return np.where(positives, np.maximum(policies, high - problem.span), np.minimum(policies, low + problem.span))
        return policies

    def local(self, group_ids, policy, costs, prices, steps, mode, hops, repair="push"):
        problem = self.problem
        size = policy.shape[1]
        directions = self.directions(size, mode)
        current = costs + np.sum(policy * prices, axis=1)
        for step in steps:
            active = np.arange(len(group_ids))
            for iteration in range(hops):
                if self.left() < 0 or not len(active):
                    return policy, costs
                candidates = self.moves(policy[active], directions, step, repair)
                values = problem.evaluate(group_ids[active], candidates)
                adjusted = values + np.einsum("abj,aj->ab", candidates, prices[active])
                choices = adjusted.argmin(axis=1)
                rows = np.arange(len(active))
                improvement = adjusted[rows, choices] < current[active] - 8e-10
                active = active[improvement]
                picks = choices[improvement]
                changes = rows[improvement]
                policy[active] = candidates[changes, picks]
                costs[active] = values[changes, picks]
                current[active] = adjusted[changes, picks]
        return policy, costs

    def search(self, prices, steps, mode="basic", hops=4, random_seeds=0, repair="push"):
        problem = self.problem
        for size, group_ids in problem.by_size.items():
            if self.left() < 0:
                break
            local_prices = prices[problem.seasons[group_ids, :size]] / problem.tpu
            policy, costs = self.start_policy(group_ids, local_prices)
            if random_seeds:
                perturbed, values = self.perturb(group_ids, policy, costs, local_prices, random_seeds)
                self.add(group_ids, perturbed[:, None], values[:, None])
                policy, costs = self.start_policy(group_ids, local_prices)
            policy, costs = self.local(group_ids, policy, costs, local_prices, steps, mode, hops, repair)
            self.add(group_ids, policy[:, None], costs[:, None])

    def perturb(self, group_ids, policy, costs, prices, nseeds):
        problem = self.problem
        size = policy.shape[1]
        count = len(group_ids)
        strength = self.rng.choice([4, 9, 17, 30, 52, 80, 140], size=(count, nseeds, 1))
        changes = (self.rng.standard_normal((count, nseeds, size)) * strength).astype(np.int32)
        common = (self.rng.standard_normal((count, nseeds, 1)) * strength).astype(np.int32)
        candidates = self.project(policy[:, None, :] + changes + common)
        values = problem.evaluate(group_ids, candidates)
        adjusted = values + np.einsum("abj,aj->ab", candidates, prices)
        baseline = costs + np.sum(policy * prices, axis=1)
        arg = adjusted.argmin(axis=1)
        rows = np.arange(count)
        improve = adjusted[rows, arg] < baseline
        policy = np.where(improve[:, None], candidates[rows, arg], policy)
        costs = np.where(improve, values[rows, arg], costs)
        return policy, costs

    def lattice(self, sizes=None, finer=False, seconds=None):
        problem = self.problem
        cutoff = self.stop - 13
        if seconds is not None:
            cutoff = min(cutoff, time.monotonic() + seconds)
        for size, all_groups in problem.by_size.items():
            if sizes is not None and size not in sizes:
                continue
            if time.monotonic() >= cutoff:
                break
            prices = self.prices.copy()
            step = ({2: 5, 3: 10, 4: 20, 5: 25, 6: 33} if finer else
                    {2: 10, 3: 20, 4: 25, 5: 50, 6: 50})[size]
            offsets = np.array(list(itertools.product(range(0, problem.span + 1, step), repeat=size)), dtype=np.int32)
            offsets = offsets[offsets.min(axis=1) == 0]
            if finer and step == 33:
                offsets[offsets == 99] = 100
            levels = np.arange(step // 2 if finer else 0, problem.upper + 1, step, dtype=np.int32)
            levels = np.unique(np.r_[0, levels, problem.upper])
            tile_size = 4 * step
            tiles = (problem.upper // tile_size) + 1
            pattern_tiles = []
            for tile in range(tiles):
                selected_levels = levels[(levels // tile_size) == tile]
                patterns = (selected_levels[:, None, None] + offsets[None, :, :]).reshape(-1, size)
                pattern_tiles.append(patterns[patterns.max(axis=1) <= problem.upper])
            local_prices = prices[problem.seasons[all_groups, :size]] / problem.tpu
            reference, reference_cost = self.start_policy(all_groups, local_prices)
            reference_score = reference_cost + np.einsum('ij,ij->i', reference, local_prices)
            cells = np.repeat(all_groups, tiles)
            floors = np.tile(np.arange(tiles, dtype=np.int32) * tile_size, len(all_groups))
            extent = np.broadcast_to(floors[:, None], (len(cells), size))
            limits = np.minimum(problem.upper, extent + tile_size - 1 + problem.span)
            eligible = (extent * np.repeat(local_prices, tiles, axis=0)).sum(axis=1) < np.repeat(reference_score + 3.2, tiles)
            active = np.flatnonzero(eligible)
            for first in range(0, len(active), 1300):
                if time.monotonic() >= cutoff:
                    break
                index = active[first:first + 1300]
                bound = problem.box_lower(cells[index], extent[index], limits[index], local_prices[index // tiles] * problem.tpu)
                eligible[index] = bound < reference_score[index // tiles] + 3.2
            eligible = eligible.reshape(len(all_groups), tiles)
            winners = []
            best_costs = []
            done = 0
            nbest = 5 if size >= 4 else 4
            for group_index, owner in enumerate(all_groups):
                if time.monotonic() >= cutoff:
                    break
                centers = np.broadcast_to(reference[group_index], (nbest, size)).copy()
                values = np.full(nbest, reference_cost[group_index])
                if np.any(eligible[group_index]):
                    patterns = np.concatenate([pattern_tiles[tile] for tile in np.flatnonzero(eligible[group_index])])
                    if len(patterns):
                        costs = problem.evaluate(np.array([owner]), patterns[None, :, :])[0]
                        scores = costs + np.einsum('ij,j->i', patterns, local_prices[group_index])
                        for rank in range(nbest):
                            pick = np.argmin(scores)
                            if scores[pick] > reference_score[group_index] + max(4.0, 7.0 - rank):
                                break
                            centers[rank], values[rank] = patterns[pick], costs[pick]
                            nearby = np.max(np.abs(patterns - patterns[pick]), axis=1) <= max(22, step)
                            scores[nearby] = np.inf
                winners.append(centers)
                best_costs.append(values)
                done += 1
            if not done:
                break
            group_ids = all_groups[:done]
            local_prices = local_prices[:done]
            winners = np.array(winners)
            best_costs = np.array(best_costs)
            self.add(group_ids, winners, best_costs)
            reference = reference[:done]
            reference_score = reference_score[:done]
            for rank in range(nbest):
                policy = winners[:, rank, :].copy()
                costs = best_costs[:, rank].copy()
                score = costs + np.sum(policy * local_prices, axis=1)
                plausible = (score <= reference_score + max(3.0, 7.0 - rank)) & np.any(policy != reference, axis=1)
                if np.any(plausible) and time.monotonic() < cutoff:
                    refined, values = self.local(group_ids[plausible], policy[plausible], costs[plausible], local_prices[plausible],
                                                 [max(9, step // 2), 8, 3, 1], "full" if rank < 2 else "basic", 5)
                    self.add(group_ids[plausible], refined[:, None], values[:, None])
            self.master(f"Coarse global search: {done} groups of size {size}")

    def branch_columns(self, size, seconds, width, initial_step=96):
        """Search target boxes in parallel and keep strong feasible columns."""
        problem = self.problem
        cutoff = min(self.stop - 4, time.monotonic() + seconds)
        group_ids = problem.by_size[size]
        local_prices = self.prices[problem.seasons[group_ids, :size]]
        initial, initial_cost = self.start_policy(group_ids, local_prices / problem.tpu)
        best, costs = initial.copy(), initial_cost.copy()
        scores = costs + np.einsum('ij,ij->i', best, local_prices) / problem.tpu
        owners = np.arange(len(group_ids), dtype=np.int32)
        splits = 0
        boxes_seen = 0
        tolerance = 2.5e-6
        tile = np.arange(0, problem.upper + 1, initial_step, dtype=np.int32)
        owners = np.repeat(owners, len(tile))
        cap = np.tile(tile + initial_step - 1, len(group_ids))
        lo = np.broadcast_to((cap - initial_step + 1)[:, None], (len(owners), size)).copy()
        hi = np.broadcast_to(np.minimum(problem.upper, cap + problem.span)[:, None], lo.shape).copy()

        def record(owners_, targets_, raw_costs_, scores_):
            improved = scores_ < scores[owners_] - tolerance
            if not np.any(improved):
                return
            improving = np.flatnonzero(improved)
            order = improving[np.lexsort((scores_[improving], owners_[improving]))]
            selected = order[np.r_[True, owners_[order[1:]] != owners_[order[:-1]]]]
            index = owners_[selected]
            best[index] = targets_[selected]
            costs[index] = raw_costs_[selected]
            scores[index] = scores_[selected]

        while len(owners) and time.monotonic() < cutoff:
            lo = np.maximum(lo, lo.max(axis=1, keepdims=True) - problem.span)
            hi = np.minimum(hi, hi.min(axis=1, keepdims=True) + problem.span)
            valid = (lo.min(axis=1) <= cap) & np.all(lo <= hi, axis=1)
            valid &= np.sum(lo * local_prices[owners], axis=1) / problem.tpu < scores[owners] + tolerance
            lo, hi, owners, cap = lo[valid], hi[valid], owners[valid], cap[valid]
            if not len(owners):
                break
            scores_per_box = []
            scores_at_center = []
            for first in range(0, len(owners), 1500):
                if time.monotonic() >= cutoff:
                    break
                active = slice(first, first + 1500)
                il, iu, io, icap = lo[active], hi[active], owners[active], cap[active]
                profile_prices = local_prices[io]
                bounds = problem.box_lower(group_ids[io], il, iu, profile_prices)
                good = bounds < scores[io] - tolerance
                center_score = np.full(len(io), np.inf)
                if np.any(good):
                    coords = np.flatnonzero(good)
                    sublo, subhi, subcap = il[good], iu[good], icap[good]
                    center = (subhi + sublo) // 2
                    minimum_coordinate = np.argmin(center, axis=1)
                    lowerable = np.argmin(sublo, axis=1)
                    must_lower = center.min(axis=1) > subcap
                    minimum_coordinate[must_lower] = lowerable[must_lower]
                    row = np.arange(len(center))
                    center[row, minimum_coordinate] = np.minimum(center[row, minimum_coordinate], subcap)
                    minimum = np.maximum(center.min(axis=1), sublo.max(axis=1) - problem.span)
                    center = np.clip(center, minimum[:, None], minimum[:, None] + problem.span)
                    trial = problem.rollout_flat(group_ids[io[good]], center)
                    adjusted = trial + np.sum(profile_prices[good] * center, axis=1) / problem.tpu
                    center_score[coords] = adjusted
                    record(io[good], center, trial, adjusted)
                scores_per_box.append(bounds)
                scores_at_center.append(center_score)
                boxes_seen += len(io)
            if not scores_per_box or time.monotonic() >= cutoff:
                break
            lower_bound = np.concatenate(scores_per_box)
            sampled = np.concatenate(scores_at_center)
            difference = hi - lo
            useful = (lower_bound < scores[owners] - tolerance) & (difference.max(axis=1) > 0)
            eligible = np.flatnonzero(useful)
            if not len(eligible):
                break
            if width:
                blend = (1.0, 0.8, 0.58, 0.85)[splits % 4]
                priority = lower_bound[eligible] if blend == 1 else lower_bound[eligible] * blend + sampled[eligible] * (1 - blend)
                order = eligible[np.lexsort((priority, owners[eligible]))]
                rank = np.arange(len(order)) - np.maximum.accumulate(np.where(np.r_[True, owners[order[1:]] != owners[order[:-1]]], np.arange(len(order)), 0))
                eligible = order[rank < width]
            owners, lo, hi, cap = owners[eligible], lo[eligible], hi[eligible], cap[eligible]
            difference = difference[eligible]
            row = np.arange(len(owners))
            coordinate = (np.argmax(np.roll(difference, splits % size, axis=1), axis=1) - splits % size) % size
            mid = (lo[row, coordinate] + hi[row, coordinate]) // 2
            new_lo, new_hi = lo.copy(), hi.copy()
            new_lo[row, coordinate] = mid + 1
            new_hi[row, coordinate] = mid
            owners = np.repeat(owners, 2)
            cap = np.repeat(cap, 2)
            lo = np.stack((lo, new_lo), axis=1).reshape(-1, size)
            hi = np.stack((new_hi, hi), axis=1).reshape(-1, size)
            splits += 1
        change = np.any(best != initial, axis=1)
        if np.any(change):
            self.add(group_ids[change], best[change, None, :], costs[change, None])
            gained = np.sum((initial_cost[change] - costs[change]) +
                            np.sum((initial[change] - best[change]) * local_prices[change], axis=1) / problem.tpu)
        else:
            gained = 0.0
        log(f"Interval search size {size}: {boxes_seen} boxes, depth {splits}, {change.sum()} improved, gain {gained:.6f}")
        if np.any(change) and self.left() > 5:
            refined, refined_cost = self.local(group_ids[change], best[change], costs[change], local_prices[change] / problem.tpu,
                                              [10, 5, 2, 1], 'full', 5)
            self.add(group_ids[change], refined[:, None, :], refined_cost[:, None])
        return gained

    def coupled_columns(self, iteration, sizes=None, seconds=25):
        """Search coordinated lattice moves in both directions from multiple basins."""
        problem = self.problem
        cutoff = min(time.monotonic() + seconds, self.stop - 3)
        prices = self.prices.copy()
        gain = 0.0
        for size, group_ids in reversed(list(problem.by_size.items())):
            if sizes is not None and size not in sizes:
                continue
            for first in range(0, len(group_ids), 64):
                if time.monotonic() >= cutoff:
                    log(f"Coordinated moves pass {iteration + 1}: gain {gain:.6f}")
                    return
                owners = group_ids[first:first + 64]
                local_prices = prices[problem.seasons[owners, :size]] / problem.tpu
                reference, costs = self.start_policy(owners, local_prices)
                base = costs + np.sum(local_prices * reference, axis=1)
                result, values = self.local(owners, reference.copy(), costs.copy(), local_prices,
                                            ((26, 13, 6, 3, 1), (43, 19, 8, 3, 1), (17, 8, 4, 2, 1))[iteration % 3],
                                            'mixed', 3, repair='center')
                gain += np.sum(base - values - np.sum(local_prices * result, axis=1))
                self.add(owners, result[:, None, :], values[:, None])
                if iteration and time.monotonic() < cutoff:
                    strength = (18, 40, 65, 95)[iteration % 4]
                    alt = self.project(result[:, None, :] + self.rng.integers(-strength, strength + 1, size=(len(owners), 80, size)))
                    alt_cost = problem.evaluate(owners, alt)
                    adjusted = alt_cost + np.einsum('abj,aj->ab', alt, local_prices)
                    delta = np.abs(alt - result[:, None, :]).max(axis=2)
                    adjusted[delta < strength // 3] = np.inf
                    row = np.arange(len(owners))
                    selection = adjusted.argmin(axis=1)
                    good = adjusted[row, selection] < (values + np.sum(result * local_prices, axis=1) + 5)
                    if np.any(good):
                        proposals = alt[row[good], selection[good]]
                        proposal_costs = alt_cost[row[good], selection[good]]
                        better, objective = self.local(owners[good], proposals, proposal_costs, local_prices[good],
                                                       [max(5, strength // 3), 7, 3, 1], 'full', 4)
                        alternative = objective + np.sum(local_prices[good] * better, axis=1)
                        incumbent = values[good] + np.sum(local_prices[good] * result[good], axis=1)
                        gain += np.maximum(incumbent - alternative, 0).sum()
                        keep = alternative < incumbent + 0.12
                        self.add(owners[good][keep], better[keep, None, :], objective[keep, None])
        log(f"Coordinated moves pass {iteration + 1}: gain {gain:.6f}")

    def scan_lines(self, iteration):
        """Explore exact costs along longer feasible moves that local steps can miss."""
        problem = self.problem
        prices = self.prices.copy()
        for size, group_ids in problem.by_size.items():
            if self.left() < 8:
                break
            local_prices = prices[problem.seasons[group_ids, :size]] / problem.tpu
            base, base_cost = self.start_policy(group_ids, local_prices)
            unit = np.eye(size, dtype=np.int32)
            uniform = np.ones((1, size), dtype=np.int32)
            directions = np.vstack((unit, uniform - unit, uniform, unit - np.roll(unit, 1, axis=1)))
            if iteration % 2:
                directions = np.vstack((directions, unit + np.roll(unit, 1, axis=1)))
            scale = (3, 5, 8)[iteration % 3]
            displacements = np.arange(-22, 23, dtype=np.int32)
            displacements = displacements[displacements != 0] * scale
            moves = (directions[:, None, :] * displacements[None, :, None]).reshape(-1, size)
            for first in range(0, len(group_ids), 100):
                if self.left() < 8:
                    break
                section = slice(first, first + 100)
                seeds = base[section]
                costs = base_cost[section]
                section_prices = local_prices[section]
                trials = self.project(seeds[:, None, :] + moves[None, :, :])
                actual_cost = problem.evaluate(group_ids[section], trials)
                adjusted = actual_cost + np.einsum("abj,aj->ab", trials, section_prices)
                arg = adjusted.argmin(axis=1)
                rows = np.arange(len(seeds))
                improve = adjusted[rows, arg] < costs + np.sum(seeds * section_prices, axis=1) - 1e-9
                if np.any(improve):
                    owners = group_ids[section][improve]
                    chosen, values = self.local(owners, trials[rows, arg][improve], actual_cost[rows, arg][improve],
                                                section_prices[improve], [7, 3, 1], "full", 5)
                    self.add(owners, chosen[:, None], values[:, None])

    def basin_pass(self, iteration):
        problem = self.problem
        prices = self.prices.copy()
        intensity = (10, 24, 45, 80, 135)[iteration % 5]
        for size, group_ids in problem.by_size.items():
            if self.left() < 0.5:
                break
            local_prices = prices[problem.seasons[group_ids, :size]] / problem.tpu
            base, base_cost = self.start_policy(group_ids, local_prices)
            count = len(group_ids)
            nseeds = 54
            changes = self.rng.integers(-intensity, intensity + 1, size=(count, nseeds, size), dtype=np.int32)
            common = self.rng.integers(-intensity, intensity + 1, size=(count, nseeds, 1), dtype=np.int32)
            trials = self.project(base[:, None, :] + changes + common)
            values = problem.evaluate(group_ids, trials)
            adjusted = values + np.einsum("abj,aj->ab", trials, local_prices)
            adjusted[np.all(trials == base[:, None, :], axis=-1)] = np.inf
            choice = adjusted.argmin(axis=1)
            selected = trials[np.arange(count), choice]
            selected_cost = values[np.arange(count), choice]
            qualified = adjusted[np.arange(count), choice] < base_cost + np.sum(base * local_prices, axis=1) + 2.0 + intensity * 0.055
            if np.any(qualified):
                selected, selected_cost = self.local(group_ids[qualified], selected[qualified], selected_cost[qualified], local_prices[qualified],
                                                     [max(4, intensity // 4), 6, 2, 1], "basic", 5)
                final = selected_cost + np.sum(selected * local_prices[qualified], axis=1)
                keep = final < base_cost[qualified] + np.sum(base[qualified] * local_prices[qualified], axis=1) + 0.12
                self.add(group_ids[qualified][keep], selected[keep, None, :], selected_cost[keep, None])

    def neighbor_columns(self, extended=False):
        problem = self.problem
        prices = self.prices.copy()
        for size, group_ids in problem.by_size.items():
            if self.left() < 0.5:
                break
            local_prices = prices[problem.seasons[group_ids, :size]] / problem.tpu
            policy = self.best[group_ids, :size]
            if extended:
                directions = self.directions(size, "full")
                steps = (1, 3, 7, 14)
            else:
                directions = np.vstack((np.eye(size, dtype=np.int32), -np.eye(size, dtype=np.int32)))
                steps = (1, 3, 8)
            candidates = np.concatenate([self.moves(policy, directions, step, "push") for step in steps], axis=1)
            values = problem.evaluate(group_ids, candidates)
            base_values = problem.evaluate(group_ids, policy[:, None, :])[:, 0]
            difference = candidates - policy[:, None, :]
            adjusted = values - base_values[:, None] + np.einsum("abj,aj->ab", difference, local_prices)
            inactive = np.all(difference == 0, axis=2)
            adjusted[inactive] = np.inf
            chosen = np.zeros_like(inactive)
            for depth in range(size):
                for sign in (-1, 1):
                    filtered = np.where(sign * difference[:, :, depth] > 0, adjusted, np.inf)
                    for column in range(2 if extended else 1):
                        pick = filtered.argmin(axis=1)
                        row = np.arange(len(group_ids))
                        include = filtered[row, pick] < 0.18
                        chosen[row[include], pick[include]] = True
                        filtered[row, pick] = np.inf
            for owner, states, costs, selected in zip(group_ids, candidates, values, chosen):
                for state, value in zip(states[selected].tolist(), costs[selected].tolist()):
                    self.columns[owner][tuple(state)] = value

    def polish(self, seconds=12):
        if self.left() < 1:
            return
        problem = self.problem
        baseline = self.best.copy()
        baseline_costs = problem.eval_single(baseline)
        borders, owners, policies, costs = self.table()
        change = policies - baseline[owners]
        primary = costs - baseline_costs[owners]
        seasons = problem.seasons[owners]
        penalty = primary + np.sum(change * self.prices[seasons], axis=1) / problem.tpu
        penalties = np.minimum.reduceat(penalty, borders[:-1])
        additional = penalty - penalties[owners]
        incumbent_load = problem.load(baseline)
        slack = problem.pools - incumbent_load
        relaxation_gap = (-penalties.sum() + np.dot(self.prices, slack) / problem.tpu)
        if relaxation_gap < 5e-7:
            return
        admissible = np.any(change != 0, axis=1) & (additional <= relaxation_gap + 1e-6)
        options = np.flatnonzero(admissible)
        if not len(options):
            return
        adjusted = penalty[options]
        eligible = change[options]
        relevant_seasons = seasons[options]
        positive = np.zeros((len(options), 6), dtype=np.int32)
        for depth in range(6):
            positive[np.arange(len(options)), relevant_seasons[:, depth]] += eligible[:, depth]
        selected = set(options[adjusted < -2e-8].tolist())
        core = min(len(options), 340)
        if core:
            selected.update(options[np.argpartition(adjusted, core - 1)[:core]].tolist())
        for season in range(6):
            for sign in (-1, 1):
                moves = sign * positive[:, season]
                for low, high, limit in ((1, 1, 28), (2, 4, 24), (5, 14, 22), (15, 48, 20), (49, 2500, 18)):
                    subset = np.flatnonzero((moves >= low) & (moves <= high))
                    if len(subset) > limit:
                        ranking = adjusted[subset] / np.sqrt(moves[subset])
                        subset = subset[np.argpartition(ranking, limit - 1)[:limit]]
                    selected.update(options[subset].tolist())
        selected = np.array(sorted(selected), dtype=np.int32)
        if len(selected) > 1930:
            best = np.argpartition(penalty[selected], 1929)[:1930]
            selected = selected[best]
        affected, position = np.unique(owners[selected], return_inverse=True)
        indicator = sparse.csc_matrix((np.ones(len(selected)), (position, np.arange(len(selected)))), shape=(len(affected), len(selected)))
        resource = np.zeros((6, len(selected)), dtype=np.float64)
        for depth in range(6):
            resource[seasons[selected, depth], np.arange(len(selected))] += change[selected, depth]
        matrix = sparse.vstack((indicator, sparse.csc_matrix(resource)), format="csc")
        limits = np.r_[np.ones(len(affected)), slack]
        objective = primary[selected]
        limit = max(0.2, min(seconds, self.left() * 0.85))
        values = None
        try:
            import gurobipy as gp
            with gp.Env(empty=True) as environment:
                environment.setParam("OutputFlag", 0)
                environment.start()
                with gp.Model(env=environment) as model:
                    model.Params.Threads = 1
                    model.Params.TimeLimit = limit
                    model.Params.MIPGap = 1e-7
                    model.Params.MIPGapAbs = 1e-7
                    variables = model.addMVar(len(selected), vtype=gp.GRB.BINARY, obj=objective)
                    variables.Start = np.zeros(len(selected))
                    model.addMConstr(matrix.tocsr(), variables, "<", limits)
                    model.optimize()
                    if model.SolCount:
                        values = variables.X
        except (ImportError, RuntimeError, ValueError, AttributeError) as error:
            log("Alternative integer backend:", error)
        except Exception as error:
            log("Integer backend unavailable:", str(error))
        if values is None and self.left() > 0.9:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", RuntimeWarning)
                result = milp(objective, integrality=np.ones(len(selected), dtype=np.uint8), bounds=Bounds(0, 1),
                              constraints=LinearConstraint(matrix, -np.inf, limits),
                              options={"threads": 1, "mip_rel_gap": 1e-6, "time_limit": min(limit, self.left() * 0.8)})
            values = result.x
        if values is not None:
            chosen = selected[np.asarray(values) > 0.5]
            modification = baseline.copy()
            modification[owners[chosen]] = policies[chosen]
            if problem.feasible(modification):
                self.save(modification, baseline_costs.sum() + primary[chosen].sum(), "Integer budget polish")

    def run(self):
        if not self.initialize():
            return
        self.master("Uniform columns")
        for stage in range(11):
            if self.left() < 1:
                break
            prices_before = self.prices.copy()
            if stage < 3:
                self.search(prices_before, [40, 16, 6, 2, 1], hops=5, random_seeds=18 if stage else 0)
            else:
                self.search(prices_before, [22, 8, 3, 1], "full", hops=5, random_seeds=30)
            if self.master(f"Price pass {stage + 1}") and stage >= 5 and np.max(np.abs(self.prices - prices_before)) < 0.007:
                break
        if self.left() > 50:
            self.lattice(seconds=max(32, min(115, self.left() * 0.37)))
            if self.left() > 9:
                self.search(self.prices, [20, 8, 3, 1], "full", hops=5)
                self.master("Post-lattice prices")
        if self.left() > 6:
            self.neighbor_columns()
            self.polish(min(12, self.left() / 3))
        if self.left() > 32:
            for size, limit, width in ((2, 7, 0), (3, 19, 50)):
                if size in self.problem.by_size and self.left() > limit + 9:
                    self.branch_columns(size, limit, width)
            self.master("Branch-refined prices")
        if self.left() > 46:
            self.coupled_columns(0, sizes=(4, 5, 6), seconds=min(24, self.left() * 0.22))
            self.master("Coordinated columns")
            self.polish(min(4, self.left() / 8))
        if self.left() > 90:
            self.lattice(sizes=(4, 5, 6), finer=True, seconds=min(140, self.left() * 0.46))
            if self.left() > 25:
                self.search(self.prices, [15, 6, 2, 1], "full", hops=5)
                self.master("Fine grid prices")
        for iteration in range(70):
            if self.left() < 12:
                break
            previous_cost = self.best_cost
            if iteration % 10 == 6 and self.left() > 44:
                self.coupled_columns(iteration // 10 + 1, sizes=(4, 5, 6), seconds=min(24, self.left() / 4))
            elif iteration % 9 == 3 and self.left() > 30:
                self.scan_lines(iteration // 9)
            elif iteration % 6 == 2:
                self.search(self.prices, [4, 2, 1], "mixed", hops=3, repair="center")
            else:
                self.basin_pass(iteration)
            self.master(f"Basin pass {iteration + 1}")
            if iteration % 5 == 4 and self.left() > 12:
                self.neighbor_columns(extended=iteration % 10 == 9)
                self.polish(min(17, self.left() / 5))
            if self.best_cost < previous_cost - 0.001:
                self.add_incumbent()
        if self.left() > 2:
            self.polish(min(30, self.left() * 0.8))


def main():
    instance_path, output_path = map(Path, sys.argv[1:])
    problem = Instance(instance_path)
    solver = Solver(problem, output_path, STARTED + SECONDS_LEFT)
    solver.run()
    if solver.best is not None:
        ticks = problem.flatten(solver.best)
        objective = problem.exact(ticks)
        log(f"Final exact objective: {objective:.12f} cents per scored visit")


if __name__ == "__main__":
    main()
