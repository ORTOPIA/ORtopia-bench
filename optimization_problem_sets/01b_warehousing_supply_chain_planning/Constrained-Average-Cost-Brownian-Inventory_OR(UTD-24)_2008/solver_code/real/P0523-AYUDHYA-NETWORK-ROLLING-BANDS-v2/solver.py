import hashlib
import itertools
import json
import os
import sys
import time
from pathlib import Path


START = time.monotonic()
SECONDS_LEFT = int(os.environ["ORTOPIA_SECONDS_LEFT"]) if __name__ == "__main__" else 3600
for library in ("OPENBLAS", "OMP", "MKL", "BLIS", "NUMEXPR"):
    os.environ[library + "_NUM_THREADS"] = "1"

import numpy as np
from scipy import sparse
from scipy.linalg import solveh_banded


HOLDING = 3000 / 73
FIXED = 1168
COUNTING = 300


def log_exprel_negative(argument, order):
    """Log of (1-exp(-z))/z and its derivatives for positive z."""
    small = argument < 0.25
    tail = np.exp(-argument)
    difference = -np.expm1(-argument)
    result = np.log(difference / argument)
    if not order:
        return result, None, None
    deriv = tail / difference - 1 / argument
    if order == 2:
        curvature = 1 / argument**2 - tail / difference**2
    else:
        curvature = None
    value = argument[small]
    square = value * value
    deriv[small] = -0.5 + value * (1/12 + square * (-1/720 + square * (
        1/30240 + square * (-1/1209600 + square / 47900160))))
    if order == 2:
        curvature[small] = 1/12 + square * (-1/240 + square * (
            1/6048 + square * (-1/172800 + square / 5322240)))
    return result, deriv, curvature


class Model:
    def __init__(self, data):
        reviews = data["reviews"]
        self.n = len(reviews)
        self.order = np.array(sorted(range(self.n), key=lambda ind: (reviews[ind][1], reviews[ind][0], ind)))
        self.scale = data["ticks_per_million"]
        self.change = self.scale**2 / data["change_divisor"]
        window = data["window"]
        self.ramps = np.array([data["inflow_ramp"], data["reset_ramp"], data["outflow_ramp"]])
        self.caps = np.array([data["caps"][reviews[ind][0]] for ind in self.order])
        moments = np.array([reviews[ind][2:] for ind in self.order], dtype=float)
        drift = moments[:, 0] / (1e8 * window)
        var = (moments[:, 1] - moments[:, 0]**2 / window) / (1e16 * (window - 1))
        self.drift = np.abs(drift)
        self.beta = 2 * self.drift / var
        self.sign = np.sign(drift)
        self.positive = drift > 0
        self.prev = np.full(self.n, -1, dtype=int)
        last = {}
        days = {}
        for ind, original in enumerate(self.order):
            branch, day = reviews[original][:2]
            self.prev[ind] = last.get(branch, -1)
            last[branch] = ind
            days.setdefault(day, []).append(ind)
        self.days = [np.array(indices) for indices in days.values()]
        self.pool = np.array([data["pool"][day] for day in days])
        self.day_of = np.repeat(np.arange(len(days)), [len(indices) for indices in self.days])
        self.right = np.flatnonzero(self.prev >= 0)
        self.left = self.prev[self.right]
        self.next = np.full(self.n, -1, dtype=int)
        self.next[self.left] = self.right
        self.vars = np.arange(3*self.n).reshape(-1, 3)

        size = 3*self.n
        self.width = max(3 * max(self.right - self.left, default=0),
                         max(3*len(indices)-2 for indices in self.days), 2)
        self.build_constraints()
        self.local_index = np.tril_indices(3)
        self.local_pos = self.bandpos(self.vars[:, self.local_index[0]], self.vars[:, self.local_index[1]])
        self.edge_pos = self.bandpos(self.vars[self.right], self.vars[self.left])
        self.transition_band = np.zeros((self.width+1, size))
        self.transition_band[0] = 2*self.change*np.repeat((self.prev >= 0).astype(int) + (self.next >= 0), 3)
        self.transition_band.ravel()[self.edge_pos] = -2*self.change

    def bandpos(self, row, col):
        return (row-col)*(3*self.n) + col

    def build_constraints(self):
        """Build A x <= b and a scatter map for its weighted Gram matrix."""
        row, column, coefficient, bound = [], [], [], []
        gram_pos, gram_row, gram_coefficient = [], [], []
        for columns, weights, bounds in self.inequality_groups():
            columns = np.asarray(columns, dtype=np.int32)
            weights = np.broadcast_to(weights, columns.shape)
            num, width = columns.shape
            rows = sum(len(arr) for arr in bound) + np.arange(num, dtype=np.int32)
            row.append(np.repeat(rows, width))
            column.append(columns.ravel())
            coefficient.append(weights.ravel())
            bound.append(np.broadcast_to(bounds, (num,)))
            first, second = np.tril_indices(width)
            positions = self.bandpos(np.maximum(columns[:, first], columns[:, second]),
                                     np.minimum(columns[:, first], columns[:, second]))
            gram_pos.append(positions.ravel())
            gram_row.append(np.repeat(rows, len(first)))
            gram_coefficient.append((weights[:, first]*weights[:, second]).ravel())
        self.matrix = sparse.csr_matrix((np.concatenate(coefficient), (np.concatenate(row), np.concatenate(column))),
                                        shape=(sum(len(arr) for arr in bound), 3*self.n))
        self.transpose = self.matrix.T.tocsr()
        self.bound_ticks = np.concatenate(bound).astype(np.int64)
        self.bound = self.bound_ticks / self.scale
        self.gram_pos = np.concatenate(gram_pos)
        self.gram_row = np.concatenate(gram_row)
        self.gram_coefficient = np.concatenate(gram_coefficient)

    def inequality_groups(self):
        yield self.vars[:, :1], -1, -1
        yield self.vars[:, :1], 1, self.caps[:, 0]
        yield self.vars[:, 2:], -1, -1
        yield self.vars[:, 2:], 1, self.caps[:, 1]
        yield self.vars[:, :2], [1, -1], 0
        yield self.vars[:, 1:], 1, self.caps[:, 2]
        for count in sorted({len(indices) for indices in self.days}):
            selected = [ind for ind, indices in enumerate(self.days) if len(indices) == count]
            yield np.array([self.vars[self.days[ind], 1:].ravel() for ind in selected]), 1, self.pool[selected]
        for axis, ramp in enumerate(self.ramps):
            indices = np.column_stack((self.vars[self.left, axis], self.vars[self.right, axis]))
            yield indices, [-1, 1], ramp
            yield indices, [1, -1], ramp

    def local(self, decisions, order=0, indices=None):
        drift, beta, sign, positive = self.drift, self.beta, self.sign, self.positive
        if indices is not None:
            drift, beta, sign, positive = (arr[indices] for arr in (drift, beta, sign, positive))
        extra_axes = (None,) * (decisions.ndim - drift.ndim - 1)
        if extra_axes:
            drift, beta, sign, positive = (arr[(...,) + extra_axes] for arr in (drift, beta, sign, positive))
        buy, reset, sell = np.moveaxis(decisions, -1, 0)
        e_buy, l_buy, k_buy = log_exprel_negative(beta*buy, order)
        e_sell, l_sell, k_sell = log_exprel_negative(beta*sell, order)
        center = reset + (sell-buy)/2
        delta = np.where(positive, beta*reset + e_buy - e_sell,
                         beta*(reset + sell-buy) + e_sell-e_buy)
        rate = np.exp(-delta) / (-np.expm1(-delta))
        buy_tariff = drift*FIXED/buy
        sell_tariff = drift*FIXED/sell
        factor = HOLDING*sign*center + buy_tariff + sell_tariff + COUNTING*drift
        base = np.where(positive, HOLDING*(reset + sell/2 - 1/beta) + sell_tariff + COUNTING*drift,
                        HOLDING*(buy/2 + 1/beta) + buy_tariff)
        value = base + factor*rate
        if order == 0:
            return value
        grad_delta = np.column_stack((beta*np.where(positive, l_buy, -1-l_buy), beta,
                                      beta*np.where(positive, -l_sell, 1+l_sell)))
        grad_factor = np.column_stack((-HOLDING*sign/2 - buy_tariff/buy,
                                       HOLDING*sign, HOLDING*sign/2 - sell_tariff/sell))
        grad_base = np.column_stack((np.where(positive, 0, HOLDING/2 - buy_tariff/buy), HOLDING*positive,
                                     np.where(positive, HOLDING/2 - sell_tariff/sell, 0)))
        deriv_rate = -rate*(1+rate)
        grad = grad_base + rate[:, None]*grad_factor + (factor*deriv_rate)[:, None]*grad_delta
        if order == 1:
            return value, grad
        second_rate = -deriv_rate*(1+2*rate)
        hess = (factor*second_rate)[:, None, None]*grad_delta[:, :, None]*grad_delta[:, None, :]
        cross = deriv_rate[:, None, None]*grad_factor[:, :, None]*grad_delta[:, None, :]
        hess += cross + cross.transpose(0, 2, 1)
        hess[:, 0, 0] += 2*buy_tariff/buy**2*(rate + ~positive) + factor*deriv_rate*sign*beta**2*k_buy
        hess[:, 2, 2] += 2*sell_tariff/sell**2*(rate + positive) - factor*deriv_rate*sign*beta**2*k_sell
        return value, grad, hess

    def objective(self, vector, order=0):
        vector = vector.reshape(-1, 3)
        local = self.local(vector, order)
        changes = vector[self.right] - vector[self.left]
        cost = self.change*np.sum(changes**2)
        if not order:
            return cost + local.sum()
        val, grad = local[:2]
        changes *= 2*self.change
        grad[self.right] += changes
        grad[self.left] -= changes
        return (cost + val.sum(), grad.ravel(), *local[2:])

    def feasible(self, integer):
        return np.all(self.matrix @ integer.ravel() <= self.bound_ticks)

    def start(self, span):
        cap_buy, cap_sell, cap_total = self.caps.T / self.scale
        buy = np.minimum(span[0], cap_buy * 0.8)
        reset = np.full(self.n, span[1])
        sell = np.minimum(span[2], cap_sell * 0.8)
        vector = np.column_stack((buy, reset, sell))
        minimum = 1 / self.scale
        anchor = np.broadcast_to([2*minimum, 4*minimum, 2*minimum], vector.shape)
        slack = self.bound - self.matrix @ anchor.ravel()
        assert np.all(slack > 0)
        direction = self.matrix @ (vector-anchor).ravel()
        increases = direction > 0
        if np.any(increases):
            fraction = min(1, 0.995*np.min(slack[increases] / direction[increases]))
            vector = anchor + fraction*(vector-anchor)
        return vector.ravel()


def continuous(model, initial, deadline, checkpoint):
    """Feasible damped Newton steps on a sequence of logarithmic barriers."""
    matrix, transpose = model.matrix, model.transpose
    size = len(initial)
    shape = (model.width+1, size)
    vector = initial.copy()
    for barrier in (10, 1.5, .2, .025, .003, .0004, .00005, .000006, .0000007, .00000008, .000000009):
        for iteration in range(55 if barrier == 10 else 36):
            if time.monotonic() >= deadline:
                return vector
            slack = model.bound - matrix @ vector
            value, grad, hess = model.objective(vector, 2)
            grad += transpose @ (barrier/slack)
            weights = barrier/slack**2
            band = np.bincount(model.gram_pos,
                               weights=weights[model.gram_row]*model.gram_coefficient,
                               minlength=np.prod(shape)).reshape(shape)
            band += model.transition_band
            base_diag = band[0].copy()
            for attempt in range(5):
                if attempt == 1:
                    eigen = np.linalg.eigvalsh(hess)[:, 0]
                    regularization = np.maximum(0, -eigen+0.002)
                elif attempt > 1:
                    regularization = regularization*10 + 0.1*10**(attempt-2)
                if attempt == 0:
                    band.ravel()[model.local_pos] += hess[:, model.local_index[0], model.local_index[1]]
                else:
                    band[0] = base_diag + (np.diagonal(hess, axis1=1, axis2=2) + regularization[:, None]).ravel()
                try:
                    step = solveh_banded(band, -grad, lower=True, check_finite=False)
                except np.linalg.LinAlgError:
                    continue
                if np.all(np.isfinite(step)):
                    break
            else:
                break
            slope = step @ grad
            if slope >= -max(1e-11, min(1e-6, barrier*2e-6))*model.n:
                break
            consumption = matrix @ step
            increasing = consumption > 0
            length = min(1.0, 0.995*np.min(slack[increasing]/consumption[increasing])) if increasing.any() else 1.0
            for _ in range(35):
                trial = vector + length*step
                new_slack = model.bound - matrix @ trial
                if np.all(new_slack > 0):
                    value_diff = model.objective(trial) - value - barrier*np.sum(np.log(new_slack/slack))
                    if value_diff <= 0.02*length*slope + 1e-9:
                        vector = trial
                        break
                length *= 0.5
            else:
                break
        checkpoint(np.floor(vector.reshape(-1, 3)*model.scale + 1e-10).astype(np.int64))
        print(f"barrier {barrier:g}, steps {iteration+1}, relaxation {model.objective(vector)/model.n:.10f}", file=sys.stderr)
    return vector


def revision_options(model, integer, indices, offsets, skip_prev=False, skip_next=False):
    """Costs of a small tick neighborhood, with external transitions fixed."""
    current = integer[indices]
    choices = current[..., None, :] + offsets
    buy, reset, sell = np.moveaxis(choices, -1, 0)
    buy_cap, sell_cap, total_cap = np.moveaxis(model.caps[indices], -1, 0)
    valid = (buy >= 1) & (sell >= 1) & (buy <= reset)
    valid &= (buy <= buy_cap[..., None]) & (sell <= sell_cap[..., None])
    valid &= reset + sell <= total_cap[..., None]
    costs = np.zeros_like(buy, dtype=float)
    for skip, adjacency in ((skip_prev, model.prev), (skip_next, model.next)):
        if skip:
            continue
        neighbor = adjacency[indices]
        active = (neighbor >= 0)[..., None]
        existing = current - integer[neighbor]
        moves = choices - integer[neighbor][..., None, :]
        valid &= ~active | np.all(np.abs(moves) <= model.ramps, axis=-1)
        costs += (model.change / model.scale**2)*active*np.sum(
            offsets * (2*existing[..., None, :] + offsets), axis=-1)
    safe_choices = np.where(valid[..., None], choices, current[..., None, :])
    costs += model.local(safe_choices/model.scale, indices=indices)
    costs -= model.local(current/model.scale, indices=indices)[..., None]
    costs[~valid] = np.inf
    return choices, costs


def block_revision(model, integer, blocks, offsets, offset_groups):
    """Optimize independent blocks of one or two dates by reserve-budget DP."""
    batch, dates, branches = blocks.shape
    width = len(offset_groups)
    shift = (width-1)//2
    option_shape = (batch, branches) + (width,)*dates
    option_costs = np.empty(option_shape)
    option_indices = np.empty(option_shape + (dates,), dtype=np.int8)
    if dates == 1:
        choices, costs = revision_options(model, integer, blocks[:, 0], offsets)
        for group, selected in enumerate(offset_groups):
            subcost = costs[..., selected]
            best = subcost.argmin(axis=-1)
            option_costs[..., group] = np.take_along_axis(subcost, best[..., None], axis=-1)[..., 0]
            option_indices[..., group, 0] = selected[best]
    else:
        first = blocks[:, 0]
        second = blocks[:, 1]
        _, first_cost = revision_options(model, integer, first, offsets, skip_next=True)
        _, second_cost = revision_options(model, integer, second, offsets, skip_prev=True)
        existing = (integer[second]-integer[first])[..., None, None, :]
        change = offsets[None, :, :] - offsets[:, None, :]
        pair_costs = first_cost[..., :, None] + second_cost[..., None, :]
        pair_costs += (model.change / model.scale**2)*np.sum(change*(2*existing+change), axis=-1)
        pair_costs[~np.all(np.abs(existing+change) <= model.ramps, axis=-1)] = np.inf
        for (group1, selected1), (group2, selected2) in itertools.product(enumerate(offset_groups), repeat=2):
            subcost = pair_costs[..., selected1[:, None], selected2].reshape(batch, branches, -1)
            best = subcost.argmin(axis=-1)
            option_costs[..., group1, group2] = np.take_along_axis(subcost, best[..., None], axis=-1)[..., 0]
            option_indices[..., group1, group2, 0] = selected1[best//len(selected2)]
            option_indices[..., group1, group2, 1] = selected2[best%len(selected2)]

    states = list(itertools.product(range(width), repeat=dates))
    cost = np.zeros((batch,) + (1,)*dates)
    history = []
    for branch in range(branches):
        previous_width = cost.shape[1]
        next_width = previous_width + width - 1
        new_cost = np.full((batch,) + (next_width,)*dates, np.inf)
        back = np.zeros(new_cost.shape, dtype=np.int8)
        for code, state in enumerate(states):
            target = (slice(None),) + tuple(slice(pos, pos+previous_width) for pos in state)
            addition = option_costs[(slice(None), branch) + state].reshape((-1,) + (1,)*dates)
            proposal = cost + addition
            better = proposal < new_cost[target]
            np.copyto(new_cost[target], proposal, where=better)
            np.copyto(back[target], code, where=better)
        cost = new_cost
        history.append(back)

    slack = model.pool[model.day_of[blocks[..., 0]]] - integer[blocks, 1:].sum(axis=(2, 3))
    for dimension, coordinates in enumerate(np.ogrid[(slice(next_width),)*dates]):
        capacity = (slack[:, dimension] + branches*shift).reshape((-1,) + (1,)*dates)
        np.copyto(cost, np.inf, where=coordinates[None, ...] > capacity)
    flat = cost.reshape(batch, -1)
    target = flat.argmin(axis=1)
    row = np.flatnonzero(flat[np.arange(batch), target] < -1e-10)
    indices = np.array(np.unravel_index(target[row], cost.shape[1:])).T
    states = np.array(states)
    for branch in range(branches-1, -1, -1):
        step = states[history[branch][(row,) + tuple(indices.T)]]
        move = option_indices[(row, branch) + tuple(step.T)]
        integer[blocks[row, :, branch]] += offsets[move]
        indices -= step
    return len(row)


def polish(model, initial, deadline, checkpoint):
    integer = initial.copy()
    offsets = np.array(list(itertools.product((0, -1, 1), repeat=3)))
    reserve_change = offsets[:, 1:].sum(axis=1)
    offset_groups = [np.flatnonzero(reserve_change == change) for change in range(-2, 3)]
    max_gap = int(max(model.day_of[model.right] - model.day_of[model.left], default=1))
    for dates, sweeps in ((1, 9), (2, 12), (1, 4)):
        period = max_gap + dates
        groups = {}
        for day in range(len(model.days) - dates + 1):
            first = model.days[day]
            if dates == 2:
                second = model.days[day+1]
                if second.shape != first.shape or not np.array_equal(model.prev[second], first):
                    continue
                block = [first, second]
            else:
                block = [first]
            groups.setdefault((day % period, len(first)), []).append(block)
        batches = [np.asarray(blocks[start:start+80]) for _, blocks in sorted(groups.items())
                   for start in range(0, len(blocks), 80)]
        for _ in range(sweeps):
            changes = 0
            for blocks in batches:
                if time.monotonic() >= deadline:
                    checkpoint(integer)
                    return
                changes += block_revision(model, integer, blocks, offsets, offset_groups)
            if not changes:
                break
            checkpoint(integer)


def branch_grid(model):
    """Place a branch's reviews in a column, preserving missing dates."""
    first = np.flatnonzero(model.prev < 0)
    grid = np.full((len(model.days), len(first)), -1, dtype=int)
    for branch, row in enumerate(first):
        while row >= 0:
            grid[model.day_of[row], branch] = row
            row = model.next[row]
    return grid


def chain_move(model, integer, grid, dates, offsets):
    """Optimize a few branches jointly by min-plus dynamic programming."""
    days, branches = grid.shape
    present = grid >= 0
    centers = integer[grid]
    choices = centers[..., None, :] + offsets
    buy, reset, sell = np.moveaxis(choices, -1, 0)
    ucap, dcap, mcap = np.moveaxis(model.caps[grid], -1, 0)
    valid = ((buy >= 1) & (buy <= reset) & (buy <= ucap[..., None]) &
             (sell >= 1) & (sell <= dcap[..., None]) & (reset+sell <= mcap[..., None]))
    values = model.local(np.where(valid[..., None], choices, centers[..., None, :])/model.scale, indices=grid)
    values -= model.local(centers/model.scale, indices=grid)[..., None]
    values[~valid] = np.inf
    values[~present] = 0
    edge_cost = model.change / model.scale**2
    prev, following = model.prev[grid], model.next[grid]
    has_edge = present & (prev >= 0)
    first_day, last_day = model.day_of[list(dates)]
    joins = has_edge & (model.day_of[prev] >= first_day)
    for adjacent, is_boundary in ((prev, has_edge & ~joins),
                                  (following, present & (following >= 0) & (model.day_of[following] > last_day))):
        difference = (centers - integer[adjacent])[..., None, :]
        values += edge_cost*np.sum(offsets*(2*difference+offsets), axis=-1)*is_boundary[..., None]
        values[np.any(np.abs(difference+offsets) > model.ramps, axis=-1) & is_boundary[..., None]] = np.inf

    width = len(offsets)
    shape = (width,)*branches
    delta = (offsets[None, :, :] - offsets[:, None, :])
    existing = (centers - integer[prev])[..., None, None, :]
    transition = edge_cost*np.sum(delta*(2*existing+delta), axis=-1)
    transition[np.any(np.abs(existing+delta) > model.ramps, axis=-1)] = np.inf
    local_shape = [tuple(width if index == axis else 1 for index in range(branches)) for axis in range(branches)]
    reserve = offsets[:, 1:].sum(axis=1)
    capacity = model.pool[first_day:last_day+1] - np.add.reduceat(integer[:, 1:].sum(axis=1),
                                                               [day[0] for day in model.days])[first_day:last_day+1]
    allowed = {}
    for pattern in set(map(tuple, present)):
        used = sum(reserve.reshape(local_shape[axis]) for axis, on in enumerate(pattern) if on)
        allowed[pattern] = used
    state = np.zeros(shape)
    trace = np.empty((days, branches)+shape, dtype=np.int8)
    for day in range(days):
        for axis in range(branches):
            if joins[day, axis]:
                reduced = np.moveaxis(state, axis, -1)[..., :, None] + transition[day, axis]
                selected = reduced.argmin(axis=-2)
                state = np.moveaxis(np.take_along_axis(reduced, selected[..., None, :], axis=-2)[..., 0, :], -1, axis)
                trace[day, axis] = np.moveaxis(selected, -1, axis)
            state += values[day, axis].reshape(local_shape[axis])
        np.copyto(state, np.inf, where=allowed[tuple(present[day])] > capacity[day])
    end = np.unravel_index(state.argmin(), shape)
    improvement = -state[end]
    if improvement <= 1e-9:
        return 0.0
    current = list(end)
    for day in range(days-1, -1, -1):
        integer[grid[day, present[day]]] += offsets[np.asarray(current)[present[day]]]
        for axis in range(branches-1, -1, -1):
            if joins[day, axis]:
                current[axis] = trace[(day, axis)+tuple(current)]
    return improvement


def chain_polish(model, integer, grid, deadline, checkpoint, rng, kind, window=0):
    """Search branch pairs, or triples in a smaller per-branch domain."""
    integer = integer.copy()
    axes = list(itertools.combinations(range(3), 2))
    if kind == 'pair':
        branches = 2
        offsets = np.array(list(itertools.product((0, -1, 1), repeat=3)))
    else:
        branches = 3
    groups = list(itertools.combinations(range(grid.shape[1]), branches))
    rng.shuffle(groups)
    recorded = gained = 0.0
    for count, group in enumerate(groups):
        if kind == 'triple':
            offsets = np.zeros((9, 3), dtype=int)
            offsets[:, axes[int(rng.integers(len(axes)))]] = list(itertools.product((0, -1, 1), repeat=2))
        if window:
            phase = int(rng.integers(window))
            windows = list(zip(range(-phase, len(grid), window), range(window-phase, len(grid)+window, window)))
            rng.shuffle(windows)
        else:
            windows = [(0, len(grid))]
        for start, stop in windows:
            if time.monotonic() >= deadline:
                checkpoint(integer)
                return gained
            start, stop = max(0, start), min(stop, len(grid))
            dates = (model.days[start][0], model.days[stop-1][0])
            gained += chain_move(model, integer, grid[start:stop, group], dates, offsets)
        if count % 8 == 7 and gained > recorded:
            checkpoint(integer)
            recorded = gained
    checkpoint(integer)
    print(f'{kind} chain sweep: improvement {gained/model.n:.10f} THB/day', file=sys.stderr)
    return gained


def window_domains(model, integer, begin, end, unit_prices, offsets):
    """Price daily reserves and bound every row option by a branch-chain DP."""
    row_lo = model.days[begin][0]
    row_hi = model.days[end-1][-1] + 1
    rows = np.arange(row_lo, row_hi)
    centers = integer[rows]
    scaling = model.scale**2 / model.change
    moves = centers[:, None, :] + offsets
    buy, reset, sell = np.moveaxis(moves, -1, 0)
    ucap, dcap, mcap = model.caps[rows].T
    valid = ((buy >= 1) & (buy <= reset) & (buy <= ucap[:, None]) &
             (sell >= 1) & (sell <= dcap[:, None]) & (reset+sell <= mcap[:, None]))
    value = model.local(np.where(valid[..., None], moves, centers[:, None, :])/model.scale, indices=rows)
    value -= model.local(centers/model.scale, indices=rows)[:, None]
    value *= scaling
    value += unit_prices[model.day_of[rows], None]*offsets[:, 1:].sum(axis=1)
    previous = model.prev[rows]
    following = model.next[rows]
    left = (previous >= row_lo) & (previous < row_hi)
    right = (following >= row_lo) & (following < row_hi)
    for neighbor, inside in ((previous, left), (following, right)):
        connected = neighbor >= 0
        difference = (centers - integer[neighbor])[:, None, :]
        value += np.sum(offsets*(2*difference+offsets), axis=-1)*connected[:, None]
        valid &= ~(connected & ~inside)[:, None] | np.all(np.abs(difference+offsets) <= model.ramps, axis=-1)
    value[~valid] = np.inf
    width = len(offsets)
    cross = -2*(offsets @ offsets.T).astype(float)
    delta = offsets[None, :, :] - offsets[:, None, :]
    transition = {}
    tail = np.zeros_like(value)
    for index in np.flatnonzero(left):
        diff = centers[index] - integer[previous[index]]
        if np.any(np.abs(diff) + np.ptp(offsets, axis=0) > model.ramps):
            transition[index] = np.where(np.all(np.abs(diff+delta) <= model.ramps, axis=-1), cross, np.inf)
        tail[index] = np.min((value[previous[index]-row_lo]+tail[previous[index]-row_lo])[:, None] +
                             transition.get(index, cross), axis=0)
    head = np.zeros_like(value)
    for index in np.flatnonzero(right)[::-1]:
        successor = following[index] - row_lo
        head[index] = np.min((value[successor]+head[successor])[None, :] + transition.get(successor, cross), axis=1)
    marginals = value + head + tail
    minimum = marginals.min(axis=1)
    slack = np.array([model.pool[day] - integer[model.days[day], 1:].sum() for day in range(begin, end)])
    correction = unit_prices[begin:end] @ slack
    lower_bound = minimum[~left].sum() - correction
    if lower_bound >= -1e-5:
        return None
    use = marginals - minimum[:, None] + lower_bound <= 1e-4
    assert np.all(use[:, 0]) and np.all(offsets[0] == 0) and use.shape == (len(rows), width)
    return rows, value, use, previous, left, slack


def solve_window(model, integer, begin, end, prices, offsets, deadline, env, gp):
    domains = window_domains(model, integer, begin, end, prices, offsets)
    if domains is None:
        return 0.0
    rows, costs, use, previous, interior, slack = domains
    available = [offsets[selected] for selected in use]
    mins = np.array([moves.min(axis=0) for moves in available])
    maxs = np.array([moves.max(axis=0) for moves in available])
    widths = maxs-mins
    complexity = 2*sum(np.dot(widths[index], widths[previous[index]-rows[0]]) for index in np.flatnonzero(interior))
    if use.sum() + widths.sum() + complexity/2 + len(slack) > 1950 or complexity + widths.sum()*2 + len(rows) + len(slack) > 1950:
        if end-begin <= 1:
            return 0.0
        middle = (begin+end)//2
        return (solve_window(model, integer, begin, middle, prices, offsets, deadline, env, gp) +
                solve_window(model, integer, middle, end, prices, offsets, deadline, env, gp))
    if deadline <= time.monotonic():
        return 0.0
    with gp.Model(env=env) as mip:
        mip.Params.Threads = 2 if end-begin >= 10 else 1
        mip.Params.MIPGapAbs = 0.00005
        mip.Params.MIPGap = 0.0
        mip.Params.IntegralityFocus = 1
        effective = costs.copy()
        for index in np.flatnonzero(interior):
            predecessor = previous[index] - rows[0]
            effective[index] -= 2*((offsets-mins[index]) @ mins[predecessor]) + mins[index] @ mins[predecessor]
            effective[predecessor] -= 2*((offsets-mins[predecessor]) @ mins[index]) + mins[index] @ mins[predecessor]
        bit_vars, bits = [], []
        reserve_totals = [gp.LinExpr() for _ in range(end-begin)]
        for index, moves in enumerate(available):
            selected = use[index]
            vars_here = mip.addVars(len(moves), ub=1, obj=effective[index, selected])
            response = list(vars_here.values())
            mip.addConstr(gp.quicksum(response) == 1)
            for case, move in enumerate(moves):
                response[case].Start = float(np.all(move == 0))
            indicators = []
            for axis in range(3):
                thresholds = np.unique(moves[:, axis])[1:]
                steps = np.diff(np.unique(moves[:, axis]))
                active = []
                for threshold, step in zip(thresholds, steps):
                    indicator = mip.addVar(vtype=gp.GRB.BINARY)
                    indicator.Start = int(threshold <= 0)
                    mip.addConstr(indicator == gp.quicksum(response[case] for case in np.flatnonzero(moves[:, axis] >= threshold)))
                    active.append((int(step), indicator, int(threshold <= 0)))
                indicators.append(active)
            bit_vars.append(indicators)
            bits.append(response)
            reserve_totals[model.day_of[rows[index]]-begin] += int(mins[index, 1:].sum()) + gp.quicksum(
                step*var for axis in (1, 2) for step, var, _ in indicators[axis])
        for day, room in enumerate(slack):
            excess = mip.addVar(ub=room+max(0, -reserve_totals[day].getConstant()), obj=prices[begin+day])
            excess.Start = int(room)
            mip.addConstr(reserve_totals[day] + excess == room)
        for index in np.flatnonzero(interior):
            predecessor = previous[index] - rows[0]
            difference = integer[rows[index]]-integer[previous[index]]
            for axis in range(3):
                for step1, flag1, start1 in bit_vars[index][axis]:
                    for step2, flag2, start2 in bit_vars[predecessor][axis]:
                        cross = mip.addVar(ub=1, obj=-2*step1*step2)
                        cross.Start = start1*start2
                        mip.addConstr(cross <= flag1)
                        mip.addConstr(cross <= flag2)
                upper = difference[axis] + maxs[index, axis] - mins[predecessor, axis]
                lower = difference[axis] + mins[index, axis] - maxs[predecessor, axis]
                if upper > model.ramps[axis] or lower < -model.ramps[axis]:
                    movement = int(difference[axis] + mins[index, axis] - mins[predecessor, axis]) + gp.quicksum(
                        step*flag for step, flag, _ in bit_vars[index][axis]) - gp.quicksum(
                        step*flag for step, flag, _ in bit_vars[predecessor][axis])
                    if upper > model.ramps[axis]:
                        mip.addConstr(movement <= model.ramps[axis])
                    if lower < -model.ramps[axis]:
                        mip.addConstr(movement >= -model.ramps[axis])
        mip.Params.TimeLimit = max(0.001, deadline-time.monotonic())
        mip.optimize()
        if mip.SolCount == 0:
            return 0.0
        change = np.asarray([moves[np.argmax(mip.getAttr('X', response))] for moves, response in zip(available, bits)])
    old_cost = model.local(integer[rows]/model.scale, indices=rows)
    new_cost = model.local((integer[rows]+change)/model.scale, indices=rows)
    edge_rows = np.unique(np.concatenate((rows[previous >= 0], model.next[rows][model.next[rows] >= rows[-1]+1])))
    edge_old = integer[edge_rows]-integer[model.prev[edge_rows]]
    extended = np.zeros_like(integer)
    extended[rows] = change
    edge_new = edge_old + extended[edge_rows] - extended[model.prev[edge_rows]]
    improvement = np.sum(old_cost-new_cost) + (np.sum(edge_old**2)-np.sum(edge_new**2))*model.change/model.scale**2
    if improvement > 1e-8:
        candidate = integer + extended
        if model.feasible(candidate):
            integer[rows] = candidate[rows]
            return improvement
    return 0.0


def window_polish(model, integer, deadline, checkpoint, rng, prices, length, radius, phase, env, gp):
    integer = integer.copy()
    steps = [0] + list(range(-radius, 0)) + list(range(1, radius+1))
    offsets = np.array(list(itertools.product(steps, repeat=3)))
    starts = list(range(-phase, len(model.days), length))
    rng.shuffle(starts)
    gains = 0.0
    for count, start in enumerate(starts):
        now = time.monotonic()
        if now >= deadline:
            break
        gains += solve_window(model, integer, max(start, 0), min(start+length, len(model.days)),
                              prices, offsets, min(deadline, now+max(0.2, length*0.035)), env, gp)
        if count % 24 == 23:
            checkpoint(integer)
    checkpoint(integer)
    print(f'{length}-day MIP sweep (radius {radius}): improvement {gains/model.n:.10f} THB/day', file=sys.stderr)
    return gains


def refine(model, best, deadline, checkpoint, relaxed):
    rng = np.random.default_rng(8113)
    grid = branch_grid(model)
    chain_polish(model, best(), grid, deadline, checkpoint, rng, 'pair')
    if time.monotonic() >= deadline:
        return
    _, gradient = model.objective(relaxed, 1)
    gradient = gradient.reshape(-1, 3)
    prices = []
    for day in model.days:
        scalable = ((relaxed.reshape(-1, 3)[day, 1] - relaxed.reshape(-1, 3)[day, 0] > 0.002) &
                    (model.caps[day, 2]/model.scale - relaxed.reshape(-1, 3)[day, 1:].sum(axis=1) > 0.002))
        prices.append(max(0, -np.median(gradient[day[scalable] if scalable.any() else day, 1])))
    prices = np.array(prices)*model.scale/model.change
    try:
        import gurobipy as gp
    except ImportError:
        gp = None
    if gp is not None:
        try:
            with gp.Env(params={'OutputFlag': 0}) as env:
                stagnant = 0
                windows = ((6, 1, 0), (8, 1, 4), (10, 1, 7), (6, 2, 3), (12, 1, 3), (9, 2, 7),
                           (14, 1, 9), (8, 2, 1), (16, 1, 11), (11, 2, 4), (12, 1, 1), (8, 2, 5))
                for index, (length, radius, phase) in enumerate(windows):
                    if time.monotonic() >= deadline:
                        return
                    gained = window_polish(model, best(), deadline, checkpoint, rng, prices, length, radius, phase, env, gp)
                    if index in (1, 4, 8) and time.monotonic()+30 < deadline:
                        gained += chain_polish(model, best(), grid, deadline, checkpoint, rng, 'pair')
                    if index in (3, 7) and time.monotonic()+70 < deadline:
                        gained += chain_polish(model, best(), grid, deadline, checkpoint, rng, 'triple')
                    stagnant = stagnant+1 if gained < 0.000015 else 0
                    if stagnant >= 3:
                        break
        except (gp.GurobiError, OSError) as error:
            print(f'Optional MIP refinement unavailable: {error}', file=sys.stderr)
    if time.monotonic() < deadline:
        for kind in ('pair', 'triple', 'pair'):
            if time.monotonic() >= deadline:
                break
            chain_polish(model, best(), grid, deadline, checkpoint, rng, kind)


def solve(data, digest, output, deadline):
    model = Model(data)
    best_value = float('inf')
    best_integer = None

    def checkpoint(integer):
        nonlocal best_value, best_integer
        if not model.feasible(integer):
            return
        value = model.objective(integer / model.scale) / model.n
        if not np.isfinite(value) or value >= best_value:
            return
        best_value, best_integer = value, integer.copy()
        decisions = np.empty_like(integer)
        decisions[model.order] = integer
        decisions[:, 2] += decisions[:, 1]
        result = dict(problem_id=data['problem_id'], instance_id=data['instance_id'],
                      instance_sha256=digest, decisions=decisions.ravel().tolist())
        temporary = output.with_name(output.name + '.tmp')
        temporary.write_text(json.dumps(result, separators=(',', ':')) + '\n')
        os.replace(temporary, output)
        print(f"incumbent {value:.12f} THB/day", file=sys.stderr, flush=True)

    initial = model.start((1.1, 2.8, 2.6))
    checkpoint(np.floor(initial.reshape(-1, 3)*model.scale).astype(np.int64))
    assert best_integer is not None
    remaining = max(0, deadline-time.monotonic())
    relaxed = continuous(model, initial, deadline - min(8, remaining*0.23), checkpoint)
    now = time.monotonic()
    polish(model, best_integer, min(deadline, now+max(4, min(30, (deadline-now)*0.24))), checkpoint)
    if time.monotonic() < deadline:
        refine(model, lambda: best_integer, deadline, checkpoint, relaxed)


def main():
    instance_path, output_path = map(Path, sys.argv[1:])
    raw = instance_path.read_bytes()
    reserve = min(14, max(0.5, SECONDS_LEFT * 0.08))
    solve(json.loads(raw), hashlib.sha256(raw).hexdigest(), output_path, START + SECONDS_LEFT - reserve)


if __name__ == '__main__':
    main()
